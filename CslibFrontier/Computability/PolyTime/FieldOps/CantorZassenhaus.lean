/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Algebra.CantorZassenhaus
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.PolyTime.FieldOps.Kernel
public import CslibFrontier.Computability.PolyTime.FieldOps.PolyDiv
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import Mathlib.LinearAlgebra.Span.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Foundations.NumberTheory.FiniteField.QuadraticChar
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Tactic.PolyTime
import Mathlib.FieldTheory.Finite.Trace

/-!
# Executable polynomial-time Cantor-Zassenhaus splitting and strict PPT prime-field root finding

This module lifts the characteristic-independent degree-one Cantor-Zassenhaus finite-field
root-finding algorithm of `CslibFrontier/Algorithms/Algebra/CantorZassenhaus.lean` (Edward Lockhart)
to executable represented-field operations over `Cslib.FieldOps`, decoupling deterministic
sample-driven factor refinement from randomness generation:

1. **Deterministic sample-driven core (`linearPart`, `czSplitPoly`, `czRefineList`, `czRefineSeq`,
   `extractLinearRoots`, `czRootsOfSamples`)**: computes the squarefree linear part
   `gcd(p, X^q - X mod p)` using `Cslib.FieldOps.ppowMod` and `Cslib.FieldOps.pgcd`, refines
   factors across an explicit list `samples : List α`, and returns `some roots` only when every
   remaining factor has length at most `2` (zero-error Las Vegas verification), or `none` if any
   higher-degree factor remains unsplit. Each split in `czRefineList` guards both factor lengths
   and `h.length + d.length ≤ g.length + 1`, guaranteeing unconditionally that the factor-list
   potential never increases and yielding an unconditional `ComputableInPolyTime` certificate in
   binary field cardinality `q : encNat`.
2. **Characteristic-2 deterministic `F₂`-basis completeness (`czSeparates_of_span_eq_top_charTwo`,
   `Lawful.czRootsOfSamples_charTwo_of_span_eq_top`)**: over any finite field `F` of characteristic
   `2`, any sample list spanning `F` over `ZMod 2` separates every pair of distinct elements under
   Frobenius-trace splitting, so `czRootsOfSamples` succeeds deterministically with zero error.
3. **Binary-prime strict PPT root finding (`zmodBinOpsFindRootsCZ`)**: draws `rounds` independent
   approximately uniform residues from `ProbComp.sampleModNat (Nat.log 2 p + 5) p` via
   `OracleComp.replicate` and maps `(zmodBinOps p).czRootsOfSamples p`. This yields uniform
   `Cslib.Probability.IsPPTOn` in binary `p : encNat`, zero-error exactness on every supported
   `some`, and failure probability at most `d ^ 2 * (3 / 4) ^ rounds` across all primes `p`
   (including `p = 2`).

## Main definitions

* `Cslib.FieldOps.CZSeparates`: pure degree-one Cantor-Zassenhaus root-separation predicate.
* `Cslib.FieldOps.linearPart`, `Cslib.FieldOps.czSplitPoly`, `Cslib.FieldOps.czRefineList`,
  `Cslib.FieldOps.czRefineSeq`, `Cslib.FieldOps.extractLinearRoots`,
  `Cslib.FieldOps.czRootsOfSamples`: executable deterministic Cantor-Zassenhaus splitting and
  zero-error root extraction over `FieldOps`.
* `Cslib.FieldOps.zmodBinOpsFindRootsCZ`: strict PPT binary-prime univariate root finder over
  `ZMod p`.

## Main results

* `Cslib.FieldOps.Lawful.linearPart_map`, `Cslib.FieldOps.Lawful.czSplitPoly_map`,
  `Cslib.FieldOps.Lawful.czRefineList_map`, `Cslib.FieldOps.Lawful.czRefineSeq_map`,
  `Cslib.FieldOps.Lawful.extractLinearRoots_map`: exact correspondence with
  `Cslib.Algorithms.Algebra.CantorZassenhaus`.
* `Cslib.FieldOps.Lawful.czRootsOfSamples_spec`,
  `Cslib.FieldOps.Lawful.czRootsOfSamples_ne_none_of_separates`: zero-error soundness,
  completeness, duplicate-freeness, and deterministic splitting criterion.
* `Cslib.FieldOps.czSeparates_of_span_eq_top_charTwo`,
  `Cslib.FieldOps.Lawful.czRootsOfSamples_charTwo_of_span_eq_top`: deterministic completeness over
  characteristic-2 spanning bases.
* `Cslib.FieldOps.IsPolyTime.czRootsOfSamples`: unconditional polynomial-time certificate in
  binary field cardinality `q : encNat`.
* `Cslib.FieldOps.toOuterMeasure_replicate_not_czSeparates_le`,
  `Cslib.FieldOps.zmodBinOpsFindRootsCZ_spec`, `Cslib.FieldOps.zmodBinOpsFindRootsCZ_none_le`,
  `Cslib.FieldOps.isPPTOn_zmodBinOpsFindRootsCZ`: single-pair separation amplification, zero-error
  exactness, failure-probability bound, and uniform strict PPT certificate in binary `p : encNat`.

## References

* Adapted from `CslibFrontier/Algorithms/Algebra/CantorZassenhaus.lean` by Edward Lockhart in
  `https://github.com/cslib-community/cslib-frontier` (Apache-2.0, commit
  `9ec6563f4c6325fb19155c722c9ac191dba1e4aa`), lifted from abstract `Polynomial.CoeffList`
  arithmetic and uniform finite-field sampling to executable `Cslib.FieldOps` operations,
  unconditional binary-`q` polynomial-time certificates, characteristic-2 spanning-basis
  completeness, and strict PPT binary-prime sampling.
* [D. G. Cantor and H. Zassenhaus, *A New Algorithm for Factoring Polynomials over Finite
  Fields*][CantorZassenhaus1981]
* [M. O. Rabin, *Probabilistic Algorithms in Finite Fields*][Rabin1980b]
* [J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*][vonZurGathenGerhard2013],
  Chapter 14 (§§14.3, 14.5 and Exercise 14.16)
-/

public section

namespace Cslib.FieldOps

open Polynomial Polynomial.CoeffList Turing.MultiTapeTM Cslib.Algorithms.Algebra
open Cslib.Probability
open scoped ENNReal

/-! ### Deterministic splitting predicate and executable `FieldOps` operations -/

section Defs

/-- Sample `a : R` separates distinct roots `r₁` and `r₂` under degree-one Cantor-Zassenhaus
splitting for field cardinality `q`: for odd `q`, `(r₁ - a)^((q - 1) / 2) = 1` and
`(r₂ - a)^((q - 1) / 2) = 1` have opposite truth values; for even `q`, the `Nat.log 2 q`-term
Frobenius trace sums of `a * r₁` and `a * r₂` do not vanish simultaneously. -/
@[expose] def CZSeparates {R : Type*} [Ring R] (q : ℕ) (a r₁ r₂ : R) : Prop :=
  if q % 2 = 1 then
    ¬ ((r₁ - a) ^ ((q - 1) / 2) = 1 ↔ (r₂ - a) ^ ((q - 1) / 2) = 1)
  else
    ¬ ((∑ k ∈ Finset.range (Nat.log 2 q), (a * r₁) ^ (2 ^ k) = 0) ↔
      (∑ k ∈ Finset.range (Nat.log 2 q), (a * r₂) ^ (2 ^ k) = 0))

variable {α : Type} [DecidableEq α]

/-- Squarefree linear-factor part `gcd(p, X^q - X mod p)` of a univariate coefficient list `p`
over `ops`. Returns `ops.ptrim p` directly when `(ops.ptrim p).length ≤ 1` so the zero polynomial
yields `[]` and constant polynomials avoid unnecessary modular exponentiation. -/
@[expose] def linearPart (ops : FieldOps α) (q : ℕ) (p : List α) : List α :=
  let p' := ops.ptrim p
  if p'.length ≤ 1 then p'
  else ops.pgcd p' (ops.psub (ops.ppowMod [ops.zero, ops.one] q p') [ops.zero, ops.one])

/-- Degree-one Cantor-Zassenhaus splitting polynomial over `ops` for field cardinality `q` and
sample `a`: `(X - a)^((q - 1) / 2) - 1 mod g` when `q` is odd, and the Frobenius trace polynomial
`ops.tracePolyMod (Nat.log 2 q) a g` when `q` is even. -/
@[expose] def czSplitPoly (ops : FieldOps α) (q : ℕ) (a : α) (g : List α) : List α :=
  if q % 2 = 1 then
    ops.psub (ops.ppowMod [ops.sub ops.zero a, ops.one] ((q - 1) / 2) g) [ops.one]
  else
    ops.tracePolyMod (Nat.log 2 q) a g

/-- Refine a list of candidate factors over `ops` using one sample `a`.

Factors of length at most `2` are kept unchanged. Each factor `g` of length greater than `2` is
split into `[h, d]` with `h = ops.pgcd g (ops.czSplitPoly q a g)` and `d = ops.pdiv g h` only when
both factors satisfy `2 ≤ length < g.length` and `h.length + d.length ≤ g.length + 1`, guaranteeing
unconditionally that the total degree-sum potential never increases. -/
@[expose] def czRefineList (ops : FieldOps α) (q : ℕ) (a : α)
    (factors : List (List α)) : List (List α) :=
  factors.flatMap fun g =>
    if g.length ≤ 2 then [g]
    else
      let h := ops.pgcd g (ops.czSplitPoly q a g)
      let d := ops.pdiv g h
      if 2 ≤ h.length ∧ h.length < g.length ∧ 2 ≤ d.length ∧ d.length < g.length ∧
          h.length + d.length ≤ g.length + 1 then
        [h, d]
      else [g]

/-- Fold `ops.czRefineList q` sequentially across a list of samples `samples`. -/
@[expose] def czRefineSeq (ops : FieldOps α) (q : ℕ) (samples : List α)
    (factors : List (List α)) : List (List α) :=
  samples.foldl (fun facs a => ops.czRefineList q a facs) factors

/-- Extract `-c₀ / c₁` (normalized via `ops.norm`) from every length-2 factor `[c₀, c₁]` whose
leading coefficient is nonzero modulo `ops.norm`. -/
@[expose] def extractLinearRoots (ops : FieldOps α) (factors : List (List α)) : List α :=
  let z0 := ops.norm ops.zero
  (factors.filter fun g =>
    decide (g.length = 2) && !decide (ops.norm (g.getD 1 ops.zero) = z0)).map fun g =>
      ops.norm (ops.sub ops.zero (ops.mul (g.getD 0 ops.zero) (ops.inv (g.getD 1 ops.zero))))

/-- Zero-error deterministic Cantor-Zassenhaus root finder over `ops` driven by an explicit sample
list `samples`. Returns `some []` when `(ops.linearPart q p).length ≤ 1`, returns
`some (ops.extractLinearRoots facs)` when every factor after refining with `samples` has length at
most `2`, and returns `none` if any higher-degree factor remains unsplit. -/
@[expose] def czRootsOfSamples (ops : FieldOps α) (q : ℕ) (samples p : List α) :
    Option (List α) :=
  let g0 := ops.linearPart q p
  if g0.length ≤ 1 then some []
  else
    let facs := ops.czRefineSeq q samples [g0]
    if facs.all fun g => decide (g.length ≤ 2) then
      some (ops.extractLinearRoots facs)
    else none

end Defs

/-! ### Unconditional structural bounds and normalization closure -/

section Structural

variable {α : Type} [DecidableEq α]

/-- `ops.linearPart q [] = []`. -/
@[simp, scoped grind =]
theorem linearPart_nil (ops : FieldOps α) (q : ℕ) : ops.linearPart q [] = [] := by
  simp [linearPart]

/-- Unconditional length bound `(ops.linearPart q p).length ≤ p.length`. -/
theorem length_linearPart_le (ops : FieldOps α) (q : ℕ) (p : List α) :
    (ops.linearPart q p).length ≤ p.length := by
  dsimp only [linearPart]
  have hp' := ops.length_ptrim_le p
  split_ifs with hlen
  · exact hp'
  · have hpow := ops.length_ppowMod_le [ops.zero, ops.one] q (ops.ptrim p)
    have hptrim := ops.length_ptrim_le (ops.ptrim p)
    have hsub := ops.length_psub_le (ops.ppowMod [ops.zero, ops.one] q (ops.ptrim p))
      [ops.zero, ops.one]
    have hgcd := ops.length_pgcd_le (ops.ptrim p)
      (ops.psub (ops.ppowMod [ops.zero, ops.one] q (ops.ptrim p)) [ops.zero, ops.one])
    simp only [List.length_cons, List.length_nil] at hsub
    omega

scoped grind_pattern length_linearPart_le => (ops.linearPart q p).length

/-- Every entry of `ops.linearPart q p` satisfies any predicate closed under `ops.norm`. -/
theorem mem_linearPart_closed (ops : FieldOps α) {P : α → Prop}
    (hnorm : ∀ a, P (ops.norm a)) (q : ℕ) (p : List α) {v : α} (hv : v ∈ ops.linearPart q p) :
    P v := by
  dsimp only [linearPart] at hv
  split_ifs at hv
  · exact ops.mem_ptrim_closed hnorm _ hv
  · exact ops.mem_pgcd_closed hnorm _ _ hv

/-- Refining with an empty sample list leaves factors unchanged. -/
@[simp, scoped grind =]
theorem czRefineSeq_nil (ops : FieldOps α) (q : ℕ) (factors : List (List α)) :
    ops.czRefineSeq q [] factors = factors := rfl

/-- Refining with `a :: rest` applies `ops.czRefineList q a` before continuing with `rest`. -/
@[simp, scoped grind =]
theorem czRefineSeq_cons (ops : FieldOps α) (q : ℕ) (a : α) (rest : List α)
    (factors : List (List α)) :
    ops.czRefineSeq q (a :: rest) factors =
      ops.czRefineSeq q rest (ops.czRefineList q a factors) := rfl

/-- Refining across concatenated sample lists composes sequentially. -/
@[simp, scoped grind =]
theorem czRefineSeq_append (ops : FieldOps α) (q : ℕ) (s₁ s₂ : List α)
    (factors : List (List α)) :
    ops.czRefineSeq q (s₁ ++ s₂) factors =
      ops.czRefineSeq q s₂ (ops.czRefineSeq q s₁ factors) :=
  List.foldl_append

/-- Degree-sum potential `∑ g, max 1 (g.length - 1)` bounding both factor count and factor lengths
unconditionally across `czRefineList` and `czRefineSeq`. -/
private def czPot (factors : List (List α)) : ℕ :=
  (factors.map fun g => max 1 (g.length - 1)).sum

omit [DecidableEq α] in
private theorem length_le_czPot (factors : List (List α)) : factors.length ≤ czPot factors := by
  induction factors with
  | nil => simp [czPot]
  | cons g rest ih =>
    simp only [czPot, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

omit [DecidableEq α] in
private theorem mem_length_le_czPot_add_one {factors : List (List α)} {g : List α}
    (hg : g ∈ factors) : g.length ≤ czPot factors + 1 := by
  induction factors with
  | nil => exact nomatch hg
  | cons x rest ih =>
    simp only [czPot, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hg with rfl | hmem
    · omega
    · have := ih hmem
      dsimp only [czPot] at this
      omega

private theorem czPot_czRefineList_le (ops : FieldOps α) (q : ℕ) (a : α)
    (factors : List (List α)) :
    czPot (ops.czRefineList q a factors) ≤ czPot factors := by
  induction factors with
  | nil => simp [czRefineList, czPot]
  | cons g rest ih =>
    simp only [czRefineList, List.flatMap_cons, czPot, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    split_ifs with hle hguard
    · simp only [List.map_singleton, List.sum_singleton]; omega
    · rcases hguard with ⟨hh2, _, hd2, _, hsum⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    · simp only [List.map_singleton, List.sum_singleton]; omega

private theorem czPot_czRefineSeq_le (ops : FieldOps α) (q : ℕ) (samples : List α)
    (factors : List (List α)) :
    czPot (ops.czRefineSeq q samples factors) ≤ czPot factors := by
  induction samples generalizing factors with
  | nil => exact le_rfl
  | cons a rest ih => exact (ih _).trans (czPot_czRefineList_le ops q a factors)

private theorem czRefineList_mem_closed (ops : FieldOps α) {P : α → Prop}
    (hnorm : ∀ a, P (ops.norm a)) (q : ℕ) (a : α) {factors : List (List α)}
    (hfacs : ∀ g ∈ factors, ∀ v ∈ g, P v) :
    ∀ g ∈ ops.czRefineList q a factors, ∀ v ∈ g, P v := by
  intro g' hg' v hv
  obtain ⟨g, hg, hg'mem⟩ := List.mem_flatMap.mp hg'
  by_cases hle : g.length ≤ 2
  · simp only [hle, ↓reduceIte, List.mem_singleton] at hg'mem
    exact hfacs g hg v (hg'mem ▸ hv)
  · simp only [hle, ↓reduceIte] at hg'mem
    split_ifs at hg'mem
    · rcases List.mem_pair.mp hg'mem with rfl | rfl
      · exact ops.mem_pgcd_closed hnorm _ _ hv
      · exact ops.mem_pdiv_closed hnorm _ _ hv
    · exact hfacs g hg v (List.mem_singleton.mp hg'mem ▸ hv)

/-- Unconditional length bound `(ops.extractLinearRoots factors).length ≤ factors.length`. -/
theorem length_extractLinearRoots_le (ops : FieldOps α) (factors : List (List α)) :
    (ops.extractLinearRoots factors).length ≤ factors.length := by
  simpa only [extractLinearRoots, List.length_map] using List.length_filter_le _ factors

scoped grind_pattern length_extractLinearRoots_le => (ops.extractLinearRoots factors).length

/-- Every element of `ops.extractLinearRoots factors` satisfies any predicate closed under
`ops.norm`. -/
theorem mem_extractLinearRoots_closed (ops : FieldOps α) {P : α → Prop}
    (hnorm : ∀ a, P (ops.norm a)) (factors : List (List α)) {v : α}
    (hv : v ∈ ops.extractLinearRoots factors) : P v := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
  exact hnorm _

/-- `ops.czRootsOfSamples q samples [] = some []`. -/
@[simp, scoped grind =]
theorem czRootsOfSamples_nil (ops : FieldOps α) (q : ℕ) (samples : List α) :
    ops.czRootsOfSamples q samples [] = some [] := by
  simp [czRootsOfSamples]

/-- Unconditional output-length bound: any `some roots` returned by `czRootsOfSamples` has length
at most `p.length`. -/
theorem length_czRootsOfSamples_le (ops : FieldOps α) (q : ℕ) (samples p roots : List α)
    (hsome : ops.czRootsOfSamples q samples p = some roots) :
    roots.length ≤ p.length := by
  dsimp only [czRootsOfSamples] at hsome
  split_ifs at hsome with hlen hall
  · injection hsome with hroots
    subst hroots
    exact Nat.zero_le _
  · injection hsome with hroots
    subst hroots
    have h1 := ops.length_extractLinearRoots_le (ops.czRefineSeq q samples [ops.linearPart q p])
    have h2 := length_le_czPot (ops.czRefineSeq q samples [ops.linearPart q p])
    have h3 : czPot (ops.czRefineSeq q samples [ops.linearPart q p]) ≤
        max 1 ((ops.linearPart q p).length - 1) := by
      simpa only [czPot, List.map_singleton, List.sum_singleton] using
        czPot_czRefineSeq_le ops q samples [ops.linearPart q p]
    have h4 := ops.length_linearPart_le q p
    omega

/-- Every root returned in `some roots` by `czRootsOfSamples` satisfies any predicate closed under
`ops.norm`. -/
theorem mem_czRootsOfSamples_closed (ops : FieldOps α) {P : α → Prop}
    (hnorm : ∀ a, P (ops.norm a)) (q : ℕ) (samples p roots : List α)
    (hsome : ops.czRootsOfSamples q samples p = some roots) {v : α} (hv : v ∈ roots) : P v := by
  dsimp only [czRootsOfSamples] at hsome
  split_ifs at hsome with hlen hall
  · injection hsome with hroots
    subst hroots
    exact nomatch hv
  · injection hsome with hroots
    subst hroots
    exact ops.mem_extractLinearRoots_closed hnorm _ hv

end Structural

/-! ### Algebraic correspondence with `Cslib.Algorithms.Algebra.CantorZassenhaus` -/

namespace Lawful

variable {α : Type} [DecidableEq α] {F : Type*} [Field F]
variable {ops : FieldOps α} {toField : α → F} {q₀ : ℕ}

/-- `(ops.linearPart q p).map toField` is always trimmed under `FieldOps.Lawful`. -/
theorem isTrimmed_map_linearPart (h : ops.Lawful toField q₀) (q : ℕ) (p : List α) :
    CoeffList.IsTrimmed ((ops.linearPart q p).map toField) := by
  dsimp only [linearPart]
  split_ifs
  · exact h.isTrimmed_map_ptrim p
  · exact h.isTrimmed_map_pgcd _ _

/-- Exact list-level correspondence between `ops.linearPart` and
`Cslib.Algorithms.Algebra.CantorZassenhaus.linearPartCL` on every nonzero polynomial `p`. -/
theorem linearPart_map [DecidableEq F] (h : ops.Lawful toField q₀) (q : ℕ) {p : List α}
    (hp : ofCoeffList (p.map toField) ≠ 0) :
    (ops.linearPart q p).map toField = CantorZassenhaus.linearPartCL q (p.map toField) := by
  refine (h.isTrimmed_map_linearPart q p).eq_of_ofCoeffList_eq (isTrimmed_gcd _ _) ?_
  have hp'_eq : ofCoeffList ((ops.ptrim p).map toField) = ofCoeffList (p.map toField) :=
    h.toRingLawful.ofCoeffList_ptrim p
  have hp'_ne : ofCoeffList ((ops.ptrim p).map toField) ≠ 0 := hp'_eq.symm ▸ hp
  have hp'_nil : (ops.ptrim p).map toField ≠ [] :=
    fun hnil => hp'_ne (by rw [hnil, ofCoeffList_nil])
  dsimp only [linearPart, CantorZassenhaus.linearPartCL]
  split_ifs with hlen
  · have hdeg0 : (ofCoeffList (p.map toField)).natDegree = 0 := by
      rw [← hp'_eq, (h.isTrimmed_map_ptrim p).natDegree_ofCoeffList hp'_nil, List.length_map]
      omega
    have hC : ofCoeffList (p.map toField) = C ((ofCoeffList (p.map toField)).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : (ofCoeffList (p.map toField)).coeff 0 ≠ 0 :=
      fun hc => hp (by rw [hC, hc, map_zero])
    have hu : IsUnit (ofCoeffList (p.map toField)) := hC ▸ Polynomial.isUnit_C.2 hc0.isUnit
    have hnegX : ofCoeffList (CoeffList.sub (CoeffList.powMod [0, 1] q (p.map toField)) [0, 1]) =
        -X := by
      simp [ofCoeffList_sub, ofCoeffList_powMod, ofCoeffList_cons,
        EuclideanDomain.mod_eq_zero.2 hu.dvd]
    have hdeg_lt : (ofCoeffList (p.map toField)).degree < (-X : F[X]).degree := by
      rw [degree_neg, degree_X, Polynomial.degree_eq_natDegree hp, hdeg0]
      exact WithBot.coe_lt_coe.2 Nat.zero_lt_one
    rw [hp'_eq, ofCoeffList_gcd, hnegX, EuclideanDomain.gcd_val,
      (Polynomial.mod_eq_self_iff (neg_ne_zero.2 X_ne_zero)).2 hdeg_lt,
      EuclideanDomain.gcd_val, EuclideanDomain.mod_eq_zero.2 hu.dvd,
      EuclideanDomain.gcd_zero_left]
  · rw [h.ofCoeffList_pgcd, h.toRingLawful.ofCoeffList_psub, h.ofCoeffList_ppowMod _ _ hp'_ne,
      hp'_eq, ofCoeffList_gcd, ofCoeffList_sub, ofCoeffList_powMod]
    simp [h.toRing_zero, h.toRing_one, ofCoeffList_cons]

/-- Exact list-level correspondence between `ops.czSplitPoly` and
`Cslib.Algorithms.Algebra.CantorZassenhaus.czSplitPoly` on every nonzero factor `g`. -/
theorem czSplitPoly_map [DecidableEq F] (h : ops.Lawful toField q₀) (q : ℕ) (a : α) {g : List α}
    (hg : ofCoeffList (g.map toField) ≠ 0) :
    (ops.czSplitPoly q a g).map toField =
      CantorZassenhaus.czSplitPoly q (toField a) (g.map toField) := by
  dsimp only [czSplitPoly, CantorZassenhaus.czSplitPoly, CantorZassenhaus.tracePolyModCL]
  split_ifs
  · rw [h.psub_map, h.ppowMod_map _ _ hg]
    simp [h.toRing_sub, h.toRing_zero, h.toRing_one]
  · exact h.tracePolyMod_map (Nat.log 2 q) a hg

private theorem czRefineList_singleton_map [DecidableEq F] (h : ops.Lawful toField q₀) (q : ℕ)
    (a : α) {g : List α} (hg_trim : CoeffList.IsTrimmed (g.map toField)) :
    (ops.czRefineList q a [g]).map (List.map toField) =
      CantorZassenhaus.czRefineList q (toField a) [g.map toField] := by
  by_cases hle2 : g.length ≤ 2
  · simp [czRefineList, CantorZassenhaus.czRefineList, hle2]
  have hg_ne : g.map toField ≠ [] := fun hnil => by
    have := congrArg List.length hnil; simp only [List.length_map, List.length_nil] at this; omega
  have hg0 : ofCoeffList (g.map toField) ≠ 0 := hg_trim.ofCoeffList_ne_zero hg_ne
  simp only [czRefineList, CantorZassenhaus.czRefineList, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.length_map, hle2, ↓reduceIte]
  set h_op := ops.pgcd g (ops.czSplitPoly q a g)
  set d_op := ops.pdiv g h_op
  have hh_map : h_op.map toField =
      CoeffList.gcd (g.map toField) (CantorZassenhaus.czSplitPoly q (toField a) (g.map toField)) :=
    by rw [h.pgcd_map, h.czSplitPoly_map q a hg0]
  have hd_map : d_op.map toField = CoeffList.div (g.map toField) (h_op.map toField) :=
    h.pdiv_map g h_op
  rw [← hh_map, List.length_map]
  by_cases hsplit : h_op.length ≤ 1 ∨ h_op.length ≥ g.length
  · have hnot : ¬ (2 ≤ h_op.length ∧ h_op.length < g.length ∧ 2 ≤ d_op.length ∧
        d_op.length < g.length ∧ h_op.length + d_op.length ≤ g.length + 1) := by omega
    rw [ite_eq_right hnot, ite_eq_left hsplit]
    rfl
  · have hmul : ofCoeffList (d_op.map toField) * ofCoeffList (h_op.map toField) =
        ofCoeffList (g.map toField) :=
      h.ofCoeffList_pdiv_mul_of_dvd (h.ofCoeffList_pgcd_dvd_left g _)
    obtain ⟨hd0, hh0⟩ := mul_ne_zero_iff.mp (hmul ▸ hg0)
    have hdeg := hmul ▸ natDegree_mul hd0 hh0
    have hlg : (ofCoeffList (g.map toField)).natDegree = g.length - 1 := by
      simpa only [List.length_map] using hg_trim.natDegree_ofCoeffList hg_ne
    have hlh : (ofCoeffList (h_op.map toField)).natDegree = h_op.length - 1 := by
      simpa only [List.length_map] using (h.isTrimmed_map_pgcd g _).natDegree_ofCoeffList
        fun hnil => hh0 (by rw [hnil, ofCoeffList_nil])
    have hld : (ofCoeffList (d_op.map toField)).natDegree = d_op.length - 1 := by
      simpa only [List.length_map] using (h.isTrimmed_map_pdiv g h_op).natDegree_ofCoeffList
        fun hnil => hd0 (by rw [hnil, ofCoeffList_nil])
    have hcond : 2 ≤ h_op.length ∧ h_op.length < g.length ∧ 2 ≤ d_op.length ∧
        d_op.length < g.length ∧ h_op.length + d_op.length ≤ g.length + 1 := by omega
    rw [ite_eq_left hcond, ite_eq_right hsplit, List.map_cons, List.map_singleton, hd_map]

/-- Exact list-level correspondence between `ops.czRefineList` and
`Cslib.Algorithms.Algebra.CantorZassenhaus.czRefineList` on trimmed factor lists. -/
theorem czRefineList_map [DecidableEq F] (h : ops.Lawful toField q₀) (q : ℕ) (a : α)
    {factors : List (List α)} (htrim : ∀ g ∈ factors, CoeffList.IsTrimmed (g.map toField)) :
    (ops.czRefineList q a factors).map (List.map toField) =
      CantorZassenhaus.czRefineList q (toField a) (factors.map (List.map toField)) := by
  induction factors with
  | nil => rfl
  | cons g rest ih =>
    have hhead := h.czRefineList_singleton_map q a (htrim g (List.mem_cons_self ..))
    have htail := ih fun x hx => htrim x (List.mem_cons_of_mem _ hx)
    simpa only [czRefineList, CantorZassenhaus.czRefineList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append, List.map_cons] using congrArg₂ (· ++ ·) hhead htail

/-- Exact list-level correspondence between `ops.czRefineSeq` and folding
`Cslib.Algorithms.Algebra.CantorZassenhaus.czRefineList` across `samples.map toField` on trimmed
factor lists. -/
theorem czRefineSeq_map [DecidableEq F] (h : ops.Lawful toField q₀) (q : ℕ) (samples : List α)
    {factors : List (List α)} (htrim : ∀ g ∈ factors, CoeffList.IsTrimmed (g.map toField)) :
    (ops.czRefineSeq q samples factors).map (List.map toField) =
      (samples.map toField).foldl (fun facs a => CantorZassenhaus.czRefineList q a facs)
        (factors.map (List.map toField)) := by
  induction samples generalizing factors with
  | nil => rfl
  | cons a rest ih =>
    have htrim' : ∀ g ∈ ops.czRefineList q a factors, CoeffList.IsTrimmed (g.map toField) :=
      fun g hg => CantorZassenhaus.isTrimmed_of_mem_czRefineList q (toField a)
        (fun _ hfx => by obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hfx; exact htrim f hf)
        (h.czRefineList_map q a htrim ▸ List.mem_map_of_mem hg)
    rw [czRefineSeq_cons, List.map_cons, List.foldl_cons, ih htrim', h.czRefineList_map q a htrim]

/-- Exact list-level correspondence between `ops.extractLinearRoots` and
`Cslib.Algorithms.Algebra.CantorZassenhaus.extractLinearRoots`. -/
theorem extractLinearRoots_map [DecidableEq F] (h : ops.Lawful toField q₀)
    (factors : List (List α)) :
    (ops.extractLinearRoots factors).map toField =
      CantorZassenhaus.extractLinearRoots (factors.map (List.map toField)) := by
  induction factors with
  | nil => rfl
  | cons g rest ih =>
    rcases g with _ | ⟨c₀, _ | ⟨c₁, _ | ⟨c₂, gs⟩⟩⟩
    · exact ih
    · exact ih
    · rw [List.map_cons, List.map_cons, List.map_singleton,
        CantorZassenhaus.extractLinearRoots_cons_pair]
      by_cases hc₁ : toField c₁ = 0
      · have hzero : ops.norm c₁ = ops.norm ops.zero := by
          rw [h.norm_eq_iff, h.toRing_zero, hc₁]
        have hnil : ops.extractLinearRoots ([c₀, c₁] :: rest) = ops.extractLinearRoots rest := by
          dsimp only [extractLinearRoots]
          rw [List.filter_cons]
          simp only [List.length_cons, List.length_nil, decide_true, Bool.true_and,
            List.getD_cons_succ, List.getD_cons_zero, hzero, decide_true, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte]
        rw [hnil, ite_eq_right (not_not.mpr hc₁), ih]
      · have hne : ops.norm c₁ ≠ ops.norm ops.zero := by
          rw [ne_eq, h.norm_eq_iff, h.toRing_zero]
          exact hc₁
        have hcons : ops.extractLinearRoots ([c₀, c₁] :: rest) =
            ops.norm (ops.sub ops.zero (ops.mul c₀ (ops.inv c₁))) ::
              ops.extractLinearRoots rest := by
          dsimp only [extractLinearRoots]
          rw [List.filter_cons]
          simp only [List.length_cons, List.length_nil, decide_true, Bool.true_and,
            List.getD_cons_succ, List.getD_cons_zero, hne, decide_false, Bool.not_false,
            ↓reduceIte, List.map_cons]
        have hval : toField (ops.norm (ops.sub ops.zero (ops.mul c₀ (ops.inv c₁)))) =
            -(toField c₀ / toField c₁) := by
          rw [h.toRing_norm, h.toRing_sub, h.toRing_zero, h.toRing_mul, h.toField_inv hc₁,
            zero_sub, div_eq_mul_inv]
        rw [hcons, List.map_cons, ite_eq_left hc₁, ih, hval]
    · have hnil : ops.extractLinearRoots ((c₀ :: c₁ :: c₂ :: gs) :: rest) =
          ops.extractLinearRoots rest := by
        dsimp only [extractLinearRoots]
        rw [List.filter_cons]
        simp only [List.length_cons, show ¬ (gs.length + 1 + 1 + 1 = 2) by omega, decide_false,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [hnil]
      exact ih

/-! ### Zero-error soundness, completeness, duplicate-freeness, and splitting criterion -/

/-- **Zero-error exactness** of `FieldOps.czRootsOfSamples`: whenever `czRootsOfSamples` returns
`some roots` for a nonzero polynomial `p` over a finite field `F`, `roots` decodes without
duplicates to the exact set of `F`-roots of `ofCoeffList (p.map toField)`. -/
theorem czRootsOfSamples_spec [Fintype F] (h : ops.Lawful toField q₀)
    {samples p roots : List α} (hp : ofCoeffList (p.map toField) ≠ 0)
    (hsome : ops.czRootsOfSamples (Fintype.card F) samples p = some roots) :
    (roots.map toField).Nodup ∧
      ∀ r : F, r ∈ roots.map toField ↔ (ofCoeffList (p.map toField)).eval r = 0 := by
  classical
  set q := Fintype.card F
  have hg0_map := h.linearPart_map q hp
  dsimp only [czRootsOfSamples] at hsome
  set g0 := ops.linearPart q p
  split_ifs at hsome with hlen0 hall
  · injection hsome with hroots
    subst hroots
    refine ⟨List.nodup_nil, fun r => ⟨fun hmem => (List.not_mem_nil hmem).elim, fun hr => ?_⟩⟩
    have hdvd : X - C r ∣ ofCoeffList (CantorZassenhaus.linearPartCL q (p.map toField)) :=
      ((CantorZassenhaus.linearPartCL_spec (p.map toField)).2.2 r).mp hr
    have hdeg1 := natDegree_le_of_dvd hdvd (ofCoeffList_gcd_ne_zero (.inl hp))
    have hdeg2 := natDegree_ofCoeffList_le (CantorZassenhaus.linearPartCL q (p.map toField))
    have hlen_cl : (CantorZassenhaus.linearPartCL q (p.map toField)).length = g0.length := by
      rw [← hg0_map, List.length_map]
    rw [natDegree_X_sub_C] at hdeg1
    omega
  · injection hsome with hroots
    subst hroots
    set facs := ops.czRefineSeq q samples [g0]
    have hseq : facs.map (List.map toField) =
        (samples.map toField).foldl (fun fs a => CantorZassenhaus.czRefineList q a fs)
          [CantorZassenhaus.linearPartCL q (p.map toField)] := by
      simpa only [List.map_singleton, hg0_map] using
        h.czRefineSeq_map q samples (factors := [g0]) fun x hx =>
          List.mem_singleton.mp hx ▸ h.isTrimmed_map_linearPart q p
    have hinv : CantorZassenhaus.FactorsInv
        (ofCoeffList (CantorZassenhaus.linearPartCL q (p.map toField)))
        (facs.map (List.map toField)) :=
      hseq ▸ CantorZassenhaus.foldl_czRefineList_preserves_inv q (samples.map toField)
        (CantorZassenhaus.factorsInv_singleton_linearPartCL q
          (by rw [← hg0_map, List.length_map]; omega))
    have hlen : ∀ g ∈ facs.map (List.map toField), g.length ≤ 2 := by
      intro g hg
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
      simpa only [List.length_map] using of_decide_eq_true (List.all_eq_true.mp hall f hf)
    rw [h.extractLinearRoots_map facs]
    exact CantorZassenhaus.extractLinearRoots_spec_of_factorsInv hinv hlen

private theorem czRootsOfSamples_eq_some_nil_of_zero (h : ops.Lawful toField q₀) (q : ℕ)
    (samples : List α) {p : List α} (hp : ofCoeffList (p.map toField) = 0) :
    ops.czRootsOfSamples q samples p = some [] := by
  have hnil : (ops.ptrim p).map toField = [] := by
    by_contra hne
    exact (h.isTrimmed_map_ptrim p).ofCoeffList_ne_zero hne
      ((h.toRingLawful.ofCoeffList_ptrim p).trans hp)
  simp [czRootsOfSamples, linearPart, List.map_eq_nil_iff.mp hnil]

/-- **Deterministic splitting criterion**: if every pair of distinct `F`-roots of `p` is separated
(`CZSeparates`) by at least one sample in `samples`, then
`ops.czRootsOfSamples (Fintype.card F) samples p` succeeds (`≠ none`). -/
theorem czRootsOfSamples_ne_none_of_separates [Fintype F] (h : ops.Lawful toField q₀)
    {samples p : List α}
    (hsep : ∀ r₁ r₂ : F, (ofCoeffList (p.map toField)).eval r₁ = 0 →
      (ofCoeffList (p.map toField)).eval r₂ = 0 → r₁ ≠ r₂ →
      ∃ a ∈ samples, CZSeparates (Fintype.card F) (toField a) r₁ r₂) :
    ops.czRootsOfSamples (Fintype.card F) samples p ≠ none := by
  classical
  by_cases hp : ofCoeffList (p.map toField) = 0
  · simp [h.czRootsOfSamples_eq_some_nil_of_zero (Fintype.card F) samples hp]
  set q := Fintype.card F
  have hg0_map := h.linearPart_map q hp
  dsimp only [czRootsOfSamples]
  set g0 := ops.linearPart q p
  split_ifs with hlen0 hall
  · simp
  · simp
  · exfalso
    apply hall
    rw [List.all_eq_true]
    intro g hg
    rw [decide_eq_true_eq]
    have hseq : (ops.czRefineSeq q samples [g0]).map (List.map toField) =
        (samples.map toField).foldl (fun fs a => CantorZassenhaus.czRefineList q a fs)
          [CantorZassenhaus.linearPartCL q (p.map toField)] := by
      simpa only [List.map_singleton, hg0_map] using
        h.czRefineSeq_map q samples (factors := [g0]) fun x hx =>
          List.mem_singleton.mp hx ▸ h.isTrimmed_map_linearPart q p
    have hle := CantorZassenhaus.length_le_two_of_mem_foldl_czRefineList
      (fun r₁ r₂ hr₁ hr₂ hne => by
        obtain ⟨a, ha, ha_sep⟩ := hsep r₁ r₂ hr₁ hr₂ hne
        refine ⟨toField a, List.mem_map_of_mem ha, fun f hf₁ hf₂ => ?_⟩
        have hev_mod (P : F[X]) (r : F) (hr : X - C r ∣ ofCoeffList f) :
            (P % ofCoeffList f).eval r = P.eval r :=
          Polynomial.eval_mod_eq_self_of_root (dvd_iff_isRoot.mp hr)
        dsimp only [CZSeparates, CantorZassenhaus.czSplitPoly,
          CantorZassenhaus.tracePolyModCL] at ha_sep ⊢
        split_ifs at ha_sep ⊢
        · simpa only [ofCoeffList_sub, ofCoeffList_powMod, ofCoeffList_cons, ofCoeffList_nil,
            eval_sub, hev_mod _ r₁ hf₁, hev_mod _ r₂ hf₂, map_neg, map_one, mul_zero, add_zero,
            mul_one, eval_pow, eval_add, eval_C, eval_X, eval_one, sub_eq_zero,
            neg_add_eq_sub] using ha_sep
        · rw [Cslib.ForMathlib.Polynomial.CoeffList.ofCoeffList_tracePolyMod]
          simpa only [hev_mod _ r₁ hf₁, hev_mod _ r₂ hf₂, eval_finsetSum, eval_pow, eval_mul,
            eval_C, eval_X] using ha_sep)
      (g.map toField) (hseq ▸ List.mem_map_of_mem hg)
    simpa only [List.length_map] using hle

end Lawful

/-! ### Characteristic-2 deterministic `F₂`-basis completeness -/

/-- **Characteristic-2 deterministic `F₂`-basis separation**: over any finite field `F` of
characteristic `2` (`Algebra (ZMod 2) F`), any set `S : Set F` spanning `F` over `ZMod 2` contains
an element separating any two distinct `r₁ ≠ r₂ : F` under Frobenius-trace splitting. -/
theorem czSeparates_of_span_eq_top_charTwo {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {S : Set F} (hspan : Submodule.span (ZMod 2) S = ⊤)
    {r₁ r₂ : F} (hr : r₁ ≠ r₂) :
    ∃ a ∈ S, CZSeparates (Fintype.card F) a r₁ r₂ := by
  have hcard : Fintype.card F = 2 ^ Module.finrank (ZMod 2) F := by
    simpa only [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
  have hfin_pos : 0 < Module.finrank (ZMod 2) F := by
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    by_contra h0
    have hle : Module.finrank (ZMod 2) F = 0 := by omega
    rw [hcard, hle, pow_zero] at h1
    omega
  have heven : Fintype.card F % 2 ≠ 1 := by
    rw [hcard, show Module.finrank (ZMod 2) F = (Module.finrank (ZMod 2) F - 1) + 1 by omega,
      pow_succ]
    omega
  have hlog : Nat.log 2 (Fintype.card F) = Module.finrank (ZMod 2) F := by
    rw [hcard, Nat.log_pow Nat.one_lt_two]
  let tr : F →ₗ[ZMod 2] ZMod 2 := Algebra.trace (ZMod 2) F
  let φ : F →ₗ[ZMod 2] ZMod 2 := tr.comp (LinearMap.mulRight (ZMod 2) (r₁ - r₂))
  have htr_sum (x : F) : ∑ k ∈ Finset.range (Nat.log 2 (Fintype.card F)), x ^ 2 ^ k =
      algebraMap (ZMod 2) F (tr x) := by
    rw [hlog, FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) F x, Nat.card_zmod]
  have hsep_iff (a : F) : CZSeparates (Fintype.card F) a r₁ r₂ ↔ φ a ≠ 0 := by
    have hz2 : ∀ x y : ZMod 2, ¬ (x = 0 ↔ y = 0) ↔ x - y ≠ 0 := by decide
    simp only [CZSeparates, heven, ↓reduceIte, htr_sum, map_eq_zero, hz2, φ,
      LinearMap.comp_apply, LinearMap.mulRight_apply, mul_sub, map_sub]
  by_contra hall
  push Not at hall
  have hsub : S ⊆ LinearMap.ker φ := fun a ha => by
    have := (hsep_iff a).not.mp (hall a ha)
    simpa only [SetLike.mem_coe, LinearMap.mem_ker, not_not] using this
  have hker_top : LinearMap.ker φ = ⊤ := top_unique (hspan ▸ Submodule.span_le.mpr hsub)
  obtain ⟨x₀, hx₀⟩ := Algebra.trace_surjective (ZMod 2) F 1
  have hzero : φ (x₀ * (r₁ - r₂)⁻¹) = 0 := by
    rw [← LinearMap.mem_ker, hker_top]
    exact Submodule.mem_top
  simp only [φ, tr, LinearMap.comp_apply, LinearMap.mulRight_apply,
    inv_mul_cancel_right₀ (sub_ne_zero.mpr hr), hx₀] at hzero
  exact one_ne_zero hzero

/-- **Characteristic-2 deterministic completeness** for `FieldOps.czRootsOfSamples`: over a finite
field `F` of characteristic `2`, any sample list whose decoded elements span `F` over `ZMod 2`
causes `ops.czRootsOfSamples (Fintype.card F) samples p` to return `some roots` containing the
exact duplicate-free list of `F`-roots of every nonzero polynomial `p`. -/
theorem Lawful.czRootsOfSamples_charTwo_of_span_eq_top {α : Type} [DecidableEq α]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {ops : FieldOps α} {toField : α → F} {q₀ : ℕ}
    (h : ops.Lawful toField q₀) {samples p : List α}
    (hspan : Submodule.span (ZMod 2) {x : F | ∃ a ∈ samples, toField a = x} = ⊤)
    (hp : ofCoeffList (p.map toField) ≠ 0) :
    ∃ roots, ops.czRootsOfSamples (Fintype.card F) samples p = some roots ∧
      (roots.map toField).Nodup ∧
      ∀ r : F, r ∈ roots.map toField ↔ (ofCoeffList (p.map toField)).eval r = 0 := by
  have hne : ops.czRootsOfSamples (Fintype.card F) samples p ≠ none :=
    h.czRootsOfSamples_ne_none_of_separates fun r₁ r₂ _ _ hne => by
      obtain ⟨x, ⟨a, ha, rfl⟩, hsep⟩ := czSeparates_of_span_eq_top_charTwo hspan hne
      exact ⟨a, ha, hsep⟩
  obtain ⟨roots, hsome⟩ := Option.ne_none_iff_exists'.mp hne
  exact ⟨roots, hsome, h.czRootsOfSamples_spec hp hsome⟩

/-! ### Unconditional polynomial-time certificates (binary field cardinality `q : encNat`) -/

namespace IsPolyTime

open ComputableInPolyTime

variable {π α γ : Type} {ops : π → FieldOps α}
variable {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}

attribute [local fun_prop] listGetD_dyn zero one norm inv add sub mul
  ptrim psub pdiv ppowMod pgcd tracePolyMod decide_ne_norm_zero

private theorem linearPart_pt [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {q : γ → ℕ} {p : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hq : ComputableInPolyTime q encIn encNat)
    (hp : ComputableInPolyTime p encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).linearPart (q x) (p x)) encIn (encList encα) := by
  unfold FieldOps.linearPart
  polytime

private theorem czSplitPoly_pt [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {q : γ → ℕ} {a : γ → α} {g : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hq : ComputableInPolyTime q encIn encNat)
    (ha : ComputableInPolyTime a encIn encα)
    (hg : ComputableInPolyTime g encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).czSplitPoly (q x) (a x) (g x))
      encIn (encList encα) := by
  have hodd : ComputableInPolyTime (fun x => decide (q x % 2 = 1)) encIn encBool :=
    decide_eq' (binary_mod' hq (const 2)) (const 1)
  have hexp : ComputableInPolyTime (fun x => (q x - 1) / 2) encIn encNat :=
    binary_div' (binary_sub' hq (const 1)) (const 2)
  have hlog : ComputableInPolyTime (fun x => Nat.log 2 (q x)) encIn encUnary :=
    binary_log_two.comp hq
  have hbranch1 : ComputableInPolyTime (fun x =>
      (ops (s x)).psub ((ops (s x)).ppowMod
        [(ops (s x)).sub (ops (s x)).zero (a x), (ops (s x)).one] ((q x - 1) / 2) (g x))
        [(ops (s x)).one]) encIn (encList encα) := by
    polytime
  have hbranch2 : ComputableInPolyTime (fun x =>
      (ops (s x)).tracePolyMod (Nat.log 2 (q x)) (a x) (g x)) encIn (encList encα) :=
    h.tracePolyMod hs hlog ha hg
  exact (hodd.ite hbranch1 hbranch2).of_enc_eq fun x =>
    congrArg (encList encα) (by simp only [FieldOps.czSplitPoly, decide_eq_true_eq])

attribute [local fun_prop] linearPart_pt czSplitPoly_pt

private theorem czRefineList_pt [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {q : γ → ℕ} {a : γ → α} {factors : γ → List (List α)}
    (hs : ComputableInPolyTime s encIn encπ)
    (hq : ComputableInPolyTime q encIn encNat)
    (ha : ComputableInPolyTime a encIn encα)
    (hfacs : ComputableInPolyTime factors encIn (encList (encList encα))) :
    ComputableInPolyTime (fun x => (ops (s x)).czRefineList (q x) (a x) (factors x))
      encIn (encList (encList encα)) := by
  unfold FieldOps.czRefineList
  refine flatMapWithInput hfacs ?_
  polytime

attribute [local fun_prop] czRefineList_pt

private theorem czPot_le_encList_sq (encα : α ↪ List Bool) (factors : List (List α)) :
    czPot factors ≤
      (encList (encList encα) factors).length * ((encList (encList encα) factors).length + 1) := by
  have hsum : ∀ l : List (List α),
      (∀ g ∈ l, g.length ≤ (encList (encList encα) factors).length) →
      czPot l ≤ l.length * ((encList (encList encα) factors).length + 1) := fun l hl => by
    induction l with
    | nil => simp [czPot]
    | cons g rest ih =>
      simp only [czPot, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
      have hg := hl g (List.mem_cons_self ..)
      have hrest := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      dsimp only [czPot] at hrest
      omega
  have hmem : ∀ g ∈ factors, g.length ≤ (encList (encList encα) factors).length := fun g hg =>
    (length_le_length_encList encα g).trans (length_le_encList_of_mem (encList encα) hg)
  exact (hsum factors hmem).trans
    (Nat.mul_le_mul_right _ (length_le_length_encList (encList encα) factors))

private theorem czRefineSeq_pt [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {q : γ → ℕ} {samples : γ → List α} {factors : γ → List (List α)}
    (hs : ComputableInPolyTime s encIn encπ)
    (hq : ComputableInPolyTime q encIn encNat)
    (hsamples : ComputableInPolyTime samples encIn (encList encα))
    (hfacs : ComputableInPolyTime factors encIn (encList (encList encα))) :
    ComputableInPolyTime (fun x => (ops (s x)).czRefineSeq (q x) (samples x) (factors x))
      encIn (encList (encList encα)) := by
  obtain ⟨B, hB, hnorm_le, _, _, _⟩ := h.elemBound
  have hB' : PolyBounded (fun x => (encIn x).length) (fun x => B (s x)) :=
    hB.comp hs.polyBounded_length
  let L (x : γ) : ℕ := (encList (encList encα) (factors x)).length
  have hL : PolyBounded (fun x => (encIn x).length) L := hfacs.polyBounded_length
  let Btot (x : γ) : ℕ := B (s x) + L x
  have hBtot : PolyBounded (fun x => (encIn x).length) Btot := hB'.add hL
  unfold FieldOps.czRefineSeq
  refine foldlWith_inv (encA := encα) (encL := encList encα)
    (encB := encList (encList encα)) (encP := encProd encπ encNat)
    (par := fun x => (s x, q x)) (step := fun pq facs a => (ops pq.1).czRefineList pq.2 a facs)
    (hs.prod hq) hsamples hfacs (by polytime)
    (fun x facs => czPot facs ≤ czPot (factors x) ∧
      ∀ g ∈ facs, ∀ v ∈ g, (encα v).length ≤ Btot x)
    (fun x => ⟨le_rfl, fun g hg v hv =>
      ((length_le_encList_of_mem encα hv).trans
        (length_le_encList_of_mem (encList encα) hg)).trans (Nat.le_add_left _ _)⟩)
    (fun x facs a _ hinv =>
      ⟨(czPot_czRefineList_le (ops (s x)) (q x) a facs).trans hinv.1,
        czRefineList_mem_closed (ops (s x)) (P := fun v => (encα v).length ≤ Btot x)
          (fun u => (hnorm_le (s x) u).trans (Nat.le_add_right _ _)) (q x) a hinv.2⟩)
    (size := fun x => (L x * (L x + 1)) * (2 * ((L x * (L x + 1) + 1) * (2 * Btot x + 1)) + 1))
    (by growth_poly) (fun x facs hinv => ?_)
  have hpot : czPot facs ≤ L x * (L x + 1) :=
    hinv.1.trans (czPot_le_encList_sq encα (factors x))
  refine length_encList_le_mul (encList encα) ((length_le_czPot facs).trans hpot) fun g hg => ?_
  have hglen : g.length ≤ L x * (L x + 1) + 1 :=
    (mem_length_le_czPot_add_one hg).trans (Nat.add_le_add_right hpot 1)
  exact length_encList_le_mul encα hglen (hinv.2 g hg)

private theorem extractLinearRoots_pt [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {factors : γ → List (List α)}
    (hs : ComputableInPolyTime s encIn encπ)
    (hfacs : ComputableInPolyTime factors encIn (encList (encList encα))) :
    ComputableInPolyTime (fun x => (ops (s x)).extractLinearRoots (factors x))
      encIn (encList encα) := by
  unfold FieldOps.extractLinearRoots
  polytime

attribute [local fun_prop] czRefineSeq_pt extractLinearRoots_pt

/-- Compositional polynomial-time certificate for `FieldOps.czRootsOfSamples` with binary field
cardinality `q : encNat` (unconditional: requires no `FieldOps.Lawful` hypothesis). -/
@[fun_prop]
theorem czRootsOfSamples [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {q : γ → ℕ} {samples p : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hq : ComputableInPolyTime q encIn encNat)
    (hsamples : ComputableInPolyTime samples encIn (encList encα))
    (hp : ComputableInPolyTime p encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).czRootsOfSamples (q x) (samples x) (p x))
      encIn (encSilentOption (encList encα)) := by
  unfold FieldOps.czRootsOfSamples
  polytime

end IsPolyTime

/-! ### Binary-prime strict PPT univariate root finding over `ZMod p` -/

section ZModBinPPT

/-- Randomized binary-prime Cantor-Zassenhaus univariate root finder over `ZMod p` using
`FieldOps.zmodBinOps p`. Draws `rounds` independent approximately uniform residues modulo `p` from
`ProbComp.sampleModNat (Nat.log 2 p + 5) p` and runs the deterministic zero-error splitter
`FieldOps.czRootsOfSamples p`. -/
@[expose] noncomputable def zmodBinOpsFindRootsCZ (p rounds : ℕ) (poly : List ℕ) :
    ProbComp (Option (List ℕ)) :=
  (fun samples => (zmodBinOps p).czRootsOfSamples p samples poly) <$>
    OracleComp.replicate rounds (ProbComp.sampleModNat (Nat.log 2 p + 5) p)

/-- Uniform strict PPT certificate for `zmodBinOpsFindRootsCZ` with binary prime modulus
`p : encNat`, unary round count `rounds : encUnary`, and binary coefficient list `poly`. -/
@[fun_prop]
theorem isPPTOn_zmodBinOpsFindRootsCZ {γ : Type} {encIn : γ ↪ List Bool}
    {p rounds : γ → ℕ} {poly : γ → List ℕ}
    (hp : ComputableInPolyTime p encIn encNat)
    (hrounds : ComputableInPolyTime rounds encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encNat)) :
    IsPPTOn encIn (encSilentOption (encList encNat))
      (fun x => zmodBinOpsFindRootsCZ (p x) (rounds x) (poly x)) := by
  have hk : ComputableInPolyTime (fun x => Nat.log 2 (p x) + 5) encIn encUnary := by polytime
  have hrep := (isPPTOn_sampleModNat hk hp).replicate hrounds
  exact hrep.map_with
    (f := fun x samples => (zmodBinOps (p x)).czRootsOfSamples (p x) samples (poly x))
    (zmodBinOps_isPolyTime.czRootsOfSamples (by polytime) (by polytime) (by polytime) (by polytime))

/-- **Zero-error exactness** of `zmodBinOpsFindRootsCZ`: every `some roots` in the support of
`zmodBinOpsFindRootsCZ p rounds poly` decodes without duplicates to the exact set of `ZMod p`
roots of `ofCoeffList (poly.map Nat.cast)` whenever `poly` represents a nonzero polynomial. -/
theorem zmodBinOpsFindRootsCZ_spec {p : ℕ} [Fact p.Prime] (rounds : ℕ) {poly roots : List ℕ}
    (hp : ofCoeffList (poly.map (Nat.cast : ℕ → ZMod p)) ≠ 0)
    (hmem : some roots ∈ (ProbComp.eval (zmodBinOpsFindRootsCZ p rounds poly)).support) :
    (roots.map (Nat.cast : ℕ → ZMod p)).Nodup ∧
      ∀ r : ZMod p, r ∈ roots.map (Nat.cast : ℕ → ZMod p) ↔
        (ofCoeffList (poly.map (Nat.cast : ℕ → ZMod p))).eval r = 0 := by
  rw [zmodBinOpsFindRootsCZ, ProbComp.eval_map, PMF.mem_support_map_iff] at hmem
  obtain ⟨samples, _, hsome⟩ := hmem
  exact (zmodBinOps_lawful (p := p)).czRootsOfSamples_spec hp (by simpa [ZMod.card] using hsome)

open Classical in
private theorem card_not_czSeparates_zmod_le {p : ℕ} [Fact p.Prime] {r₁ r₂ : ZMod p}
    (hr : r₁ ≠ r₂) :
    3 * (Finset.univ.filter fun a : ZMod p => ¬ CZSeparates p a r₁ r₂).card ≤ 2 * p := by
  have hp : p.Prime := Fact.out
  have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
    (p := fun a => CZSeparates p a r₁ r₂)
  rw [Finset.card_univ, ZMod.card] at hcomp
  rcases hp.eq_two_or_odd with rfl | hodd
  · obtain ⟨a, _, ha⟩ := czSeparates_of_span_eq_top_charTwo (F := ZMod 2) Submodule.span_univ hr
    rw [ZMod.card] at ha
    have hpos : 0 < (Finset.univ.filter fun x : ZMod 2 => CZSeparates 2 x r₁ r₂).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    omega
  · have hp2 : 2 ≤ p := hp.two_le
    have hchar : ringChar (ZMod p) ≠ 2 := (ZMod.ringChar_zmod_n p).symm ▸ by omega
    have hsum : ∑ x : ZMod p, ((1 : ℤ) - (if CZSeparates p x r₁ r₂ then 2 else 0) -
          (if x = r₁ then 1 else 0) - (if x = r₂ then 1 else 0)) ≤ -1 := by
      refine (Finset.sum_le_sum fun x _ => ?_).trans_eq
        ((NumberTheory.FiniteField.sum_quadraticChar_sub_left_mul_sub_left hchar r₁ r₂).trans
          (by simp only [hr, ↓reduceIte, zero_sub]))
      rcases eq_or_ne x r₁ with rfl | h1
      · simp only [sub_self, quadraticChar_zero, zero_mul, ↓reduceIte, hr]
        split_ifs <;> omega
      rcases eq_or_ne x r₂ with rfl | h2
      · simp only [sub_self, quadraticChar_zero, mul_zero, ↓reduceIte, hr.symm]
        split_ifs <;> omega
      simp only [h1, h2, ↓reduceIte, sub_zero, CZSeparates, hodd,
        show (p - 1) / 2 = p / 2 by omega,
        quadraticChar_eq_pow_of_char_ne_two hchar (sub_ne_zero.mpr (Ne.symm h1)),
        quadraticChar_eq_pow_of_char_ne_two hchar (sub_ne_zero.mpr (Ne.symm h2)), ZMod.card]
      split_ifs <;> simp_all
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, Finset.sum_ite, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
      Finset.card_singleton] at hsum
    omega

open scoped Cslib.Probability.PMF in
private theorem toOuterMeasure_sampleModNat_not_czSeparates_le {p : ℕ} [Fact p.Prime]
    {r₁ r₂ : ZMod p} (hr : r₁ ≠ r₂) :
    (ProbComp.eval (ProbComp.sampleModNat (Nat.log 2 p + 5) p)).toOuterMeasure
      {a : ℕ | ¬ CZSeparates p (a : ZMod p) r₁ r₂} ≤ (3 : ℝ≥0∞) / 4 := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set μ := (ProbComp.eval (ProbComp.sampleModNat (Nat.log 2 p + 5) p)).map (Nat.cast : ℕ → ZMod p)
  set E : Set (ZMod p) := {a | ¬ CZSeparates p a r₁ r₂}
  have hunif : ((PMF.uniformOfFintype (ZMod p)).toOuterMeasure E).toReal ≤ (2 : ℝ) / 3 := by
    rw [Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, ZMod.card,
      div_le_div_iff₀ (by exact_mod_cast (Fact.out : p.Prime).pos) (by norm_num)]
    linarith [show (3 : ℝ) * (Finset.univ.filter (· ∈ E)).card ≤ 2 * p by
      exact_mod_cast card_not_czSeparates_zmod_le hr]
  have hdist : dist μ (PMF.uniformOfFintype (ZMod p)) ≤ (1 : ℝ) / 16 := by
    refine (ProbComp.dist_map_natCast_eval_sampleModNat_le (Nat.log 2 p + 5) p).trans ?_
    rw [show Nat.log 2 p + 5 = (Nat.log 2 p + 1) + 4 by omega, pow_add,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [show (p : ℝ) < (2 : ℝ) ^ (Nat.log 2 p + 1) by
      exact_mod_cast Nat.lt_pow_succ_log_self Nat.one_lt_two p]
  have habs := (abs_le.mp
    (Probability.PMF.abs_toOuterMeasure_toReal_sub_le_dist μ (PMF.uniformOfFintype (ZMod p)) E)).2
  refine (PMF.toOuterMeasure_map_apply (f := (Nat.cast : ℕ → ZMod p)) _ E).symm.trans_le ?_
  rw [← ENNReal.ofReal_toReal (Probability.PMF.toOuterMeasure_ne_top μ E)]
  exact (ENNReal.ofReal_le_ofReal (q := (3 : ℝ) / 4) (by linarith)).trans_eq
    (by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num)

/-- For every prime `p` (including `p = 2`) and every pair of distinct elements `r₁ ≠ r₂ : ZMod p`,
the probability that `rounds` independent draws from `ProbComp.sampleModNat (Nat.log 2 p + 5) p`
all fail to separate `r₁` and `r₂` under `CZSeparates` is at most `(3 / 4) ^ rounds`. -/
theorem toOuterMeasure_replicate_not_czSeparates_le {p : ℕ} [Fact p.Prime] (rounds : ℕ)
    {r₁ r₂ : ZMod p} (hr : r₁ ≠ r₂) :
    (ProbComp.eval (OracleComp.replicate rounds
        (ProbComp.sampleModNat (Nat.log 2 p + 5) p))).toOuterMeasure
      {samples | ∀ a ∈ samples, ¬ CZSeparates p (a : ZMod p) r₁ r₂} ≤
      ((3 : ℝ≥0∞) / 4) ^ rounds := by
  classical
  have hrep := ProbComp.toOuterMeasure_replicate_forall
    (ProbComp.sampleModNat (Nat.log 2 p + 5) p)
    (fun a => !decide (CZSeparates p (a : ZMod p) r₁ r₂)) rounds
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hrep
  exact hrep.trans_le (pow_le_pow_left (toOuterMeasure_sampleModNat_not_czSeparates_le hr) rounds)

/-- Failure probability of `zmodBinOpsFindRootsCZ`: for every prime `p` (including `p = 2`) and
every polynomial `poly` over `ZMod p` of degree at most `d`, `zmodBinOpsFindRootsCZ` returns
`none` with probability at most `d ^ 2 * (3 / 4) ^ rounds`. -/
theorem zmodBinOpsFindRootsCZ_none_le {p d : ℕ} [Fact p.Prime] (rounds : ℕ)
    (poly : List ℕ)
    (hdeg : (ofCoeffList (poly.map (Nat.cast : ℕ → ZMod p))).natDegree ≤ d) :
    (ProbComp.eval (zmodBinOpsFindRootsCZ p rounds poly)).toOuterMeasure {none} ≤
      (d ^ 2 : ℝ≥0∞) * ((3 : ℝ≥0∞) / 4) ^ rounds := by
  classical
  set P : Polynomial (ZMod p) := ofCoeffList (poly.map (Nat.cast : ℕ → ZMod p))
  by_cases hp : P = 0
  · have hempty :
        (fun samples => (zmodBinOps p).czRootsOfSamples p samples poly) ⁻¹' {none} = ∅ := by
      ext samples
      simp [(zmodBinOps_lawful (p := p)).czRootsOfSamples_eq_some_nil_of_zero p samples hp]
    rw [zmodBinOpsFindRootsCZ, ProbComp.eval_map, PMF.toOuterMeasure_map_apply, hempty,
      MeasureTheory.measure_empty]
    exact zero_le
  let Rset : Finset (ZMod p) := Finset.univ.filter fun r => P.eval r = 0
  have hRcard : Rset.card ≤ d :=
    (card_le_degree_of_subset_roots fun r hr => by simpa [Rset, mem_roots hp] using hr).trans hdeg
  set ν := ProbComp.eval (OracleComp.replicate rounds (ProbComp.sampleModNat (Nat.log 2 p + 5) p))
  rw [zmodBinOpsFindRootsCZ, ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
  calc
    ν.toOuterMeasure ((fun samples => (zmodBinOps p).czRootsOfSamples p samples poly) ⁻¹' {none})
      ≤ ν.toOuterMeasure (⋃ ab ∈ (Rset.offDiag : Set (ZMod p × ZMod p)),
          {samples | ∀ a ∈ samples, ¬ CZSeparates p (a : ZMod p) ab.1 ab.2}) := by
        refine MeasureTheory.measure_mono fun samples hnone => ?_
        by_contra hnot
        simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_offDiag, Set.mem_ofPred_eq,
          exists_prop, not_exists, not_and, not_forall, not_not] at hnot
        have hok := (zmodBinOps_lawful (p := p)).czRootsOfSamples_ne_none_of_separates
          fun r₁ r₂ hr₁ hr₂ hne => by
            simpa only [ZMod.card] using hnot (r₁, r₂)
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₁⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₂⟩, hne⟩
        rw [ZMod.card] at hok
        exact hok hnone
    _ ≤ ∑ ab ∈ Rset.offDiag,
          ν.toOuterMeasure {samples | ∀ a ∈ samples, ¬ CZSeparates p (a : ZMod p) ab.1 ab.2} :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ _ab ∈ Rset.offDiag, ((3 : ℝ≥0∞) / 4) ^ rounds :=
        Finset.sum_le_sum fun ab hab => by
          obtain ⟨_, _, hne⟩ := Finset.mem_offDiag.mp hab
          exact toOuterMeasure_replicate_not_czSeparates_le rounds hne
    _ ≤ (d ^ 2 : ℝ≥0∞) * ((3 : ℝ≥0∞) / 4) ^ rounds := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card]
        gcongr
        exact_mod_cast (Nat.sub_le _ _).trans (by nlinarith [hRcard])

end ZModBinPPT

end Cslib.FieldOps
