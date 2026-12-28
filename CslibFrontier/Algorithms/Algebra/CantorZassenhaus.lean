/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Polynomial.CoeffList.DivMod
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Foundations.FieldTheory.Finite.FrobeniusPolynomial
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.FinsetCard
import Mathlib.FieldTheory.Finite.Trace

/-!
# Characteristic-Independent Cantor–Zassenhaus Finite-Field Root Finding

This module implements randomized finite-field root finding via the degree-one specialization of
Cantor–Zassenhaus splitting over an arbitrary finite field `F` (of either odd or even
characteristic). Polynomials are represented as little-endian coefficient lists
(`Polynomial.CoeffList`), and randomness is modeled as a `Cslib.ProbComp` computation drawing
uniform field elements via `Cslib.ProbComp.uniform F`.

Given a coefficient list `p : List F` representing a nonzero univariate polynomial of degree at
most `d` over a finite field `F` of cardinality `q = Fintype.card F`:

1. **Linear squarefree part (`linearPartCL`)**: computes `g₀ = gcd(p, X^q - X mod p)` using
   binary modular exponentiation (`Polynomial.CoeffList.powMod`), isolating the squarefree product
   of distinct linear factors `X - r` (`r ∈ F`) and discarding irreducible factors of degree greater
   than `1` as well as root multiplicities (`[vonZurGathenGerhard2013]`, §14.5).
2. **Degree-one characteristic-independent splitting (`czSplitPoly`, `czRefineList`)**:
   specializes equal-degree splitting to degree `1`:
   - In odd characteristic (`q % 2 = 1`), splits factors using `(X - a)^((q - 1)/2) - 1 mod g`
     for a uniform `a ∈ F` (`[Rabin1980b]`; `[CantorZassenhaus1981]`;
     `[vonZurGathenGerhard2013]`, §§14.3 and 14.5).
   - In characteristic `2` (`q = 2^m` with `m = Nat.log 2 q`), splits factors using the Frobenius
     trace polynomial `∑_{k < m} (a * X)^(2^k) mod g` (`tracePolyModCL`) for a uniform `a ∈ F`
     (`[vonZurGathenGerhard2013]`, Exercise 14.16).
   In both regimes, each independent uniform sample `a ∈ F` separates any fixed pair of distinct
   roots `r₁ ≠ r₂` with probability at least `1 / 3` (at least `1 / 2` in characteristic `2` and
   `(q - 1) / (2 * q) ≥ 1 / 3` for all odd prime powers `q ≥ 3`).
3. **Fixed-round sampling schedule & root extraction (`czLoopFacs`, `extractLinearRoots`,
   `findRootsCZ`)**: instead of a Las Vegas loop that retries until all factors are linear,
   `findRootsCZ rounds p` executes a fixed budget of `rounds` synchronous refinement rounds—making
   `0` queries and returning `[]` immediately when `g₀.length ≤ 1`, and otherwise drawing one
   uniform element `a ← ProbComp.uniform F` per round and applying it to every current factor of
   length greater than `2`. Afterward, `extractLinearRoots` reads `-c₀ / c₁` from each length-2
   factor and drops any unsplit factors of degree at least `2`.

## Scope and guarantees

This module delivers **finite-field root finding** (degree-one factors only); it does not return
general equal-degree factors of degree greater than `1`.

- `isQueryBounded_findRootsCZ`: `findRootsCZ` issues at most `rounds` uniform queries (counting
  uniform samples from `ProbComp.uniform F`, not algebraic operations or running time).
- `findRootsCZ_sound`: every element in any supported output is a root of `ofCoeffList p` in `F`.
- `findRootsCZ_complete`: for any nonzero `ofCoeffList p` of degree at most `d`, the probability
  that at least one `F`-root is missing from the output is at most `d^2 * (2 / 3)^rounds`.

## Main definitions

- `Cslib.Algorithms.Algebra.CantorZassenhaus.tracePolyModCL`: Frobenius trace polynomial modulo a
  coefficient list for characteristic-2 splitting.
- `Cslib.Algorithms.Algebra.CantorZassenhaus.linearPartCL`: squarefree linear part
  `gcd(p, X^q - X mod p)`.
- `Cslib.Algorithms.Algebra.CantorZassenhaus.czSplitPoly`, `czRefineList`, `czLoopFacs`,
  `extractLinearRoots`, `findRootsCZ`, `FactorsInv`: degree-one Cantor-Zassenhaus splitting,
  refinement invariant, fixed-round refinement loop, linear root extraction, and finite-field root
  finder.

## Main results

- `Cslib.Algorithms.Algebra.CantorZassenhaus.linearPartCL_spec`, `isTrimmed_of_mem_czRefineList`,
  `factorsInv_singleton_linearPartCL`, `czRefineList_preserves_inv`,
  `foldl_czRefineList_preserves_inv`, `extractLinearRoots_cons_pair`,
  `extractLinearRoots_spec_of_factorsInv`, `length_le_two_of_mem_foldl_czRefineList`:
  deterministic specification, invariant preservation, duplicate-free root extraction, and
  sample-driven splitting criterion for `CoeffList` refinement.
- `Cslib.Algorithms.Algebra.CantorZassenhaus.isQueryBounded_findRootsCZ`: `findRootsCZ` makes at
  most `rounds` uniform queries.
- `Cslib.Algorithms.Algebra.CantorZassenhaus.findRootsCZ_sound`: every returned element is a root
  of `ofCoeffList p` in `F`.
- `Cslib.Algorithms.Algebra.CantorZassenhaus.findRootsCZ_complete`: failure probability of missing
  any `F`-root is at most `d^2 * (2 / 3)^rounds` for nonzero inputs of degree at most `d`.

## References

- [D. G. Cantor and H. Zassenhaus, *A New Algorithm for Factoring Polynomials over Finite
  Fields*][CantorZassenhaus1981]
- [M. O. Rabin, *Probabilistic Algorithms in Finite Fields*][Rabin1980b]
- [J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*][vonZurGathenGerhard2013],
  Chapter 14 (§§14.3, 14.5 and Exercise 14.16)
-/

public section

namespace Cslib.Algorithms.Algebra.CantorZassenhaus

open Polynomial Polynomial.CoeffList Cslib Cslib.OracleComp Cslib.Probability.PMF
open scoped ENNReal

section Deterministic

universe u

variable {F : Type u} [Field F] [DecidableEq F]

/-- Trace polynomial `∑_{k=0}^{m-1} (a * X)^(2^k) mod g` for characteristic-2 degree-one splitting
(`[vonZurGathenGerhard2013]`, Exercise 14.16). -/
@[expose]
def tracePolyModCL (m : ℕ) (a : F) (g : List F) : List F :=
  Cslib.ForMathlib.Polynomial.CoeffList.tracePolyMod m a g

/-- Squarefree linear-factor part `gcd(p, X^q - X mod p)` of a univariate coefficient list `p`
(`[vonZurGathenGerhard2013]`, §14.5). -/
@[expose]
def linearPartCL (q : ℕ) (p : List F) : List F :=
  CoeffList.gcd p (CoeffList.sub (powMod [0, 1] q p) [0, 1])

/-- One degree-one Cantor–Zassenhaus splitting polynomial given field cardinality `q` and sample
`a : F`: `(X - a)^((q - 1)/2) - 1 mod g` when `q` is odd (`[Rabin1980b]`,
`[CantorZassenhaus1981]`, `[vonZurGathenGerhard2013]` §§14.3, 14.5), and the Frobenius trace
polynomial `tracePolyModCL (Nat.log 2 q) a g` when `q` is even (`[vonZurGathenGerhard2013]`,
Exercise 14.16). -/
@[expose]
def czSplitPoly (q : ℕ) (a : F) (g : List F) : List F :=
  if q % 2 = 1 then
    CoeffList.sub (powMod [-a, 1] ((q - 1) / 2) g) [1]
  else
    tracePolyModCL (Nat.log 2 q) a g

/-- Refine a list of squarefree linear-splitting factors using one sample `a : F`.

Each factor `g` of length at most `2` is kept as is. For a factor `g` of length greater than `2`,
computes `h = gcd(g, czSplitPoly q a g)` and splits `g` into `[h, g / h]` when `1 < h.length`
and `h.length < g.length`, or retains `[g]` otherwise. -/
@[expose]
def czRefineList (q : ℕ) (a : F) (factors : List (List F)) : List (List F) :=
  factors.flatMap fun g =>
    if g.length ≤ 2 then [g]
    else
      let h := CoeffList.gcd g (czSplitPoly q a g)
      if h.length ≤ 1 ∨ h.length ≥ g.length then [g]
      else [h, CoeffList.div g h]

/-- Extract the unique root `-c₀ / c₁` from every linear (length-2) factor in a list, dropping
factors of any other length. -/
@[expose]
def extractLinearRoots (factors : List (List F)) : List F :=
  factors.filterMap fun g =>
    match g with
    | [c₀, c₁] => if c₁ ≠ 0 then some (-(c₀ / c₁)) else none
    | _ => none

/-- Refining a factor list refines each factor separately. -/
private theorem czRefineList_eq_flatMap (q : ℕ) (a : F) (factors : List (List F)) :
    czRefineList q a factors = factors.flatMap fun g => czRefineList q a [g] := by
  simp [czRefineList]

private theorem dvd_of_mem_czRefineList_singleton (q : ℕ) (a : F) {g g' : List F}
    (hg' : g' ∈ czRefineList q a [g]) :
    ofCoeffList g' ∣ ofCoeffList g := by
  simp only [czRefineList, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hg'
  split_ifs at hg'
  · rw [List.mem_singleton.mp hg']
  · rw [List.mem_singleton.mp hg']
  · rcases List.mem_pair.mp hg' with rfl | rfl
    · exact ofCoeffList_gcd_dvd_left g _
    · exact Dvd.intro _ (ofCoeffList_div_mul_of_dvd (ofCoeffList_gcd_dvd_left g _))

omit [DecidableEq F] in
private theorem length_eq_natDegree_add_one {g : List F} (hg : IsTrimmed g)
    (h0 : ofCoeffList g ≠ 0) : g.length = (ofCoeffList g).natDegree + 1 := by
  classical
  rw [← length_trim_eq_natDegree_add_one h0, hg.trim_eq]

/-- If the splitting polynomial of a squarefree trimmed `g` vanishes at the root `s` of `g` but
not at its root `t`, then no factor in the refinement of `g` is divisible by both `X - C s` and
`X - C t`. -/
private theorem not_dvd_both_of_mem_czRefineList_singleton (q : ℕ) (a : F) {g g' : List F}
    (hg : IsTrimmed g) (hsq : Squarefree (ofCoeffList g)) {s t : F}
    (hs : X - C s ∣ ofCoeffList g) (ht : X - C t ∣ ofCoeffList g)
    (hs0 : (ofCoeffList (czSplitPoly q a g)).eval s = 0)
    (ht0 : (ofCoeffList (czSplitPoly q a g)).eval t ≠ 0)
    (hg' : g' ∈ czRefineList q a [g]) :
    ¬ (X - C s ∣ ofCoeffList g' ∧ X - C t ∣ ofCoeffList g') := by
  simp only [czRefineList, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hg'
  set h := CoeffList.gcd g (czSplitPoly q a g)
  have hmul : ofCoeffList (CoeffList.div g h) * ofCoeffList h = ofCoeffList g :=
    ofCoeffList_div_mul_of_dvd (ofCoeffList_gcd_dvd_left g _)
  have hsh : X - C s ∣ ofCoeffList h := dvd_ofCoeffList_gcd hs (dvd_iff_isRoot.mpr hs0)
  have hth : ¬ X - C t ∣ ofCoeffList h := fun hd =>
    ht0 (dvd_iff_isRoot.mp (hd.trans (ofCoeffList_gcd_dvd_right g _)))
  have htd : X - C t ∣ ofCoeffList (CoeffList.div g h) :=
    ((prime_X_sub_C t).dvd_or_dvd (hmul ▸ ht)).resolve_right hth
  -- `h` and `g / h` both have a root, so refinement splits `g` into `[h, g / h]`.
  obtain ⟨hd0, hh0⟩ := mul_ne_zero_iff.mp (hmul ▸ hsq.ne_zero)
  have hdeg := natDegree_mul hd0 hh0
  have hh1 := natDegree_le_of_dvd hsh hh0
  have hd1 := natDegree_le_of_dvd htd hd0
  have hg_len := length_eq_natDegree_add_one hg hsq.ne_zero
  have hh_len := length_eq_natDegree_add_one (g := h) (isTrimmed_gcd g _) hh0
  rw [hmul] at hdeg
  rw [natDegree_X_sub_C] at hh1 hd1
  simp only [show ¬ g.length ≤ 2 by omega, show ¬ (h.length ≤ 1 ∨ h.length ≥ g.length) by omega,
    ↓reduceIte, List.mem_pair] at hg'
  rintro ⟨hs', ht'⟩
  rcases hg' with rfl | rfl
  · exact hth ht'
  · exact not_isUnit_X_sub_C s (hsq _ (hmul ▸ mul_dvd_mul hs' hsh))

/-- Every extracted root is a root of some factor. -/
private theorem exists_of_mem_extractLinearRoots {factors : List (List F)} {x : F}
    (hx : x ∈ extractLinearRoots factors) : ∃ g ∈ factors, (ofCoeffList g).eval x = 0 := by
  obtain ⟨g, hg, hx⟩ := List.mem_filterMap.mp hx
  refine ⟨g, hg, ?_⟩
  rcases g with _ | ⟨c₀, _ | ⟨c₁, _ | _⟩⟩ <;>
    simp only [reduceCtorEq, ne_eq, ite_not, Option.ite_none_left_eq_some, Option.some.injEq] at hx
  obtain ⟨hc₁, rfl⟩ := hx
  simp only [ofCoeffList_cons, ofCoeffList_nil, mul_zero, add_zero, X_mul_C, eval_add, eval_C,
    eval_mul, eval_X, mul_neg]
  field_simp
  ring

/-- The root of a trimmed degree-one factor is extracted. -/
private theorem mem_extractLinearRoots {factors : List (List F)} {g : List F} (hg : g ∈ factors)
    (htrim : IsTrimmed g) (hdeg : (ofCoeffList g).natDegree = 1) {r : F}
    (hr : (ofCoeffList g).eval r = 0) : r ∈ extractLinearRoots factors := by
  have hlen : g.length = 2 := by
    rw [length_eq_natDegree_add_one htrim fun h0 => by simp [h0] at hdeg, hdeg]
  rcases g with _ | ⟨c₀, _ | ⟨c₁, _ | _⟩⟩ <;> simp at hlen
  have hc₁ : c₁ ≠ 0 := by simpa using htrim.coeff_last_ne_zero (List.cons_ne_nil _ _)
  refine List.mem_filterMap.mpr ⟨_, hg, ?_⟩
  simp only [ofCoeffList_cons, ofCoeffList_nil, mul_zero, add_zero, X_mul_C, eval_add, eval_C,
    eval_mul, eval_X, ne_eq, hc₁, not_false_eq_true, ↓reduceIte, Option.some.injEq] at hr ⊢
  field_simp
  linear_combination -hr

/-- Specification of `linearPartCL`: `ofCoeffList (linearPartCL (Fintype.card F) p)` divides both
`ofCoeffList p` and `X ^ Fintype.card F - X`, and its linear factors `X - C r` are precisely the
`F`-roots of `ofCoeffList p`. -/
theorem linearPartCL_spec [Fintype F] (p : List F) :
    ofCoeffList (linearPartCL (Fintype.card F) p) ∣ ofCoeffList p ∧
    ofCoeffList (linearPartCL (Fintype.card F) p) ∣
      (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial F) ∧
    ∀ r : F, (ofCoeffList p).eval r = 0 ↔
      (Polynomial.X - Polynomial.C r) ∣ ofCoeffList (linearPartCL (Fintype.card F) p) := by
  set q := Fintype.card F
  have h1 : ofCoeffList (linearPartCL q p) ∣ ofCoeffList p := ofCoeffList_gcd_dvd_left p _
  -- Divisors of `p` cannot tell `X ^ q mod p - X` from `X ^ q - X`.
  have hiff {u : F[X]} (hu : u ∣ ofCoeffList p) :
      u ∣ ofCoeffList (CoeffList.sub (powMod [0, 1] q p) [0, 1]) ↔ u ∣ X ^ q - X := by
    have heq : ofCoeffList (CoeffList.sub (powMod [0, 1] q p) [0, 1]) =
        (X ^ q - X) - ofCoeffList p * (X ^ q / ofCoeffList p) := by
      simp [ofCoeffList_sub, ofCoeffList_powMod, ofCoeffList_cons,
        EuclideanDomain.mod_eq_sub_mul_div]
      ring
    rw [heq, dvd_sub_left (dvd_mul_of_dvd_left hu _)]
  refine ⟨h1, (hiff h1).mp (ofCoeffList_gcd_dvd_right _ _), fun r =>
    ⟨fun hr => ?_, fun hd => dvd_iff_isRoot.mp (hd.trans h1)⟩⟩
  have hp : X - C r ∣ ofCoeffList p := dvd_iff_isRoot.mpr hr
  exact dvd_ofCoeffList_gcd hp
    ((hiff hp).mpr (dvd_iff_isRoot.mpr (by simp [q, FiniteField.pow_card])))

/-- Refining a trimmed factor list with `czRefineList` produces only trimmed factors. -/
theorem isTrimmed_of_mem_czRefineList (q : ℕ) (a : F) {factors : List (List F)}
    (htrim : ∀ g ∈ factors, IsTrimmed g) {g' : List F} (hg' : g' ∈ czRefineList q a factors) :
    IsTrimmed g' := by
  obtain ⟨g, hg, hg'mem⟩ := List.mem_flatMap.mp hg'
  dsimp only at hg'mem
  split_ifs at hg'mem
  · exact List.mem_singleton.mp hg'mem ▸ htrim g hg
  · exact List.mem_singleton.mp hg'mem ▸ htrim g hg
  · rcases List.mem_pair.mp hg'mem with rfl | rfl
    · exact isTrimmed_gcd _ _
    · exact isTrimmed_div _ _

/-- Invariant of factor refinement: every factor is trimmed of length at least `2` and their product
equals `G₀`. -/
@[expose] def FactorsInv (G₀ : F[X]) (facs : List (List F)) : Prop :=
  (∀ g ∈ facs, IsTrimmed g ∧ 2 ≤ g.length) ∧ (facs.map ofCoeffList).prod = G₀

omit [DecidableEq F] in
/-- Every factor in a list satisfying `FactorsInv G₀` divides `G₀`. -/
theorem FactorsInv.dvd {G₀ : F[X]} {facs : List (List F)}
    (hinv : FactorsInv G₀ facs) {g : List F} (hg : g ∈ facs) :
    ofCoeffList g ∣ G₀ :=
  hinv.2 ▸ List.dvd_prod (List.mem_map_of_mem hg)

/-- A nontrivial `linearPartCL q p` (length at least `2`) satisfies `FactorsInv` as a singleton. -/
theorem factorsInv_singleton_linearPartCL (q : ℕ) {p : List F}
    (hlen : 2 ≤ (linearPartCL q p).length) :
    FactorsInv (ofCoeffList (linearPartCL q p)) [linearPartCL q p] :=
  ⟨fun _ hg => List.mem_singleton.mp hg ▸ ⟨isTrimmed_gcd _ _, hlen⟩, by simp⟩

/-- Refining a factor list with `czRefineList q a` preserves `FactorsInv G₀`. -/
theorem czRefineList_preserves_inv (q : ℕ) (a : F) {G₀ : F[X]} {facs : List (List F)}
    (hinv : FactorsInv G₀ facs) : FactorsInv G₀ (czRefineList q a facs) := by
  have hone (g : List F) (hg : IsTrimmed g ∧ 2 ≤ g.length) :
      (∀ g' ∈ czRefineList q a [g], IsTrimmed g' ∧ 2 ≤ g'.length) ∧
        ((czRefineList q a [g]).map ofCoeffList).prod = ofCoeffList g := by
    simp only [czRefineList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    split_ifs with hle hbad
    · simpa using hg
    · simpa using hg
    · set h := CoeffList.gcd g (czSplitPoly q a g)
      have hmul : ofCoeffList (CoeffList.div g h) * ofCoeffList h = ofCoeffList g :=
        ofCoeffList_div_mul_of_dvd (ofCoeffList_gcd_dvd_left g _)
      have hg0 : ofCoeffList g ≠ 0 := hg.1.ofCoeffList_ne_zero fun hnil => by simp [hnil] at hle
      obtain ⟨hd0, hh0⟩ := mul_ne_zero_iff.mp (hmul ▸ hg0)
      have hdeg := hmul ▸ natDegree_mul hd0 hh0
      have hlg := length_eq_natDegree_add_one hg.1 hg0
      have hlh := length_eq_natDegree_add_one (g := h) (isTrimmed_gcd g _) hh0
      have hld := length_eq_natDegree_add_one (g := CoeffList.div g h) (isTrimmed_div g h) hd0
      refine ⟨fun g' hg' => ?_, ?_⟩
      · rcases List.mem_pair.mp hg' with rfl | rfl
        · exact ⟨isTrimmed_gcd _ _, by omega⟩
        · exact ⟨isTrimmed_div _ _, by omega⟩
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        rwa [mul_comm]
  obtain ⟨hfacs, hprod⟩ := hinv
  rw [czRefineList_eq_flatMap]
  refine ⟨fun g' hg' => ?_, ?_⟩
  · obtain ⟨g, hg, hg'⟩ := List.mem_flatMap.mp hg'
    exact (hone g (hfacs g hg)).1 g' hg'
  · rw [← hprod]
    clear hprod
    induction facs with
    | nil => rfl
    | cons g rest ih =>
      simp [List.flatMap_cons, (hone g (hfacs g (by simp))).2,
        ih fun x hx => hfacs x (by simp [hx])]

/-- Folding `czRefineList q` across a list of samples preserves `FactorsInv G₀`. -/
theorem foldl_czRefineList_preserves_inv (q : ℕ) (samples : List F) {G₀ : F[X]}
    {facs : List (List F)} (hinv : FactorsInv G₀ facs) :
    FactorsInv G₀ (samples.foldl (fun fs a => czRefineList q a fs) facs) := by
  induction samples generalizing facs with
  | nil => exact hinv
  | cons a rest ih => exact ih (czRefineList_preserves_inv q a hinv)

/-- Extracting linear roots from a length-2 factor `[c₀, c₁] :: rest` prepends `-(c₀ / c₁)` when
`c₁ ≠ 0` and drops the factor when `c₁ = 0`. -/
theorem extractLinearRoots_cons_pair (c₀ c₁ : F) (rest : List (List F)) :
    extractLinearRoots ([c₀, c₁] :: rest) =
      if c₁ ≠ 0 then -(c₀ / c₁) :: extractLinearRoots rest else extractLinearRoots rest := by
  rw [extractLinearRoots, List.filterMap_cons]
  dsimp only
  split_ifs <;> rfl

private theorem prod_eq_C_mul_extractLinearRoots {facs : List (List F)}
    (hlen : ∀ g ∈ facs, IsTrimmed g ∧ g.length = 2) :
    ∃ u : F, u ≠ 0 ∧
      (facs.map ofCoeffList).prod =
        C u * ((extractLinearRoots facs).map fun r => X - C r).prod := by
  induction facs with
  | nil => exact ⟨1, one_ne_zero, by simp [extractLinearRoots]⟩
  | cons g rest ih =>
    obtain ⟨hg_trim, hg_len⟩ := hlen g (List.mem_cons_self ..)
    obtain ⟨u, hu, hrest⟩ := ih fun x hx => hlen x (List.mem_cons_of_mem _ hx)
    obtain ⟨c₀, c₁, rfl⟩ := List.length_eq_two.mp hg_len
    have hc₁ : c₁ ≠ 0 := by simpa using hg_trim.coeff_last_ne_zero (List.cons_ne_nil _ _)
    have hfac : ofCoeffList [c₀, c₁] = C c₁ * (X - C (-(c₀ / c₁))) := by
      simp only [ofCoeffList_cons, ofCoeffList_nil, mul_zero, add_zero, X_mul_C, map_neg,
        sub_neg_eq_add, mul_add, ← map_mul, mul_div_cancel₀ _ hc₁]
      ring
    refine ⟨c₁ * u, mul_ne_zero hc₁ hu, ?_⟩
    rw [extractLinearRoots_cons_pair, ite_eq_left hc₁, List.map_cons, List.prod_cons,
      List.map_cons, List.prod_cons, hfac, hrest, map_mul]
    ring

/-- If `facs` satisfies `FactorsInv (ofCoeffList (linearPartCL (Fintype.card F) p)) facs` and every
factor in `facs` has length at most `2`, then `extractLinearRoots facs` is duplicate-free and
contains precisely the `F`-roots of `ofCoeffList p`. -/
theorem extractLinearRoots_spec_of_factorsInv [Fintype F] {p : List F} {facs : List (List F)}
    (hinv : FactorsInv (ofCoeffList (linearPartCL (Fintype.card F) p)) facs)
    (hlen : ∀ g ∈ facs, g.length ≤ 2) :
    (extractLinearRoots facs).Nodup ∧
      ∀ r : F, r ∈ extractLinearRoots facs ↔ (ofCoeffList p).eval r = 0 := by
  obtain ⟨_, hdvd_xq, hroot_iff⟩ := linearPartCL_spec p
  have hsep := Cslib.ForMathlib.FiniteField.separable_X_pow_card_sub_X.of_dvd hdvd_xq
  obtain ⟨u, hu, hprod⟩ := prod_eq_C_mul_extractLinearRoots fun g hg =>
    ⟨(hinv.1 g hg).1, le_antisymm (hlen g hg) (hinv.1 g hg).2⟩
  have hG0_eq : ofCoeffList (linearPartCL (Fintype.card F) p) =
      C u * ((extractLinearRoots facs).map fun r => X - C r).prod :=
    hinv.2.symm.trans hprod
  have hroots : (ofCoeffList (linearPartCL (Fintype.card F) p)).roots =
      (extractLinearRoots facs : Multiset F) := by
    rw [hG0_eq, roots_C_mul _ hu]
    simpa only [← Multiset.prod_coe, ← Multiset.map_coe] using
      roots_multiset_prod_X_sub_C (extractLinearRoots facs : Multiset F)
  refine ⟨Multiset.coe_nodup.mp (hroots ▸ nodup_roots hsep), fun r => ?_⟩
  rw [← Multiset.mem_coe, ← hroots, mem_roots hsep.ne_zero, ← dvd_iff_isRoot, ← hroot_iff r]

/-- Two roots `r₁` and `r₂` remain together in `facs` when some factor is divisible by both
`X - C r₁` and `X - C r₂`. -/
private def Together (r₁ r₂ : F) (facs : List (List F)) : Prop :=
  ∃ g ∈ facs, X - C r₁ ∣ ofCoeffList g ∧ X - C r₂ ∣ ofCoeffList g

private theorem not_together_czRefineList_of_not_together (q : ℕ) (a : F) {r₁ r₂ : F}
    {facs : List (List F)} (hnot : ¬ Together r₁ r₂ facs) :
    ¬ Together r₁ r₂ (czRefineList q a facs) := by
  rintro ⟨g', hg', h1, h2⟩
  obtain ⟨g, hg, hg'g⟩ := List.mem_flatMap.mp (czRefineList_eq_flatMap q a facs ▸ hg')
  have hd := dvd_of_mem_czRefineList_singleton q a hg'g
  exact hnot ⟨g, hg, h1.trans hd, h2.trans hd⟩

private theorem not_together_czRefineList_of_sep (q : ℕ) (a : F) {G₀ : F[X]}
    (hsqG₀ : Squarefree G₀) {facs : List (List F)} (hinv : FactorsInv G₀ facs) {r₁ r₂ : F}
    (hsep : ∀ g ∈ facs, X - C r₁ ∣ ofCoeffList g → X - C r₂ ∣ ofCoeffList g →
      ¬ ((ofCoeffList (czSplitPoly q a g)).eval r₁ = 0 ↔
        (ofCoeffList (czSplitPoly q a g)).eval r₂ = 0)) :
    ¬ Together r₁ r₂ (czRefineList q a facs) := by
  rintro ⟨g', hg', h1, h2⟩
  obtain ⟨g, hg, hg'g⟩ := List.mem_flatMap.mp (czRefineList_eq_flatMap q a facs ▸ hg')
  have hd := dvd_of_mem_czRefineList_singleton q a hg'g
  have hr₁ : X - C r₁ ∣ ofCoeffList g := h1.trans hd
  have hr₂ : X - C r₂ ∣ ofCoeffList g := h2.trans hd
  have hsq_g : Squarefree (ofCoeffList g) := hsqG₀.squarefree_of_dvd (hinv.dvd hg)
  have hne := hsep g hg hr₁ hr₂
  by_cases hs : (ofCoeffList (czSplitPoly q a g)).eval r₁ = 0
  · exact not_dvd_both_of_mem_czRefineList_singleton q a (hinv.1 g hg).1 hsq_g
      hr₁ hr₂ hs (fun ht => hne (iff_of_true hs ht)) hg'g ⟨h1, h2⟩
  · exact not_dvd_both_of_mem_czRefineList_singleton q a (hinv.1 g hg).1 hsq_g
      hr₂ hr₁ (not_not.mp fun ht => hne (iff_of_false hs ht)) hs hg'g ⟨h2, h1⟩

/-- Deterministic splitting criterion for iterated `czRefineList`: if for every pair of distinct
`F`-roots `r₁ ≠ r₂` of `p` some sample `a ∈ samples` makes `czSplitPoly q a g` vanish at exactly
one of `r₁, r₂` (on any factor `g` having both roots), then every factor remaining after folding
`czRefineList q` across `samples` from `[linearPartCL q p]` has length at most `2`. -/
theorem length_le_two_of_mem_foldl_czRefineList [Fintype F] {samples p : List F}
    (hsep : ∀ r₁ r₂ : F, (ofCoeffList p).eval r₁ = 0 → (ofCoeffList p).eval r₂ = 0 → r₁ ≠ r₂ →
      ∃ a ∈ samples, ∀ g : List F, X - C r₁ ∣ ofCoeffList g → X - C r₂ ∣ ofCoeffList g →
        ¬ ((ofCoeffList (czSplitPoly (Fintype.card F) a g)).eval r₁ = 0 ↔
          (ofCoeffList (czSplitPoly (Fintype.card F) a g)).eval r₂ = 0)) :
    ∀ g ∈ samples.foldl (fun facs a => czRefineList (Fintype.card F) a facs)
        [linearPartCL (Fintype.card F) p], g.length ≤ 2 := by
  set q := Fintype.card F
  by_cases hlen : 2 ≤ (linearPartCL q p).length
  case neg =>
    suffices h : samples.foldl (fun fs a => czRefineList q a fs) [linearPartCL q p] =
        [linearPartCL q p] from fun g hg => List.mem_singleton.mp (h ▸ hg) ▸ by omega
    clear hsep
    induction samples with
    | nil => rfl
    | cons _ _ ih => simpa [czRefineList, show (linearPartCL q p).length ≤ 2 by omega] using ih
  obtain ⟨hdvd_p, hdvd_xq, _⟩ := linearPartCL_spec p
  have hinv0 := factorsInv_singleton_linearPartCL q hlen
  have hinv := foldl_czRefineList_preserves_inv q samples hinv0
  have hsqG₀ : Squarefree (ofCoeffList (linearPartCL q p)) :=
    Cslib.ForMathlib.FiniteField.separable_X_pow_card_sub_X.squarefree.squarefree_of_dvd hdvd_xq
  have hnot_tog : ∀ {r₁ r₂ a : F}, a ∈ samples →
      (∀ g : List F, X - C r₁ ∣ ofCoeffList g → X - C r₂ ∣ ofCoeffList g →
        ¬ ((ofCoeffList (czSplitPoly q a g)).eval r₁ = 0 ↔
          (ofCoeffList (czSplitPoly q a g)).eval r₂ = 0)) →
      ¬ Together r₁ r₂ (samples.foldl (fun fs x => czRefineList q x fs) [linearPartCL q p]) := by
    intro r₁ r₂ a ha ha_sep
    have hstay : ∀ (t : List F) (fs : List (List F)), ¬ Together r₁ r₂ fs →
        ¬ Together r₁ r₂ (t.foldl (fun acc x => czRefineList q x acc) fs) := fun t => by
      induction t with
      | nil => exact fun _ h => h
      | cons y ys ihy =>
        exact fun fs h => ihy _ (not_together_czRefineList_of_not_together q y h)
    suffices ∀ (s : List F) (fs : List (List F)), a ∈ s →
        FactorsInv (ofCoeffList (linearPartCL q p)) fs →
        ¬ Together r₁ r₂ (s.foldl (fun acc x => czRefineList q x acc) fs) from
      this samples [linearPartCL q p] ha hinv0
    intro s
    induction s with
    | nil => intro _ hnil; exact nomatch hnil
    | cons x rest ih =>
      intro fs hmem hfs
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact hstay rest _ (not_together_czRefineList_of_sep q a hsqG₀ hfs fun g _ => ha_sep g)
      · exact ih (czRefineList q x fs) hrest (czRefineList_preserves_inv q x hfs)
  intro g hg
  by_contra hgt
  have hg_dvd : ofCoeffList g ∣ ofCoeffList (linearPartCL q p) := hinv.dvd hg
  have hg0 : ofCoeffList g ≠ 0 := (hsqG₀.squarefree_of_dvd hg_dvd).ne_zero
  have hcard : 1 < (ofCoeffList g).roots.toFinset.card := by
    rw [← Cslib.ForMathlib.FiniteField.natDegree_eq_card_roots_toFinset_of_dvd
      (hg_dvd.trans hdvd_xq)]
    have := length_eq_natDegree_add_one (hinv.1 g hg).1 hg0
    omega
  obtain ⟨r₁, hr₁, r₂, hr₂, hne⟩ := Finset.one_lt_card.mp hcard
  rw [Multiset.mem_toFinset, mem_roots hg0, ← dvd_iff_isRoot] at hr₁ hr₂
  obtain ⟨a, ha, ha_sep⟩ := hsep r₁ r₂
    (dvd_iff_isRoot.mp (hr₁.trans (hg_dvd.trans hdvd_p)))
    (dvd_iff_isRoot.mp (hr₂.trans (hg_dvd.trans hdvd_p))) hne
  exact hnot_tog ha ha_sep ⟨g, hg, hr₁, hr₂⟩

end Deterministic

section RootFinding

variable {F : Type} [Field F] [DecidableEq F]

/-- Run `r` synchronous rounds of Cantor–Zassenhaus factor refinement, drawing one uniform sample
from `ProbComp.uniform F` per round and applying `czRefineList` to the current factor list. -/
@[expose]
noncomputable def czLoopFacs [Fintype F] : ℕ → List (List F) → ProbComp (List (List F))
  | 0, facs => pure facs
  | r + 1, facs => do
    let a ← ProbComp.uniform F
    czLoopFacs r (czRefineList (Fintype.card F) a facs)

/-- Fixed-round Cantor–Zassenhaus finite-field root finder over a finite field `F`.

Extracts the squarefree linear part `g₀ = linearPartCL (Fintype.card F) p = gcd(p, X^q - X mod p)`
(discarding irreducible factors of degree greater than `1`), runs `rounds` synchronous refinement
rounds with one uniform draw from `ProbComp.uniform F` per round (or zero draws if `g₀.length ≤ 1`),
and returns the roots extracted from all resulting linear factors. -/
@[expose]
noncomputable def findRootsCZ [Fintype F] (rounds : ℕ) (p : List F) : ProbComp (List F) :=
  let g0 := linearPartCL (Fintype.card F) p
  if g0.length ≤ 1 then pure []
  else do
    let facs ← czLoopFacs rounds [g0]
    pure (extractLinearRoots facs)

/-- `findRootsCZ` issues at most `rounds` uniform queries (one `ProbComp.uniform F` draw per
refinement round, or zero when `linearPartCL (Fintype.card F) p` has length at most `1`). This
counts uniform samples only and makes no claim about algebraic operation count or running time. -/
theorem isQueryBounded_findRootsCZ [Fintype F] (rounds : ℕ) (p : List F) :
    (findRootsCZ (F := F) rounds p).IsQueryBounded rounds := by
  dsimp only [findRootsCZ]
  split_ifs
  · exact IsCostBounded.pure [] rounds
  · have hloop : ∀ (r : ℕ) (facs : List (List F)),
        (czLoopFacs (F := F) r facs).IsQueryBounded r := by
      intro r
      induction r with
      | zero => intro facs; exact IsCostBounded.pure _ 0
      | succ r ih =>
        intro facs
        exact ((ProbComp.isQueryBounded_uniform F).bind fun a =>
          ih (czRefineList (Fintype.card F) a facs)).mono (by omega)
    exact ((hloop rounds _).bind fun facs =>
      IsCostBounded.pure (extractLinearRoots facs) 0).mono (by omega)

/-- Every output of `czLoopFacs` satisfies each property of factor lists that its input satisfies
and that every `czRefineList` step preserves. -/
private theorem czLoopFacs_support_induction [Fintype F] (P : List (List F) → Prop)
    (hP : ∀ a fs, P fs → P (czRefineList (Fintype.card F) a fs)) :
    ∀ (r : ℕ) (fs : List (List F)), P fs →
      ∀ out ∈ (ProbComp.eval (czLoopFacs r fs)).support, P out := by
  intro r
  induction r with
  | zero =>
    intro fs hinv out hout
    simp only [czLoopFacs, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    exact hout ▸ hinv
  | succ r ih =>
    intro fs hinv out hout
    change out ∈ (ProbComp.eval (ProbComp.uniform F >>= fun a =>
      czLoopFacs r (czRefineList (Fintype.card F) a fs))).support at hout
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hout
    obtain ⟨a, _, ha_out⟩ := hout
    exact ih _ (hP a fs hinv) out ha_out

private theorem czLoopFacs_preserves_inv [Fintype F] {G₀ : F[X]} {r : ℕ}
    {fs out : List (List F)} (hinv : FactorsInv G₀ fs)
    (hout : out ∈ (ProbComp.eval (czLoopFacs r fs)).support) : FactorsInv G₀ out :=
  czLoopFacs_support_induction (FactorsInv G₀)
    (fun a _ h => czRefineList_preserves_inv (Fintype.card F) a h) r fs hinv out hout

/-- Soundness of `findRootsCZ`: every element in any supported output is a root of
`ofCoeffList p` in `F`. -/
theorem findRootsCZ_sound [Fintype F] (rounds : ℕ) (p : List F) {roots : List F}
    (hmem : roots ∈ (ProbComp.eval (findRootsCZ rounds p)).support) :
    ∀ r ∈ roots, (ofCoeffList p).eval r = 0 := by
  dsimp only [findRootsCZ] at hmem
  split_ifs at hmem with hlen
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
    subst hmem; intro _ h; exact nomatch h
  · rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem
    obtain ⟨facs, hfacs_supp, hout⟩ := hmem
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout
    intro x hx
    obtain ⟨g, hg, hgx⟩ := exists_of_mem_extractLinearRoots hx
    exact eval_eq_zero_of_dvd_of_eval_eq_zero (((czLoopFacs_preserves_inv
      (factorsInv_singleton_linearPartCL (Fintype.card F) (by omega))
      hfacs_supp).dvd hg).trans (linearPartCL_spec p).1) hgx

private theorem card_cz_not_split_le [Fintype F] {r₁ r₂ : F} (hr : r₁ ≠ r₂)
    (g : List F) (hr₁ : Polynomial.X - Polynomial.C r₁ ∣ ofCoeffList g)
    (hr₂ : Polynomial.X - Polynomial.C r₂ ∣ ofCoeffList g) :
    3 * (Finset.univ.filter fun a : F =>
      ((ofCoeffList (czSplitPoly (Fintype.card F) a g)).eval r₁ = 0) ↔
      ((ofCoeffList (czSplitPoly (Fintype.card F) a g)).eval r₂ = 0)).card ≤
      2 * Fintype.card F := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let same : F → Prop := fun a =>
    ((ofCoeffList (czSplitPoly q a g)).eval r₁ = 0) ↔
      ((ofCoeffList (czSplitPoly q a g)).eval r₂ = 0)
  have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F)) (p := same)
  rw [Finset.card_univ] at hcomp
  suffices hsep : q ≤ 3 * (Finset.univ.filter fun a : F => ¬ same a).card by
    change 3 * (Finset.univ.filter same).card ≤ 2 * q
    omega
  have hev_mod (P : Polynomial F) (r : F) (hrd : Polynomial.X - Polynomial.C r ∣ ofCoeffList g) :
      (P % ofCoeffList g).eval r = P.eval r :=
    Polynomial.eval_mod_eq_self_of_root (Polynomial.dvd_iff_isRoot.mp hrd)
  by_cases hodd : q % 2 = 1
  · have hq3 : 3 ≤ q := by omega
    set e := (q - 1) / 2
    have h2e : 2 * e = q - 1 := by omega
    have he_pos : 1 ≤ e := by omega
    have hchar : ringChar F ≠ 2 := fun h => by
      have := FiniteField.even_card_iff_char_two.mp h; omega
    have hone_ne_neg : (1 : F) ≠ -1 := (Ring.neg_one_ne_one_of_char_ne_two hchar).symm
    have hdich {u : F} (hu : u ≠ 0) : u ^ e = 1 ∨ u ^ e = -1 := by
      rw [show e = Fintype.card F / 2 by omega]; exact FiniteField.pow_dichotomy hchar hu
    have hcount_neg : e ≤ (Finset.univ.filter fun u : F => u ^ e = -1).card := by
      have hpos_le : (Finset.univ.filter fun u : F => u ^ e = 1).card ≤ e := by
        have : (Finset.univ.filter fun u : F => u ^ e = 1) = Polynomial.nthRootsFinset e 1 := by
          ext; simp [Polynomial.mem_nthRootsFinset he_pos]
        rw [this, Polynomial.nthRootsFinset_def]
        exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots e 1)
      have hcover : (Finset.univ.erase (0 : F)) ⊆
          (Finset.univ.filter fun u : F => u ^ e = 1) ∪
          (Finset.univ.filter fun u : F => u ^ e = -1) := by
        intro u hu
        simpa using hdich (Finset.mem_erase.mp hu).1
      finset_card [Finset.mem_univ (0 : F)]
    have hne1 : ∀ u : F, u ^ e = -1 → 1 - u ≠ 0 := fun u hu =>
      sub_ne_zero.mpr fun h => by subst h; simp only [one_pow] at hu; exact hone_ne_neg hu
    have hev_odd : ∀ (a r : F), Polynomial.X - Polynomial.C r ∣ ofCoeffList g →
        (ofCoeffList (czSplitPoly q a g)).eval r = (r - a) ^ e - 1 := by
      intro a r hrd
      simp only [czSplitPoly, hodd, ↓reduceIte, ofCoeffList_sub, ofCoeffList_powMod,
        ofCoeffList_cons, ofCoeffList_nil, Polynomial.eval_sub]
      rw [hev_mod _ r hrd]
      simp [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
        sub_eq_add_neg, add_comm, e]
    have hsplit_ge : e ≤ (Finset.univ.filter fun a : F => ¬ same a).card := by
      refine hcount_neg.trans ?_
      refine Finset.card_le_card_of_injOn (fun u => (r₁ - u * r₂) / (1 - u)) ?_ ?_
      · intro u hu
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, same] at hu ⊢
        have hu1 : 1 - u ≠ 0 := hne1 u hu
        let a := (r₁ - u * r₂) / (1 - u)
        have hr2a : r₂ - a = (r₂ - r₁) * (1 - u)⁻¹ := by dsimp only [a]; field_simp [hu1]; ring
        have hr1a : r₁ - a = u * (r₂ - a) := by dsimp only [a]; field_simp [hu1]; ring
        have hr2a_ne : r₂ - a ≠ 0 := by
          rw [hr2a]; exact mul_ne_zero (sub_ne_zero.mpr hr.symm) (inv_ne_zero hu1)
        rw [hev_odd a r₁ hr₁, hev_odd a r₂ hr₂, hr1a, mul_pow, hu]
        rcases hdich hr2a_ne with h | h <;> simp [h, sub_eq_zero, hone_ne_neg.symm]
      · intro u₁ hu₁ u₂ hu₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
        have h1ne : 1 - u₁ ≠ 0 := hne1 u₁ hu₁
        have h2ne : 1 - u₂ ≠ 0 := hne1 u₂ hu₂
        dsimp only at heq
        rw [div_eq_div_iff h1ne h2ne] at heq
        have hfac : (u₁ - u₂) * (r₁ - r₂) = 0 := by linear_combination heq
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hr))
    omega
  · have : CharP F 2 := ringChar.of_eq (FiniteField.even_card_iff_char_two.mpr (by omega))
    let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
    set m := Nat.log 2 q
    -- The Frobenius sum is the absolute trace.
    let tr : F →ₗ[ZMod 2] ZMod 2 := Algebra.trace (ZMod 2) F
    have htr (x : F) : ∑ j ∈ Finset.range m, x ^ 2 ^ j = algebraMap (ZMod 2) F (tr x) := by
      have hm : m = Module.finrank (ZMod 2) F := by
        have hcard := Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
        rw [ZMod.card] at hcard
        simp only [m, q, hcard, Nat.log_pow Nat.one_lt_two]
      simpa [hm] using (FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) F x).symm
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, tr x₀ = 1 := Algebra.trace_surjective (ZMod 2) F 1
    have hev_tr (a r : F) (hrd : Polynomial.X - Polynomial.C r ∣ ofCoeffList g) :
        (ofCoeffList (czSplitPoly q a g)).eval r = algebraMap (ZMod 2) F (tr (a * r)) := by
      simp only [czSplitPoly, hodd, ↓reduceIte]
      rw [tracePolyModCL, Cslib.ForMathlib.Polynomial.CoeffList.ofCoeffList_tracePolyMod,
        hev_mod _ r hrd, Polynomial.eval_finsetSum, ← htr]
      exact Finset.sum_congr rfl fun j _ => by simp
    have hcard_eq : (Finset.univ.filter same).card =
        (Finset.univ.filter fun a : F => ¬ same a).card := by
      let φ : F →ₗ[ZMod 2] ZMod 2 := tr.comp (LinearMap.mulRight (ZMod 2) (r₁ - r₂))
      have hiff_tr (a : F) : same a ↔ φ a = 0 := by
        have h : ∀ x y : ZMod 2, (x = 0 ↔ y = 0) ↔ x - y = 0 := by decide
        simp only [same, φ, LinearMap.comp_apply, LinearMap.mulRight_apply, hev_tr a r₁ hr₁,
          hev_tr a r₂ hr₂, map_eq_zero, h, mul_sub, map_sub]
      have hsurj : Function.Surjective φ := fun z =>
        ⟨z • (x₀ * (r₁ - r₂)⁻¹), by
          simp [φ, inv_mul_cancel_right₀ (sub_ne_zero.mpr hr), hx₀]⟩
      have hmul := AddMonoidHom.card_filter_eq_mul_card_of_surjective φ hsurj 0
      have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F)) same
      rw [ZMod.card, Finset.filter_congr fun a _ => (hiff_tr a).symm] at hmul
      rw [Finset.card_univ] at hsplit
      omega
    omega

/-- Completeness of `findRootsCZ`: if `ofCoeffList p ≠ 0` has degree at most `d`, then the
probability that `findRootsCZ` misses at least one `F`-root is at most
`d^2 * (2 / 3)^rounds`. -/
theorem findRootsCZ_complete [Fintype F] {d : ℕ} (rounds : ℕ)
    (p : List F) (hp : ofCoeffList p ≠ 0) (hdeg : (ofCoeffList p).natDegree ≤ d) :
    (ProbComp.eval (findRootsCZ rounds p)).toOuterMeasure
      {roots | ∃ r : F, (ofCoeffList p).eval r = 0 ∧ r ∉ roots} ≤
      (d ^ 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) / 3) ^ rounds := by
  classical
  set q := Fintype.card F
  let Rset : Finset F := Finset.univ.filter fun r : F => (ofCoeffList p).eval r = 0
  have hRcard : Rset.card ≤ d :=
    (card_le_degree_of_subset_roots fun r hr => by simpa [Rset, mem_roots hp] using hr).trans hdeg
  have hroot (r : F) : (ofCoeffList p).eval r = 0 ↔ X - C r ∣ ofCoeffList (linearPartCL q p) :=
    (linearPartCL_spec p).2.2 r
  dsimp only [findRootsCZ]
  split_ifs with hlen0
  · -- A linear part of length at most one is a constant, so `p` has no roots.
    change (linearPartCL q p).length ≤ 1 at hlen0
    have hR_emp (r : F) : (ofCoeffList p).eval r ≠ 0 := fun hr => by
      have h1 := natDegree_le_of_dvd ((hroot r).mp hr) (ofCoeffList_gcd_ne_zero (.inl hp))
      have h2 := natDegree_ofCoeffList_le (linearPartCL q p)
      rw [natDegree_X_sub_C] at h1
      omega
    simp [hR_emp]
  -- Every factor divides the squarefree `X ^ q - X`, so a root lies in at most one factor.
  set G₀ := ofCoeffList (linearPartCL q p)
  have hsqG₀ : Squarefree G₀ :=
    Cslib.ForMathlib.FiniteField.separable_X_pow_card_sub_X.squarefree.squarefree_of_dvd
      (linearPartCL_spec p).2.1
  have hsq {facs : List (List F)} (hinv : FactorsInv G₀ facs) {g : List F} (hg : g ∈ facs) :
      Squarefree (ofCoeffList g) :=
    hsqG₀.squarefree_of_dvd (hinv.dvd hg)
  have huniq {facs : List (List F)} (hinv : FactorsInv G₀ facs) {r : F} {g₀ g : List F}
      (hg₀ : g₀ ∈ facs) (hg : g ∈ facs) (h₀ : X - C r ∣ ofCoeffList g₀)
      (h : X - C r ∣ ofCoeffList g) : g₀ = g := by
    by_contra hne
    have hsq_prod : Squarefree (facs.map ofCoeffList).prod := hinv.2.symm ▸ hsqG₀
    rw [← List.prod_map_erase ofCoeffList hg] at hsq_prod
    exact not_isUnit_X_sub_C r (hsq_prod _ (mul_dvd_mul h
      (h₀.trans (List.dvd_prod (List.mem_map_of_mem (by simp [hne, hg₀]))))))
  -- Once all pairs of roots are separated, every root sits in a degree-one factor.
  have hsep_ok {facs : List (List F)} (hinv : FactorsInv G₀ facs)
      (hnosep : ∀ r₁ ∈ Rset, ∀ r₂ ∈ Rset, r₁ ≠ r₂ → ¬ Together r₁ r₂ facs) :
      ∀ r ∈ Rset, r ∈ extractLinearRoots facs := by
    intro r hr
    obtain ⟨P, hP, hrP⟩ := (prime_X_sub_C r).dvd_prod_iff.mp
      (hinv.2 ▸ (hroot r).mp (Finset.mem_filter.mp hr).2)
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hP
    have hg0 := (hsq hinv hg).ne_zero
    refine mem_extractLinearRoots hg (hinv.1 g hg).1 ?_ (dvd_iff_isRoot.mp hrP)
    rw [Cslib.ForMathlib.FiniteField.natDegree_eq_card_roots_toFinset_of_dvd
      ((hinv.dvd hg).trans (linearPartCL_spec p).2.1), Finset.card_eq_one]
    refine ⟨r, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun x hx => ?_⟩⟩
    · simpa [mem_roots hg0] using dvd_iff_isRoot.mp hrP
    · rw [Multiset.mem_toFinset, mem_roots hg0, ← dvd_iff_isRoot] at hx
      by_contra hxr
      exact hnosep r hr x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hroot x).mpr
        (hx.trans (hinv.dvd hg))⟩) (Ne.symm hxr) ⟨g, hg, hrP, hx⟩
  -- Separated roots stay separated.
  have hzero (r₁ r₂ : F) (k : ℕ) (facs : List (List F)) (hnot : ¬ Together r₁ r₂ facs) :
      (ProbComp.eval (czLoopFacs k facs)).toOuterMeasure {fs | Together r₁ r₂ fs} = 0 :=
    (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr (Set.disjoint_left.mpr
      (czLoopFacs_support_induction (¬ Together r₁ r₂ ·)
        (fun a _ h => not_together_czRefineList_of_not_together q a h) k facs hnot))
  -- Each round separates a fixed pair of roots with probability at least `1 / 3`.
  have hpair (r₁ r₂ : F) (hr : r₁ ≠ r₂) (k : ℕ) : ∀ facs, FactorsInv G₀ facs →
      (ProbComp.eval (czLoopFacs k facs)).toOuterMeasure {fs | Together r₁ r₂ fs} ≤
        ((2 : ℝ≥0∞) / 3) ^ k := by
    induction k with
    | zero => intro facs _; simpa using toOuterMeasure_le_one _ _
    | succ k ih =>
      intro facs hinv
      by_cases ht : Together r₁ r₂ facs
      swap
      · exact (hzero r₁ r₂ _ facs ht).trans_le zero_le
      obtain ⟨g, hg, hr₁, hr₂⟩ := ht
      let S : F → F[X] := fun a => ofCoeffList (czSplitPoly q a g)
      let badA : Set F := {a | (S a).eval r₁ = 0 ↔ (S a).eval r₂ = 0}
      have hbad : (uniformOfFintype F).toOuterMeasure badA ≤ (2 : ℝ≥0∞) / 3 := by
        have hcard := card_cz_not_split_le hr g hr₁ hr₂
        have hcast : (3 : ℝ≥0∞) * (Finset.univ.filter (· ∈ badA)).card ≤ 2 * q := by
          exact_mod_cast hcard
        rw [toOuterMeasure_uniformOfFintype, ← div_eq_mul_inv,
          ENNReal.div_le_iff (by simp) (by simp), mul_comm, ← mul_div_assoc,
          ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
        exact hcast.trans_eq (mul_comm _ _)
      have hgood (a : F) (ha : a ∉ badA) : ¬ Together r₁ r₂ (czRefineList q a facs) :=
        not_together_czRefineList_of_sep q a hsqG₀ hinv fun g₀ hg₀ h1 _ =>
          huniq hinv hg₀ hg h1 hr₁ ▸ ha
      change (ProbComp.eval (ProbComp.uniform F >>= fun a =>
        czLoopFacs k (czRefineList q a facs))).toOuterMeasure _ ≤ _
      rw [ProbComp.eval_bind, ProbComp.eval_uniform, pow_succ']
      exact toOuterMeasure_bind_le_mul_ennreal _ _ badA _ hbad
        (fun a _ _ => ih _ (czRefineList_preserves_inv q a hinv))
        (fun a _ ha => hzero r₁ r₂ k _ (hgood a ha))
  -- Union bound over the ordered pairs of distinct roots.
  have hinv0 := factorsInv_singleton_linearPartCL q (p := p) (by dsimp only [q]; omega)
  let μ := ProbComp.eval (czLoopFacs rounds [linearPartCL q p])
  rw [ProbComp.eval_bind]
  simp only [ProbComp.eval_pure]
  change (μ.map extractLinearRoots).toOuterMeasure _ ≤ _
  rw [PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_apply_inter_support]
  calc
    _ ≤ μ.toOuterMeasure (⋃ ab ∈ (Rset.offDiag : Set (F × F)), {fs | Together ab.1 ab.2 fs}) := by
        refine MeasureTheory.measure_mono fun facs ⟨⟨r, hr0, hr_not⟩, hsupp⟩ => ?_
        by_contra hnot
        simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_offDiag, Set.mem_ofPred_eq,
          exists_prop, not_exists, not_and] at hnot
        exact hr_not (hsep_ok (czLoopFacs_preserves_inv hinv0 hsupp)
          (fun r₁ h₁ r₂ h₂ hne => hnot (r₁, r₂) ⟨h₁, h₂, hne⟩) r
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0⟩))
    _ ≤ ∑ ab ∈ Rset.offDiag, μ.toOuterMeasure {fs | Together ab.1 ab.2 fs} :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ _ab ∈ Rset.offDiag, ((2 : ℝ≥0∞) / 3) ^ rounds :=
        Finset.sum_le_sum fun ab hab =>
          hpair ab.1 ab.2 (Finset.mem_offDiag.mp hab).2.2 rounds _ hinv0
    _ ≤ (d ^ 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) / 3) ^ rounds := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card]
        gcongr
        exact_mod_cast (Nat.sub_le _ _).trans (by nlinarith [hRcard])

end RootFinding

end Cslib.Algorithms.Algebra.CantorZassenhaus
