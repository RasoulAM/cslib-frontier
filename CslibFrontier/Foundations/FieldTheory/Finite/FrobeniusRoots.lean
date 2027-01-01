/-
Copyright (c) 2026 The Tau Ceti contributors, 2026 Brandon Weeks, Samuel Schlesinger.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Brandon Weeks, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Trace.Defs
import CslibFrontier.Foundations.FieldTheory.Finite.ConjugateRoots
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Trace.Basic

/-!
# Frobenius powers of a root over a finite field

Let `p` be an irreducible polynomial over a finite field `F` with `q` elements, and let `x` be a
root of `p` in an extension. The degree of `p` is the period of `x` under the map `y ↦ y ^ q`:
`x ^ q ^ s = x` exactly when `deg p ∣ s` [Roth2006, Lemma 7.6]. So the iterates
`x, x ^ q, …, x ^ q ^ (deg p - 1)` are distinct [Roth2006, Proposition 7.2], and they are all the
roots of `p`. Roth takes `x` in a finite extension field, defines conjugacy by these powers and
the minimal polynomial `M_x` as the product of `X - y` over the conjugates `y` of `x`, and shows
that `M_x` is an irreducible polynomial over `F` dividing every polynomial with root `x`
[Roth2006, Propositions 7.2–7.5]; the root list is those statements read for an arbitrary
irreducible `p` with root `x`. Here `x` lies in any nontrivial ring (for the period and
distinctness) or domain (for the root list) that is an `F`-algebra, and conjugacy is Mathlib's
`IsConjRoot`, equality of minimal polynomials.

## Main results

* `Cslib.pow_card_pow_eq_self_iff`: `x ^ q ^ s = x ↔ deg p ∣ s`.
* `Cslib.injOn_pow_card_pow`: the first `deg p` iterates are distinct.
* `Cslib.aroots_eq_map_pow_card_pow`: they are the roots of `p`, each once.
* `Cslib.isConjRoot_iff_exists_pow_card_pow`: the conjugates of an integral element are its
  first `deg` iterates.
* `Cslib.ncard_isConjRoot`: an element has as many conjugates as its degree.
* `Cslib.trace_pow_card_pow`: the Frobenius iterates of an element have the same trace.
* `Cslib.irreducible_map_of_coprime_finrank`: an irreducible polynomial over a finite field remains
  irreducible over any finite extension of coprime degree.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], §7.1: Proposition 7.2 and the
  definition of the minimal polynomial (p. 219), Propositions 7.3–7.5 (pp. 220–221) and
  Lemma 7.6 (p. 221).
* `pow_card_pow_eq_self_iff` is ported and `aroots_eq_map_pow_card_pow` adapted from Tau Ceti's
  [Orbit.lean](https://github.com/TauCetiProject/TauCeti/blob/0e9d92a3853f25ee45d1b1d8c857c001e078f638/TauCeti/FieldTheory/Finite/Minpoly/Orbit.lean),
  by the Tau Ceti contributors and released under Apache 2.0. `injOn_pow_card_pow` restates
  `pow_card_pow_injOn_of_aeval_eq_zero` from the same file, with a different proof: distinctness
  comes from Mathlib's minimal period.
* That file records that its lemmas on the roots of an irreducible polynomial are in turn
  adapted from src/Lib/General/NumberTheory/FrobeniusOrbits.lean in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

namespace Cslib

open Polynomial Function

section

variable {F E : Type*} [Field F] [Fintype F] {p : F[X]}

/-- **A root returns under Frobenius exactly at multiples of the degree**
[Roth2006, Lemma 7.6]: for a root `x` of an irreducible `p` over a finite field with `q` elements,
`x ^ q ^ s = x ↔ deg p ∣ s`. Roth takes `s` positive; `s = 0` is included. -/
theorem pow_card_pow_eq_self_iff [Ring E] [Nontrivial E] [Algebra F E]
    (hp : Irreducible p) {x : E} (hx : aeval x p = 0) {s : ℕ} :
    x ^ Fintype.card F ^ s = x ↔ p.natDegree ∣ s := by
  rw [hp.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, ← hp.dvd_iff_aeval_eq_zero hx]
  simp [sub_eq_zero, Nat.card_eq_fintype_card]

/-- **The Frobenius iterates of a root before its first return are distinct**
[Roth2006, Proposition 7.2]: for a root `x` of an irreducible `p` over a finite field with `q`
elements, `i ↦ x ^ q ^ i` is injective on `i < deg p`. -/
theorem injOn_pow_card_pow [Ring E] [Nontrivial E] [Algebra F E]
    (hp : Irreducible p) {x : E} (hx : aeval x p = 0) :
    Set.InjOn (fun i => x ^ Fintype.card F ^ i) (Set.Iio p.natDegree) := by
  let f : E → E := (· ^ Fintype.card F)
  have hperiod : minimalPeriod f x = p.natDegree := by
    apply Nat.dvd_right_iff_eq.mp
    intro i
    rw [← isPeriodicPt_iff_minimalPeriod_dvd, ← pow_card_pow_eq_self_iff hp hx]
    simp only [IsPeriodicPt, IsFixedPt, f, pow_iterate]
  intro i hi j hj he
  rw [Set.mem_Iio, ← hperiod] at hi hj
  apply (iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp
  simpa only [f, pow_iterate] using he

variable [CommRing E] [IsDomain E] [Algebra F E] {x y : E}

/-- **The roots of an irreducible polynomial are the Frobenius iterates of any one of them**
[Roth2006, Proposition 7.2 with the definition of the minimal polynomial and
Propositions 7.3–7.5]: in a domain, the roots of `p` are `x ^ q ^ i` for `i < deg p`, each
with multiplicity one. -/
theorem aroots_eq_map_pow_card_pow (hp : Irreducible p) (hx : aeval x p = 0) :
    p.aroots E = (Multiset.range p.natDegree).map fun i => x ^ Fintype.card F ^ i := by
  have hnodup : ((Multiset.range p.natDegree).map fun i => x ^ Fintype.card F ^ i).Nodup :=
    (Multiset.nodup_range p.natDegree).map_on fun i hi j hj he =>
      injOn_pow_card_pow hp hx (Multiset.mem_range.mp hi) (Multiset.mem_range.mp hj) he
  symm
  apply Multiset.eq_of_le_of_card_le
  · refine (Multiset.le_iff_subset hnodup).mpr ?_
    intro z hz
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
    exact mem_aroots.mpr ⟨hp.ne_zero,
      eval₂_pow_card_pow_eq_zero (algebraMap F E) ((aeval_def x p).symm.trans hx) i⟩
  · simpa using card_roots' (p.map (algebraMap F E))

/-- The conjugates of an integral element `x` over a finite field with `q` elements are
`x ^ q ^ i` for `i` below the degree of `x`. The domain may be infinite. -/
theorem isConjRoot_iff_exists_pow_card_pow (hx : IsIntegral F x) :
    IsConjRoot F x y ↔ ∃ i < (minpoly F x).natDegree, x ^ Fintype.card F ^ i = y := by
  rw [isConjRoot_iff_mem_minpoly_aroots hx,
    aroots_eq_map_pow_card_pow (minpoly.irreducible hx) (minpoly.aeval F x)]
  simp only [Multiset.mem_map, Multiset.mem_range]

/-- **The size of a conjugacy class is the degree of the minimal polynomial**
[Roth2006, Proposition 7.2]: an element of a domain has exactly as many conjugates over a finite
field as its degree. Both numbers are `0` for an element that is not integral, which has
infinitely many conjugates. -/
theorem ncard_isConjRoot {F : Type*} [Field F] [Finite F] [Algebra F E] :
    {y | IsConjRoot F x y}.ncard = (minpoly F x).natDegree := by
  by_cases hx : IsIntegral F x
  swap
  · rw [minpoly.eq_zero hx, natDegree_zero]
    have ht := transcendental_iff_injective.mp fun h => hx h.isIntegral
    refine Set.Infinite.ncard (Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => x ^ (k + 1)) (fun j k h => ?_) fun k => ?_)
    · have := congrArg natDegree (@ht (X ^ (j + 1)) (X ^ (k + 1)) (by simpa using h))
      simpa using this
    · rw [Set.mem_ofPred_eq, isConjRoot_def, minpoly.eq_zero hx,
        minpoly.eq_zero fun h => hx (.of_pow k.succ_pos h)]
  have := Fintype.ofFinite F
  have h : {y | IsConjRoot F x y} =
      (fun i => x ^ Fintype.card F ^ i) '' Set.Iio (minpoly F x).natDegree := by
    ext y
    simp [isConjRoot_iff_exists_pow_card_pow hx]
  rw [h, (injOn_pow_card_pow (minpoly.irreducible hx) (minpoly.aeval F x)).ncard_image,
    ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]

/-- **The trace is invariant under Frobenius**: over a finite field with `q` elements, `x ^ q ^ s`
and `x` have the same trace. In an infinite extension both traces are `0`. -/
theorem trace_pow_card_pow {K : Type*} [Field K] [Algebra F K] (x : K) (s : ℕ) :
    Algebra.trace F K (x ^ Fintype.card F ^ s) = Algebra.trace F K x := by
  by_cases hE : FiniteDimensional F K
  · induction s with
    | zero => simp
    | succ s ih =>
      have h (y : K) : FiniteField.frobeniusAlgEquivOfAlgebraic F K y = y ^ Fintype.card F := rfl
      rw [pow_succ, pow_mul, ← h, Algebra.trace_eq_of_algEquiv, ih]
  · rw [Algebra.trace_eq_zero_of_not_exists_basis F fun ⟨_, ⟨B⟩⟩ => hE (Module.Finite.of_basis B),
      LinearMap.zero_apply, LinearMap.zero_apply]

end

/-- Irreducibility lifting across finite-field extensions of coprime degree: if `p : K[X]` is
irreducible over a finite field `K` and `Nat.Coprime p.natDegree (Module.finrank K F)`, then
`p.map (algebraMap K F)` remains irreducible over `F`. -/
theorem irreducible_map_of_coprime_finrank {K F : Type*} [Field K] [Field F]
    [Finite F] [Algebra K F] {p : K[X]} (hp : Irreducible p)
    (hcop : Nat.Coprime p.natDegree (Module.finrank K F)) :
    Irreducible (p.map (algebraMap K F)) := by
  have : Finite K := Finite.of_injective (algebraMap K F) (algebraMap K F).injective
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype F := Fintype.ofFinite F
  set P := p.map (algebraMap K F)
  have hP_deg : P.natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap K F).injective p
  have hP_pos : 0 < P.natDegree := hP_deg ▸ hp.natDegree_pos
  have hP_ne : P ≠ 0 := fun h0 => by simp [h0] at hP_pos
  have hfac_deg : ∀ g : F[X], Irreducible g → g ∣ P → P.natDegree ≤ g.natDegree := by
    intro g hg_irr hg_dvd
    have : Fact (Irreducible g) := ⟨hg_irr⟩
    let L := AdjoinRoot g
    let pb := AdjoinRoot.powerBasis hg_irr.ne_zero
    have : Module.Finite K F := Module.Finite.of_finite
    have : Module.Finite F L := pb.finite
    have : Module.Finite K L := Module.Finite.trans F L
    have : Finite L := Module.finite_of_finite K
    let _ : Fintype L := Fintype.ofFinite L
    have hcardL : Fintype.card L = Fintype.card K ^ (Module.finrank K F * g.natDegree) := by
      rw [Module.card_eq_pow_finrank (K := K), ← Module.finrank_mul_finrank K F L, pb.finrank,
        AdjoinRoot.powerBasis_dim]
    have hroot : Polynomial.aeval (AdjoinRoot.root g) p = 0 := by
      obtain ⟨h, hh⟩ := hg_dvd
      rw [show Polynomial.aeval (AdjoinRoot.root g) p = Polynomial.aeval (AdjoinRoot.root g) P by
        simp [P, Polynomial.aeval_map_algebraMap], hh, map_mul, AdjoinRoot.aeval_eq,
        AdjoinRoot.mk_self, zero_mul]
    have hdvd : p.natDegree ∣ Module.finrank K F * g.natDegree :=
      (Cslib.pow_card_pow_eq_self_iff hp hroot).mp (hcardL ▸ FiniteField.pow_card _)
    exact hP_deg ▸ Nat.le_of_dvd hg_irr.natDegree_pos (hcop.dvd_of_dvd_mul_left hdvd)
  refine ⟨fun hu => by simp [Polynomial.natDegree_eq_zero_of_isUnit hu] at hP_pos, ?_⟩
  intro a b hab
  by_contra hnot
  push Not at hnot
  have ha0 : a ≠ 0 := fun h0 => hP_ne (by simp [hab, h0])
  have hb0 : b ≠ 0 := fun h0 => hP_ne (by simp [hab, h0])
  obtain ⟨g, hg_irr, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnot.1 ha0
  have hge := hfac_deg g hg_irr (hg_dvd.trans ⟨b, hab⟩)
  have hga : g.natDegree ≤ a.natDegree := Polynomial.natDegree_le_of_dvd hg_dvd ha0
  have hab_deg : P.natDegree = a.natDegree + b.natDegree := hab ▸ Polynomial.natDegree_mul ha0 hb0
  exact hnot.2 (Polynomial.isUnit_iff_degree_eq_zero.mpr
    ((Polynomial.degree_eq_natDegree hb0).trans (by simp [show b.natDegree = 0 by omega])))

end Cslib
