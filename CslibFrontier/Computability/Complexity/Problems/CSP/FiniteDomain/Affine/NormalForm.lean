/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.ZMod.PrimeSplitting
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Linear-equation normal form for affine-Maltsev relations over prime-field products

For any finite index type `κ` and prime moduli `m : κ → ℕ` (allowing repeated primes and empty
`κ`), every relation `R ⊆ ∀ k : κ, ZMod (m k)` closed under the ternary affine Maltsev operation
`(x, y, z) ↦ x - y + z` equals the exact solution set of a finite list of single-prime linear
equations `PrimeEquation κ` (without auxiliary variables).

When `R` is empty, the inconsistent constant equation `0 ≡ 1 (mod 2)` defines `R`. When `R` is
nonempty with base point `c ∈ R`, translating yields an additive subgroup
`H = {x | x + c ∈ R}`. For each distinct prime `q`, multiplying by `a * Q` where
`Q = ∏ r ∈ (univ.image m).erase q, r` and `a * Q ≡ 1 (mod q)` (coprime / Chinese-remainder
idempotent splitting) projects `H` onto its `q`-isotypic component inside `H`. Viewing each
`q`-component as a `ZMod q`-subspace and applying `Submodule.exists_le_ker_of_notMem` separates
every tuple outside `R` by a single-prime linear equation, generalizing the Boolean (`ZMod 2`)
argument of `CslibFrontier/Logics/Propositional/CSP/Affine.lean` (cf. [Chen2006CSP], Theorem 4.3,
arXiv v1, pp. 15–16).

## Main definitions

* `Cslib.Complexity.FinCSP.PrimeTerm`, `PrimeEquation`, `PrimeEquation.relabel`,
  `PrimeEquation.WellFormed`, `PrimeEquation.Holds`.

## Main results

* `Cslib.Complexity.FinCSP.exists_primeEquations_of_affineMaltsev`: finite single-prime
  linear-equation characterization of every affine-Maltsev-closed relation over a finite product
  of prime fields.

## References

* [H. Chen, *A Rendezvous of Logic, Complexity, and Algebra*][Chen2006CSP], Theorem 4.3 (arXiv v1,
  pp. 15–16; Boolean `ZMod 2` case).
-/

public section

namespace Cslib.Complexity.FinCSP

/-- One linear term `coeff * x_var` in a single-prime linear equation over index type `κ`. -/
structure PrimeTerm (κ : Type*) where
  /-- Coordinate index. -/
  var : κ
  /-- Raw natural-number scalar coefficient (cast into `ZMod prime`). -/
  coeff : ℕ
deriving DecidableEq, Repr

/-- One single-prime linear equation `∑ t ∈ terms, t.coeff * x_{t.var} = rhs` over `ZMod prime`.
Repeated `var` indices in `terms` sum. An empty `terms` list with `rhs ≢ 0 (mod prime)` encodes
the unsatisfiable constant equation `0 = rhs`. -/
structure PrimeEquation (κ : Type*) where
  /-- Prime modulus of the equation. -/
  prime : ℕ
  /-- Linear terms summed in `ZMod prime`; repeated coordinates sum. -/
  terms : List (PrimeTerm κ)
  /-- Raw natural-number right-hand side (cast into `ZMod prime`). -/
  rhs : ℕ
deriving DecidableEq, Repr

/-- Rename the coordinate indices of a `PrimeEquation`, retaining all occurrences. -/
@[expose] def PrimeEquation.relabel {κ κ' : Type*} (f : κ → κ') (e : PrimeEquation κ) :
    PrimeEquation κ' :=
  ⟨e.prime, e.terms.map fun t => ⟨f t.var, t.coeff⟩, e.rhs⟩

/-- `e` is well-formed relative to `m : κ → ℕ` when `e.prime` is prime and every referenced
coordinate has modulus `e.prime`. -/
@[expose] def PrimeEquation.WellFormed {κ : Type*} (m : κ → ℕ)
    (e : PrimeEquation κ) : Prop :=
  e.prime.Prime ∧ ∀ t ∈ e.terms, m t.var = e.prime

/-- Satisfaction of a `PrimeEquation` by `x : ∀ k, ZMod (m k)`. -/
@[expose] def PrimeEquation.Holds {κ : Type*} {m : κ → ℕ}
    (e : PrimeEquation κ) (x : ∀ k : κ, ZMod (m k)) : Prop :=
  (e.terms.map fun t => (t.coeff : ZMod e.prime) * ((x t.var).val : ZMod e.prime)).sum =
    (e.rhs : ZMod e.prime)

/-- Relabeling preserves well-formedness against the pulled-back modulus map. -/
@[simp] theorem PrimeEquation.wellFormed_relabel {κ κ' : Type*} (f : κ → κ') (m' : κ' → ℕ)
    (e : PrimeEquation κ) :
    (e.relabel f).WellFormed m' ↔ e.WellFormed (m' ∘ f) := by
  simp [relabel, WellFormed]

/-- Relabeling composes with assignment pullback; the index map need not be injective. -/
@[simp] theorem PrimeEquation.holds_relabel {κ κ' : Type*} (f : κ → κ') {m' : κ' → ℕ}
    (e : PrimeEquation κ) (x : ∀ k' : κ', ZMod (m' k')) :
    (e.relabel f).Holds x ↔ e.Holds (fun k => x (f k)) := by
  simp only [relabel, Holds, List.map_map]
  rfl

end Cslib.Complexity.FinCSP

end

/-! ### Internal separation lemma -/

namespace Cslib.Complexity.FinCSP

open Cslib.ForMathlib.ZMod

theorem exists_separating_primeEquation_of_nonempty {κ : Type*} [Finite κ] (m : κ → ℕ)
    [∀ k, Fact (m k).Prime] {R : Set (∀ k : κ, ZMod (m k))}
    (hR : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, x - y + z ∈ R)
    {c a : ∀ k : κ, ZMod (m k)} (hc : c ∈ R) (ha : a ∉ R) :
    ∃ e : PrimeEquation κ, e.WellFormed m ∧ (∀ x ∈ R, e.Holds x) ∧ ¬ e.Holds a := by
  classical
  let _ := Fintype.ofFinite κ
  let H : AddSubgroup (∀ k : κ, ZMod (m k)) :=
    { carrier := {x | x + c ∈ R}
      zero_mem' := by simpa using hc
      add_mem' := fun {x y} hx hy => by
        change x + y + c ∈ R
        rw [show x + y + c = (x + c) - c + (y + c) by abel]
        exact hR _ hx _ hc _ hy
      neg_mem' := fun {x} hx => by
        change -x + c ∈ R
        rw [show -x + c = c - (x + c) + c by abel]
        exact hR _ hc _ hx _ hc }
  obtain ⟨q, hq_mem, hq_not⟩ : ∃ q ∈ Finset.univ.image m, primeProj m q (a - c) ∉ H := by
    by_contra! h
    exact ha (by simpa [H] using (mem_addSubgroup_iff_forall_primeProj m H (a - c)).mpr h)
  obtain ⟨k₀, _, rfl⟩ := Finset.mem_image.mp hq_mem
  let ι := {k : κ // m k = m k₀}
  let emb : (ι → ZMod (m k₀)) →+ (∀ k : κ, ZMod (m k)) :=
    { toFun := fun v k =>
        if hk : m k = m k₀ then ZMod.castHom (dvd_of_eq hk) (ZMod (m k)) (v ⟨k, hk⟩) else 0
      map_zero' := by ext k; split_ifs <;> simp only [map_zero, Pi.zero_apply]
      map_add' := fun u v => by
        ext k; dsimp only [Pi.add_apply]; split_ifs with hk
        · exact map_add _ _ _
        · simp }
  let proj : (∀ k : κ, ZMod (m k)) →+ (ι → ZMod (m k₀)) :=
    { toFun := fun x i => ZMod.castHom (dvd_of_eq i.property.symm) (ZMod (m k₀)) (x i.val)
      map_zero' := by ext i; exact map_zero _
      map_add' := fun x y => by ext i; exact map_add _ _ _ }
  have hemb_proj (x : ∀ k, ZMod (m k)) : emb (proj x) = primeProj m (m k₀) x := by
    have aux : ∀ {n : ℕ} [NeZero n] (h : n = m k₀) (z : ZMod n),
        ZMod.castHom (dvd_of_eq h) (ZMod n)
          (ZMod.castHom (dvd_of_eq h.symm) (ZMod (m k₀)) z) = z := by
      rintro _ _ rfl z; simp
    ext k
    simp only [emb, proj, primeProj_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    split_ifs with hk
    · exact aux hk (x k)
    · rfl
  let W : Submodule (ZMod (m k₀)) (ι → ZMod (m k₀)) :=
    AddSubgroup.toZModSubmodule (m k₀) (H.comap emb)
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_notMem (p := W) (v := proj (a - c)) (by
    simp only [W, AddSubgroup.mem_toZModSubmodule, AddSubgroup.mem_comap, hemb_proj]
    exact hq_not)
  let e : PrimeEquation κ :=
    ⟨m k₀, (Finset.univ : Finset ι).toList.map fun i => ⟨i.val, (f (Pi.single i 1)).val⟩,
      (f (proj c)).val⟩
  have hholds (x : ∀ k, ZMod (m k)) : e.Holds x ↔ f (proj (x - c)) = 0 := by
    rw [PrimeEquation.Holds, show (e.terms.map fun t =>
        (t.coeff : ZMod e.prime) * ((x t.var).val : ZMod e.prime)).sum = f (proj x) from ?_]
    · simp only [e, ZMod.natCast_zmod_val, map_sub, sub_eq_zero]
    · calc _ = ∑ i : ι, f (Pi.single i 1) * proj x i := by
              simp only [e, List.map_map, Function.comp_def, Finset.sum_map_toList]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [ZMod.natCast_zmod_val, ← ZMod.cast_eq_val (R := ZMod (m k₀)),
                ← ZMod.castHom_apply (h := dvd_of_eq i.property.symm)]
              rfl
        _ = f (∑ i : ι, proj x i • Pi.single i 1) := by
            simp only [map_sum, map_smul, smul_eq_mul]
            exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = f (proj x) := congrArg f (by ext j; simp [Finset.sum_apply, Pi.single_apply])
  refine ⟨e, ⟨Fact.out, fun t ht => ?_⟩, fun x hx => ?_, fun h => hf ((hholds a).mp h)⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
    exact i.property
  · refine (hholds x).mpr (LinearMap.mem_ker.mp (hker ?_))
    simp only [W, AddSubgroup.mem_toZModSubmodule, AddSubgroup.mem_comap, hemb_proj]
    exact primeProj_mem_of_addSubgroup m H (m k₀) (show x - c ∈ H by simpa [H] using hx)

end Cslib.Complexity.FinCSP

/-! ### Public normal-form theorem -/

public section

namespace Cslib.Complexity.FinCSP

/-- **Single-prime linear-equation normal form for affine-Maltsev relations.** Every relation on a
finite product of prime fields `∀ k : κ, ZMod (m k)` (allowing repeated primes and empty `κ`)
preserved by `(x, y, z) ↦ x - y + z` is the exact solution set of a finite list of well-formed
single-prime linear equations. Empty relations are defined by `[⟨2, [], 1⟩]`. -/
theorem exists_primeEquations_of_affineMaltsev {κ : Type*} [Finite κ] (m : κ → ℕ)
    [∀ k, Fact (m k).Prime] (R : Set (∀ k : κ, ZMod (m k)))
    (hR : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, x - y + z ∈ R) :
    ∃ eqs : List (PrimeEquation κ), (∀ e ∈ eqs, e.WellFormed m) ∧
      ∀ x, x ∈ R ↔ ∀ e ∈ eqs, e.Holds x := by
  classical
  rcases R.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · refine ⟨[⟨2, [], 1⟩], ?_, ?_⟩
    · simp [PrimeEquation.WellFormed, Nat.prime_two]
    · simp [PrimeEquation.Holds]
  · have : ∀ k, NeZero (m k) := fun k => ⟨(Fact.out : (m k).Prime).ne_zero⟩
    let _ := Fintype.ofFinite (∀ k : κ, ZMod (m k))
    choose e hwf he hbad using fun a : {a : ∀ k : κ, ZMod (m k) // a ∉ R} =>
      exists_separating_primeEquation_of_nonempty m hR hc a.property
    refine ⟨(Finset.univ : Finset {a // a ∉ R}).toList.map e, ?_, fun x => ?_⟩
    · intro eq heq
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp heq
      exact hwf a
    · refine ⟨fun hx eq heq => ?_, fun h => by_contra fun hx => ?_⟩
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp heq
        exact he a x hx
      · exact hbad ⟨x, hx⟩
          (h _ (List.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩))

end Cslib.Complexity.FinCSP

end
