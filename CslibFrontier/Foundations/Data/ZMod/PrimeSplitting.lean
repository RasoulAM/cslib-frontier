/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Algebra.Group.ShiftAddSubgroup
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Prime-isotypic splitting of additive subgroups of products of prime fields

For an arbitrary index type `κ` and prime moduli `m : κ → ℕ` with finite range
`(Set.range m).Finite` (allowing repeated primes, empty `κ`, and infinite `κ`), every additive
subgroup `H : AddSubgroup (∀ k : κ, ZMod (m k))` splits into its prime-isotypic components:
projecting `x ∈ H` onto the coordinates of modulus `q` (`Cslib.ForMathlib.ZMod.primeProj m q x`)
stays in `H` via Chinese-remainder multiplication by `a * Q` where `Q = ∏ r ∈ hm.toFinset.erase q,
r` and `a * Q ≡ 1 (mod q)`.

## Main definitions

* `Cslib.ForMathlib.ZMod.primeProj`: coordinatewise projection keeping only indices with modulus
  `q` and zeroing all others.
* `Cslib.ForMathlib.ZMod.primeBlockEmbed`: zero-extension additive homomorphism from a
  constant-modulus block `{k : κ // m k = q} → ZMod q` into `∀ k : κ, ZMod (m k)`.
* `Cslib.ForMathlib.ZMod.primeBlockProj`: restriction additive homomorphism from
  `∀ k : κ, ZMod (m k)` to the constant-modulus block `{k : κ // m k = q} → ZMod q`.
* `Cslib.ForMathlib.ZMod.primeBlockSubgroup`: constant-modulus-`q` isotypic block subgroup
  obtained by pulling an `AddSubgroup` back along `primeBlockEmbed`.

## Main results

* `Cslib.ForMathlib.ZMod.primeProj_apply`: coordinatewise evaluation of `primeProj`.
* `Cslib.ForMathlib.ZMod.primeBlockEmbed_restrict`: zero-extending a constant-modulus restriction
  recovers `primeProj`.
* `Cslib.ForMathlib.ZMod.primeProj_mem_of_addSubgroup`: every additive subgroup of
  `∀ k, ZMod (m k)` is closed under `primeProj m q`.
* `Cslib.ForMathlib.ZMod.mem_addSubgroup_iff_forall_primeProj`: membership in an additive subgroup
  of `∀ k, ZMod (m k)` is equivalent to membership of every prime-isotypic projection.
* `Cslib.ForMathlib.ZMod.mem_addSubgroup_iff_forall_primeBlock`: membership in an additive subgroup
  of `∀ k, ZMod (m k)` is equivalent to membership of every constant-modulus restriction in its
  `primeBlockSubgroup`.
* `Cslib.ForMathlib.ZMod.primeSplit_of_affineMaltsev`: every nonempty affine-Maltsev-closed
  relation in a product of prime fields with finitely many distinct moduli splits across distinct
  prime blocks.
-/

public section

namespace Cslib.ForMathlib.ZMod

/-- Coordinatewise projection keeping only indices with modulus `q` and zeroing all others. -/
def primeProj {κ : Type*} (m : κ → ℕ) (q : ℕ) (x : ∀ k : κ, ZMod (m k)) :
    ∀ k : κ, ZMod (m k) :=
  fun k => if m k = q then x k else 0

/-- Coordinatewise evaluation of `primeProj`. -/
@[simp] theorem primeProj_apply {κ : Type*} (m : κ → ℕ) (q : ℕ)
    (x : ∀ k : κ, ZMod (m k)) (k : κ) :
    primeProj m q x k = if m k = q then x k else 0 :=
  (rfl)

/-- Zero-extension additive homomorphism embedding the constant-modulus block
`{k : κ // m k = q} → ZMod q` into `∀ k : κ, ZMod (m k)`. -/
def primeBlockEmbed {κ : Type*} (m : κ → ℕ) (q : ℕ) :
    ({k : κ // m k = q} → ZMod q) →+ (∀ k : κ, ZMod (m k)) where
  toFun v k := if hk : m k = q then hk.symm ▸ v ⟨k, hk⟩ else 0
  map_zero' := funext fun k => by
    dsimp only [Pi.zero_apply]
    split_ifs with hk
    · cases hk
      rfl
    · rfl
  map_add' v w := funext fun k => by
    dsimp only [Pi.add_apply]
    split_ifs with hk
    · cases hk
      rfl
    · exact (add_zero 0).symm

/-- Coordinatewise evaluation of `primeBlockEmbed`. -/
@[simp] theorem primeBlockEmbed_apply {κ : Type*} (m : κ → ℕ) (q : ℕ)
    (v : {k : κ // m k = q} → ZMod q) (k : κ) :
    primeBlockEmbed m q v k = if hk : m k = q then hk.symm ▸ v ⟨k, hk⟩ else 0 :=
  (rfl)

/-- Restriction additive homomorphism from `∀ k : κ, ZMod (m k)` to the constant-modulus block
`{k : κ // m k = q} → ZMod q`. -/
def primeBlockProj {κ : Type*} (m : κ → ℕ) (q : ℕ) :
    (∀ k : κ, ZMod (m k)) →+ ({k : κ // m k = q} → ZMod q) where
  toFun x k := k.property ▸ x k.val
  map_zero' := funext fun ⟨_, h⟩ => by
    cases h
    rfl
  map_add' _ _ := funext fun ⟨_, h⟩ => by
    cases h
    rfl

/-- Coordinatewise evaluation of `primeBlockProj`. -/
@[simp] theorem primeBlockProj_apply {κ : Type*} (m : κ → ℕ) (q : ℕ)
    (x : ∀ k : κ, ZMod (m k)) (k : {k : κ // m k = q}) :
    primeBlockProj m q x k = k.property ▸ x k.val :=
  (rfl)

/-- Zero-extending the constant-modulus-`q` restriction of `x` recovers `primeProj m q x`. -/
theorem primeBlockEmbed_restrict {κ : Type*} (m : κ → ℕ) (q : ℕ)
    (x : ∀ k : κ, ZMod (m k)) :
    primeBlockEmbed m q (primeBlockProj m q x) = primeProj m q x :=
  funext fun k => by
    simp only [primeBlockEmbed_apply, primeBlockProj_apply, primeProj_apply]
    split_ifs with hk
    · cases hk
      rfl
    · rfl

/-- Constant-modulus-`q` isotypic block subgroup of an additive subgroup
`H ≤ ∀ k : κ, ZMod (m k)`, obtained by pulling `H` back along `primeBlockEmbed m q`. -/
def primeBlockSubgroup {κ : Type*} (m : κ → ℕ) (q : ℕ)
    (H : AddSubgroup (∀ k : κ, ZMod (m k))) :
    AddSubgroup ({k : κ // m k = q} → ZMod q) :=
  H.comap (primeBlockEmbed m q)

/-- Membership in `primeBlockSubgroup m q H`: `v` lies in the block subgroup iff its
zero-extension lies in `H`. -/
@[simp] theorem mem_primeBlockSubgroup {κ : Type*} {m : κ → ℕ} {q : ℕ}
    {H : AddSubgroup (∀ k : κ, ZMod (m k))} {v : {k : κ // m k = q} → ZMod q} :
    v ∈ primeBlockSubgroup m q H ↔ primeBlockEmbed m q v ∈ H :=
  Iff.rfl

/-- Every additive subgroup of a product of prime fields whose moduli take only finitely many
distinct values is closed under projection onto the coordinates of any modulus `q`. -/
theorem primeProj_mem_of_addSubgroup {κ : Type*} (m : κ → ℕ)
    [∀ k, Fact (m k).Prime] (hm : (Set.range m).Finite)
    (H : AddSubgroup (∀ k : κ, ZMod (m k))) (q : ℕ)
    {x : ∀ k : κ, ZMod (m k)} (hx : x ∈ H) :
    primeProj m q x ∈ H := by
  by_cases hq : ∃ k, m k = q
  · obtain ⟨k₀, hk₀⟩ := hq
    have hq_prime : q.Prime := hk₀ ▸ (Fact.out : (m k₀).Prime)
    have : Fact q.Prime := ⟨hq_prime⟩
    let S : Finset ℕ := hm.toFinset.erase q
    let Q : ℕ := ∏ r ∈ S, r
    have hcop : Q.Coprime q := Nat.Coprime.prod_left fun r hr => by
      rcases hm.mem_toFinset.mp (Finset.mem_of_mem_erase hr) with ⟨k, rfl⟩
      exact (Nat.coprime_primes (Fact.out : (m k).Prime) hq_prime).mpr (Finset.ne_of_mem_erase hr)
    have hQne : (Q : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact (hq_prime.coprime_iff_not_dvd).mp hcop.symm
    let a : ℕ := ((Q : ZMod q)⁻¹).val
    have hmod : a * Q ≡ 1 [MOD q] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp [a, inv_mul_cancel₀ hQne]
    have heq : (a * Q) • x = primeProj m q x := by
      ext k
      simp only [Pi.smul_apply, nsmul_eq_mul, primeProj_apply]
      split_ifs with hk
      · have h1 : ((a * Q : ℕ) : ZMod (m k)) = 1 := by
          simpa using (ZMod.natCast_eq_natCast_iff (a * Q) 1 (m k)).mpr (hk ▸ hmod)
        rw [h1, one_mul]
      · have hkS : m k ∈ S :=
          Finset.mem_erase.mpr ⟨hk, hm.mem_toFinset.mpr ⟨k, rfl⟩⟩
        have h0 : ((a * Q : ℕ) : ZMod (m k)) = 0 :=
          (ZMod.natCast_eq_zero_iff (a * Q) (m k)).mpr
            (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hkS) a)
        rw [h0, zero_mul]
    exact heq ▸ H.nsmul_mem hx (a * Q)
  · have h0 : primeProj m q x = 0 := funext fun k => by
      simp [primeProj_apply, show m k ≠ q from fun h => hq ⟨k, h⟩]
    exact h0 ▸ H.zero_mem

/-- Membership in an additive subgroup of a product of prime fields whose moduli take only finitely
many distinct values is equivalent to membership of all its prime-isotypic projections. -/
theorem mem_addSubgroup_iff_forall_primeProj {κ : Type*} (m : κ → ℕ)
    [∀ k, Fact (m k).Prime] (hm : (Set.range m).Finite)
    (H : AddSubgroup (∀ k : κ, ZMod (m k)))
    (x : ∀ k : κ, ZMod (m k)) :
    x ∈ H ↔ ∀ q ∈ Set.range m, primeProj m q x ∈ H := by
  refine ⟨fun hx q _ => primeProj_mem_of_addSubgroup m hm H q hx, fun h => ?_⟩
  have hsum : (∑ q ∈ hm.toFinset, primeProj m q x) = x := by
    ext k
    simp [primeProj_apply, Finset.sum_apply, hm.mem_toFinset]
  exact hsum ▸ H.sum_mem fun q hq => h q (hm.mem_toFinset.mp hq)

/-- Membership in an additive subgroup of a product of prime fields whose moduli take only finitely
many distinct values is equivalent to membership of every constant-modulus restriction in its
`primeBlockSubgroup`. -/
theorem mem_addSubgroup_iff_forall_primeBlock {κ : Type*} (m : κ → ℕ)
    [∀ k, Fact (m k).Prime] (hm : (Set.range m).Finite)
    (H : AddSubgroup (∀ k : κ, ZMod (m k))) (x : ∀ k : κ, ZMod (m k)) :
    x ∈ H ↔ ∀ q ∈ Set.range m, primeBlockProj m q x ∈ primeBlockSubgroup m q H := by
  simp_rw [mem_primeBlockSubgroup, primeBlockEmbed_restrict]
  exact mem_addSubgroup_iff_forall_primeProj m hm H x

/-- Every nonempty affine-Maltsev-closed relation in a product of prime fields whose moduli take
only finitely many distinct values splits across distinct prime blocks. -/
theorem primeSplit_of_affineMaltsev {κ : Type*} (p : κ → ℕ) [∀ i, Fact (p i).Prime]
    (hp_fin : (Set.range p).Finite) {R : Set (∀ i, ZMod (p i))}
    (hM : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, x - y + z ∈ R) (hne : R.Nonempty) :
    ∀ z : ∀ i, ZMod (p i),
      z ∈ R ↔ ∀ r ∈ Set.range p, ∃ u ∈ R, ∀ i : κ, p i = r → u i = z i := by
  intro z
  refine ⟨fun hz r _ => ⟨z, hz, fun _ _ => rfl⟩, fun h => ?_⟩
  obtain ⟨r₀, hr₀⟩ := hne
  let H := Cslib.ForMathlib.AddSubgroup.shiftAddSubgroup
    (fun t u v ht hu hv => hM t ht u hu v hv) hr₀
  have hmem : z - r₀ ∈ H :=
    (mem_addSubgroup_iff_forall_primeProj p hp_fin H (z - r₀)).mpr fun q hq => by
      obtain ⟨u, hu, huz⟩ := h q hq
      have hzu : u - r₀ ∈ H := Cslib.ForMathlib.AddSubgroup.mem_shiftAddSubgroup.mpr <| by
        simpa only [add_sub_cancel] using hu
      have hproj : primeProj p q (z - r₀) = primeProj p q (u - r₀) := funext fun i => by
        simp only [primeProj_apply, Pi.sub_apply]
        split_ifs with hi
        · exact congrArg (· - r₀ i) (huz i hi).symm
        · rfl
      exact hproj ▸ primeProj_mem_of_addSubgroup p hp_fin H q hzu
  simpa only [add_sub_cancel] using Cslib.ForMathlib.AddSubgroup.mem_shiftAddSubgroup.mp hmem

end Cslib.ForMathlib.ZMod

end
