/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.OreStickelbergerRabin.NormalBasis
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Trace.Defs
import CslibFrontier.Foundations.Algebra.DFT
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryIrreducible
import CslibFrontier.Foundations.FieldTheory.Finite.FrobeniusRoots
import CslibFrontier.Foundations.FieldTheory.Finite.LinearizedPolynomial
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.Tactic.Ring

/-!
# Self-dual normal bases of binary finite fields and the Lempel-Weinberger theorem

Develops self-dual bases and self-dual normal bases of finite binary extension fields `F / 𝔽₂`
(`Algebra (ZMod 2) F`), proving:

1. **Self-dual basis and self-dual normal basis API**: `Cslib.IsSelfDualBasis`,
   `Cslib.IsSelfDualNormalElem`, coordinate extraction by trace
   (`Cslib.IsSelfDualBasis.repr_eq_trace`), trace inner product as coordinate dot product
   (`Cslib.IsSelfDualBasis.trace_mul_eq_dotProduct`), automatic bridge to
   `Cslib.FieldTheory.OreStickelberger.IsNormalBasisElem`, and explicit Frobenius cyclic shift on
   coordinates (`Cslib.IsSelfDualNormalElem.repr_sq`,
   `Cslib.IsSelfDualNormalElem.repr_pow_two_pow`).
2. **Binary Lempel-Weinberger characterization theorem** ([LempelWeinberger1988];
   [ArnaultPickettVinatier2012], Theorem 1, binary `q = 2` specialization): a finite binary
   field `F` admits a self-dual normal basis over `ZMod 2` if and only if
   `¬ 4 ∣ Module.finrank (ZMod 2) F`, i.e.
   `(∃ β : F, IsSelfDualNormalElem F β) ↔ ¬ 4 ∣ Module.finrank (ZMod 2) F`
   (`Cslib.exists_isSelfDualNormalElem_iff`).
   - For odd `k = Module.finrank (ZMod 2) F`, the cyclic-convolution squaring argument constructs a
     symmetric square root of the inverse Gram vector of any normal basis generator.
   - For `k = 2 * m` with `Odd m`, multiplying a self-dual normal generator of `𝔽₄` with one of
     `𝔽_{2^m}` yields a self-dual normal generator of `𝔽_{2^k}` via the Chinese remainder theorem.
   - For `4 ∣ k`, a degree-4 Frobenius sub-sum yields a direct algebraic contradiction.

## Main definitions

* `Cslib.IsSelfDualBasis`: predicate that a `ZMod 2`-basis satisfies `Tr(b i * b j) = δ_{ij}`.
* `Cslib.IsSelfDualNormalElem`: predicate that the Frobenius orbit `{β ^ (2 ^ i)}` is self-dual.
* `Cslib.IsSelfDualNormalElem.basis`: the `Module.Basis` formed by the Frobenius orbit of `β`.

## Main results

* `Cslib.IsSelfDualBasis.repr_eq_trace`, `Cslib.IsSelfDualBasis.trace_mul_eq_dotProduct`:
  self-dual coordinate extraction and trace-inner-product identity.
* `Cslib.not_isSelfDualNormalElem_of_infinite`, `Cslib.isSelfDualNormalElem_iff_zero`:
  finite-dimensionality exclusion of infinite extensions and single-generator reduction of trace
  orthonormality.
* `Cslib.IsSelfDualNormalElem.isNormalBasisElem`, `Cslib.IsSelfDualNormalElem.isSelfDualBasis`,
  `Cslib.IsSelfDualNormalElem.trace_gen`, `Cslib.IsSelfDualNormalElem.sum_orbit_eq_one`,
  `Cslib.IsSelfDualNormalElem.trace_eq_sum_repr`, `Cslib.IsSelfDualNormalElem.basis_sq`,
  `Cslib.IsSelfDualNormalElem.repr_sq`, `Cslib.IsSelfDualNormalElem.repr_pow_two_pow`:
  structural, trace, and Frobenius-shift laws for self-dual normal bases.
* `Cslib.pow_two_pow_of_cube_one`: iterated squaring on a cube root of unity.
* `Cslib.isSelfDualNormalElem_mul_of_coprime_periods`: product construction of a self-dual normal
  generator in `𝔽_{2^(2*m)}` from `𝔽₄` and `𝔽_{2^m}` (`Odd m`).
* `Cslib.exists_isSelfDualNormalElem_of_odd`, `Cslib.exists_isSelfDualNormalElem_of_two_mul_odd`,
  `Cslib.not_exists_isSelfDualNormalElem_of_four_dvd`, `Cslib.exists_isSelfDualNormalElem_iff`:
  full binary Lempel-Weinberger characterization
  (`(∃ β, IsSelfDualNormalElem F β) ↔ ¬ 4 ∣ finrank`).

## References

* [F. Arnault, E. J. Pickett, S. Vinatier,
  *Construction of self-dual normal bases and their complexity*,
  Theorem 1 and Sections 1.2-1.3][ArnaultPickettVinatier2012]
* [A. Lempel, M. J. Weinberger,
  *Self-Complementary Normal Bases in Finite Fields*][LempelWeinberger1988]
* [R. Lidl, H. Niederreiter, *Finite Fields*, Section 2.3][LidlNiederreiter1997]
* [Z. Ji, A. Natarajan, T. Vidick, J. Wright, H. Yuen, *MIP* = RE*][JNVWY2020]
* The odd-degree cyclic-convolution squaring proof architecture follows the mathematical outline
  in `planning/self-dual-basis.md` by Thomas Vidick in `vidick/MIPRE-formalization`
  (https://github.com/vidick/MIPRE-formalization, Apache-2.0,
  commit `5926bdff5db621f44682a101007ef2fe3ae8d970`; used strictly as a mathematical reference).
* Reuses `Cslib.TrinomialField` authored by Renfei Zhou in
  `CslibFrontier/Foundations/FieldTheory/Finite/Trinomial.lean`
  (https://github.com/cslib-community/cslib-frontier, Apache-2.0,
  commit `5b42e6c0d7f1867f7bfc181de95160298dd7cf8b`).
* Reuses `Cslib.trace_pow_card_pow` authored by Brandon Weeks in
  `CslibFrontier/Foundations/FieldTheory/Finite/FrobeniusRoots.lean`
  (https://github.com/cslib-community/cslib-frontier, Apache-2.0,
  commit `63782094fb0ec841861748b9197f49650beba5ea`; file authors:
  The Tau Ceti contributors, Brandon Weeks, Samuel Schlesinger).
-/

public section

namespace Cslib

open scoped BigOperators Matrix

/-! ### 1. Basic Frobenius and trace helpers over `ZMod 2` -/

section BinaryFieldHelpers

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

private theorem charP_two : CharP F 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2

private theorem pow_two_pow_fin_add [Finite F] (x : F)
    (i j : Fin (Module.finrank (ZMod 2) F)) :
    (x ^ (2 ^ i.val)) ^ (2 ^ j.val) = x ^ (2 ^ (i + j).val) := by
  rw [← pow_mul, ← pow_add, pow_two_pow_mod rfl, Fin.val_add]

private theorem trace_mul_frob_fin [Finite F] (x : F)
    (i j : Fin (Module.finrank (ZMod 2) F)) :
    Algebra.trace (ZMod 2) F (x ^ (2 ^ i.val) * x ^ (2 ^ j.val)) =
      Algebra.trace (ZMod 2) F (x * x ^ (2 ^ (j - i).val)) := by
  have : NeZero (Module.finrank (ZMod 2) F) := ⟨Module.finrank_pos.ne'⟩
  have h : x ^ (2 ^ i.val) * x ^ (2 ^ j.val) = (x * x ^ (2 ^ (j - i).val)) ^ (2 ^ i.val) := by
    rw [mul_pow, pow_two_pow_fin_add, sub_add_cancel]
  rw [h, ← trace_pow_card_pow (F := ZMod 2) (x * x ^ (2 ^ (j - i).val)) i.val, ZMod.card]

end BinaryFieldHelpers

/-! ### 2. Self-dual bases and self-dual normal bases over `ZMod 2` -/

/-- A `ZMod 2`-basis `b` of a binary field `F` is *self-dual* (or *trace-orthogonal*) if
`Tr_{F/𝔽₂}(b i * b j) = δ_{ij}` for all indices `i, j`. -/
@[expose] def IsSelfDualBasis {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ι : Type*} [DecidableEq ι] (b : Module.Basis ι (ZMod 2) F) : Prop :=
  ∀ i j : ι, Algebra.trace (ZMod 2) F (b i * b j) = if i = j then 1 else 0

namespace IsSelfDualBasis

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {ι : Type*} [DecidableEq ι]
  {b : Module.Basis ι (ZMod 2) F}

/-- Trace inner product of two vectors in a self-dual basis is the Kronecker delta. -/
theorem trace_mul (hb : IsSelfDualBasis b) (i j : ι) :
    Algebra.trace (ZMod 2) F (b i * b j) = if i = j then 1 else 0 :=
  hb i j

/-- In a self-dual basis, the `i`-th coordinate of `x` is `Tr_{F/𝔽₂}(x * b i)`. -/
theorem repr_eq_trace (hb : IsSelfDualBasis b) (x : F) (i : ι) :
    b.repr x i = Algebra.trace (ZMod 2) F (x * b i) := by
  conv_rhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [Finset.sum_mul, map_sum]
  by_cases hi : i ∈ (b.repr x).support
  · rw [Finset.sum_eq_single i]
    · simp [hb i i]
    · intro j _ hj
      rw [smul_mul_assoc, map_smul, hb j i, ite_eq_right hj, smul_zero]
    · exact fun hm => absurd hi hm
  · rw [Finsupp.notMem_support_iff.mp hi, Finset.sum_eq_zero]
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    rw [smul_mul_assoc, map_smul, hb j i, ite_eq_right hji, smul_zero]

/-- Every element expands in a self-dual basis with trace coefficients `Tr(x * b i)`. -/
theorem eq_sum_trace_smul [Fintype ι] (hb : IsSelfDualBasis b) (x : F) :
    x = ∑ i : ι, Algebra.trace (ZMod 2) F (x * b i) • b i := by
  conv_lhs => rw [← b.sum_repr x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hb.repr_eq_trace]

/-- Trace inner product equals coordinate dot product in any self-dual basis. -/
theorem trace_mul_eq_dotProduct [Fintype ι] (hb : IsSelfDualBasis b) (x y : F) :
    Algebra.trace (ZMod 2) F (x * y) = ∑ i : ι, b.repr x i * b.repr y i := by
  conv_lhs => rw [← b.sum_repr x]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm (b i) y, ← hb.repr_eq_trace y i]

end IsSelfDualBasis

/-- An element `β : F` generates a *self-dual normal basis* of `F / 𝔽₂` if `F` is
finite-dimensional over `ZMod 2` and its Frobenius orbit `{β ^ (2 ^ i) | i < finrank (ZMod 2) F}`
satisfies `Tr(β^(2^i) * β^(2^j)) = δ_{ij}`. -/
@[expose] def IsSelfDualNormalElem (F : Type*) [Field F] [Algebra (ZMod 2) F] (β : F) : Prop :=
  FiniteDimensional (ZMod 2) F ∧
    ∀ i j : Fin (Module.finrank (ZMod 2) F),
      Algebra.trace (ZMod 2) F (β ^ (2 ^ i.val) * β ^ (2 ^ j.val)) = if i = j then 1 else 0

/-- Infinite binary field extensions admit no self-dual normal generator. -/
theorem not_isSelfDualNormalElem_of_infinite {F : Type*} [Field F] [Infinite F]
    [Algebra (ZMod 2) F] (β : F) : ¬ IsSelfDualNormalElem F β := by
  intro hβ
  have : FiniteDimensional (ZMod 2) F := hβ.1
  have : Finite F := Module.finite_of_finite (ZMod 2)
  exact not_finite F

/-- Because Frobenius preserves `Algebra.trace (ZMod 2) F`, checking self-dual normality reduces to
inner products against the generator `β` itself. -/
theorem isSelfDualNormalElem_iff_zero {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (β : F) :
    IsSelfDualNormalElem F β ↔
      ∀ j : Fin (Module.finrank (ZMod 2) F),
        Algebra.trace (ZMod 2) F (β * β ^ (2 ^ j.val)) = if j.val = 0 then 1 else 0 := by
  have : NeZero (Module.finrank (ZMod 2) F) := ⟨Module.finrank_pos.ne'⟩
  constructor
  · intro hβ j
    have h := hβ.2 0 j
    simp only [Fin.val_zero, pow_zero, pow_one, Fin.ext_iff] at h
    simpa only [show (0 = j.val) ↔ (j.val = 0) from eq_comm] using h
  · intro h0
    refine ⟨Module.Finite.of_finite, fun i j => ?_⟩
    rw [trace_mul_frob_fin, h0 (j - i)]
    exact if_congr (by rw [Fin.val_eq_zero_iff, sub_eq_zero, eq_comm]) rfl rfl

namespace IsSelfDualNormalElem

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {β : F}

/-- A field admitting a self-dual normal generator is finite-dimensional over `ZMod 2`. -/
theorem finiteDimensional (hβ : IsSelfDualNormalElem F β) : FiniteDimensional (ZMod 2) F :=
  hβ.1

/-- A field admitting a self-dual normal generator over `ZMod 2` is finite. -/
theorem finite (hβ : IsSelfDualNormalElem F β) : Finite F := by
  have : FiniteDimensional (ZMod 2) F := hβ.1
  exact Module.finite_of_finite (ZMod 2)

/-- Trace inner product of Frobenius conjugates of a self-dual normal generator. -/
theorem trace_frob_mul (hβ : IsSelfDualNormalElem F β)
    (i j : Fin (Module.finrank (ZMod 2) F)) :
    Algebra.trace (ZMod 2) F (β ^ (2 ^ i.val) * β ^ (2 ^ j.val)) = if i = j then 1 else 0 :=
  hβ.2 i j

/-- The Frobenius orbit of a self-dual normal generator is `ZMod 2`-linearly independent. -/
theorem linearIndependent (hβ : IsSelfDualNormalElem F β) :
    LinearIndependent (ZMod 2) (fun i : Fin (Module.finrank (ZMod 2) F) => β ^ (2 ^ i.val)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have htr := congrArg (fun x => Algebra.trace (ZMod 2) F (x * β ^ (2 ^ j.val))) hc
  rw [zero_mul, map_zero, Finset.sum_mul, map_sum] at htr
  rw [Finset.sum_eq_single j] at htr
  · simpa [smul_mul_assoc, hβ.2 j j] using htr
  · intro i _ hij
    rw [smul_mul_assoc, map_smul, hβ.2 i j, ite_eq_right hij, smul_zero]
  · intro hm
    exact absurd (Finset.mem_univ _) hm

/-- Every self-dual normal generator is a normal basis generator in the sense of
`Cslib.FieldTheory.OreStickelberger.IsNormalBasisElem`. -/
theorem isNormalBasisElem (hβ : IsSelfDualNormalElem F β) :
    FieldTheory.OreStickelberger.IsNormalBasisElem (ZMod 2) β := by
  have : FiniteDimensional (ZMod 2) F := hβ.1
  rw [FieldTheory.OreStickelberger.isNormalBasisElem_iff_isFrobOrbitLinearIndependent]
  simpa only [FieldTheory.OreStickelberger.IsFrobOrbitLinearIndependent, ZMod.card] using
    hβ.linearIndependent

/-- The `Module.Basis` formed by the Frobenius orbit `{β ^ (2 ^ i)}` of a self-dual normal
generator `β`. -/
@[expose] noncomputable def basis (hβ : IsSelfDualNormalElem F β) :
    Module.Basis (Fin (Module.finrank (ZMod 2) F)) (ZMod 2) F :=
  have : FiniteDimensional (ZMod 2) F := hβ.1
  Module.Basis.mk hβ.linearIndependent
    (Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hβ.linearIndependent).trans (Fintype.card_fin _))).ge

/-- The `i`-th element of `hβ.basis` is `β ^ (2 ^ i.val)`. -/
@[simp, scoped grind =]
theorem basis_apply (hβ : IsSelfDualNormalElem F β)
    (i : Fin (Module.finrank (ZMod 2) F)) :
    hβ.basis i = β ^ (2 ^ i.val) := by
  simp [basis]

/-- `hβ.basis` is a self-dual basis of `F / 𝔽₂`. -/
theorem isSelfDualBasis (hβ : IsSelfDualNormalElem F β) : IsSelfDualBasis hβ.basis := by
  intro i j
  rw [hβ.basis_apply, hβ.basis_apply]
  exact hβ.2 i j

/-- A self-dual normal generator has trace `1`. -/
theorem trace_gen (hβ : IsSelfDualNormalElem F β) : Algebra.trace (ZMod 2) F β = 1 := by
  have : FiniteDimensional (ZMod 2) F := hβ.1
  have hk : 0 < Module.finrank (ZMod 2) F := Module.finrank_pos
  have h := hβ.2 ⟨0, hk⟩ ⟨0, hk⟩
  rw [← trace_pow_card_pow (F := ZMod 2) β 1]
  simpa only [pow_zero, pow_one, ↓reduceIte, ← sq, ZMod.card] using h

/-- The Frobenius orbit of a self-dual normal generator sums to `1`. -/
theorem sum_orbit_eq_one (hβ : IsSelfDualNormalElem F β) :
    ∑ i : Fin (Module.finrank (ZMod 2) F), β ^ (2 ^ i.val) = 1 := by
  have : Finite F := hβ.finite
  have h := congrArg (algebraMap (ZMod 2) F) hβ.trace_gen
  rw [FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_zmod, map_one,
    ← Fin.sum_univ_eq_sum_range] at h
  exact h

/-- In a self-dual normal basis, `1` has the all-ones coordinate vector. -/
theorem repr_one (hβ : IsSelfDualNormalElem F β)
    (i : Fin (Module.finrank (ZMod 2) F)) :
    hβ.basis.repr 1 i = 1 := by
  rw [hβ.isSelfDualBasis.repr_eq_trace, one_mul, hβ.basis_apply, ← hβ.trace_gen,
    ← trace_pow_card_pow (F := ZMod 2) β i.val, ZMod.card]

/-- In a self-dual normal basis, the trace of `x` is the sum (parity) of its coordinates. -/
theorem trace_eq_sum_repr (hβ : IsSelfDualNormalElem F β) (x : F) :
    Algebra.trace (ZMod 2) F x = ∑ i : Fin (Module.finrank (ZMod 2) F), hβ.basis.repr x i := by
  calc Algebra.trace (ZMod 2) F x
      = Algebra.trace (ZMod 2) F (x * 1) := by rw [mul_one]
    _ = ∑ i, hβ.basis.repr x i * hβ.basis.repr 1 i := hβ.isSelfDualBasis.trace_mul_eq_dotProduct x 1
    _ = ∑ i, hβ.basis.repr x i := Finset.sum_congr rfl fun i _ => by rw [hβ.repr_one, mul_one]

/-- A field admitting a self-dual normal generator has positive `ZMod 2`-dimension. -/
theorem finrank_pos (hβ : IsSelfDualNormalElem F β) : 0 < Module.finrank (ZMod 2) F := by
  have : FiniteDimensional (ZMod 2) F := hβ.1
  exact Module.finrank_pos

/-- Frobenius squaring cyclically shifts the basis vectors `b_i ↦ b_{(i + 1) mod k}`. -/
theorem basis_sq (hβ : IsSelfDualNormalElem F β)
    (i : Fin (Module.finrank (ZMod 2) F)) :
    (hβ.basis i) ^ 2 =
      hβ.basis ⟨(i.val + 1) % Module.finrank (ZMod 2) F, Nat.mod_lt _ hβ.finrank_pos⟩ := by
  have : Finite F := hβ.finite
  rw [hβ.basis_apply, hβ.basis_apply, ← pow_mul, ← pow_succ, pow_two_pow_mod rfl]

/-- Frobenius squaring cyclically shifts self-dual normal coordinates right by one position. -/
theorem repr_sq (hβ : IsSelfDualNormalElem F β) (x : F)
    (i : Fin (Module.finrank (ZMod 2) F)) :
    hβ.basis.repr (x ^ 2)
        ⟨(i.val + 1) % Module.finrank (ZMod 2) F, Nat.mod_lt _ hβ.finrank_pos⟩ =
      hβ.basis.repr x i := by
  rw [hβ.isSelfDualBasis.repr_eq_trace, hβ.isSelfDualBasis.repr_eq_trace, ← hβ.basis_sq i,
    ← mul_pow, ← trace_pow_card_pow (F := ZMod 2) (x * hβ.basis i) 1, ZMod.card, pow_one]

/-- Iterated Frobenius `x ↦ x ^ (2 ^ r)` cyclically shifts self-dual normal coordinates by `r`. -/
theorem repr_pow_two_pow (hβ : IsSelfDualNormalElem F β) (x : F) (r : ℕ)
    (i : Fin (Module.finrank (ZMod 2) F)) :
    hβ.basis.repr (x ^ (2 ^ r))
        ⟨(i.val + r) % Module.finrank (ZMod 2) F, Nat.mod_lt _ hβ.finrank_pos⟩ =
      hβ.basis.repr x i := by
  induction r with
  | zero =>
    simp only [pow_zero, pow_one, add_zero]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  | succ r ih =>
    rw [pow_succ, pow_mul]
    have hk : 0 < Module.finrank (ZMod 2) F := hβ.finrank_pos
    have hfin : (⟨(i.val + (r + 1)) % Module.finrank (ZMod 2) F, Nat.mod_lt _ hk⟩ :
        Fin (Module.finrank (ZMod 2) F)) =
        ⟨((i.val + r) % Module.finrank (ZMod 2) F + 1) % Module.finrank (ZMod 2) F,
          Nat.mod_lt _ hk⟩ := Fin.ext (by
      dsimp only
      rw [← add_assoc, Nat.mod_add_mod])
    rw [hfin, hβ.repr_sq (x ^ (2 ^ r))
      ⟨(i.val + r) % Module.finrank (ZMod 2) F, Nat.mod_lt _ hk⟩, ih]

end IsSelfDualNormalElem

/-! ### 3. Lempel-Weinberger characterization (`∃ β, IsSelfDualNormalElem F β ↔ ¬ 4 ∣ k`) -/

section LempelWeinberger

/-! #### 3a. Cyclic convolution over `Fin k` and odd-degree existence -/

private def cyclicRev {k : ℕ} (f : Fin k → ZMod 2) : Fin k → ZMod 2 :=
  fun i => f (-i)

private def cyclicDelta (k : ℕ) : Fin k → ZMod 2 :=
  fun i => if i.val = 0 then 1 else 0

private theorem circulant_cyclicConv {k : ℕ} (f g : Fin k → ZMod 2) :
    Matrix.circulant (cyclicConv f g) = Matrix.circulant f * Matrix.circulant g := by
  rw [Matrix.Fin.circulant_mul_comm, Matrix.Fin.circulant_mul]
  congr 1
  funext m
  simp [cyclicConv, Matrix.mulVec, dotProduct, mul_comm]

private theorem cyclicConv_self_of_odd {k : ℕ} [NeZero k] (hk : Odd k) (g : Fin k → ZMod 2) :
    cyclicConv (fun i => g (i + i)) (fun i => g (i + i)) = g := by
  obtain ⟨t, rfl⟩ := hk
  have hstep (x : Fin (2 * t + 1)) : (2 * t + 2) • x = x := by
    rw [succ_nsmul, show (2 * t + 1) • x = 0 from by simpa using card_nsmul_eq_zero (x := x),
      zero_add]
  have hcancel (x : Fin (2 * t + 1)) : (t + 1) • (x + x) = x := by
    rw [← two_nsmul, ← mul_nsmul', show (t + 1) * 2 = 2 * t + 2 by ring, hstep]
  funext m
  unfold cyclicConv
  set c : Fin (2 * t + 1) := (t + 1) • m
  have h2c : c + c = m := by
    rw [← two_nsmul, ← mul_nsmul', show 2 * (t + 1) = 2 * t + 2 by ring, hstep]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
  have hdiag : g (c + c) * g ((m - c) + (m - c)) = g m := by
    rw [sub_eq_of_eq_add h2c.symm, h2c]
    exact (by decide : ∀ b : ZMod 2, b * b = b) (g m)
  have hoff : ∑ i ∈ Finset.univ.erase c, g (i + i) * g ((m - i) + (m - i)) = 0 :=
    Finset.sum_involution (fun i _ => m - i)
      (fun i _ => by
        rw [sub_sub_cancel, mul_comm (g ((m - i) + (m - i)))]
        exact CharTwo.add_self_eq_zero _)
      (fun i hi _ heq =>
        (Finset.mem_erase.mp hi).1 (by rw [← hcancel i, ← eq_add_of_sub_eq heq]))
      (fun i hi => Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hi).1
          (add_left_cancel (h2c.trans (sub_eq_iff_eq_add.mp h))).symm, Finset.mem_univ _⟩)
      (fun i _ => sub_sub_cancel m i)
  rw [hdiag, hoff, add_zero]

private noncomputable def frobActFin {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (f : Fin (Module.finrank (ZMod 2) F) → ZMod 2) (x : F) : F :=
  ∑ i : Fin (Module.finrank (ZMod 2) F), f i • x ^ (2 ^ i.val)

private noncomputable def gramVec {F : Type*} [Field F] [Algebra (ZMod 2) F] (x : F) :
    Fin (Module.finrank (ZMod 2) F) → ZMod 2 :=
  fun m => Algebra.trace (ZMod 2) F (x * x ^ (2 ^ m.val))

private theorem cyclicRev_gramVec {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F] (x : F) :
    cyclicRev (gramVec x) = gramVec x := by
  have : NeZero (Module.finrank (ZMod 2) F) := ⟨Module.finrank_pos.ne'⟩
  funext m
  simpa [cyclicRev, gramVec, mul_comm] using (trace_mul_frob_fin x m 0).symm

private theorem gramVec_frobActFin {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    [NeZero (Module.finrank (ZMod 2) F)]
    (f : Fin (Module.finrank (ZMod 2) F) → ZMod 2) (x : F) :
    gramVec (frobActFin f x) = cyclicConv (cyclicConv f (cyclicRev f)) (gramVec x) := by
  have : CharP F 2 := charP_two
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  funext m
  dsimp only [gramVec, frobActFin]
  rw [sum_pow_char_pow]
  simp_rw [smul_pow, ZMod.pow_card_pow, pow_two_pow_fin_add]
  rw [Finset.sum_mul_sum, map_sum]
  simp_rw [map_sum, smul_mul_smul_comm, map_smul, smul_eq_mul, trace_mul_frob_fin]
  simp only [cyclicConv, cyclicRev, gramVec, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Fintype.sum_equiv (Equiv.subLeft i) _ _ fun j => ?_
  simp only [Equiv.subLeft_apply, show -(i - j - i) = j by abel,
    show m - (i - j) = j + m - i by abel]

private theorem exists_gramVec_inv {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    [NeZero (Module.finrank (ZMod 2) F)] {α : F}
    (hα : FieldTheory.OreStickelberger.IsNormalBasisElem (ZMod 2) α) :
    ∃ g : Fin (Module.finrank (ZMod 2) F) → ZMod 2,
      cyclicConv g (gramVec α) = cyclicDelta (Module.finrank (ZMod 2) F) := by
  let b : Module.Basis (Fin (Module.finrank (ZMod 2) F)) (ZMod 2) F :=
    Module.Basis.mk (by simpa only [ZMod.card] using hα.1)
      (by simpa only [ZMod.card] using hα.2.ge)
  refine ⟨fun i => b.repr (b.traceDual 0) i, funext fun m => ?_⟩
  have h := b.trace_traceDual_mul 0 m
  conv_lhs at h => rw [← b.sum_repr (b.traceDual 0)]
  simp only [b, Module.Basis.mk_apply, Finset.sum_mul, map_sum, smul_mul_assoc, map_smul,
    smul_eq_mul, trace_mul_frob_fin, Fin.ext_iff, Fin.val_zero] at h
  exact h.trans (by simp [cyclicDelta])

/-- **Lempel-Weinberger (odd degree)**: every binary field of odd `ZMod 2`-degree admits a
self-dual normal basis. -/
theorem exists_isSelfDualNormalElem_of_odd (F : Type*) [Field F] [Algebra (ZMod 2) F]
    (hodd : Odd (Module.finrank (ZMod 2) F)) :
    ∃ β : F, IsSelfDualNormalElem F β := by
  classical
  have : FiniteDimensional (ZMod 2) F := Module.finite_of_finrank_pos hodd.pos
  have : Finite F := Module.finite_of_finite (ZMod 2)
  let _ : Fintype F := Fintype.ofFinite F
  set k := Module.finrank (ZMod 2) F
  have : NeZero k := ⟨hodd.pos.ne'⟩
  have hnb := FieldTheory.OreStickelberger.card_normalBasisElems_eq_polyEulerTotient (ZMod 2) F
  obtain ⟨α, hα_mem⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hnb.1 ▸ hnb.2))
  obtain ⟨g, hg⟩ := exists_gramVec_inv (Finset.mem_filter.mp hα_mem).2
  have hGM : Matrix.circulant g * Matrix.circulant (gramVec α) = 1 := by
    rw [← circulant_cyclicConv, hg]
    exact Matrix.Fin.circulant_ite (ZMod 2) k
  have hrev_g : cyclicRev g = g := Matrix.Fin.circulant_inj.mp <| by
    change Matrix.circulant (fun i => g (-i)) = Matrix.circulant g
    rw [← Matrix.Fin.transpose_circulant]
    calc (Matrix.circulant g)ᵀ
        = (Matrix.circulant g)ᵀ * (Matrix.circulant (gramVec α) * Matrix.circulant g) := by
          rw [Matrix.Fin.circulant_mul_comm, hGM, Matrix.mul_one]
      _ = (Matrix.circulant (gramVec α) * Matrix.circulant g)ᵀ * Matrix.circulant g := by
          rw [← Matrix.mul_assoc, Matrix.transpose_mul, Matrix.Fin.transpose_circulant (gramVec α),
            show (fun i => gramVec α (-i)) = gramVec α from cyclicRev_gramVec α]
      _ = Matrix.circulant g := by
          rw [Matrix.Fin.circulant_mul_comm, hGM, Matrix.transpose_one, Matrix.one_mul]
  let a : Fin k → ZMod 2 := fun i => g (i + i)
  have hrev_a : cyclicRev a = a := funext fun i => by
    change g ((-i) + (-i)) = g (i + i)
    rw [← neg_add]
    exact congrFun hrev_g (i + i)
  refine ⟨frobActFin a α, (isSelfDualNormalElem_iff_zero _).mpr fun j => ?_⟩
  have hgram : gramVec (frobActFin a α) = cyclicDelta k := by
    rw [gramVec_frobActFin, hrev_a, cyclicConv_self_of_odd hodd g, hg]
  simpa only [gramVec, cyclicDelta] using congrFun hgram j

/-! #### 3b. Degree `2 * m` with `Odd m` via `𝔽₄ ⊗ 𝔽_{2^m}` and CRT -/

private theorem pow_two_pow_mod_of_pow_eq {F : Type*} [Monoid F] {x : F} {p : ℕ}
    (hx : x ^ (2 ^ p) = x) (n : ℕ) : x ^ (2 ^ n) = x ^ (2 ^ (n % p)) := by
  have hper : Function.IsPeriodicPt (fun y : F => y ^ 2) p x := by
    simpa [Function.IsPeriodicPt, Function.IsFixedPt, pow_iterate] using hx
  simpa [pow_iterate] using (hper.iterate_mod_apply n).symm

private theorem algebraMap_trace_mul_of_coprime_periods {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {m : ℕ} (hm : Odd m) (hk : Module.finrank (ZMod 2) F = 2 * m)
    {ω γ : F} (hω : ω ^ 4 = ω) (hγ : γ ^ (2 ^ m) = γ) :
    algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (ω * γ)) =
      (ω + ω ^ 2) * ∑ b : Fin m, γ ^ (2 ^ b.val) := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  have : NeZero (2 * m) := ⟨(Nat.mul_pos two_pos hm.pos).ne'⟩
  let e : Fin (2 * m) ≃ Fin 2 × Fin m :=
    (ZMod.finEquiv (2 * m)).toEquiv.trans <|
      (ZMod.chineseRemainder (Nat.coprime_two_left.mpr hm)).toEquiv.trans <|
        Equiv.prodCongr (ZMod.finEquiv 2).symm.toEquiv (ZMod.finEquiv m).symm.toEquiv
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hk, Nat.card_zmod, ← Fin.sum_univ_eq_sum_range,
    Fintype.sum_equiv e _ (fun p : Fin 2 × Fin m => ω ^ (2 ^ p.1.val) * γ ^ (2 ^ p.2.val))]
  · simp [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, Fin.sum_univ_two]
  · intro i
    let x := ZMod.finEquiv (2 * m) i
    have hcast : ∀ {n : ℕ} [NeZero n] (z : ZMod n),
        z = ZMod.cast x → ((ZMod.finEquiv n).symm z).val = i.val % n := by
      rintro n _ _ rfl
      rw [ZMod.val_finEquiv_symm, ZMod.cast_eq_val, ZMod.val_natCast, ZMod.val_finEquiv]
    rw [mul_pow, pow_two_pow_mod_of_pow_eq (p := 2) (by simpa using hω) i.val,
      pow_two_pow_mod_of_pow_eq hγ i.val,
      ← hcast (n := 2) _ (Prod.fst_zmod_cast (R := ZMod 2) (S := ZMod m) x),
      ← hcast (n := m) _ (Prod.snd_zmod_cast (R := ZMod 2) (S := ZMod m) x)]
    rfl

/-- For any cube root of unity `ω` (`ω ^ 3 = 1`), repeated squaring alternates between `ω` and
`ω ^ 2` according to the parity of the exponent. -/
theorem pow_two_pow_of_cube_one {F : Type*} [Monoid F] {ω : F} (hω3 : ω ^ 3 = 1) (n : ℕ) :
    ω ^ (2 ^ n) = if Even n then ω else ω ^ 2 := by
  have hω4 : ω ^ 4 = ω := by
    rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, hω3, one_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, ih]
    by_cases hn : Even n
    · have hodd : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
      simp [hn, hodd]
    · have hev : Even (n + 1) := by simpa [Nat.even_add_one] using hn
      simp [hn, hev, ← pow_mul, hω4]

/-- **Product construction for degree `2 * m` (`m` odd)**: multiplying a primitive cube root of
unity `ω` (`ω ^ 2 + ω + 1 = 0`) with the image of a self-dual normal generator of a degree-`m`
subfield yields a self-dual normal generator of `F`. -/
theorem isSelfDualNormalElem_mul_of_coprime_periods {F K₂ : Type*} [Field F]
    [Algebra (ZMod 2) F] [Field K₂] [Algebra (ZMod 2) K₂] {m : ℕ} (hm : Odd m)
    (hk : Module.finrank (ZMod 2) F = 2 * m) (hrank2 : Module.finrank (ZMod 2) K₂ = m)
    (φ₂ : K₂ →ₐ[ZMod 2] F) {ω : F} (hω_rel : ω ^ 2 + ω + 1 = 0)
    {γ₀ : K₂} (hγ₀ : IsSelfDualNormalElem K₂ γ₀) :
    IsSelfDualNormalElem F (ω * φ₂ γ₀) := by
  have : FiniteDimensional (ZMod 2) F :=
    Module.finite_of_finrank_pos (hk.symm ▸ Nat.mul_pos two_pos hm.pos)
  have : Finite F := Module.finite_of_finite (ZMod 2)
  have : Finite K₂ := hγ₀.finite
  have hω3 : ω ^ 3 = 1 := sub_eq_zero.mp (by linear_combination (ω - 1) * hω_rel)
  have hω4 : ω ^ 4 = ω := sub_eq_zero.mp (by linear_combination ω * (ω - 1) * hω_rel)
  let γ : F := φ₂ γ₀
  have hγ_pow : γ ^ (2 ^ m) = γ := by
    rw [← map_pow, show γ₀ ^ (2 ^ m) = γ₀ by simpa using pow_two_pow_mod hrank2 γ₀ m]
  refine (isSelfDualNormalElem_iff_zero _).mpr fun j => ?_
  apply (algebraMap (ZMod 2) F).injective
  rw [mul_pow, mul_mul_mul_comm, algebraMap_trace_mul_of_coprime_periods hm hk
    (by rw [mul_pow, ← pow_mul ω (2 ^ j.val) 4, mul_comm (2 ^ j.val) 4, pow_mul ω 4, hω4])
    (by rw [mul_pow, ← pow_mul γ (2 ^ j.val) (2 ^ m), mul_comm (2 ^ j.val) (2 ^ m),
      pow_mul γ (2 ^ m), hγ_pow])]
  have hfirst : ω * ω ^ (2 ^ j.val) + (ω * ω ^ (2 ^ j.val)) ^ 2 = if Even j.val then 1 else 0 := by
    have : CharP F 2 := charP_two
    rw [pow_two_pow_of_cube_one hω3 j.val]
    split_ifs with hev
    · linear_combination (ω ^ 2 - ω + 1) * hω_rel - CharTwo.add_self_eq_zero (1 : F)
    · rw [show ω * ω ^ 2 = ω ^ 3 by ring, hω3, one_pow, CharTwo.add_self_eq_zero]
  have hsecond : ∑ b : Fin m, (γ * γ ^ (2 ^ j.val)) ^ (2 ^ b.val) =
      if m ∣ j.val then 1 else 0 := by
    trans φ₂ (algebraMap (ZMod 2) K₂ (Algebra.trace (ZMod 2) K₂ (γ₀ * γ₀ ^ (2 ^ (j.val % m)))))
    · rw [FiniteField.algebraMap_trace_eq_sum_pow, hrank2, Nat.card_zmod,
        ← Fin.sum_univ_eq_sum_range, map_sum]
      exact Finset.sum_congr rfl fun b _ => by
        rw [← map_pow, pow_two_pow_mod hrank2 γ₀ j.val, ← map_mul, ← map_pow]
    · rw [(isSelfDualNormalElem_iff_zero γ₀).mp hγ₀
        ⟨j.val % m, hrank2.symm ▸ Nat.mod_lt _ hm.pos⟩]
      simp [Nat.dvd_iff_mod_eq_zero, apply_ite]
  rw [hfirst, hsecond]
  have h0_iff : (Even j.val ∧ m ∣ j.val) ↔ j.val = 0 :=
    ⟨fun ⟨⟨a, ha⟩, hmd⟩ => Nat.eq_zero_of_dvd_of_lt
        ((Nat.coprime_two_left.mpr hm).mul_dvd_of_dvd_of_dvd ⟨a, by omega⟩ hmd) (hk ▸ j.isLt),
      fun hj0 => hj0 ▸ ⟨Even.zero, dvd_zero m⟩⟩
  split_ifs <;> simp_all

/-- **Lempel-Weinberger (`2 * m` with `Odd m`)**: every binary field of `ZMod 2`-degree `2 * m`
(`m` odd) admits a self-dual normal basis. -/
theorem exists_isSelfDualNormalElem_of_two_mul_odd (F : Type*) [Field F]
    [Algebra (ZMod 2) F] {m : ℕ} (hm : Odd m) (hk : Module.finrank (ZMod 2) F = 2 * m) :
    ∃ β : F, IsSelfDualNormalElem F β := by
  have : FiniteDimensional (ZMod 2) F :=
    Module.finite_of_finrank_pos (hk.symm ▸ Nat.mul_pos two_pos hm.pos)
  have : Finite F := Module.finite_of_finite (ZMod 2)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨φ₁⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2)
    (K := TrinomialField 0) (L := F)
    (by
      rw [TrinomialField.finrank, pow_zero, mul_one, hk]
      exact dvd_mul_right 2 m)
  let K₂ := GaloisField 2 m
  have hrank2 : Module.finrank (ZMod 2) K₂ = m := GaloisField.finrank 2 hm.pos.ne'
  obtain ⟨φ₂⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := K₂) (L := F)
    (by
      rw [hrank2, hk]
      exact dvd_mul_left m 2)
  obtain ⟨γ₀, hγ₀⟩ := exists_isSelfDualNormalElem_of_odd K₂ (hrank2.symm ▸ hm)
  have hω_rel : (φ₁ (AdjoinRoot.root (trinomial 0))) ^ 2 +
      φ₁ (AdjoinRoot.root (trinomial 0)) + 1 = 0 := by
    simpa only [pow_zero, mul_one, pow_one, map_add, map_pow, map_one, map_zero] using
      congrArg φ₁ (TrinomialField.root_sq_half_add 0)
  exact ⟨_, isSelfDualNormalElem_mul_of_coprime_periods hm hk hrank2 φ₂ hω_rel hγ₀⟩

/-! #### 3c. Necessity: no self-dual normal basis when `4 ∣ finrank (ZMod 2) F` -/

private theorem charTwo_deg4_trace_mul_sq {F : Type*} [CommRing F] [CharP F 2] {u : F}
    (hu16 : u ^ 16 = u) (hu_sum : ∑ s : Fin 4, u ^ (2 ^ s.val) = 1) :
    ∑ s : Fin 4, (u * u ^ 2) ^ (2 ^ s.val) = 1 := by
  have hsum4 (x : F) : ∑ s : Fin 4, x ^ (2 ^ s.val) = x + x ^ 2 + x ^ 4 + x ^ 8 := by
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by decide,
      pow_zero, pow_one, show (2 : ℕ) ^ 2 = 4 by decide, show (2 : ℕ) ^ 3 = 8 by decide, add_assoc]
  rw [hsum4] at hu_sum ⊢
  let w : F := u + u ^ 4
  have hw_sq : w ^ 2 = u ^ 2 + u ^ 8 := (add_pow_char 2 u (u ^ 4)).trans (by rw [← pow_mul])
  have hw_sum : w + w ^ 2 = 1 := by
    rw [hw_sq]
    linear_combination hu_sum
  have hw_prod : w * w ^ 2 = 1 := by
    linear_combination (w + 1) * hw_sum - CharTwo.add_self_eq_zero (w ^ 2)
  rw [← hw_prod, hw_sq]
  linear_combination u ^ 8 * hu16

private theorem frob_subsum_four_pow_sixteen {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    {d : ℕ} [NeZero d] (hd : Module.finrank (ZMod 2) F = 4 * d) (β : F) :
    (∑ r : ZMod d, β ^ (2 ^ (4 * r.val))) ^ 16 = ∑ r : ZMod d, β ^ (2 ^ (4 * r.val)) := by
  have : CharP F 2 := charP_two
  rw [show (16 : ℕ) = 2 ^ 4 by decide, sum_pow_char_pow]
  refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod d)) _ _ fun r => ?_
  rw [← pow_mul, ← pow_add, pow_two_pow_mod hd,
    show 4 * r.val + 4 = 4 * (r.val + 1) by ring, Nat.mul_mod_mul_left]
  congr 3
  change (r.val + 1) % d = (r + 1).val
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]

private theorem bijective_fin4_zmod {k d : ℕ} [NeZero d] (hd : k = 4 * d) :
    Function.Bijective (fun p : Fin 4 × ZMod d =>
      (⟨4 * p.2.val + p.1.val, by
        have := ZMod.val_lt p.2
        omega⟩ : Fin k)) := by
  let e : Fin 4 × ZMod d ≃ Fin k :=
    ((Equiv.prodComm (Fin 4) (ZMod d)).trans
      (Equiv.prodCongr (ZMod.finEquiv d).symm.toEquiv (Equiv.refl (Fin 4)))).trans
        (finProdFinEquiv.trans (finCongr (by rw [hd, mul_comm])))
  convert e.bijective using 1
  funext ⟨s, r⟩
  ext
  simp [e, ZMod.val_finEquiv_symm, add_comm]

/-- **Lempel-Weinberger (necessity)**: if `4 ∣ Module.finrank (ZMod 2) F`, then `F` has no
self-dual normal basis over `ZMod 2`. -/
theorem not_exists_isSelfDualNormalElem_of_four_dvd (F : Type*) [Field F]
    [Algebra (ZMod 2) F] (h4 : 4 ∣ Module.finrank (ZMod 2) F) :
    ¬ ∃ β : F, IsSelfDualNormalElem F β := by
  rintro ⟨β, hβ⟩
  have : Finite F := hβ.finite
  have : CharP F 2 := charP_two
  set k := Module.finrank (ZMod 2) F
  have hk : 0 < k := hβ.finrank_pos
  obtain ⟨d, hd⟩ := h4
  have : NeZero d := ⟨by nlinarith⟩
  let u : F := ∑ r : ZMod d, β ^ (2 ^ (4 * r.val))
  have hu16 : u ^ 16 = u := frob_subsum_four_pow_sixteen hd β
  have hu_pow4 : ∀ r : ℕ, u ^ (2 ^ (4 * r)) = u := fun r => by
    simpa [Nat.mul_mod_right] using
      pow_two_pow_mod_of_pow_eq (p := 4) (by simpa using hu16) (4 * r)
  have hbij := bijective_fin4_zmod hd
  have hu_sum : ∑ s : Fin 4, u ^ (2 ^ s.val) = 1 := by
    have h := hβ.sum_orbit_eq_one
    rw [← Fintype.sum_bijective _ hbij
      (fun p : Fin 4 × ZMod d => β ^ (2 ^ (4 * p.2.val + p.1.val)))
      (fun i : Fin k => β ^ (2 ^ i.val)) (fun _ => rfl), Fintype.sum_prod_type] at h
    rw [← h]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [u]
    rw [sum_pow_char_pow]
    exact Finset.sum_congr rfl fun r _ => by rw [← pow_mul, ← pow_add]
  have htr_zero : Algebra.trace (ZMod 2) F (u * β ^ 2) = 0 := by
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hrlt : 4 * r.val < k := by
      have := ZMod.val_lt r
      omega
    have hne : (⟨4 * r.val, hrlt⟩ : Fin k) ≠ ⟨1, by omega⟩ :=
      Fin.ne_of_val_ne (show 4 * r.val ≠ 1 by omega)
    simpa only [pow_one, hne, ↓reduceIte] using hβ.2 ⟨4 * r.val, hrlt⟩ ⟨1, by omega⟩
  have htr_one : algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (u * β ^ 2)) = 1 := by
    rw [FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_zmod, ← Fin.sum_univ_eq_sum_range,
      ← Fintype.sum_bijective _ hbij
        (fun p : Fin 4 × ZMod d => (u * β ^ 2) ^ (2 ^ (4 * p.2.val + p.1.val)))
        (fun i : Fin k => (u * β ^ 2) ^ (2 ^ i.val)) (fun _ => rfl),
      Fintype.sum_prod_type, ← charTwo_deg4_trace_mul_sq hu16 hu_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hterm : ∀ r : ZMod d, (u * β ^ 2) ^ (2 ^ (4 * r.val + s.val)) =
        u ^ (2 ^ s.val) * (β ^ (2 ^ (4 * r.val))) ^ (2 ^ (s.val + 1)) := fun r => by
      rw [mul_pow, pow_add 2 (4 * r.val) s.val, pow_mul u, hu_pow4 r.val, ← pow_mul β,
        ← pow_mul β, ← pow_add, show 2 * 2 ^ (4 * r.val + s.val) =
          2 ^ (4 * r.val) * 2 ^ (s.val + 1) by
          rw [pow_add, pow_succ]
          ring]
    simp_rw [hterm, ← Finset.mul_sum, ← sum_pow_char_pow]
    rw [mul_pow, ← pow_mul u, ← pow_succ']
  rw [htr_zero, map_zero] at htr_one
  exact zero_ne_one htr_one

/-- **Lempel-Weinberger Theorem** ([LempelWeinberger1988]; [ArnaultPickettVinatier2012],
Theorem 1, binary `q = 2` specialization): a finite binary field `F` admits a self-dual normal
basis over `ZMod 2` if and only if `4` does not divide `Module.finrank (ZMod 2) F`. -/
-- Finiteness restricts the public domain to finite binary fields rather than relying on the
-- `finrank = 0` convention for infinite extensions.
@[nolint unusedArguments]
theorem exists_isSelfDualNormalElem_iff (F : Type*) [Field F] [Finite F] [Algebra (ZMod 2) F] :
    (∃ β : F, IsSelfDualNormalElem F β) ↔ ¬ 4 ∣ Module.finrank (ZMod 2) F := by
  constructor
  · intro hex h4
    exact not_exists_isSelfDualNormalElem_of_four_dvd F h4 hex
  · intro h4
    by_cases hev : Even (Module.finrank (ZMod 2) F)
    · obtain ⟨m, hm⟩ := hev
      have h2m : Module.finrank (ZMod 2) F = 2 * m := by omega
      have hodd : Odd m := by
        rw [Nat.odd_iff]
        by_contra h0
        have hm2 : m % 2 = 0 := by omega
        exact h4 ⟨m / 2, by omega⟩
      exact exists_isSelfDualNormalElem_of_two_mul_odd F hodd h2m
    · exact exists_isSelfDualNormalElem_of_odd F (Nat.not_even_iff_odd.mp hev)

end LempelWeinberger

end Cslib
