/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.DiscreteGaussian
public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import CslibFrontier.Crypto.Computational.SubExp.Basic
import CslibFrontier.Computability.Circuit.Boolean.TMToCircuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Efficient
import CslibFrontier.Crypto.Computational.SubExp.Hybrid
import CslibFrontier.Crypto.Computational.SubExp.Reduction
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Sub-exponential prime-modulus decision LWE and matrix-secret hybrids

Defines the novel sub-exponential prime-modulus decision-LWE assumption
`Cslib.Crypto.PrimeLWE.SubExpPrimeDecisionLWE` over `ZMod (q κ)` with bounded-support noise
`noise : BoundedPrimeNoise q` and explicit sub-exponential modulus-to-noise ratio
`q κ ≤ noise.bound κ * 2 ^ ((k κ) ^ ε)`, reusing `PrimeLWE.realEnsemble` and
`PrimeLWE.uniformEnsemble`.

Proves:
* Explicit bit-length bounds for `PrimeLWE.encZMod`, `PrimeLWE.encZModVec`, and
  `PrimeLWE.encMatrix`, plus polynomial bit-size of `q κ` under a sub-exponential ratio bound.
* Implications from `SubExpPrimeDecisionLWE` to `NonuniformlyIndistinguishable` and standard
  uniform-PPT `PrimeDecisionLWE`.
* Multi-column matrix-secret hybrid (`SubExpPrimeDecisionLWE.matrixSecret`): for any polynomially
  bounded column count `r` and sample count `m`, `[A * S + E | A]` with uniform `k × r` secret
  matrix `S` is sub-exponentially indistinguishable from uniform against De Morgan circuits.

## Main definitions

* `Cslib.Crypto.PrimeLWE.encZModMaxLen`, `Cslib.Crypto.PrimeLWE.encZModVecMaxLen`,
  `Cslib.Crypto.PrimeLWE.encMatrixMaxLen`: explicit upper bounds on encoded bit lengths.
* `Cslib.Crypto.PrimeLWE.SubExpPrimeDecisionLWE`: novel sub-exponential prime-modulus decision LWE
  assumption with bounded-support noise and sub-exponential modulus-to-noise ratio.
* `Cslib.Crypto.PrimeLWE.publicMatrixMultiSecret`,
  `Cslib.Crypto.PrimeLWE.publicMatrixMultiSecretLaw`,
  `Cslib.Crypto.PrimeLWE.matrixRealEnsemble`, `Cslib.Crypto.PrimeLWE.matrixUniformEnsemble`,
  `Cslib.Crypto.PrimeLWE.multiSecretOverheadArg`:
  `r`-column matrix-secret prime-modulus LWE ensembles and concrete batching overhead bound.

## Main results

* `Cslib.Crypto.PrimeLWE.length_encZMod_le`, `Cslib.Crypto.PrimeLWE.length_encZModVec_le`,
  `Cslib.Crypto.PrimeLWE.length_encMatrix_le`,
  `Cslib.Crypto.PrimeLWE.polynomiallyBounded_encMatrixMaxLen`,
  `Cslib.Crypto.PrimeLWE.polynomiallyBounded_size_of_subExpRatio`: encoding length and modulus
  bit-size bounds.
* `Cslib.Crypto.PrimeLWE.SubExpPrimeDecisionLWE.nonuniformlyIndistinguishable`,
  `Cslib.Crypto.PrimeLWE.SubExpPrimeDecisionLWE.toPrimeDecisionLWE`: implications to nonuniform
  and uniform decision LWE.
* `Cslib.Crypto.PrimeLWE.matrixRealEnsemble_one`,
  `Cslib.Crypto.PrimeLWE.matrixUniformEnsemble_one`: exact `r = 1` agreement with single-secret
  `realEnsemble` and `uniformEnsemble`.
* `Cslib.Crypto.PrimeLWE.circuitIndistinguishableAt_matrixSecret`,
  `Cslib.Crypto.PrimeLWE.subExp_matrixSecret`,
  `Cslib.Crypto.PrimeLWE.SubExpPrimeDecisionLWE.matrixSecret`: concrete and noise-parametric
  sub-exponential circuit indistinguishability for `r`-column secret matrices.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and
  cryptography*][Regev2009], Section 2 (`A_{s,χ}` and `LWE_{p,χ}`, p. 15) and Section 4 (decision
  variant, Lemma 4.1, p. 30, May 2, 2009 author PDF).
* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997], Section 4.
* [C. Peikert, *A Decade of Lattice Cryptography*][Peikert2016], Section 4.2.
-/

public section

namespace Cslib.Crypto.PrimeLWE

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Encoding
open Cslib.Probability Cslib.Crypto Turing.MultiTapeTM Filter
open scoped _root_.Matrix NNReal

/-! ### Encoding length bounds and modulus bit-size -/

/-- Upper bound on the bit length of `PrimeLWE.encZMod q a`. -/
@[expose] def encZModMaxLen (q : ℕ) : ℕ :=
  q.size + 1

/-- Upper bound on the bit length of `PrimeLWE.encZModVec n q v`. -/
@[expose] def encZModVecMaxLen (n q : ℕ) : ℕ :=
  n * (2 * encZModMaxLen q + 1)

/-- Upper bound on the bit length of `PrimeLWE.encMatrix rows cols q M`. -/
@[expose] def encMatrixMaxLen (rows cols q : ℕ) : ℕ :=
  rows * (2 * encZModVecMaxLen cols q + 1)

/-- Every residue `a : ZMod q` (for `q ≠ 0`) encodes in at most `encZModMaxLen q` bits. -/
theorem length_encZMod_le {q : ℕ} [NeZero q] (a : ZMod q) :
    (encZMod q a).length ≤ encZModMaxLen q := by
  simp only [encZMod, encZModMaxLen, Function.Embedding.coeFn_mk, length_encIntBin,
    ZMod.cast_eq_val, Int.natAbs_natCast]
  exact Nat.add_le_add_right (Nat.size_le_size (ZMod.val_lt a).le) 1

/-- Every vector `v : Fin k → ZMod q` (for `q ≠ 0`) encodes in at most `encZModVecMaxLen k q`
bits. -/
theorem length_encZModVec_le {k q : ℕ} [NeZero q] (v : Fin k → ZMod q) :
    (encZModVec k q v).length ≤ encZModVecMaxLen k q := by
  simp only [encZModVec, encZModVecMaxLen, Function.Embedding.coeFn_mk]
  exact length_encList_le_mul (encZMod q) (by simp) fun a _ => length_encZMod_le a

/-- Every matrix `M : Matrix (Fin rows) (Fin cols) (ZMod q)` encodes in at most
`encMatrixMaxLen rows cols q` bits. -/
theorem length_encMatrix_le {rows cols q : ℕ} [NeZero q]
    (M : Matrix (Fin rows) (Fin cols) (ZMod q)) :
    (encMatrix rows cols q M).length ≤ encMatrixMaxLen rows cols q := by
  simp only [encMatrix, encMatrixMaxLen, encZModVecMaxLen, Function.Embedding.coeFn_mk]
  refine length_encList_le_mul (encList (encZMod q)) (by simp) fun row hrow => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
  exact length_encList_le_mul (encZMod q) (by simp) fun a _ => length_encZMod_le a

/-- Polynomial growth of `encMatrixMaxLen` from polynomial dimensions and modulus bit-size. -/
theorem polynomiallyBounded_encMatrixMaxLen {rows cols q : ℕ → ℕ}
    (hrows : PolynomiallyBounded rows) (hcols : PolynomiallyBounded cols)
    (hqsize : PolynomiallyBounded fun κ => (q κ).size) :
    PolynomiallyBounded fun κ => encMatrixMaxLen (rows κ) (cols κ) (q κ) := by
  unfold encMatrixMaxLen encZModVecMaxLen encZModMaxLen
  fun_prop

/-- Under a modulus-to-noise ratio `q κ ≤ B κ * 2 ^ ((k κ) ^ ε)` for any fixed `ε : ℝ` and
polynomially bounded `k, B`, the binary bit length `(q κ).size` is polynomially bounded. -/
theorem polynomiallyBounded_size_of_subExpRatio {q k B : ℕ → ℕ} {ε : ℝ}
    (hk : PolynomiallyBounded k) (hB : PolynomiallyBounded B)
    (hratio : ∀ᶠ κ in atTop, (q κ : ℝ) ≤ (B κ : ℝ) * (2 : ℝ) ^ ((k κ : ℝ) ^ ε)) :
    PolynomiallyBounded fun κ => (q κ).size := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp hratio
  let N : ℕ := Nat.ceil ε
  have hbound : ∀ κ, K ≤ κ → (q κ).size ≤ B κ + (k κ ^ N + 1) := by
    intro κ hκ
    have h2pow : (2 : ℝ) ^ ((k κ : ℝ) ^ ε) ≤ ((2 ^ (k κ ^ N + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rcases Nat.eq_zero_or_pos (k κ) with h0 | hpos
      · by_cases hε0 : ε = 0
        · rw [h0, hε0, Nat.cast_zero, Real.rpow_zero]
          have h1 : (1 : ℕ) ≤ 0 ^ N + 1 := Nat.le_add_left 1 _
          exact_mod_cast h1
        · rw [h0, Nat.cast_zero, Real.zero_rpow hε0]
          positivity
      · have h1 : (1 : ℝ) ≤ (k κ : ℝ) := by exact_mod_cast hpos
        have hle : (k κ : ℝ) ^ ε ≤ (k κ : ℝ) ^ N := by
          simpa only [Real.rpow_natCast] using
            Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil ε)
        push_cast
        linarith
    have hqle : q κ ≤ B κ * 2 ^ (k κ ^ N + 1) := by
      have hmul : (q κ : ℝ) ≤ ((B κ * 2 ^ (k κ ^ N + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        exact (hK κ hκ).trans (mul_le_mul_of_nonneg_left h2pow (Nat.cast_nonneg _))
      exact_mod_cast hmul
    have hlt : q κ < 2 ^ (B κ + (k κ ^ N + 1)) := by
      rw [pow_add]
      exact lt_of_le_of_lt hqle
        (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.pow_pos (by omega)))
    exact Nat.size_le.mpr hlt
  let C : ℕ := (Finset.range K).sup fun κ => (q κ).size
  have hall : ∀ κ, (q κ).size ≤ C + (B κ + (k κ ^ N + 1)) := fun κ => by
    by_cases hlt : κ < K
    · exact (Finset.le_sup (f := fun j => (q j).size) (Finset.mem_range.mpr hlt)).trans
        (Nat.le_add_right _ _)
    · exact (hbound κ (Nat.le_of_not_lt hlt)).trans (Nat.le_add_left _ _)
  have hpoly : PolynomiallyBounded (fun κ => C + (B κ + (k κ ^ N + 1))) := by fun_prop
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hpoly
  exact polynomiallyBounded_iff_le.mpr ⟨c, d, fun κ => (hall κ).trans (hcd κ)⟩

/-! ### Sub-exponential prime-modulus Decision LWE assumption -/

/-- Sub-exponential prime-modulus decision LWE (`SubExpPrimeDecisionLWE`), novel to this library:
over prime modulus `q κ` (`Fact (Nat.Prime (q κ))`) with polynomially bounded secret dimension
`k κ`, PPT-samplable bounded-support noise `noise : BoundedPrimeNoise q`, and sub-exponential
modulus-to-noise ratio `q κ ≤ noise.bound κ * 2 ^ ((k κ) ^ ε)` (`0 < ε < 1`), there exists a
uniform reciprocal hardness exponent `d > 0` such that for every polynomially bounded sample
schedule `m`, `PrimeLWE.realEnsemble k m q noise.law` and `PrimeLWE.uniformEnsemble k m q` are
`SubExpCircuitIndistinguishableWithExp d w` at some polynomially bounded width `w`.

[Regev2009] Section 2 (`A_{s,χ}` and `LWE_{p,χ}`, p. 15) and Section 4 (decision variant,
Lemma 4.1, p. 30, May 2, 2009 author PDF) is the closest source. This assumption strictly
strengthens uniform polynomial-time `PrimeDecisionLWE` by admitting non-uniform De Morgan circuit
distinguishers of sub-exponential size `2 ^ m` with advantage at most `(2 ^ m)⁻¹` for `m ^ d ≤ κ`
(matching `PRG.IsSubexponentiallySecure` [RazborovRudich1997]) and using a sub-exponential
modulus-to-noise ratio `2 ^ ((k κ) ^ ε)` rather than Regev's polynomial modulus `p ≤ poly(n)`.
It implies `NonuniformlyIndistinguishable` (`SubExpPrimeDecisionLWE.nonuniformlyIndistinguishable`)
and `PrimeDecisionLWE` (`SubExpPrimeDecisionLWE.toPrimeDecisionLWE`); no converse is claimed.
Plausible under standard sub-exponential LWE hardness conjectures for nondegenerate growing
prime-modulus discrete Gaussian noise regimes (where known lattice-reduction attacks run in time
`2 ^ Ω(k ^ (1 - ε))` and no non-uniform speedup is known); fails for zero noise or constant
parameters. -/
@[expose] def SubExpPrimeDecisionLWE (q k : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : BoundedPrimeNoise q) (ε : ℝ) : Prop :=
  0 < ε ∧ ε < 1 ∧
  PolynomiallyBounded k ∧
  (∀ᶠ κ in atTop, (q κ : ℝ) ≤ (noise.bound κ : ℝ) * (2 : ℝ) ^ ((k κ : ℝ) ^ ε)) ∧
  ∃ d : ℕ, 0 < d ∧
    ∀ m : ℕ → ℕ, PolynomiallyBounded m →
      ∃ w : ℕ → ℕ, PolynomiallyBounded w ∧
        SubExpCircuitIndistinguishableWithExp d w
          (realEnsemble k m q noise.law)
          (uniformEnsemble k m q)

/-- `SubExpPrimeDecisionLWE` implies nonuniform computational indistinguishability for every
polynomially bounded sample schedule `m`. -/
theorem SubExpPrimeDecisionLWE.nonuniformlyIndistinguishable
    {q k : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))] {noise : BoundedPrimeNoise q} {ε : ℝ}
    (h : SubExpPrimeDecisionLWE q k noise ε) {m : ℕ → ℕ} (hm : PolynomiallyBounded m) :
    NonuniformlyIndistinguishable (realEnsemble k m q noise.law) (uniformEnsemble k m q) := by
  obtain ⟨_, _, _, _, _, _, hsec⟩ := h
  obtain ⟨w, hw, hind⟩ := hsec m hm
  exact hind.nonuniformlyIndistinguishable hw

/-- `SubExpPrimeDecisionLWE` implies standard uniform strict-PPT `PrimeDecisionLWE` for every
polynomially bounded sample schedule `m`. -/
theorem SubExpPrimeDecisionLWE.toPrimeDecisionLWE
    {q k : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))] {noise : BoundedPrimeNoise q} {ε : ℝ}
    (h : SubExpPrimeDecisionLWE q k noise ε) {m : ℕ → ℕ} (hm : PolynomiallyBounded m) :
    PrimeDecisionLWE k m q noise.law :=
  (h.nonuniformlyIndistinguishable hm).computationallyIndistinguishable

/-! ### Multi-column matrix-secret prime-modulus LWE hybrid -/

/-- The `m × (r + k)` matrix `[A * S + E | A]` for an `r`-column secret matrix `S`. -/
@[expose] def publicMatrixMultiSecret {k m r q : ℕ}
    (A : Matrix (Fin m) (Fin k) (ZMod q))
    (S : Matrix (Fin k) (Fin r) (ZMod q))
    (E : Matrix (Fin m) (Fin r) (ZMod q)) :
    Matrix (Fin m) (Fin (r + k)) (ZMod q) :=
  fun i => Fin.append ((A * S + E) i) (A i)

/-- Draw `[A * S + E | A]` with uniform `A`, uniform `k × r` secret matrix `S`, and independent
entries of `E` from `noise`. -/
@[expose] noncomputable def publicMatrixMultiSecretLaw (k m r q : ℕ) [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) : PMF (Matrix (Fin m) (Fin (r + k)) (ZMod q)) := do
  let A ← PMF.uniformOfFintype (Matrix (Fin m) (Fin k) (ZMod q))
  let S ← PMF.uniformOfFintype (Matrix (Fin k) (Fin r) (ZMod q))
  let E ← PMF.pi fun _ : Fin m => PMF.pi fun _ : Fin r => noise
  return publicMatrixMultiSecret A S (Matrix.of E)

/-- Encoded `r`-column matrix-secret real prime-modulus LWE ensemble. -/
@[expose] noncomputable def matrixRealEnsemble (k m r q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ))) (κ : ℕ) : PMF (List Bool) :=
  (publicMatrixMultiSecretLaw (k κ) (m κ) (r κ) (q κ) (noise κ)).map
    (encMatrix (m κ) (r κ + k κ) (q κ))

/-- Encoded uniform comparison ensemble for `r`-column matrix-secret prime-modulus LWE. -/
@[expose] noncomputable def matrixUniformEnsemble (k m r q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (κ : ℕ) : PMF (List Bool) :=
  (PMF.uniformOfFintype (Matrix (Fin (m κ)) (Fin (r κ + k κ)) (ZMod (q κ)))).map
    (encMatrix (m κ) (r κ + k κ) (q κ))

private theorem encMatrix_cast_cols {m cols₁ cols₂ q : ℕ} (h : cols₁ = cols₂)
    (M : Matrix (Fin m) (Fin cols₁) (ZMod q)) :
    encMatrix m cols₂ q (Matrix.of fun i j => M i (Fin.cast h.symm j)) =
      encMatrix m cols₁ q M := by
  subst h
  rfl

/-- At `r = 1`, `matrixRealEnsemble` coincides identically with `realEnsemble`. -/
theorem matrixRealEnsemble_one (k m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ))) (κ : ℕ) :
    matrixRealEnsemble k m (fun _ => 1) q noise κ = realEnsemble k m q noise κ := by
  dsimp only [matrixRealEnsemble, realEnsemble, publicMatrixMultiSecretLaw, LWE.publicMatrixLaw]
  let eS : (Fin (k κ) → ZMod (q κ)) ≃ Matrix (Fin (k κ)) (Fin 1) (ZMod (q κ)) :=
    { toFun := fun s => Matrix.of fun i _ => s i
      invFun := fun S i => S i 0
      left_inv := fun _ => rfl
      right_inv := fun S => by
        ext i j
        rw [Subsingleton.elim j 0]
        rfl }
  have hE : (PMF.pi fun _ : Fin (m κ) => PMF.pi fun _ : Fin 1 => noise κ) =
      (PMF.pi fun _ : Fin (m κ) => noise κ).map (fun e i (_ : Fin 1) => e i) := by
    let e1 : ZMod (q κ) ≃ (Fin 1 → ZMod (q κ)) :=
      { toFun := fun x _ => x, invFun := fun f => f 0, left_inv := fun _ => rfl,
        right_inv := fun f => funext fun i => by rw [Subsingleton.elim i 0] }
    have h1 : (PMF.pi fun _ : Fin 1 => noise κ) = (noise κ).map (fun x (_ : Fin 1) => x) := by
      ext f
      simpa [PMF.pi_apply, e1] using (Cslib.Probability.PMF.map_equiv_apply (noise κ) e1 f).symm
    simp_rw [h1]
    exact Cslib.Probability.PMF.pi_map (fun _ : Fin (m κ) => noise κ)
      (fun _ (x : ZMod (q κ)) (_ : Fin 1) => x)
  rw [hE]
  pmf_swap with A
  relabel_uniform ← eS with s
  congr 1 with e : 1
  congr 1
  have hmat :
      publicMatrixMultiSecret A (eS s) (Matrix.of fun i _ => e i) =
        Matrix.of fun i j => LWE.publicMatrix A s e i (Fin.cast (Nat.add_comm 1 (k κ)) j) := by
    ext i j
    rw [Matrix.of_apply]
    refine Fin.addCases (fun c => ?_) (fun c => ?_) j
    · obtain rfl : c = 0 := Subsingleton.elim c 0
      have h0 : Fin.cast (Nat.add_comm 1 (k κ)) (Fin.castAdd (k κ) (0 : Fin 1)) = 0 :=
        Fin.ext rfl
      rw [publicMatrixMultiSecret, Fin.append_left, h0]
      simp only [LWE.publicMatrix, Fin.cons_zero, Matrix.add_apply, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, Matrix.of_apply, eS]
      rfl
    · have hcast : Fin.cast (Nat.add_comm 1 (k κ)) (Fin.natAdd 1 c) = c.succ := by
        ext
        simp
      rw [publicMatrixMultiSecret, Fin.append_right, hcast]
      simp [LWE.publicMatrix]
  rw [hmat, encMatrix_cast_cols (Nat.add_comm (k κ) 1)]

/-- At `r = 1`, `matrixUniformEnsemble` coincides identically with `uniformEnsemble`. -/
theorem matrixUniformEnsemble_one (k m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))] (κ : ℕ) :
    matrixUniformEnsemble k m (fun _ => 1) q κ = uniformEnsemble k m q κ := by
  dsimp only [matrixUniformEnsemble, uniformEnsemble]
  let e : Matrix (Fin (m κ)) (Fin (k κ + 1)) (ZMod (q κ)) ≃
      Matrix (Fin (m κ)) (Fin (1 + k κ)) (ZMod (q κ)) :=
    { toFun := fun M => Matrix.of fun i j => M i (Fin.cast (Nat.add_comm 1 (k κ)) j)
      invFun := fun M => Matrix.of fun i j => M i (Fin.cast (Nat.add_comm (k κ) 1) j)
      left_inv := fun M => by ext i j; simp
      right_inv := fun M => by ext i j; simp }
  relabel_uniform ← e with M
  exact encMatrix_cast_cols (Nat.add_comm (k κ) 1) M

private def colTransposeEquiv {a r : ℕ} {α : Type*} :
    (Fin r → Fin a → α) ≃ Matrix (Fin a) (Fin r) α where
  toFun M i c := M c i
  invFun M c i := M i c
  left_inv _ := rfl
  right_inv _ := rfl

private theorem pi_colTranspose_eq {m r q : ℕ} [NeZero q] (noise : PMF (ZMod q)) :
    (PMF.pi fun _ : Fin r => PMF.pi fun _ : Fin m => noise).map colTransposeEquiv =
      (PMF.pi fun _ : Fin m => PMF.pi fun _ : Fin r => noise).map Matrix.of := by
  ext M
  have hof : (PMF.pi fun _ : Fin m => PMF.pi fun _ : Fin r => noise).map Matrix.of M =
      ∏ i : Fin m, ∏ c : Fin r, noise (M i c) := by
    simpa [PMF.pi_apply] using
      Cslib.Probability.PMF.map_equiv_apply (PMF.pi fun _ : Fin m => PMF.pi fun _ : Fin r => noise)
        (Matrix.of : (Fin m → Fin r → ZMod q) ≃ Matrix (Fin m) (Fin r) (ZMod q)) M
  rw [Cslib.Probability.PMF.map_equiv_apply, hof, PMF.pi_apply]
  simp only [colTransposeEquiv, PMF.pi_apply]
  exact Finset.prod_comm

private def mergeCols {k m r q : ℕ} (j : ℕ)
    (A : Matrix (Fin m) (Fin k) (ZMod q))
    (U : Fin r → Fin m → ZMod q)
    (S : Fin r → Fin k → ZMod q)
    (E : Fin r → Fin m → ZMod q) :
    Matrix (Fin m) (Fin (r + k)) (ZMod q) :=
  fun i => Fin.append (fun c : Fin r => if c.val < j then U c i else (A *ᵥ S c + E c) i) (A i)

private theorem mergeCols_zero {k m r q : ℕ}
    (A : Matrix (Fin m) (Fin k) (ZMod q))
    (U : Fin r → Fin m → ZMod q) (S : Fin r → Fin k → ZMod q) (E : Fin r → Fin m → ZMod q) :
    mergeCols 0 A U S E =
      publicMatrixMultiSecret A (colTransposeEquiv S) (colTransposeEquiv E) := by
  ext i col
  refine Fin.addCases (fun c => ?_) (fun t => by simp [mergeCols, publicMatrixMultiSecret]) col
  simp only [mergeCols, publicMatrixMultiSecret, Fin.append_left, Matrix.mulVec, Matrix.mul_apply,
    dotProduct, Pi.add_apply, Matrix.add_apply, Nat.not_lt_zero, ↓reduceIte]
  rfl

private theorem mergeCols_end {k m r q : ℕ}
    (A : Matrix (Fin m) (Fin k) (ZMod q))
    (U : Fin r → Fin m → ZMod q) (S : Fin r → Fin k → ZMod q) (E : Fin r → Fin m → ZMod q) :
    mergeCols r A U S E = fun i => Fin.append (fun c => U c i) (A i) := by
  ext i col
  refine Fin.addCases (fun c => by simp [mergeCols]) (fun t => by simp [mergeCols]) col

private theorem mergeCols_update_real {k m r q j : ℕ} (hj : j < r)
    (A : Matrix (Fin m) (Fin k) (ZMod q)) (U : Fin r → Fin m → ZMod q)
    (S : Fin r → Fin k → ZMod q) (E : Fin r → Fin m → ZMod q)
    (s : Fin k → ZMod q) (e : Fin m → ZMod q) :
    mergeCols j A U (Function.update S ⟨j, hj⟩ s) (Function.update E ⟨j, hj⟩ e) =
      fun i => Fin.append (fun c : Fin r =>
        if c.val < j then U c i else if c.val = j then (A *ᵥ s + e) i
        else (A *ᵥ S c + E c) i) (A i) := by
  ext i col
  refine Fin.addCases (fun c => ?_) (fun t => by simp [mergeCols]) col
  simp only [mergeCols, Fin.append_left]
  by_cases hlt : c.val < j
  · simp [hlt]
  · by_cases heq : c.val = j
    · have hcj : c = ⟨j, hj⟩ := Fin.ext heq
      subst hcj; simp
    · have hcj : c ≠ ⟨j, hj⟩ := fun h => heq (congrArg Fin.val h)
      simp [hlt, heq, hcj]

private theorem mergeCols_update_unif {k m r q j : ℕ} (hj : j < r)
    (A : Matrix (Fin m) (Fin k) (ZMod q)) (U : Fin r → Fin m → ZMod q)
    (S : Fin r → Fin k → ZMod q) (E : Fin r → Fin m → ZMod q)
    (b : Fin m → ZMod q) :
    mergeCols (j + 1) A (Function.update U ⟨j, hj⟩ b) S E =
      fun i => Fin.append (fun c : Fin r =>
        if c.val < j then U c i else if c.val = j then b i else (A *ᵥ S c + E c) i) (A i) := by
  ext i col
  refine Fin.addCases (fun c => ?_) (fun t => by simp [mergeCols]) col
  simp only [mergeCols, Fin.append_left]
  by_cases hlt : c.val < j
  · have hne : c ≠ ⟨j, hj⟩ := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
    simp [hlt, Nat.lt_succ_of_lt hlt, hne]
  · by_cases heq : c.val = j
    · have hcj : c = ⟨j, hj⟩ := Fin.ext heq
      subst hcj; simp
    · have hge : ¬ c.val < j + 1 := by omega
      simp [hlt, heq, hge]

private noncomputable def hybridMatrixLaw (k m r q : ℕ) [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (j : ℕ) : PMF (Matrix (Fin m) (Fin (r + k)) (ZMod q)) := do
  let A ← PMF.uniformOfFintype (Matrix (Fin m) (Fin k) (ZMod q))
  let U ← PMF.uniformOfFintype (Fin r → Fin m → ZMod q)
  let S ← PMF.uniformOfFintype (Fin r → Fin k → ZMod q)
  let E ← PMF.pi fun _ : Fin r => PMF.pi fun _ : Fin m => noise
  return mergeCols j A U S E

private theorem hybridMatrixLaw_zero (k m r q : ℕ) [Fact (Nat.Prime q)] (noise : PMF (ZMod q)) :
    hybridMatrixLaw k m r q noise 0 = publicMatrixMultiSecretLaw k m r q noise := by
  simp only [hybridMatrixLaw, publicMatrixMultiSecretLaw, mergeCols_zero,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_const]
  congr 1 with A : 1
  relabel_uniform ← colTransposeEquiv.symm with S
  simpa [PMF.bind_map, Function.comp_def, Equiv.apply_symm_apply] using
    congrArg (·.bind fun E => PMF.pure (publicMatrixMultiSecret A S E))
      (pi_colTranspose_eq (m := m) (r := r) noise)

private theorem hybridMatrixLaw_end (k m r q : ℕ) [Fact (Nat.Prime q)] (noise : PMF (ZMod q)) :
    hybridMatrixLaw k m r q noise r =
      PMF.uniformOfFintype (Matrix (Fin m) (Fin (r + k)) (ZMod q)) := by
  simp only [hybridMatrixLaw, mergeCols_end, PMF.monad_bind_eq_bind, PMF.bind_const]
  let E : Matrix (Fin m) (Fin k) (ZMod q) × (Fin r → Fin m → ZMod q) ≃
      Matrix (Fin m) (Fin (r + k)) (ZMod q) :=
    { toFun := fun p i => Fin.append (fun c => p.2 c i) (p.1 i)
      invFun := fun M => (fun i t => M i (Fin.natAdd r t), fun c i => M i (Fin.castAdd k c))
      left_inv := fun ⟨_, _⟩ => Prod.ext (Matrix.ext fun _ _ => by simp)
        (funext fun _ => funext fun _ => by simp)
      right_inv := fun M => Matrix.ext fun i col =>
        Fin.addCases (fun _ => by simp) (fun _ => by simp) col }
  relabel_uniform E

private structure MultiSecretAux where
  k : ℕ
  m : ℕ
  r : ℕ
  j : ℕ
  q : ℕ
  uRows : List (List ℕ)
  sCols : List (List ℕ)
  eRows : List (List ℕ)

private enc_structure encMultiSecretAux : MultiSecretAux where
  k : encUnary,
  m : encUnary,
  r : encUnary,
  j : encUnary,
  q : encNat,
  uRows : (encList (encList encNat)),
  sCols : (encList (encList encNat)),
  eRows : (encList (encList encNat))

private def assembleMultiSecretRows (aux : MultiSecretAux) (rows : List (List ℕ)) :
    List (List ℕ) :=
  (List.range aux.m).map fun i =>
    let row := rows.getD i []
    let bRow := (List.range aux.r).map fun c =>
      if decide (c < aux.j) then (aux.uRows.getD i []).getD c 0 % aux.q
      else if decide (aux.j < c) then
        let dot := ((List.range aux.k).map fun t =>
          row.getD (t + 1) 0 * (aux.sCols.getD c []).getD t 0).sum
        (dot + (aux.eRows.getD i []).getD c 0) % aux.q
      else row.getD 0 0 % aux.q
    let aRow := (List.range aux.k).map fun t => row.getD (t + 1) 0 % aux.q
    bRow ++ aRow

private def assembleMultiSecretWord (p : MultiSecretAux × List Bool) : List Bool :=
  encodeNatRows (assembleMultiSecretRows p.1 (decodeZModRows p.1.q p.2))

private theorem computableInPolyTime_assembleMultiSecretWord :
    ComputableInPolyTime assembleMultiSecretWord
      (encProd encMultiSecretAux encBits) encBits := by
  open ComputableInPolyTime in
  unfold assembleMultiSecretWord assembleMultiSecretRows
  have haux := fst encMultiSecretAux encBits
  have hk := encMultiSecretAux_k_polyTime haux
  have hm := encMultiSecretAux_m_polyTime haux
  have hr := encMultiSecretAux_r_polyTime haux
  have hj := encMultiSecretAux_j_polyTime haux
  have hq := encMultiSecretAux_q_polyTime haux
  have hrows := computableInPolyTime_decodeZModRows hq (snd encMultiSecretAux encBits)
  refine computableInPolyTime_encodeNatRows (mapWithInput (unary_range' hm) ?_)
  have hI1 := fst (encProd encMultiSecretAux encBits) encUnary
  have hi := snd (encProd encMultiSecretAux encBits) encUnary
  have hrow := listGetDWithInput (hrows.comp' hI1) hi []
  refine (listAppend encNat).comp
    ((mapWithInput (unary_range' (hr.comp' hI1)) ?_).prod
      (mapWithInput (unary_range' (hk.comp' hI1)) ?_))
  · have hC1 := fst (encProd (encProd encMultiSecretAux encBits) encUnary) encUnary
    have hc := snd (encProd (encProd encMultiSecretAux encBits) encUnary) encUnary
    have hauxC := (haux.comp' hI1).comp' hC1
    have hrowC := hrow.comp' hC1
    have hqC := encMultiSecretAux_q_polyTime hauxC
    have hjC := encMultiSecretAux_j_polyTime hauxC
    have hT1 := fst (encProd (encProd (encProd encMultiSecretAux encBits) encUnary) encUnary)
      encUnary
    have ht := snd (encProd (encProd (encProd encMultiSecretAux encBits) encUnary) encUnary)
      encUnary
    have hterm : ComputableInPolyTime
        (fun p : (((MultiSecretAux × List Bool) × ℕ) × ℕ) × ℕ =>
          ((decodeZModRows p.1.1.1.1.q p.1.1.1.2).getD p.1.1.2 []).getD (p.2 + 1) 0 *
            (p.1.1.1.1.sCols.getD p.1.2 []).getD p.2 0)
        (encProd (encProd (encProd (encProd encMultiSecretAux encBits) encUnary) encUnary) encUnary)
        encNat :=
      binary_mul'
        (listGetDWithInput (hrowC.comp' hT1) (unary_add' ht (const 1)) 0)
        (listGetDWithInput
          (listGetDWithInput (encMultiSecretAux_sCols_polyTime (hauxC.comp' hT1)) (hc.comp' hT1) [])
          ht 0)
    have hdot := binary_sum.comp'
      (mapWithInput
        (f := fun a t =>
          ((decodeZModRows a.1.1.1.q a.1.1.2).getD a.1.2 []).getD (t + 1) 0 *
            (a.1.1.1.sCols.getD a.2 []).getD t 0)
        (unary_range' (encMultiSecretAux_k_polyTime hauxC)) hterm)
    exact (unary_lt' hc hjC).ite
      (binary_mod' (listGetDWithInput
        (listGetDWithInput (encMultiSecretAux_uRows_polyTime hauxC) (hi.comp' hC1) []) hc 0) hqC)
      ((unary_lt' hjC hc).ite
        (binary_mod' (binary_add' hdot (listGetDWithInput
          (listGetDWithInput (encMultiSecretAux_eRows_polyTime hauxC) (hi.comp' hC1) []) hc 0)) hqC)
        (binary_mod' (listGetDWithInput hrowC (const 0) 0) hqC))
  · have hT1 := fst (encProd (encProd encMultiSecretAux encBits) encUnary) encUnary
    have ht := snd (encProd (encProd encMultiSecretAux encBits) encUnary) encUnary
    exact binary_mod' (listGetDWithInput (hrow.comp' hT1) (unary_add' ht (const 1)) 0)
      ((hq.comp' hI1).comp' hT1)

private noncomputable def auxHybridLaw (k m r q : ℕ) [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (j : ℕ) : PMF MultiSecretAux := do
  let U ← PMF.uniformOfFintype (Fin r → Fin m → ZMod q)
  let S ← PMF.uniformOfFintype (Fin r → Fin k → ZMod q)
  let E ← PMF.pi fun _ : Fin r => PMF.pi fun _ : Fin m => noise
  return
    { k, m, r, j, q
      uRows := List.ofFn fun i => List.ofFn fun c => (U c i).val
      sCols := List.ofFn fun c => List.ofFn fun t => (S c t).val
      eRows := List.ofFn fun i => List.ofFn fun c => (E c i).val }

private theorem assembleMultiSecretWord_eq_encMatrix {k m r j q : ℕ} [Fact (Nat.Prime q)]
    (U : Fin r → Fin m → ZMod q) (S : Fin r → Fin k → ZMod q) (E : Fin r → Fin m → ZMod q)
    (A : Matrix (Fin m) (Fin k) (ZMod q)) (b : Fin m → ZMod q) :
    assembleMultiSecretWord
        ({ k, m, r, j, q
           uRows := List.ofFn fun i => List.ofFn fun c => (U c i).val
           sCols := List.ofFn fun c => List.ofFn fun t => (S c t).val
           eRows := List.ofFn fun i => List.ofFn fun c => (E c i).val },
         encMatrix m (k + 1) q (LWE.augmentedMatrix A b)) =
      encMatrix m (r + k) q (fun i => Fin.append (fun c : Fin r =>
        if c.val < j then U c i else if c.val = j then b i else (A *ᵥ S c + E c) i) (A i)) := by
  have hqp : 0 < q := (Fact.out : Nat.Prime q).pos
  unfold assembleMultiSecretWord
  rw [decodeZModRows_encMatrix]
  refine encodeNatRows_eq_encMatrix _ _ (by simp [assembleMultiSecretRows]) (fun row hrow => ?_) ?_
  · dsimp only [assembleMultiSecretRows] at hrow
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrow
    refine ⟨by simp, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      split_ifs <;> exact Nat.mod_lt _ hqp
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      exact Nat.mod_lt _ hqp
  · intro i col
    simp only [assembleMultiSecretRows, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
    refine Fin.addCases (fun c => ?_) (fun t => ?_) col
    · rw [Fin.append_left, List.getElem?_append_left (by simp [c.isLt])]
      simp only [Fin.val_castAdd, List.getElem?_map, List.getElem?_range c.isLt, Option.map_some,
        Option.getD_some]
      by_cases hlt : c.val < j
      · simp [hlt, i.isLt, c.isLt]
      · by_cases heq : c.val = j
        · simp [heq, i.isLt, LWE.augmentedMatrix]
        · have hgt : j < c.val := by omega
          have hsum :
              ((∑ t : Fin k,
                (LWE.augmentedMatrix A b i ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩).val *
                  (S c t).val : ℕ) : ZMod q) = (A *ᵥ S c) i := by
            rw [Matrix.mulVec, dotProduct, Nat.cast_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            simp only [Nat.cast_mul, ZMod.natCast_zmod_val, LWE.augmentedMatrix]
            change Fin.cons (α := fun _ => ZMod q) (b i) (A i) t.succ * S c t = A i t * S c t
            rw [Fin.cons_succ]
          simpa [hlt, heq, hgt, i.isLt, c.isLt, List.sum_map_range] using
            congrArg (· + E c i) hsum
    · rw [Fin.append_right, List.getElem?_append_right (by simp), List.length_map,
        List.length_range, Fin.val_natAdd, Nat.add_sub_cancel_left]
      simp [t.isLt, i.isLt, LWE.augmentedMatrix]

private theorem hybridMatrixLaw_step_real {k m r q : ℕ} [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) {j : ℕ} (hj : j < r) :
    (hybridMatrixLaw k m r q noise j).map (encMatrix m (r + k) q) =
      (auxHybridLaw k m r q noise j).bind fun a =>
        ((LWE.publicMatrixLaw k m noise).map (encMatrix m (k + 1) q)).map fun bs =>
          assembleMultiSecretWord (a, bs) := by
  have hpub (A : Matrix (Fin m) (Fin k) (ZMod q)) (s : Fin k → ZMod q) (e : Fin m → ZMod q) :
      LWE.publicMatrix A s e = LWE.augmentedMatrix A (A *ᵥ s + e) := rfl
  simp only [hybridMatrixLaw, auxHybridLaw, LWE.publicMatrixLaw, hpub, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
    assembleMultiSecretWord_eq_encMatrix]
  conv_lhs =>
    enter [2, A, 2, U]
    rw [← PMF.uniformOfFintype_update (ι := Fin r) (γ := Fin k → ZMod q) ⟨j, hj⟩]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    enter [2, s, 2, S]
    rw [← PMF.pi_bind_update (fun _ : Fin r => PMF.pi fun _ : Fin m => noise) ⟨j, hj⟩]
    simp only [PMF.pi_update_pure, PMF.bind_bind, PMF.bind_map, Function.comp_def,
      mergeCols_update_real hj]
  pmf_swap

private theorem hybridMatrixLaw_step_unif {k m r q : ℕ} [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) {j : ℕ} (hj : j < r) :
    (hybridMatrixLaw k m r q noise (j + 1)).map (encMatrix m (r + k) q) =
      (auxHybridLaw k m r q noise j).bind fun a =>
        ((PMF.uniformOfFintype (Matrix (Fin m) (Fin (k + 1)) (ZMod q))).map
          (encMatrix m (k + 1) q)).map fun bs => assembleMultiSecretWord (a, bs) := by
  rw [← LWE.uniformOfFintype_augmentedMatrix]
  simp only [hybridMatrixLaw, auxHybridLaw, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, assembleMultiSecretWord_eq_encMatrix]
  conv_lhs =>
    enter [2, A]
    rw [← PMF.uniformOfFintype_update (ι := Fin r) (γ := Fin m → ZMod q) ⟨j, hj⟩]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, mergeCols_update_unif hj]
  pmf_swap

private def auxMultiSecretMaxLen (k m r q : ℕ) : ℕ :=
  2 * k + 1 + (2 * m + 1 + (2 * r + 1 + (2 * r + 1 + (2 * q.size + 1 +
    (2 * (m * (2 * (r * (2 * q.size + 1)) + 1)) + 1 +
      (2 * (r * (2 * (k * (2 * q.size + 1)) + 1)) + 1 +
        m * (2 * (r * (2 * q.size + 1)) + 1)))))))

private theorem length_encList_matVal_le {a b q : ℕ} [Fact (Nat.Prime q)]
    (f : Fin a → Fin b → ZMod q) :
    (encList (encList encNat) (List.ofFn fun i : Fin a =>
      List.ofFn fun c : Fin b => (f i c).val)).length ≤
      a * (2 * (b * (2 * q.size + 1)) + 1) := by
  refine length_encList_le_mul (encList encNat) (by simp) fun row hrow => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
  refine length_encList_le_mul encNat (by simp) fun v hv => ?_
  obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hv
  rw [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le_size (ZMod.val_lt (f i c)).le

private theorem length_encMultiSecretAux_le {k m r q j : ℕ} [Fact (Nat.Prime q)]
    {noise : PMF (ZMod q)} (hj : j < r) {a : MultiSecretAux}
    (ha : a ∈ (auxHybridLaw k m r q noise j).support) :
    (encMultiSecretAux a).length ≤ auxMultiSecretMaxLen k m r q := by
  simp only [auxHybridLaw, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ha
  obtain ⟨U, _, S, _, E, _, rfl⟩ := ha
  have hU := length_encList_matVal_le (fun i c => U c i)
  have hS := length_encList_matVal_le S
  have hE := length_encList_matVal_le (fun i c => E c i)
  rw [encMultiSecretAux_apply]
  simp only [encMultiSecretAuxFields, auxMultiSecretMaxLen, Turing.MultiTapeTM.encProd_apply,
    List.length_append, length_delimit, encUnary_apply, List.length_replicate,
    Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len]
  omega

private theorem length_assembleMultiSecretWord_le {k m r q j : ℕ} [Fact (Nat.Prime q)]
    {noise : PMF (ZMod q)} {a : MultiSecretAux}
    (ha : a ∈ (auxHybridLaw k m r q noise j).support)
    (M : Matrix (Fin m) (Fin (k + 1)) (ZMod q)) :
    (assembleMultiSecretWord (a, encMatrix m (k + 1) q M)).length ≤
      encMatrixMaxLen m (r + k) q := by
  simp only [auxHybridLaw, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ha
  obtain ⟨U, _, S, _, E, _, rfl⟩ := ha
  let A : Matrix (Fin m) (Fin k) (ZMod q) := fun i t => M i t.succ
  let b : Fin m → ZMod q := fun i => M i 0
  have hM : M = LWE.augmentedMatrix A b := (LWE.augmentedMatrixEquiv.apply_symm_apply M).symm
  rw [hM, assembleMultiSecretWord_eq_encMatrix U S E A b]
  exact length_encMatrix_le _

/-- Explicit polynomial upper bound on the input-length argument passed to the multi-secret
reduction circuit polynomial for dimensions `(k, m, r, q)`. -/
@[expose] def multiSecretOverheadArg (k m r q : ℕ) : ℕ :=
  2 * k + 1 + (2 * m + 1 + (2 * r + 1 + (2 * r + 1 + (2 * q.size + 1 +
    (2 * (m * (2 * (r * (2 * q.size + 1)) + 1)) + 1 +
      (2 * (r * (2 * (k * (2 * q.size + 1)) + 1)) + 1 +
        m * (2 * (r * (2 * q.size + 1)) + 1))))))) +
    (2 * encMatrixMaxLen m (k + 1) q + 1) +
    (2 * encMatrixMaxLen m (r + k) q + 1)

/-- **Concrete `r`-column multi-secret batching reduction for prime-modulus LWE/LPN:**
there exists a universal monotone polynomially bounded circuit-size overhead schedule `redPoly`
such that for all parameters `(k, m, r, q)` with `q` prime, any noise law `noise : PMF (ZMod q)`,
and any concrete circuit size `sizeBound` and advantage `ε`, single-secret security at width
`encMatrixMaxLen m (k + 1) q` and size `sizeBound + redPoly (multiSecretOverheadArg k m r q)`
implies `r`-column matrix-secret security at width `encMatrixMaxLen m (r + k) q`, size `sizeBound`,
and advantage `r * ε`. -/
theorem circuitIndistinguishableAt_matrixSecret :
    ∃ redPoly : ℕ → ℕ, PolynomiallyBounded redPoly ∧ Monotone redPoly ∧
      ∀ {k m r q sizeBound : ℕ} [Fact (Nat.Prime q)] {ε : ℝ≥0} (noise : PMF (ZMod q)),
        CircuitIndistinguishableAt (encMatrixMaxLen m (k + 1) q)
          (sizeBound + redPoly (multiSecretOverheadArg k m r q)) ε
          ((LWE.publicMatrixLaw k m noise).map (encMatrix m (k + 1) q))
          ((PMF.uniformOfFintype (Matrix (Fin m) (Fin (k + 1)) (ZMod q))).map
            (encMatrix m (k + 1) q)) →
        CircuitIndistinguishableAt (encMatrixMaxLen m (r + k) q) sizeBound (r * ε)
          ((publicMatrixMultiSecretLaw k m r q noise).map (encMatrix m (r + k) q))
          ((PMF.uniformOfFintype (Matrix (Fin m) (Fin (r + k)) (ZMod q))).map
            (encMatrix m (r + k) q)) := by
  have hframed : ComputableInPolyTime
      (fun p : MultiSecretAux × List Bool =>
        delimit (assembleMultiSecretWord (p.1, undelimit p.2)))
      (encProd encMultiSecretAux encBits) encBits := by
    have := computableInPolyTime_assembleMultiSecretWord
    fun_prop
  obtain ⟨redPoly, hpoly, hmono, hcirc⟩ :=
    exists_multiOutput_circuit_of_computableInPolyTime_aux hframed
  refine ⟨redPoly, hpoly, hmono, fun {k m r q sizeBound} _ {ε} noise hsingle => ?_⟩
  let w₁ := encMatrixMaxLen m (k + 1) q
  let wr := encMatrixMaxLen m (r + k) q
  let H (j : ℕ) : PMF (List Bool) :=
    (hybridMatrixLaw k m r q noise j).map (encMatrix m (r + k) q)
  rw [← congrArg (PMF.map (encMatrix m (r + k) q)) (hybridMatrixLaw_zero k m r q noise),
    ← congrArg (PMF.map (encMatrix m (r + k) q)) (hybridMatrixLaw_end k m r q noise)]
  refine CircuitIndistinguishableAt.hybrid_of_bind_reduction
    (w := wr) (sizeBound := sizeBound) (redSize := redPoly (multiSecretOverheadArg k m r q))
    (ε := ε) H r (fun _ => w₁) (auxHybridLaw k m r q noise)
    (fun _ _ => (LWE.publicMatrixLaw k m noise).map (encMatrix m (k + 1) q))
    (fun _ _ => (PMF.uniformOfFintype _).map (encMatrix m (k + 1) q))
    (fun _ a bs => assembleMultiSecretWord (a, bs))
    (fun bs hbs => by
      obtain ⟨M, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
      exact length_encMatrix_le M)
    (fun j hj => ⟨hybridMatrixLaw_step_real noise hj, hybridMatrixLaw_step_unif noise hj⟩)
    (fun _ _ a ha =>
      ⟨fun bs hbs => by
        obtain ⟨M, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
        exact length_assembleMultiSecretWord_le ha M,
      fun bs hbs => by
        obtain ⟨M, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
        exact length_assembleMultiSecretWord_le ha M⟩)
    (fun j hj a ha => by
      obtain ⟨R, hRsize, hReval⟩ := hcirc a (2 * w₁ + 1) (2 * wr + 1)
      have harg : (encMultiSecretAux a).length + (2 * w₁ + 1) + (2 * wr + 1) ≤
          multiSecretOverheadArg k m r q := by
        have haux := length_encMultiSecretAux_le hj ha
        dsimp only [multiSecretOverheadArg, auxMultiSecretMaxLen, w₁, wr] at haux ⊢
        omega
      refine ⟨R, hRsize.trans (hmono harg), ?_, ?_⟩
      all_goals
        intro bs hbs
        obtain ⟨M, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
        rw [hReval, undelimit_ofFn_toFixedBitString (length_encMatrix_le M)]
        rfl)
    (fun _ _ _ _ => hsingle)

private theorem size_le_width_of_mem_support {k m q : ℕ} [Fact (Nat.Prime q)] {w : ℕ}
    (hm : 1 ≤ m)
    (hsupp : ∀ bs ∈ ((PMF.uniformOfFintype (Matrix (Fin m) (Fin (k + 1)) (ZMod q))).map
      (encMatrix m (k + 1) q)).support, bs.length ≤ w) :
    q.size ≤ w := by
  have hq2 : 2 ≤ q := (Fact.out : Nat.Prime q).two_le
  let M : Matrix (Fin m) (Fin (k + 1)) (ZMod q) := fun _ _ => ((q - 1 : ℕ) : ZMod q)
  have hle := hsupp _ ((PMF.mem_support_map_iff _ _ _).mpr ⟨M, by simp, rfl⟩)
  have hrow0 : (encZMod q (M ⟨0, hm⟩ 0)).length ≤ (encMatrix m (k + 1) q M).length := by
    dsimp only [encMatrix, Function.Embedding.coeFn_mk]
    exact (length_le_encList_of_mem (encZMod q) (List.mem_ofFn.mpr ⟨0, rfl⟩)).trans
      (length_le_encList_of_mem (encList (encZMod q)) (List.mem_ofFn.mpr ⟨⟨0, hm⟩, rfl⟩))
  have hsz : q.size ≤ (q - 1).size + 1 := by
    rw [Nat.size_le]
    have hlt := Nat.lt_size_self (q - 1)
    rw [pow_succ']
    omega
  have hzm : (encZMod q (M ⟨0, hm⟩ 0)).length = (q - 1).size + 1 := by
    dsimp only [encZMod, Function.Embedding.coeFn_mk, M]
    rw [length_encIntBin, ZMod.cast_eq_val, Int.natAbs_natCast,
      ZMod.val_natCast_of_lt (by omega : q - 1 < q)]
  omega

private theorem map_encMatrix_of_rows_eq_zero {rows cols q : ℕ} (h : rows = 0)
    (μ : PMF (Matrix (Fin rows) (Fin cols) (ZMod q))) :
    μ.map (encMatrix rows cols q) = PMF.pure [] := by
  subst h
  have hfun : (encMatrix 0 cols q : _ → List Bool) = Function.const _ [] :=
    funext fun M => by simp [encMatrix]
  rw [hfun, PMF.map_const]

private theorem matrixSecret_polyBounds {k m r q w redPoly : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))]
    (hk : PolynomiallyBounded k) (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r)
    (hw : PolynomiallyBounded w) (hredPoly : PolynomiallyBounded redPoly)
    (hredMono : Monotone redPoly)
    (hYlen : ∀ κ, ∀ bs ∈ (uniformEnsemble k m q κ).support, bs.length ≤ w κ) :
    PolynomiallyBounded (fun κ => encMatrixMaxLen (m κ) (r κ + k κ) (q κ)) ∧
    PolynomiallyBounded (fun κ =>
      if m κ = 0 then 0 else redPoly (multiSecretOverheadArg (k κ) (m κ) (r κ) (q κ)) + 2) := by
  have hqsize (κ : ℕ) (hpos : 1 ≤ m κ) : (q κ).size ≤ w κ :=
    size_le_width_of_mem_support hpos (hYlen κ)
  refine ⟨PolynomiallyBounded.mono_of_le
      (by fun_prop : PolynomiallyBounded fun κ =>
        m κ * (2 * ((r κ + k κ) * (2 * (w κ + 1) + 1)) + 1)) fun κ => ?_,
    PolynomiallyBounded.mono_of_le
      (PolynomiallyBounded.add
        (hredPoly.comp (by fun_prop : PolynomiallyBounded fun κ =>
          2 * k κ + 1 + (2 * m κ + 1 + (2 * r κ + 1 + (2 * r κ + 1 + (2 * w κ + 1 +
            (2 * (m κ * (2 * (r κ * (2 * w κ + 1)) + 1)) + 1 +
              (2 * (r κ * (2 * (k κ * (2 * w κ + 1)) + 1)) + 1 +
                m κ * (2 * (r κ * (2 * w κ + 1)) + 1))))))) +
            (2 * (m κ * (2 * ((k κ + 1) * (2 * (w κ + 1) + 1)) + 1)) + 1) +
            (2 * (m κ * (2 * ((r κ + k κ) * (2 * (w κ + 1) + 1)) + 1)) + 1)))
        (PolynomiallyBounded.const 2)) fun κ => ?_⟩
  · by_cases h0 : m κ = 0
    · simp [encMatrixMaxLen, h0]
    · have hq := hqsize κ (Nat.pos_of_ne_zero h0)
      unfold encMatrixMaxLen encZModVecMaxLen encZModMaxLen
      gcongr
  · split_ifs with h0
    · exact Nat.zero_le _
    · have hq := hqsize κ (Nat.pos_of_ne_zero h0)
      refine Nat.add_le_add_right (hredMono ?_) 2
      unfold multiSecretOverheadArg encMatrixMaxLen encZModVecMaxLen encZModMaxLen
      gcongr

/-- **Noise-parametric sub-exponential multi-secret batching reduction:**
for any polynomially bounded secret dimension `k`, sample count `m`, secret-column count `r`, and
word-width bound `w`, and any prime-modulus noise family `noise`, sub-exponential single-secret
security (`SubExpCircuitIndistinguishableWithExp d w`) implies sub-exponential `r`-column
matrix-secret security (`SubExpCircuitIndistinguishableWithExp (d + 1)`) at the explicit
polynomially bounded width `fun κ => encMatrixMaxLen (m κ) (r κ + k κ) (q κ)`, without requiring
an explicit modulus-ratio bound. -/
theorem subExp_matrixSecret
    {k m r q w : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))]
    {noise : (κ : ℕ) → PMF (ZMod (q κ))} {d : ℕ}
    (hk : PolynomiallyBounded k) (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r)
    (hw : PolynomiallyBounded w)
    (hsec : SubExpCircuitIndistinguishableWithExp d w
      (realEnsemble k m q noise) (uniformEnsemble k m q)) :
    PolynomiallyBounded (fun κ => encMatrixMaxLen (m κ) (r κ + k κ) (q κ)) ∧
    SubExpCircuitIndistinguishableWithExp (d + 1)
      (fun κ => encMatrixMaxLen (m κ) (r κ + k κ) (q κ))
      (matrixRealEnsemble k m r q noise)
      (matrixUniformEnsemble k m r q) := by
  obtain ⟨redPoly, hredPoly, hredMono, hbatch⟩ := circuitIndistinguishableAt_matrixSecret
  let overhead (κ : ℕ) : ℕ :=
    if m κ = 0 then 0 else redPoly (multiSecretOverheadArg (k κ) (m κ) (r κ) (q κ)) + 2
  obtain ⟨hwOut, hoverPoly⟩ :=
    matrixSecret_polyBounds hk hm hr hw hredPoly hredMono hsec.2.2.1
  have hsupp {rows cols q' : ℕ} [NeZero q'] (μ : PMF (Matrix (Fin rows) (Fin cols) (ZMod q'))) :
      ∀ bs ∈ (μ.map (encMatrix rows cols q')).support, bs.length ≤ encMatrixMaxLen rows cols q' :=
    fun bs hbs => by
      obtain ⟨M, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
      exact length_encMatrix_le M
  refine ⟨hwOut, subExp_of_concrete_poly_reduction
    (overhead := overhead) (loss := r) (invScale := fun _ => 0) (sampPoly := fun _ => 0)
    hsec (fun κ => hsupp _) (fun κ => hsupp _)
    hoverPoly hr (PolynomiallyBounded.const 0) (PolynomiallyBounded.const 0)
    (Eventually.of_forall fun κ sizeBound err hind => ?_)⟩
  by_cases h0 : m κ = 0
  · rw [matrixRealEnsemble, matrixUniformEnsemble,
      map_encMatrix_of_rows_eq_zero h0, map_encMatrix_of_rows_eq_zero h0]
    exact CircuitIndistinguishableAt.refl (by simp)
  · have hsingle := CircuitIndistinguishableAt.switch_width (hsupp _) (hsupp _)
      (by simpa only [overhead, h0, ↓reduceIte, ← add_assoc, realEnsemble, uniformEnsemble] using
        hind)
    simpa only [matrixRealEnsemble, matrixUniformEnsemble,
      Nat.cast_zero, zero_mul, zero_div, add_zero] using hbatch (noise κ) hsingle

/-- Under `SubExpPrimeDecisionLWE q k noise ε`, for any polynomially bounded sample count `m` and
secret-column count `r`, the `r`-column matrix-secret ensemble `[A * S + E | A]` is
sub-exponentially indistinguishable from uniform against De Morgan circuits. -/
theorem SubExpPrimeDecisionLWE.matrixSecret
    {q k m r : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))] {noise : BoundedPrimeNoise q} {ε : ℝ}
    (h : SubExpPrimeDecisionLWE q k noise ε)
    (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r) :
    SubExpCircuitIndistinguishable (fun κ => encMatrixMaxLen (m κ) (r κ + k κ) (q κ))
      (matrixRealEnsemble k m r q noise.law)
      (matrixUniformEnsemble k m r q) := by
  obtain ⟨_, _, hk, _, _, _, hsec⟩ := h
  obtain ⟨wIn, hwIn, hind⟩ := hsec m hm
  exact (subExp_matrixSecret hk hm hr hwIn hind).2.subExp

end Cslib.Crypto.PrimeLWE
