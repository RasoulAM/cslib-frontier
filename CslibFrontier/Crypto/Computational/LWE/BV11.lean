/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.LWE.DiscreteGaussian
public import CslibFrontier.Crypto.Computational.LWE.NormalForm
public import CslibFrontier.Crypto.Computational.LWE.SubExp
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Efficient
import CslibFrontier.Crypto.Computational.SubExp.CloseToHybrid
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Subsingleton
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Constant-degree LWE homomorphic encryption without relinearization (BV11)

Formalizes the constant-degree leveled homomorphic encryption scheme over `ZMod p` without
relinearization of Brakerski and Vaikuntanathan (FOCS 2011) as used in JLS21 Appendix B.
A degree-`d` ciphertext is a flat vector of `(k + 1) ^ d` residues in `ZMod p` paired with the
`d`-fold Kronecker power `sTensor s d` of the extended secret key `sVec s = 1 :: (-s)`.

* **Arithmetic evaluation & exact noise growth**: `ArithExpr l` captures constant-degree
  arithmetic circuits with `const`, `var`, `add`, and `mul`. Homomorphic multiplication is the
  Kronecker product `kron`, homomorphic addition lifts lower-degree summands via `liftCt`, and
  `phase_evalCt` proves the exact invariant
  `phase s e.degree (evalCt k e cts) = e.evalInt (fun i => x i + t * r i) (mod p)`.
* **Exact decryption correctness & noise smudging**: `valMinAbs_phase_evalCt`, `dec_evalCt`, and
  `dec_evalCtAtDegree` establish exact decryption over `ZMod t` whenever
  `2 * e.phaseBound (M + t * B) < p`. `smudgeCt` and `smudgeCt_closeTo` combine output-noise
  flooding with `PrimeLWE.smudging_uniformBox1D_closeTo`.
* **Strict-PPT & polynomial-time algorithms**: `keyGen`, `encOne`, `encVec`, and `pptEncVec` are
  certified `IsPPTOn` using `ProbComp.sampleModNat` and `BoundedPrimeNoise.sample`; `natEvalExpr`
  (for any fixed `e : ArithExpr l`) and `natDec` (for any fixed constant degree `d`) are certified
  `ComputableInPolyTime`, agree identically with `evalCt` and `dec`, and compose with `keyGen` and
  `encVec` in `natDec_natEvalExpr_of_mem_support_encVec`.
* **Sub-exponential semantic security**: reduced in one hop from `SubExpPrimeDecisionLWE` via
  the affine `t`-scaling map on `PrimeLWE.realEnsemble` vs `PrimeLWE.uniformEnsemble`, yielding
  `SubExpCircuitIndistinguishable` for ideal-coin multi-message encryption
  (`idealEncVec_semanticSecurity_subExp_of_subExpPrimeDecisionLWE`) and for the strict-PPT encoder
  whenever the noise sampler has sub-exponential TV error
  (`pptEncVec_semanticSecurity_subExp_of_subExpPrimeDecisionLWE`), as well as
  `NonuniformlyIndistinguishable` for arbitrary `BoundedPrimeNoise`.

## Main definitions

* `Cslib.Crypto.BV11.ArithExpr`, `ArithExpr.degree`, `ArithExpr.evalInt`, `ArithExpr.evalZMod`,
  `ArithExpr.phaseBound`: arithmetic expressions and exact phase bounds.
* `Cslib.Crypto.BV11.listDot`, `addCt`, `kron`, `sVec`, `sTensor`, `unitVec`, `liftCt`,
  `freshCt`, `evalCt`, `evalCtAtDegree`, `phase`, `dec`, `smudgeCt`: algebraic tensor HE.
* `Cslib.Crypto.BV11.natEvalExpr`, `natDec`, `keyGen`, `encOne`, `encVec`, `pptEncVec`: concrete
  computable and strict-PPT algorithms over residue lists.
* `Cslib.Crypto.BV11.idealEncVecLaw`, `idealEncVecEnsemble`, `pptEncVecEnsemble`: ideal-coin and
  strict-PPT multi-message encryption ensembles.

## Main results

* `Cslib.Crypto.BV11.listDot_kron`, `phase_evalCt`, `valMinAbs_phase_evalCt`, `dec_evalCt`,
  `dec_evalCtAtDegree`, `smudgeCt_closeTo`, `natDec_natEvalExpr_of_mem_support_encVec`: exact
  homomorphism, noise-growth bound, decryption correctness, noise smudging, and end-to-end
  executable scheme correctness.
* `Cslib.Crypto.BV11.computableInPolyTime_natEvalExpr`, `computableInPolyTime_natDec`,
  `isPPTOn_keyGen`, `isPPTOn_encOne`, `isPPTOn_encVec`, `isPPTOn_pptEncVec`: strict-PPT and
  polytime certificates.
* `Cslib.Crypto.BV11.idealEncVec_subExp_uniform_of_subExpPrimeDecisionLWE`,
  `idealEncVec_semanticSecurity_subExp_of_subExpPrimeDecisionLWE`, `closeTo_pptEncVec_idealEncVec`,
  `pptEncVec_nonuniformlyIndistinguishable_of_subExpPrimeDecisionLWE`,
  `pptEncVec_semanticSecurity_subExp_of_subExpPrimeDecisionLWE`: sub-exponential and nonuniform
  semantic security from `SubExpPrimeDecisionLWE`.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and
  cryptography*][Regev2009], Section 2 and Section 4.
* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], Section 3.
* [Z. Brakerski, C. Gentry, V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], Section 3.
* Z. Brakerski, V. Vaikuntanathan, *Efficient Fully Homomorphic Encryption from (Standard) LWE*,
  FOCS 2011, Section 3; A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from
  Well-Founded Assumptions*, STOC 2021, Appendix B.
-/

public section

namespace Cslib.Crypto.BV11

open Cslib.Crypto Cslib.Crypto.PrimeLWE Cslib.Crypto.SubExp Cslib.Encoding Cslib.Probability
open Turing.MultiTapeTM Filter
open scoped _root_.Matrix ENNReal NNReal

/-! ### Arithmetic expressions and exact integer phase bounds -/

/-- Arithmetic expressions over `l` variables supporting integer constants, additions, and
multiplications, used to specify constant-degree BV11 homomorphic evaluations. -/
inductive ArithExpr (l : ℕ) where
  | const (c : ℤ)
  | var (i : Fin l)
  | add (e₁ e₂ : ArithExpr l)
  | mul (e₁ e₂ : ArithExpr l)

namespace ArithExpr

/-- Multiplicative degree of an arithmetic expression. -/
@[expose] def degree {l : ℕ} : ArithExpr l → ℕ
  | const _ => 0
  | var _ => 1
  | add e₁ e₂ => max e₁.degree e₂.degree
  | mul e₁ e₂ => e₁.degree + e₂.degree

/-- Exact integer evaluation of an arithmetic expression. -/
@[expose] def evalInt {l : ℕ} : ArithExpr l → (Fin l → ℤ) → ℤ
  | const c, _ => c
  | var i, x => x i
  | add e₁ e₂, x => e₁.evalInt x + e₂.evalInt x
  | mul e₁ e₂, x => e₁.evalInt x * e₂.evalInt x

/-- Evaluation of an arithmetic expression in `ZMod t`. -/
@[expose] def evalZMod {l : ℕ} (t : ℕ) : ArithExpr l → (Fin l → ZMod t) → ZMod t
  | const c, _ => (c : ZMod t)
  | var i, x => x i
  | add e₁ e₂, x => e₁.evalZMod t x + e₂.evalZMod t x
  | mul e₁ e₂, x => e₁.evalZMod t x * e₂.evalZMod t x

/-- Structural upper bound on `|(e.evalInt x)|` when every input satisfies `|x i| ≤ B`. -/
@[expose] def phaseBound {l : ℕ} : ArithExpr l → ℕ → ℕ
  | const c, _ => c.natAbs
  | var _, B => B
  | add e₁ e₂, B => e₁.phaseBound B + e₂.phaseBound B
  | mul e₁ e₂, B => e₁.phaseBound B * e₂.phaseBound B

attribute [simp, scoped grind =] degree evalInt evalZMod phaseBound

/-- Every integer input vector bounded by `B` yields an evaluation bounded by `e.phaseBound B`. -/
theorem natAbs_evalInt_le {l B : ℕ} (e : ArithExpr l) {x : Fin l → ℤ}
    (hx : ∀ i, (x i).natAbs ≤ B) : (e.evalInt x).natAbs ≤ e.phaseBound B := by
  induction e with
  | const c => exact le_rfl
  | var i => exact hx i
  | add e₁ e₂ ih₁ ih₂ =>
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add ih₁ ih₂)
  | mul e₁ e₂ ih₁ ih₂ =>
    rw [evalInt, Int.natAbs_mul]
    exact Nat.mul_le_mul ih₁ ih₂

/-- Perturbing every input by a multiple of `t` perturbs `e.evalInt` by a multiple of `t`. -/
theorem exists_evalInt_add_mul {l : ℕ} (t : ℤ) (e : ArithExpr l) (x r : Fin l → ℤ) :
    ∃ e_f : ℤ, e.evalInt (fun i => x i + t * r i) = e.evalInt x + t * e_f := by
  induction e with
  | const c => exact ⟨0, by simp⟩
  | var i => exact ⟨r i, rfl⟩
  | add e₁ e₂ ih₁ ih₂ =>
    obtain ⟨r₁, hr₁⟩ := ih₁
    obtain ⟨r₂, hr₂⟩ := ih₂
    exact ⟨r₁ + r₂, by simp only [evalInt, hr₁, hr₂]; ring⟩
  | mul e₁ e₂ ih₁ ih₂ =>
    obtain ⟨r₁, hr₁⟩ := ih₁
    obtain ⟨r₂, hr₂⟩ := ih₂
    refine ⟨e₁.evalInt x * r₂ + r₁ * e₂.evalInt x + t * r₁ * r₂, ?_⟩
    simp only [evalInt, hr₁, hr₂]
    ring

/-- Casting `e.evalInt x` to `ZMod t` equals `e.evalZMod t` on the cast inputs. -/
@[simp]
theorem intCast_evalInt {l t : ℕ} (e : ArithExpr l) (x : Fin l → ℤ) :
    ((e.evalInt x : ℤ) : ZMod t) = e.evalZMod t (fun i => (x i : ZMod t)) := by
  induction e with
  | const c => rfl
  | var i => rfl
  | add e₁ e₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul e₁ e₂ ih₁ ih₂ => simp [ih₁, ih₂]

end ArithExpr

/-! ### Kronecker tensor algebra and exact BV11 correctness -/

/-- Dot product of two residue lists in `ZMod p`. -/
@[expose] def listDot {p : ℕ} (u v : List (ZMod p)) : ZMod p :=
  (List.zipWith (· * ·) u v).sum

/-- Componentwise addition of two ciphertext residue lists in `ZMod p`. -/
@[expose] def addCt {p : ℕ} (u v : List (ZMod p)) : List (ZMod p) :=
  List.zipWith (· + ·) u v

/-- Flat Kronecker (tensor) product of two residue lists in `ZMod p`. -/
@[expose] def kron {p : ℕ} (u v : List (ZMod p)) : List (ZMod p) :=
  u.flatMap fun a => v.map fun b => a * b

@[simp, scoped grind =]
theorem listDot_nil_left {p : ℕ} (v : List (ZMod p)) : listDot [] v = 0 := rfl

@[simp, scoped grind =]
theorem listDot_nil_right {p : ℕ} (u : List (ZMod p)) : listDot u [] = 0 := by
  cases u <;> rfl

@[simp, scoped grind =]
theorem listDot_cons {p : ℕ} (a b : ZMod p) (u v : List (ZMod p)) :
    listDot (a :: u) (b :: v) = a * b + listDot u v := rfl

@[simp, scoped grind =]
theorem length_addCt {p : ℕ} (u v : List (ZMod p)) :
    (addCt u v).length = min u.length v.length := by
  simp [addCt]

@[simp, scoped grind =]
theorem length_kron {p : ℕ} (u v : List (ZMod p)) :
    (kron u v).length = u.length * v.length := by
  induction u with
  | nil => simp [kron]
  | cons a u ih =>
    simp only [kron, List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
    have h : (u.flatMap fun x => v.map fun b => x * b).length = u.length * v.length := ih
    rw [h]
    ring

theorem listDot_append {p : ℕ} {u₁ u₂ v₁ v₂ : List (ZMod p)} (h : u₁.length = v₁.length) :
    listDot (u₁ ++ u₂) (v₁ ++ v₂) = listDot u₁ v₁ + listDot u₂ v₂ := by
  induction u₁ generalizing v₁ with
  | nil =>
    cases v₁ with
    | nil => simp
    | cons _ _ => simp at h
  | cons a u₁ ih =>
    cases v₁ with
    | nil => simp at h
    | cons b v₁ =>
      simp only [List.cons_append, listDot_cons, ih (Nat.succ.inj h), add_assoc]

theorem listDot_map_left {p : ℕ} (a : ZMod p) (u v : List (ZMod p)) :
    listDot (u.map (a * ·)) v = a * listDot u v := by
  induction u generalizing v with
  | nil => simp
  | cons x u ih =>
    cases v with
    | nil => simp
    | cons y v =>
      simp only [List.map_cons, listDot_cons, ih v]
      ring

theorem listDot_map_right {p : ℕ} (b : ZMod p) (u v : List (ZMod p)) :
    listDot u (v.map (b * ·)) = b * listDot u v := by
  induction u generalizing v with
  | nil => simp
  | cons x u ih =>
    cases v with
    | nil => simp
    | cons y v =>
      simp only [List.map_cons, listDot_cons, ih v]
      ring

theorem listDot_addCt {p : ℕ} {u v w : List (ZMod p)} (h : u.length = v.length) :
    listDot (addCt u v) w = listDot u w + listDot v w := by
  induction u generalizing v w with
  | nil =>
    cases v with
    | nil => simp [addCt]
    | cons _ _ => simp at h
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      cases w with
      | nil => simp [addCt]
      | cons c w =>
        simp only [addCt, List.zipWith_cons_cons, listDot_cons]
        have hih := ih (w := w) (Nat.succ.inj h)
        simp only [addCt] at hih
        rw [hih]
        ring

/-- Bilinearity of `listDot` on Kronecker products:
`⟨u₁ ⊗ u₂, v₁ ⊗ v₂⟩ = ⟨u₁, v₁⟩ * ⟨u₂, v₂⟩`. -/
theorem listDot_kron {p : ℕ} {u₁ u₂ v₁ v₂ : List (ZMod p)}
    (h₁ : u₁.length = v₁.length) (h₂ : u₂.length = v₂.length) :
    listDot (kron u₁ u₂) (kron v₁ v₂) = listDot u₁ v₁ * listDot u₂ v₂ := by
  induction u₁ generalizing v₁ with
  | nil =>
    cases v₁ with
    | nil => simp [kron]
    | cons _ _ => simp at h₁
  | cons a u₁ ih =>
    cases v₁ with
    | nil => simp at h₁
    | cons b v₁ =>
      simp only [kron, List.flatMap_cons]
      rw [listDot_append (by simp [h₂]), listDot_map_left, listDot_map_right]
      have hih : listDot (kron u₁ u₂) (kron v₁ v₂) = listDot u₁ v₁ * listDot u₂ v₂ :=
        ih (Nat.succ.inj h₁)
      simp only [kron] at hih
      rw [hih, listDot_cons]
      ring

/-- Extended secret vector `1 :: (-s)` of length `k + 1`. -/
@[expose] def sVec {k p : ℕ} (s : Fin k → ZMod p) : List (ZMod p) :=
  1 :: List.ofFn (-s)

/-- `d`-fold Kronecker tensor power of `sVec s`, of length `(k + 1) ^ d`. -/
@[expose] def sTensor {k p : ℕ} (s : Fin k → ZMod p) : ℕ → List (ZMod p)
  | 0 => [1]
  | d + 1 => kron (sTensor s d) (sVec s)

/-- Unit vector `(1, 0, ..., 0)` of length `k + 1`, satisfying `⟨unitVec k, sVec s⟩ = 1`. -/
@[expose] def unitVec (k p : ℕ) : List (ZMod p) :=
  1 :: List.replicate k 0

/-- Lift a ciphertext from degree `d` to degree `d + m` by tensoring `m` times with `unitVec k`. -/
@[expose] def liftCt {p : ℕ} (k : ℕ) : ℕ → List (ZMod p) → List (ZMod p)
  | 0, c => c
  | m + 1, c => kron (liftCt k m c) (unitVec k p)

@[simp, scoped grind =]
theorem length_sVec {k p : ℕ} (s : Fin k → ZMod p) : (sVec s).length = k + 1 := by
  simp [sVec]

@[simp, scoped grind =]
theorem length_sTensor {k p : ℕ} (s : Fin k → ZMod p) (d : ℕ) :
    (sTensor s d).length = (k + 1) ^ d := by
  induction d with
  | zero => simp [sTensor]
  | succ d ih =>
    simp only [sTensor, length_kron, ih, length_sVec, pow_succ]

@[simp, scoped grind =]
theorem length_unitVec (k p : ℕ) : (unitVec k p).length = k + 1 := by
  simp [unitVec]

@[simp, scoped grind =]
theorem length_liftCt {p : ℕ} (k m : ℕ) (c : List (ZMod p)) :
    (liftCt k m c).length = c.length * (k + 1) ^ m := by
  induction m with
  | zero => simp [liftCt]
  | succ m ih =>
    simp only [liftCt, length_kron, ih, length_unitVec, pow_succ, mul_assoc]

@[local simp]
private theorem listDot_replicate_zero {p : ℕ} (n : ℕ) (v : List (ZMod p)) :
    listDot (List.replicate n 0) v = 0 := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    cases v with
    | nil => simp
    | cons b v => simp [List.replicate_succ, ih v]

@[simp, scoped grind =]
theorem listDot_unitVec_sVec {k p : ℕ} (s : Fin k → ZMod p) :
    listDot (unitVec k p) (sVec s) = 1 := by
  simp [unitVec, sVec]

private theorem sTensor_headD {k p : ℕ} (s : Fin k → ZMod p) (d : ℕ) :
    (sTensor s d).headD 0 = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases h : sTensor s d with
    | nil =>
      have hlen := length_sTensor s d
      rw [h] at hlen
      exact absurd hlen (Ne.symm (pow_ne_zero d (by omega)))
    | cons x xs =>
      rw [h] at ih
      simp only [List.headD_cons] at ih
      subst ih
      simp [sTensor, h, kron, sVec]

theorem listDot_liftCt_sTensor {k p d m : ℕ} (s : Fin k → ZMod p) {c : List (ZMod p)}
    (hc : c.length = (k + 1) ^ d) :
    listDot (liftCt k m c) (sTensor s (d + m)) = listDot c (sTensor s d) := by
  induction m with
  | zero => simp [liftCt]
  | succ m ih =>
    rw [show d + (m + 1) = (d + m) + 1 by omega]
    simp only [liftCt, sTensor]
    rw [listDot_kron (by simp [hc, pow_add]) (by simp), listDot_unitVec_sVec, mul_one, ih]

/-- Fresh BV11 ciphertext encrypting integer plaintext `x` with noise `e`, plaintext modulus `t`,
random mask `a`, and secret `s`: `(⟨a, s⟩ + t * e + x) :: a`. -/
@[expose] def freshCt {k p : ℕ} (t : ℕ) (s a : Fin k → ZMod p) (x e : ℤ) : List (ZMod p) :=
  (dotProduct a s + (t : ZMod p) * (e : ZMod p) + (x : ZMod p)) :: List.ofFn a

@[simp, scoped grind =]
theorem length_freshCt {k p : ℕ} (t : ℕ) (s a : Fin k → ZMod p) (x e : ℤ) :
    (freshCt t s a x e).length = k + 1 := by
  simp [freshCt]

/-- Phase (inner product with `sTensor s d`) of a degree-`d` ciphertext. -/
@[expose] def phase {k p : ℕ} (s : Fin k → ZMod p) (d : ℕ) (c : List (ZMod p)) : ZMod p :=
  listDot c (sTensor s d)

/-- Decryption of a degree-`d` ciphertext into `ZMod t` via centered representative modulo `p`. -/
@[expose] def dec {k p : ℕ} (t : ℕ) (s : Fin k → ZMod p) (d : ℕ) (c : List (ZMod p)) : ZMod t :=
  ((phase s d c).valMinAbs : ZMod t)

private theorem listDot_ofFn {k p : ℕ} (u v : Fin k → ZMod p) :
    listDot (List.ofFn u) (List.ofFn v) = dotProduct u v := by
  induction k with
  | zero => simp [listDot, dotProduct]
  | succ k ih =>
    simp only [List.ofFn_succ, listDot_cons, ih, dotProduct, Fin.sum_univ_succ]

@[simp, scoped grind =]
theorem phase_freshCt {k p : ℕ} (t : ℕ) (s a : Fin k → ZMod p) (x e : ℤ) :
    phase s 1 (freshCt t s a x e) = ((x + t * e : ℤ) : ZMod p) := by
  have h1 : sTensor s 1 = sVec s := by
    simp [sTensor, kron]
  have hneg : dotProduct a (-s) = -dotProduct a s := by
    simp [dotProduct]
  simp only [phase, h1, freshCt, sVec, listDot_cons, listDot_ofFn, hneg, mul_one,
    Int.cast_add, Int.cast_mul, Int.cast_natCast]
  ring

/-- Homomorphic evaluation of an arithmetic expression `e : ArithExpr l` on fresh ciphertexts. -/
@[expose] def evalCt {l p : ℕ} (k : ℕ) : ArithExpr l → (Fin l → List (ZMod p)) → List (ZMod p)
  | .const c, _ => [(c : ZMod p)]
  | .var i, cts => cts i
  | .add e₁ e₂, cts =>
    let d := max e₁.degree e₂.degree
    addCt (liftCt k (d - e₁.degree) (evalCt k e₁ cts))
      (liftCt k (d - e₂.degree) (evalCt k e₂ cts))
  | .mul e₁ e₂, cts => kron (evalCt k e₁ cts) (evalCt k e₂ cts)

/-- Degree-padded homomorphic evaluation producing a ciphertext of fixed constant degree `D`. -/
@[expose] def evalCtAtDegree {l p : ℕ} (k D : ℕ) (e : ArithExpr l)
    (cts : Fin l → List (ZMod p)) : List (ZMod p) :=
  liftCt k (D - e.degree) (evalCt k e cts)

theorem length_evalCt {l k p : ℕ} (e : ArithExpr l) {cts : Fin l → List (ZMod p)}
    (hcts : ∀ i, (cts i).length = k + 1) :
    (evalCt k e cts).length = (k + 1) ^ e.degree := by
  induction e with
  | const c => simp [evalCt]
  | var i => simp [evalCt, hcts i]
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [evalCt, length_addCt, length_liftCt, ih₁, ih₂, ← pow_add,
      Nat.add_sub_cancel' (le_max_left e₁.degree e₂.degree),
      Nat.add_sub_cancel' (le_max_right e₁.degree e₂.degree), min_self, ArithExpr.degree]
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [evalCt, length_kron, ih₁, ih₂, ← pow_add, ArithExpr.degree]

private theorem kron_assoc {p : ℕ} (u v w : List (ZMod p)) :
    kron (kron u v) w = kron u (kron v w) := by
  have hinner (a : ZMod p) (v' : List (ZMod p)) :
      (v'.map (a * ·)).flatMap (fun x => w.map (x * ·)) =
        (v'.flatMap fun x => w.map (x * ·)).map (a * ·) := by
    induction v' with
    | nil => simp
    | cons b v' ih =>
      simp only [List.map_cons, List.flatMap_cons, List.map_append, List.map_map,
        Function.comp_def, mul_assoc, ih]
  induction u with
  | nil => simp [kron]
  | cons a u ih =>
    simp only [kron, List.flatMap_cons, List.flatMap_append, hinner]
    congr 1

private theorem sTensor_add {k p : ℕ} (s : Fin k → ZMod p) (a b : ℕ) :
    sTensor s (a + b) = kron (sTensor s a) (sTensor s b) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, sTensor, kron, List.map_cons, List.map_nil, mul_one,
      List.flatMap_singleton']
  | succ b ih =>
    rw [← Nat.add_assoc, sTensor, sTensor, ih, kron_assoc]

/-- **Exact homomorphic phase invariant**: evaluating `e` on fresh encryptions of `x` with noise
`r` produces a degree-`e.degree` ciphertext whose exact phase is
`e.evalInt (fun i => x i + t * r i)` modulo `p`. -/
theorem phase_evalCt {l k p t : ℕ} (s : Fin k → ZMod p) (e : ArithExpr l)
    {cts : Fin l → List (ZMod p)} {x r : Fin l → ℤ}
    (hcts : ∀ i, (cts i).length = k + 1)
    (hphase : ∀ i, phase s 1 (cts i) = ((x i + t * r i : ℤ) : ZMod p)) :
    phase s e.degree (evalCt k e cts) = ((e.evalInt (fun i => x i + t * r i) : ℤ) : ZMod p) := by
  induction e with
  | const c =>
    simp [phase, evalCt, sTensor]
  | var i =>
    simpa [evalCt] using hphase i
  | add e₁ e₂ ih₁ ih₂ =>
    let d := max e₁.degree e₂.degree
    have h1 := length_evalCt e₁ hcts
    have h2 := length_evalCt e₂ hcts
    have hd₁ : e₁.degree + (d - e₁.degree) = d := Nat.add_sub_cancel' (le_max_left _ _)
    have hd₂ : e₂.degree + (d - e₂.degree) = d := Nat.add_sub_cancel' (le_max_right _ _)
    have hlen : (liftCt k (d - e₁.degree) (evalCt k e₁ cts)).length =
        (liftCt k (d - e₂.degree) (evalCt k e₂ cts)).length := by
      simp [h1, h2, ← pow_add, hd₁, hd₂]
    simp only [phase, evalCt, ArithExpr.degree, ArithExpr.evalInt, Int.cast_add]
    rw [listDot_addCt hlen]
    have hl₁ : listDot (liftCt k (d - e₁.degree) (evalCt k e₁ cts)) (sTensor s d) =
        phase s e₁.degree (evalCt k e₁ cts) := by
      have ht := listDot_liftCt_sTensor (d := e₁.degree) (m := d - e₁.degree) s h1
      rwa [hd₁] at ht
    have hl₂ : listDot (liftCt k (d - e₂.degree) (evalCt k e₂ cts)) (sTensor s d) =
        phase s e₂.degree (evalCt k e₂ cts) := by
      have ht := listDot_liftCt_sTensor (d := e₂.degree) (m := d - e₂.degree) s h2
      rwa [hd₂] at ht
    rw [hl₁, hl₂, ih₁, ih₂]
  | mul e₁ e₂ ih₁ ih₂ =>
    have h1 := length_evalCt e₁ hcts
    have h2 := length_evalCt e₂ hcts
    simp only [phase, evalCt, ArithExpr.degree, ArithExpr.evalInt, Int.cast_mul, sTensor_add]
    rw [listDot_kron (by simp [h1]) (by simp [h2]), ← phase, ← phase, ih₁, ih₂]

/-- **Exact centered phase recovery and noise-growth bound**: when
`2 * e.phaseBound (M + t * B) < p`, the centered representative of
`phase s e.degree (evalCt k e cts)` equals the exact integer evaluation
`e.evalInt (fun i => x i + t * r i)`, and its magnitude is at most `e.phaseBound (M + t * B)`. -/
theorem valMinAbs_phase_evalCt {l k p t M B : ℕ} (s : Fin k → ZMod p) (e : ArithExpr l)
    {cts : Fin l → List (ZMod p)} {x r : Fin l → ℤ}
    (hcts : ∀ i, (cts i).length = k + 1)
    (hphase : ∀ i, phase s 1 (cts i) = ((x i + t * r i : ℤ) : ZMod p))
    (hx : ∀ i, (x i).natAbs ≤ M) (hr : ∀ i, (r i).natAbs ≤ B)
    (hbound : 2 * e.phaseBound (M + t * B) < p) :
    (phase s e.degree (evalCt k e cts)).valMinAbs = e.evalInt (fun i => x i + t * r i) ∧
    (e.evalInt (fun i => x i + t * r i)).natAbs ≤ e.phaseBound (M + t * B) := by
  have hin : ∀ i, (x i + t * r i).natAbs ≤ M + t * B := fun i => by
    calc (x i + t * r i).natAbs ≤ (x i).natAbs + (t * r i).natAbs := Int.natAbs_add_le _ _
      _ = (x i).natAbs + t * (r i).natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ M + t * B := Nat.add_le_add (hx i) (Nat.mul_le_mul_left t (hr i))
  have habs : (e.evalInt (fun i => x i + t * r i)).natAbs ≤ e.phaseBound (M + t * B) :=
    e.natAbs_evalInt_le hin
  refine ⟨?_, habs⟩
  rw [phase_evalCt s e hcts hphase]
  refine Cslib.ForMathlib.ZMod.valMinAbs_intCast_of_two_mul_abs_lt ?_
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Nat.mul_le_mul_left 2 habs).trans_lt hbound

/-- **Exact BV11 homomorphic decryption correctness** over `ZMod t` whenever
`2 * e.phaseBound (M + t * B) < p`. -/
theorem dec_evalCt {l k p t M B : ℕ} (s : Fin k → ZMod p) (e : ArithExpr l)
    {cts : Fin l → List (ZMod p)} {x r : Fin l → ℤ}
    (hcts : ∀ i, (cts i).length = k + 1)
    (hphase : ∀ i, phase s 1 (cts i) = ((x i + t * r i : ℤ) : ZMod p))
    (hx : ∀ i, (x i).natAbs ≤ M) (hr : ∀ i, (r i).natAbs ≤ B)
    (hbound : 2 * e.phaseBound (M + t * B) < p) :
    dec t s e.degree (evalCt k e cts) = e.evalZMod t (fun i => (x i : ZMod t)) := by
  obtain ⟨hval, _⟩ := valMinAbs_phase_evalCt s e hcts hphase hx hr hbound
  obtain ⟨e_f, hef⟩ := e.exists_evalInt_add_mul t x r
  simp only [dec, hval, hef, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, add_zero, ArithExpr.intCast_evalInt]

/-- **Fixed-degree padded decryption correctness**: lifting an expression of degree `≤ D` to
constant degree `D` decrypts identically to `e.evalZMod t`. -/
theorem dec_evalCtAtDegree {l k p t M B D : ℕ} (s : Fin k → ZMod p) (e : ArithExpr l)
    (hdeg : e.degree ≤ D) {cts : Fin l → List (ZMod p)} {x r : Fin l → ℤ}
    (hcts : ∀ i, (cts i).length = k + 1)
    (hphase : ∀ i, phase s 1 (cts i) = ((x i + t * r i : ℤ) : ZMod p))
    (hx : ∀ i, (x i).natAbs ≤ M) (hr : ∀ i, (r i).natAbs ≤ B)
    (hbound : 2 * e.phaseBound (M + t * B) < p) :
    dec t s D (evalCtAtDegree k D e cts) = e.evalZMod t (fun i => (x i : ZMod t)) := by
  have hph : phase s D (evalCtAtDegree k D e cts) = phase s e.degree (evalCt k e cts) := by
    unfold phase evalCtAtDegree
    have hD : e.degree + (D - e.degree) = D := Nat.add_sub_cancel' hdeg
    have ht := listDot_liftCt_sTensor (d := e.degree) (m := D - e.degree) s (length_evalCt e hcts)
    rwa [hD] at ht
  simpa only [dec, hph] using dec_evalCt s e hcts hphase hx hr hbound

/-- Add noise-flooding offset `δ : ZMod p` to the constant (head) coordinate of a ciphertext. -/
@[expose] def smudgeCt {p : ℕ} (c : List (ZMod p)) (δ : ZMod p) : List (ZMod p) :=
  match c with
  | [] => []
  | a :: rest => (a + δ) :: rest

/-- Adding `δ` to the head coordinate shifts `phase s d` by `δ` for every non-empty ciphertext. -/
theorem phase_smudgeCt {k p d : ℕ} (s : Fin k → ZMod p) {c : List (ZMod p)} (hc : c ≠ [])
    (δ : ZMod p) : phase s d (smudgeCt c δ) = phase s d c + δ := by
  cases c with
  | nil => exact absurd rfl hc
  | cons a rest =>
    cases hs : sTensor s d with
    | nil =>
      have hlen := length_sTensor s d
      rw [hs] at hlen
      exact absurd hlen (Ne.symm (pow_ne_zero d (by omega)))
    | cons u us =>
      have hu : u = 1 := by
        have hh := sTensor_headD s d
        rw [hs] at hh
        exact hh
      subst hu
      simp only [phase, smudgeCt, hs, listDot_cons]
      ring

/-- **Noise flooding / smudging on evaluated BV11 ciphertexts**: adding `t * z` with
`z ← uniformBox1D B_large` to the head coordinate hides an evaluated noise shift `t * β`
(`β.natAbs ≤ B_smudge`) within statistical distance `B_smudge / (2 * B_large + 1)`. -/
theorem smudgeCt_closeTo {p t B_large B_smudge : ℕ} (c : List (ZMod p))
    (β : ℤ) (hβ : β.natAbs ≤ B_smudge) :
    CloseTo
      ((uniformBox1D B_large).map fun (z : ℤ) =>
        smudgeCt c ((t : ZMod p) * ((z + β : ℤ) : ZMod p)))
      ((uniformBox1D B_large).map fun (z : ℤ) =>
        smudgeCt c ((t : ZMod p) * (z : ZMod p)))
      ((B_smudge : ℝ≥0) / (2 * B_large + 1 : ℝ≥0) : ℝ≥0) := by
  have hsm := PrimeLWE.smudging_uniformBox1D_closeTo B_large B_smudge β hβ
  have hmap := hsm.map fun (z : ℤ) => smudgeCt c ((t : ZMod p) * (z : ZMod p))
  rw [PMF.map_comp] at hmap
  simpa only [Function.comp_def] using hmap

/-! ### Concrete computable `Eval`, `Dec` and strict-PPT `KeyGen`, `Enc` -/

/-- Modular componentwise addition of residue lists modulo `p`. -/
@[expose] def natAddCtMod (p : ℕ) (u v : List ℕ) : List ℕ :=
  (u.zip v).map fun ab => (ab.1 + ab.2) % p

/-- Modular Kronecker product of residue lists modulo `p`. -/
@[expose] def natKronMod (p : ℕ) (u v : List ℕ) : List ℕ :=
  u.flatMap fun a => v.map fun b => (a * b) % p

/-- Modular dot product of residue lists modulo `p`. -/
@[expose] def natDotMod (p : ℕ) (u v : List ℕ) : ℕ :=
  ((u.zip v).map fun ab => ab.1 * ab.2).sum % p

/-- Residue representation of `sVec s` modulo `p`. -/
@[expose] def natSVec (p : ℕ) (s : List ℕ) : List ℕ :=
  (1 % p) :: s.map fun x => (p - x % p) % p

/-- Residue representation of `sTensor s d` modulo `p`. -/
@[expose] def natSTensor (p : ℕ) (s : List ℕ) : ℕ → List ℕ
  | 0 => [1 % p]
  | d + 1 => natKronMod p (natSTensor p s d) (natSVec p s)

/-- Residue representation of `liftCt k m c` modulo `p`. -/
@[expose] def natLiftCt (k p : ℕ) : ℕ → List ℕ → List ℕ
  | 0, c => c
  | m + 1, c => natKronMod p (natLiftCt k p m c) ((1 % p) :: List.replicate k 0)

/-- Concrete modular homomorphic evaluation on residue-list ciphertexts. -/
@[expose] def natEvalExpr {l : ℕ} (k p : ℕ) : ArithExpr l → List (List ℕ) → List ℕ
  | .const c, _ => [(c % (p : ℤ)).toNat]
  | .var i, cts => cts.getD i.val []
  | .add e₁ e₂, cts =>
    let d := max e₁.degree e₂.degree
    natAddCtMod p (natLiftCt k p (d - e₁.degree) (natEvalExpr k p e₁ cts))
      (natLiftCt k p (d - e₂.degree) (natEvalExpr k p e₂ cts))
  | .mul e₁ e₂, cts => natKronMod p (natEvalExpr k p e₁ cts) (natEvalExpr k p e₂ cts)

/-- Concrete modular decryption returning a residue in `ℕ` modulo `t`. -/
@[expose] def natDec (p t d : ℕ) (s c : List ℕ) : ℕ :=
  let v := natDotMod p c (natSTensor p s d)
  if decide (2 * v ≤ p) then v % t else (t - (p - v) % t) % t

private theorem map_natCast_natAddCtMod (p : ℕ) (u v : List ℕ) :
    (natAddCtMod p u v).map (Nat.cast : ℕ → ZMod p) =
      addCt (u.map Nat.cast) (v.map Nat.cast) := by
  induction u generalizing v with
  | nil => rfl
  | cons a u ih =>
    cases v with
    | nil => rfl
    | cons b v =>
      simp only [natAddCtMod, addCt, List.zip_cons_cons, List.map_cons, List.zipWith_cons_cons,
        ZMod.natCast_mod, Nat.cast_add]
      congr 1
      exact ih v

private theorem map_natCast_natKronMod (p : ℕ) (u v : List ℕ) :
    (natKronMod p u v).map (Nat.cast : ℕ → ZMod p) =
      kron (u.map Nat.cast) (v.map Nat.cast) := by
  simp [natKronMod, kron, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]

private theorem natCast_natDotMod (p : ℕ) (u v : List ℕ) :
    (natDotMod p u v : ZMod p) = listDot (u.map Nat.cast) (v.map Nat.cast) := by
  induction u generalizing v with
  | nil => simp [natDotMod, listDot]
  | cons a u ih =>
    cases v with
    | nil => simp [natDotMod, listDot]
    | cons b v =>
      simp only [natDotMod, List.zip_cons_cons, List.map_cons, List.sum_cons, ZMod.natCast_mod,
        Nat.cast_add, Nat.cast_mul, listDot_cons] at ih ⊢
      rw [← ih v]

private theorem map_natCast_natSVec {k p : ℕ} [NeZero p] (s : Fin k → ZMod p) :
    (natSVec p (List.ofFn fun i => (s i).val)).map (Nat.cast : ℕ → ZMod p) = sVec s := by
  simp only [natSVec, sVec, List.map_cons, ZMod.natCast_mod, Nat.cast_one, List.map_ofFn,
    Function.comp_def]
  congr 1
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_ofFn, Pi.neg_apply]
  have hlt : (s ⟨i, by simpa using hi⟩).val < p := ZMod.val_lt _
  rw [Nat.mod_eq_of_lt hlt, Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val,
    zero_sub]

private theorem map_natCast_natSTensor {k p : ℕ} [NeZero p] (s : Fin k → ZMod p) (d : ℕ) :
    (natSTensor p (List.ofFn fun i => (s i).val) d).map (Nat.cast : ℕ → ZMod p) = sTensor s d := by
  induction d with
  | zero => simp [natSTensor, sTensor]
  | succ d ih =>
    rw [natSTensor, map_natCast_natKronMod, ih, map_natCast_natSVec, sTensor]

private theorem map_natCast_natLiftCt (k p m : ℕ) (c : List ℕ) :
    (natLiftCt k p m c).map (Nat.cast : ℕ → ZMod p) =
      liftCt k m (c.map Nat.cast) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [natLiftCt, map_natCast_natKronMod, ih, liftCt]
    simp [unitVec]

/-- `natEvalExpr` followed by casting to `ZMod p` equals `evalCt`. -/
theorem map_natCast_natEvalExpr {l k p : ℕ} [NeZero p] (e : ArithExpr l)
    (cts : Fin l → List ℕ) :
    (natEvalExpr k p e (List.ofFn cts)).map (Nat.cast : ℕ → ZMod p) =
      evalCt k e (fun i => (cts i).map Nat.cast) := by
  induction e with
  | const c =>
    simp [natEvalExpr, evalCt, ZMod.toNat_emod_eq_val]
  | var i =>
    simp [natEvalExpr, evalCt, List.getD_eq_getElem?_getD, i.isLt]
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [natEvalExpr, evalCt, map_natCast_natAddCtMod, map_natCast_natLiftCt, ih₁, ih₂]
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [natEvalExpr, evalCt, map_natCast_natKronMod, ih₁, ih₂]

/-- `natDec` cast to `ZMod t` equals `dec t` whenever `0 < p` and `0 < t`. -/
theorem natCast_natDec {k p t d : ℕ} [NeZero p] [NeZero t] (s : Fin k → ZMod p) (c : List ℕ) :
    (natDec p t d (List.ofFn fun i => (s i).val) c : ZMod t) =
      dec t s d (c.map Nat.cast) := by
  have hpos : 0 < p := NeZero.pos p
  have htpos : 0 < t := NeZero.pos t
  set v := natDotMod p c (natSTensor p (List.ofFn fun i => (s i).val) d)
  have hvlt : v < p := Nat.mod_lt _ hpos
  have hvcast : (v : ZMod p) = phase s d (c.map Nat.cast) := by
    rw [phase, ← map_natCast_natSTensor s d, ← natCast_natDotMod]
  have hval : (phase s d (c.map Nat.cast)).val = v := by
    rw [← hvcast, ZMod.val_natCast, Nat.mod_eq_of_lt hvlt]
  have hmin : (phase s d (c.map Nat.cast)).valMinAbs =
      if 2 * v ≤ p then (v : ℤ) else (v : ℤ) - p := by
    rw [← hvcast]
    refine (ZMod.valMinAbs_spec _ _).mpr ⟨?_, Set.mem_Ioc.mpr ?_⟩
    · split_ifs <;> simp
    · split_ifs <;> omega
  change ((if decide (2 * v ≤ p) then v % t else (t - (p - v) % t) % t : ℕ) : ZMod t) =
    ((phase s d (c.map Nat.cast)).valMinAbs : ZMod t)
  rw [hmin]
  by_cases hle : 2 * v ≤ p
  · simp [hle]
  · have hmodlt : (p - v) % t ≤ t := (Nat.mod_lt _ htpos).le
    simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, ZMod.natCast_mod,
      Nat.cast_sub hmodlt, ZMod.natCast_self, zero_sub, Int.cast_sub, Int.cast_natCast]
    rw [Nat.cast_sub hvlt.le]
    ring

/-! ### Polynomial-time and strict-PPT certificates -/

/-- Binary encoding for a modulus paired with two residue lists `(p, (u, v))`. -/
private abbrev encModVecPair : (ℕ × List ℕ × List ℕ) ↪ List Bool :=
  encProd encNat (encProd (encList encNat) (encList encNat))

open ComputableInPolyTime in
private theorem computableInPolyTime_natAddCtMod :
    ComputableInPolyTime (fun x : ℕ × List ℕ × List ℕ => natAddCtMod x.1 x.2.1 x.2.2)
      encModVecPair (encList encNat) := by
  unfold natAddCtMod
  have hp := fst encNat (encProd (encList encNat) (encList encNat))
  have hlists := snd encNat (encProd (encList encNat) (encList encNat))
  have hzip := (zip encNat encNat).comp hlists
  refine mapWithInput hzip ?_
  have h1 := fst encModVecPair (encProd encNat encNat)
  have h2 := snd encModVecPair (encProd encNat encNat)
  exact binary_mod' (binary_add' ((fst encNat encNat).comp' h2) ((snd encNat encNat).comp' h2))
    (hp.comp' h1)

open ComputableInPolyTime in
private theorem computableInPolyTime_natKronMod :
    ComputableInPolyTime (fun x : ℕ × List ℕ × List ℕ => natKronMod x.1 x.2.1 x.2.2)
      encModVecPair (encList encNat) := by
  unfold natKronMod
  have hp := fst encNat (encProd (encList encNat) (encList encNat))
  have hlists := snd encNat (encProd (encList encNat) (encList encNat))
  have hu := (fst (encList encNat) (encList encNat)).comp' hlists
  have hv := (snd (encList encNat) (encList encNat)).comp' hlists
  refine flatMapWithInput hu ?_
  have h1 := fst encModVecPair encNat
  have ha := snd encModVecPair encNat
  refine mapWithInput (hv.comp' h1) ?_
  have h2 := fst (encProd encModVecPair encNat) encNat
  have hb := snd (encProd encModVecPair encNat) encNat
  exact binary_mod' (binary_mul' (ha.comp' h2) hb) ((hp.comp' h1).comp' h2)

open ComputableInPolyTime in
private theorem computableInPolyTime_natDotMod :
    ComputableInPolyTime (fun x : ℕ × List ℕ × List ℕ => natDotMod x.1 x.2.1 x.2.2)
      encModVecPair encNat := by
  unfold natDotMod
  have hp := fst encNat (encProd (encList encNat) (encList encNat))
  have hlists := snd encNat (encProd (encList encNat) (encList encNat))
  refine binary_mod' (binary_sum.comp' (mapWithInput ((zip encNat encNat).comp hlists) ?_)) hp
  have h2 := snd encModVecPair (encProd encNat encNat)
  exact binary_mul' ((fst encNat encNat).comp' h2) ((snd encNat encNat).comp' h2)

open ComputableInPolyTime in
private theorem computableInPolyTime_natLiftCt (m : ℕ) :
    ComputableInPolyTime (fun x : ℕ × ℕ × List ℕ => natLiftCt x.1 x.2.1 m x.2.2)
      (encProd encUnary (encProd encNat (encList encNat))) (encList encNat) := by
  induction m with
  | zero => exact (snd encNat (encList encNat)).comp' (snd encUnary _)
  | succ m ih =>
    have hk := fst encUnary (encProd encNat (encList encNat))
    have hp := (fst encNat (encList encNat)).comp' (snd encUnary _)
    have hunit : ComputableInPolyTime
        (fun x : ℕ × ℕ × List ℕ => (1 % x.2.1) :: List.replicate x.1 0)
        (encProd encUnary (encProd encNat (encList encNat))) (encList encNat) :=
      (cons encNat).comp ((binary_mod' (const 1) hp).prod (replicate hk (const 0)))
    exact computableInPolyTime_natKronMod.comp (hp.prod (ih.prod hunit))

open ComputableInPolyTime in
/-- **Polynomial-time constant-degree `Eval`**: for any fixed arithmetic expression
`e : ArithExpr l`, `natEvalExpr k p e cts` is `ComputableInPolyTime` in `(k, p, cts)`. -/
theorem computableInPolyTime_natEvalExpr {l : ℕ} (e : ArithExpr l) :
    ComputableInPolyTime (fun x : ℕ × ℕ × List (List ℕ) => natEvalExpr x.1 x.2.1 e x.2.2)
      (encProd encUnary (encProd encNat (encList (encList encNat)))) (encList encNat) := by
  have hk := fst encUnary (encProd encNat (encList (encList encNat)))
  have hp := (fst encNat (encList (encList encNat))).comp' (snd encUnary _)
  have hcts := (snd encNat (encList (encList encNat))).comp' (snd encUnary _)
  induction e with
  | const c =>
    exact (cons encNat).comp ((intBin_emodNat' (const c) hp).prod (const []))
  | var i =>
    exact listGetDWithInput hcts (const i.val) []
  | add e₁ e₂ ih₁ ih₂ =>
    let d := max e₁.degree e₂.degree
    have hl₁ := (computableInPolyTime_natLiftCt (d - e₁.degree)).comp (hk.prod (hp.prod ih₁))
    have hl₂ := (computableInPolyTime_natLiftCt (d - e₂.degree)).comp (hk.prod (hp.prod ih₂))
    exact computableInPolyTime_natAddCtMod.comp (hp.prod (hl₁.prod hl₂))
  | mul e₁ e₂ ih₁ ih₂ =>
    exact computableInPolyTime_natKronMod.comp (hp.prod (ih₁.prod ih₂))

open ComputableInPolyTime in
/-- **Polynomial-time constant-degree `Dec`**: for any fixed constant degree `d`,
`natDec p t d s c` is `ComputableInPolyTime` in `(p, t, s, c)`. -/
theorem computableInPolyTime_natDec (d : ℕ) :
    ComputableInPolyTime (fun x : ℕ × ℕ × List ℕ × List ℕ => natDec x.1 x.2.1 d x.2.2.1 x.2.2.2)
      (encProd encNat (encProd encNat (encProd (encList encNat) (encList encNat)))) encNat := by
  have hp := fst encNat (encProd encNat (encProd (encList encNat) (encList encNat)))
  have h234 := snd encNat (encProd encNat (encProd (encList encNat) (encList encNat)))
  have ht := (fst encNat (encProd (encList encNat) (encList encNat))).comp' h234
  have h34 := (snd encNat (encProd (encList encNat) (encList encNat))).comp' h234
  have hs := (fst (encList encNat) (encList encNat)).comp' h34
  have hc := (snd (encList encNat) (encList encNat)).comp' h34
  have hsVec : ComputableInPolyTime
      (fun x : ℕ × ℕ × List ℕ × List ℕ => natSVec x.1 x.2.2.1)
      (encProd encNat (encProd encNat (encProd (encList encNat) (encList encNat))))
      (encList encNat) := by
    unfold natSVec
    refine (cons encNat).comp ((binary_mod' (const 1) hp).prod (mapWithInput hs ?_))
    have h1 := fst (encProd encNat (encProd encNat (encProd (encList encNat) (encList encNat))))
      encNat
    have hx := snd (encProd encNat (encProd encNat (encProd (encList encNat) (encList encNat))))
      encNat
    exact binary_mod' (binary_sub' (hp.comp' h1) (binary_mod' hx (hp.comp' h1))) (hp.comp' h1)
  have hsTens : ∀ n, ComputableInPolyTime
      (fun x : ℕ × ℕ × List ℕ × List ℕ => natSTensor x.1 x.2.2.1 n)
      (encProd encNat (encProd encNat (encProd (encList encNat) (encList encNat))))
      (encList encNat) := by
    intro n
    induction n with
    | zero => exact (cons encNat).comp ((binary_mod' (const 1) hp).prod (const []))
    | succ n ih => exact computableInPolyTime_natKronMod.comp (hp.prod (ih.prod hsVec))
  have hv := computableInPolyTime_natDotMod.comp (hp.prod (hc.prod (hsTens d)))
  unfold natDec
  exact (binary_le' (binary_mul' (const 2) hv) hp).ite
    (binary_mod' hv ht)
    (binary_mod' (binary_sub' ht (binary_mod' (binary_sub' hp hv) ht)) ht)

/-- Strict-PPT key generation: draw `k` approximately uniform residues modulo `p` via
`ProbComp.sampleModNat (p.size + prec) p`. -/
@[expose] noncomputable def keyGen (k p prec : ℕ) : ProbComp (List ℕ) :=
  OracleComp.replicate k (ProbComp.sampleModNat (p.size + prec) p)

/-- Strict-PPT single-plaintext encryption producing `(⟨a, s⟩ + t * e + μ mod p) :: a`. -/
@[expose] noncomputable def encOne (k p t prec : ℕ) (noise : ProbComp (ZMod p)) (s : List ℕ)
    (μ : ℕ) : ProbComp (List ℕ) := do
  let a ← OracleComp.replicate k (ProbComp.sampleModNat (p.size + prec) p)
  let e ← noise
  return ((natDotMod p a s + t * e.val + μ) % p) :: a

/-- Strict-PPT multi-plaintext encryption of a list of plaintexts under a shared secret key `s`. -/
@[expose] noncomputable def encVec (k p t prec : ℕ) (noise : ProbComp (ZMod p)) (s : List ℕ)
    (μs : List ℕ) : ProbComp (List (List ℕ)) :=
  μs.mapM (encOne k p t prec noise s)

/-- `keyGen` is uniformly strict PPT for polynomially computable `(k, p, prec)`. -/
theorem isPPTOn_keyGen {α : Type} {encIn : α ↪ List Bool} {k p prec : α → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hp : ComputableInPolyTime p encIn encNat)
    (hprec : ComputableInPolyTime prec encIn encUnary) :
    IsPPTOn encIn (encList encNat) (fun a => keyGen (k a) (p a) (prec a)) :=
  (isPPTOn_sampleModNat
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.binary_size.comp' hp) hprec)
    hp).replicate hk

private theorem isPPTOn_noiseVal {q : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : BoundedPrimeNoise q) :
    IsPPTOn encUnary encNat (fun κ => (fun z : ZMod (q κ) => z.val) <$> noise.sample κ) := by
  obtain ⟨_, _, hdecNat⟩ := Decoder.nat.computable
  have hdec : ComputableInPolyTime (fun w : List Bool => Decoder.nat.decode w.tail)
      encBits encNat :=
    hdecNat.computableInPolyTime.comp
      (ComputableInPolyTime.bitsDropWithInput ComputableInPolyTime.id'
        (ComputableInPolyTime.const 1) |>.of_enc_eq fun w => by cases w <;> rfl)
  refine (noise.sample_ppt.map hdec).congr fun κ => ?_
  simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def]
  congr 1 with z : 1
  simp only [PrimeLWE.encZMod, Function.Embedding.coeFn_mk, ZMod.cast_eq_val,
    Turing.MultiTapeTM.encIntBin_apply, Int.natAbs_natCast, List.tail_cons]
  exact Decoder.nat.decode_enc z.val

private theorem isPPTOn_encOne_on {α : Type} {encIn : α ↪ List Bool}
    {q k t prec : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))] (noise : BoundedPrimeNoise q)
    {idx : α → ℕ} {s : α → List ℕ} {μ : α → ℕ}
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    (hs : ComputableInPolyTime s encIn (encList encNat))
    (hμ : ComputableInPolyTime μ encIn encNat) :
    IsPPTOn encIn (encList encNat)
      (fun x => encOne (k (idx x)) (q (idx x)) (t (idx x)) (prec (idx x))
        (noise.sample (idx x)) (s x) (μ x)) := by
  have ha := isPPTOn_keyGen (hk.comp' hidx) (hq.comp' hidx) (hprec.comp' hidx)
  have hnv := (isPPTOn_noiseVal noise).preprocess hidx
  have hae := ha.bind_with
    (second := fun (x : α) (a : List ℕ) =>
      (fun ev => (a, ev)) <$> ((fun z : ZMod (q (idx x)) => z.val) <$> noise.sample (idx x)))
    ((hnv.preprocess (ComputableInPolyTime.fst encIn (encList encNat))).map_with
      ((ComputableInPolyTime.snd encIn (encList encNat)).comp'
        (ComputableInPolyTime.fst (encProd encIn (encList encNat)) encNat) |>.prod
        (ComputableInPolyTime.snd (encProd encIn (encList encNat)) encNat)))
  open ComputableInPolyTime in
  have hpost : ComputableInPolyTime
      (fun y : α × List ℕ × ℕ =>
        ((natDotMod (q (idx y.1)) y.2.1 (s y.1) + t (idx y.1) * y.2.2 + μ y.1) %
          q (idx y.1)) :: y.2.1)
      (encProd encIn (encProd (encList encNat) encNat)) (encList encNat) := by
    have hx := fst encIn (encProd (encList encNat) encNat)
    have hi := hidx.comp' hx
    have hpa := (fst (encList encNat) encNat).comp' (snd encIn _)
    have hpe := (snd (encList encNat) encNat).comp' (snd encIn _)
    have hdot := computableInPolyTime_natDotMod.comp ((hq.comp' hi).prod (hpa.prod (hs.comp' hx)))
    have hhead := binary_mod'
      (binary_add' (binary_add' hdot (binary_mul' (ht.comp' hi) hpe)) (hμ.comp' hx)) (hq.comp' hi)
    exact (cons encNat).comp (hhead.prod hpa)
  refine (hae.map_with
    (f := fun x ae =>
      ((natDotMod (q (idx x)) ae.1 (s x) + t (idx x) * ae.2 + μ x) % q (idx x)) :: ae.1)
    hpost).congr fun x => ?_
  simp only [encOne, keyGen, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]

/-- `encOne` is uniformly strict PPT in `κ : ℕ`. -/
theorem isPPTOn_encOne {q k t prec : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : BoundedPrimeNoise q) {s : ℕ → List ℕ} {μ : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary (encList encNat))
    (hμ : ComputableInPolyTime μ encUnary encNat) :
    IsPPTOn encUnary (encList encNat)
      (fun κ => encOne (k κ) (q κ) (t κ) (prec κ) (noise.sample κ) (s κ) (μ κ)) :=
  isPPTOn_encOne_on noise ComputableInPolyTime.id' hk hq ht hprec hs hμ

/-- `encVec` is uniformly strict PPT for polynomially computable plaintext lists `μs`. -/
theorem isPPTOn_encVec {q k t prec : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : BoundedPrimeNoise q) {s : ℕ → List ℕ} {μs : ℕ → List ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary (encList encNat))
    (hμs : ComputableInPolyTime μs encUnary (encList encNat)) :
    IsPPTOn encUnary (encList (encList encNat))
      (fun κ => encVec (k κ) (q κ) (t κ) (prec κ) (noise.sample κ) (s κ) (μs κ)) :=
  (isPPTOn_encOne_on noise (ComputableInPolyTime.fst encUnary encNat) hk hq ht hprec
    (hs.comp' (ComputableInPolyTime.fst encUnary encNat))
    (ComputableInPolyTime.snd encUnary encNat)).mapMWith hμs

/-- Strict-PPT key generation followed by encryption of `μs` encoded via
`PrimeLWE.encodeNatRows`. -/
@[expose] noncomputable def pptEncVec (k p t prec : ℕ) (noise : ProbComp (ZMod p)) (μs : List ℕ) :
    ProbComp (List Bool) := do
  let s ← keyGen k p prec
  let rows ← encVec k p t prec noise s μs
  return PrimeLWE.encodeNatRows rows

/-- `pptEncVec` is uniformly strict PPT for polynomially computable parameters and plaintexts. -/
theorem isPPTOn_pptEncVec {q k t prec : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : BoundedPrimeNoise q) {μs : ℕ → List ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    (hμs : ComputableInPolyTime μs encUnary (encList encNat)) :
    IsPPTOn encUnary encBits
      (fun κ => pptEncVec (k κ) (q κ) (t κ) (prec κ) (noise.sample κ) (μs κ)) := by
  have hkg := isPPTOn_keyGen hk hq hprec
  have henc : IsPPTOn (encProd encUnary (encList encNat)) (encList (encList encNat))
      (fun p : ℕ × List ℕ => encVec (k p.1) (q p.1) (t p.1) (prec p.1) (noise.sample p.1)
        p.2 (μs p.1)) :=
    (isPPTOn_encOne_on noise
      ((ComputableInPolyTime.fst encUnary (encList encNat)).comp'
        (ComputableInPolyTime.fst (encProd encUnary (encList encNat)) encNat))
      hk hq ht hprec
      ((ComputableInPolyTime.snd encUnary (encList encNat)).comp'
        (ComputableInPolyTime.fst (encProd encUnary (encList encNat)) encNat))
      (ComputableInPolyTime.snd (encProd encUnary (encList encNat)) encNat)).mapMWith
      (hμs.comp' (ComputableInPolyTime.fst encUnary (encList encNat)))
  refine ((hkg.bind_with
    (second := fun κ s => encVec (k κ) (q κ) (t κ) (prec κ) (noise.sample κ) s (μs κ))
    henc).map (computableInPolyTime_encodeNatRows ComputableInPolyTime.id')).congr fun κ => ?_
  simp only [pptEncVec, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map, PMF.bind_bind, Function.comp_def]

/-! ### Ideal-coin and strict-PPT ensembles and sub-exponential semantic security -/

/-- Ideal-coin multi-message BV11 ciphertext matrix `[A *ᵥ s + t • e + μ | A]`. -/
@[expose] noncomputable def idealEncVecLaw (k L p t : ℕ) [Fact (Nat.Prime p)]
    (noise : PMF (ZMod p)) (μ : Fin L → ZMod p) :
    PMF (Matrix (Fin L) (Fin (k + 1)) (ZMod p)) := do
  let s ← PMF.uniformOfFintype (Fin k → ZMod p)
  let A ← PMF.uniformOfFintype (Matrix (Fin L) (Fin k) (ZMod p))
  let e ← PMF.pi fun _ : Fin L => noise
  return LWE.augmentedMatrix A (A *ᵥ s + (t : ZMod p) • e + μ)

/-- Encoded ideal-coin multi-message BV11 encryption ensemble. -/
@[expose] noncomputable def idealEncVecEnsemble (k L p t : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : (κ : ℕ) → PMF (ZMod (p κ))) (μ : (κ : ℕ) → Fin (L κ) → ZMod (p κ)) (κ : ℕ) :
    PMF (List Bool) :=
  (idealEncVecLaw (k κ) (L κ) (p κ) (t κ) (noise κ) (μ κ)).map
    (encMatrix (L κ) (k κ + 1) (p κ))

/-- Encoded strict-PPT multi-message BV11 encryption ensemble. -/
@[expose] noncomputable def pptEncVecEnsemble (k L p t prec : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : BoundedPrimeNoise p) (μ : (κ : ℕ) → Fin (L κ) → ZMod (p κ)) (κ : ℕ) :
    PMF (List Bool) :=
  ProbComp.eval (pptEncVec (k κ) (p κ) (t κ) (prec κ) (noise.sample κ)
    (List.ofFn fun i => (μ κ i).val))

private structure ScaleShiftAux where
  L : ℕ
  k : ℕ
  t : ℕ
  p : ℕ
  μs : List ℕ

private enc_structure encScaleShiftAux : ScaleShiftAux where
  L : encUnary,
  k : encUnary,
  t : encNat,
  p : encNat,
  μs : (encList encNat)

private def scaleShiftRows (aux : ScaleShiftAux) (rows : List (List ℕ)) : List (List ℕ) :=
  (List.range aux.L).map fun i =>
    let row := rows.getD i []
    ((aux.t * row.getD 0 0 + aux.μs.getD i 0) % aux.p) ::
      (List.range aux.k).map fun j => (aux.t * row.getD (j + 1) 0) % aux.p

private def scaleShiftWord (x : ScaleShiftAux × List Bool) : List Bool :=
  encodeNatRows (scaleShiftRows x.1 (decodeZModRows x.1.p x.2))

private theorem computableInPolyTime_scaleShiftWord :
    ComputableInPolyTime scaleShiftWord (encProd encScaleShiftAux encBits) encBits := by
  open ComputableInPolyTime in
  unfold scaleShiftWord scaleShiftRows
  have haux := fst encScaleShiftAux encBits
  have hp := encScaleShiftAux_p_polyTime haux
  have hrows := computableInPolyTime_decodeZModRows hp (snd encScaleShiftAux encBits)
  refine computableInPolyTime_encodeNatRows
    (mapWithInput (unary_range' (encScaleShiftAux_L_polyTime haux)) ?_)
  have hI1 := fst (encProd encScaleShiftAux encBits) encUnary
  have hi := snd (encProd encScaleShiftAux encBits) encUnary
  have hauxI := haux.comp' hI1
  have hrow := listGetDWithInput (hrows.comp' hI1) hi []
  have hhead := binary_mod'
    (binary_add'
      (binary_mul' (encScaleShiftAux_t_polyTime hauxI) (listGetDWithInput hrow (const 0) 0))
      (listGetDWithInput (encScaleShiftAux_μs_polyTime hauxI) hi 0))
    (encScaleShiftAux_p_polyTime hauxI)
  refine (cons encNat).comp
    (hhead.prod (mapWithInput (unary_range' (encScaleShiftAux_k_polyTime hauxI)) ?_))
  have hJ1 := fst (encProd (encProd encScaleShiftAux encBits) encUnary) encUnary
  have hj := snd (encProd (encProd encScaleShiftAux encBits) encUnary) encUnary
  exact binary_mod'
    (binary_mul' (encScaleShiftAux_t_polyTime (hauxI.comp' hJ1))
      (listGetDWithInput (hrow.comp' hJ1) (unary_add' hj (const 1)) 0))
    (encScaleShiftAux_p_polyTime (hauxI.comp' hJ1))

private theorem scaleShiftWord_eq_encMatrix {k L p t : ℕ} [Fact (Nat.Prime p)]
    (μ : Fin L → ZMod p) (A : Matrix (Fin L) (Fin k) (ZMod p)) (b : Fin L → ZMod p) :
    scaleShiftWord
        ({ L, k, t := t % p, p, μs := List.ofFn fun i => (μ i).val },
          encMatrix L (k + 1) p (LWE.augmentedMatrix A b)) =
      encMatrix L (k + 1) p
        (LWE.augmentedMatrix ((t : ZMod p) • A) ((t : ZMod p) • b + μ)) := by
  have hpp : 0 < p := (Fact.out : Nat.Prime p).pos
  unfold scaleShiftWord
  rw [decodeZModRows_encMatrix]
  refine encodeNatRows_eq_encMatrix _ _ (by simp [scaleShiftRows]) (fun row hrow => ?_) ?_
  · dsimp only [scaleShiftRows] at hrow
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrow
    refine ⟨by simp, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.mod_lt _ hpp
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      exact Nat.mod_lt _ hpp
  · intro i col
    simp only [scaleShiftRows, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
    refine Fin.cases ?_ (fun j => ?_) col
    · simp [i.isLt, LWE.augmentedMatrix]
    · simp only [Fin.val_succ, List.getElem?_cons_succ, List.getElem?_map,
        List.getElem?_range j.isLt, Option.map_some, Option.getD_some, List.getElem?_ofFn,
        i.isLt, Nat.succ_lt_succ j.isLt, ↓reduceDIte, ZMod.natCast_mod, Nat.cast_mul,
        ZMod.natCast_zmod_val, LWE.augmentedMatrix]
      change (t : ZMod p) * Fin.cons (α := fun _ => ZMod p) (b i) (A i) j.succ =
        (t : ZMod p) * A i j
      rw [Fin.cons_succ]

private theorem idealEncVecLaw_eq_map_publicMatrix {k L p t : ℕ} [Fact (Nat.Prime p)]
    (hcop : Nat.Coprime t p) (noise : PMF (ZMod p)) (μ : Fin L → ZMod p) :
    (idealEncVecLaw k L p t noise μ).map (encMatrix L (k + 1) p) =
      ((LWE.publicMatrixLaw k L noise).map (encMatrix L (k + 1) p)).map fun bs =>
        scaleShiftWord ({ L, k, t := t % p, p, μs := List.ofFn fun i => (μ i).val }, bs) := by
  have hpub (A : Matrix (Fin L) (Fin k) (ZMod p)) (s : Fin k → ZMod p) (e : Fin L → ZMod p) :
      LWE.publicMatrix A s e = LWE.augmentedMatrix A (A *ᵥ s + e) := rfl
  simp only [idealEncVecLaw, LWE.publicMatrixLaw, hpub, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
    scaleShiftWord_eq_encMatrix]
  congr 1 with s : 1
  relabel_uniform ← (MulAction.toPerm (ZMod.unitOfCoprime t hcop)) with A
  simp only [MulAction.toPerm_apply, Units.smul_def, ZMod.coe_unitOfCoprime, smul_add,
    Matrix.smul_mulVec]

private theorem uniform_eq_map_scaleShift {k L p t : ℕ} [Fact (Nat.Prime p)]
    (hcop : Nat.Coprime t p) (μ : Fin L → ZMod p) :
    (PMF.uniformOfFintype (Matrix (Fin L) (Fin (k + 1)) (ZMod p))).map
        (encMatrix L (k + 1) p) =
      ((PMF.uniformOfFintype (Matrix (Fin L) (Fin (k + 1)) (ZMod p))).map
        (encMatrix L (k + 1) p)).map fun bs =>
          scaleShiftWord ({ L, k, t := t % p, p, μs := List.ofFn fun i => (μ i).val }, bs) := by
  rw [← LWE.uniformOfFintype_augmentedMatrix]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, scaleShiftWord_eq_encMatrix]
  relabel_uniform ← (MulAction.toPerm (ZMod.unitOfCoprime t hcop)) with A
  relabel_uniform ← ((MulAction.toPerm (ZMod.unitOfCoprime t hcop)).trans (Equiv.addRight μ)) with b

private def scaleShiftAuxMaxLen (L k p : ℕ) : ℕ :=
  2 * L + 1 + (2 * k + 1 + (2 * p.size + 1 + (2 * p.size + 1 + L * (2 * p.size + 1))))

private theorem length_encScaleShiftAux_le {L k t p : ℕ} [Fact (Nat.Prime p)]
    (μ : Fin L → ZMod p) :
    (encScaleShiftAux { L, k, t := t % p, p, μs := List.ofFn fun i => (μ i).val }).length ≤
      scaleShiftAuxMaxLen L k p := by
  have hμ : (encList encNat (List.ofFn fun i => (μ i).val)).length ≤ L * (2 * p.size + 1) := by
    refine length_encList_le_mul encNat (by simp) fun v hv => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    rw [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le_size (ZMod.val_lt (μ i)).le
  have ht : (t % p).size ≤ p.size :=
    Nat.size_le_size (Nat.mod_lt _ (Fact.out : Nat.Prime p).pos).le
  rw [encScaleShiftAux_apply]
  simp only [encScaleShiftAuxFields, scaleShiftAuxMaxLen, Turing.MultiTapeTM.encProd_apply,
    List.length_append, length_delimit, encUnary_apply, List.length_replicate,
    Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len]
  omega

private theorem length_scaleShiftWord_le {k L p t : ℕ} [Fact (Nat.Prime p)]
    (μ : Fin L → ZMod p) (M : Matrix (Fin L) (Fin (k + 1)) (ZMod p)) :
    (scaleShiftWord ({ L, k, t := t % p, p, μs := List.ofFn fun i => (μ i).val },
      encMatrix L (k + 1) p M)).length ≤ encMatrixMaxLen L (k + 1) p := by
  let A : Matrix (Fin L) (Fin k) (ZMod p) := fun i j => M i j.succ
  let b : Fin L → ZMod p := fun i => M i 0
  have hM : M = LWE.augmentedMatrix A b := (LWE.augmentedMatrixEquiv.apply_symm_apply M).symm
  rw [hM, scaleShiftWord_eq_encMatrix]
  exact length_encMatrix_le _

/-- Under `SubExpPrimeDecisionLWE`, ideal-coin multi-message BV11 ciphertexts are
`SubExpCircuitIndistinguishable` from `PrimeLWE.uniformEnsemble` for any polynomially bounded
message count `L`, coprime plaintext modulus schedule `t`, and arbitrary message schedule `μ`. -/
theorem idealEncVec_subExp_uniform_of_subExpPrimeDecisionLWE {p k L t : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (p κ))] {noise : BoundedPrimeNoise p} {ε : ℝ}
    (h : SubExpPrimeDecisionLWE p k noise ε)
    (hL : PolynomiallyBounded L)
    (hcop : ∀ κ, Nat.Coprime (t κ) (p κ))
    (μ : (κ : ℕ) → Fin (L κ) → ZMod (p κ)) :
    SubExpCircuitIndistinguishable (fun κ => encMatrixMaxLen (L κ) (k κ + 1) (p κ))
      (idealEncVecEnsemble k L p t noise.law μ)
      (uniformEnsemble k L p) := by
  have ⟨_, _, hk, hratio, _, _, hsec⟩ := h
  obtain ⟨wIn, hwIn, hind⟩ := hsec L hL
  have hpsize := polynomiallyBounded_size_of_subExpRatio hk noise.bound_poly hratio
  have hwOut : PolynomiallyBounded (fun κ => encMatrixMaxLen (L κ) (k κ + 1) (p κ)) :=
    polynomiallyBounded_encMatrixMaxLen hL (by fun_prop) hpsize
  have hauxPoly : PolynomiallyBounded (fun κ => scaleShiftAuxMaxLen (L κ) (k κ) (p κ)) := by
    unfold scaleShiftAuxMaxLen; fun_prop
  have hhyb := subExp_of_polyHybrid (encAux := encScaleShiftAux)
    (H := fun κ j => if j = 0 then idealEncVecEnsemble k L p t noise.law μ κ
      else uniformEnsemble k L p κ)
    (μ := fun κ _ => PMF.pure
      { L := L κ, k := k κ, t := t κ % p κ, p := p κ, μs := List.ofFn fun i => (μ κ i).val })
    (F := scaleShiftWord)
    computableInPolyTime_scaleShiftWord hind hwIn hwOut
    (by fun_prop : PolynomiallyBounded fun _ => 1) hauxPoly
    (fun κ bs hbs => by
      obtain ⟨M, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
      exact length_encMatrix_le M)
    (fun κ _ _ a ha => by
      rw [(PMF.mem_support_pure_iff _ _).mp ha]
      exact length_encScaleShiftAux_le (μ κ))
    (fun κ j hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      refine ⟨?_, ?_⟩
      · simpa only [↓reduceIte, PMF.pure_bind, idealEncVecEnsemble, realEnsemble] using
          idealEncVecLaw_eq_map_publicMatrix (hcop κ) (noise.law κ) (μ κ)
      · simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, PMF.pure_bind,
          uniformEnsemble] using uniform_eq_map_scaleShift (k := k κ) (hcop κ) (μ κ))
    (fun κ _ _ a ha => by
      rw [(PMF.mem_support_pure_iff _ _).mp ha]
      exact ⟨fun bs hbs => by
          obtain ⟨M, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
          exact length_scaleShiftWord_le (μ κ) M,
        fun bs hbs => by
          obtain ⟨M, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
          exact length_scaleShiftWord_le (μ κ) M⟩)
  simpa only [↓reduceIte, one_ne_zero] using hhyb.subExp

/-- Under `SubExpPrimeDecisionLWE`, ideal-coin multi-message BV11 ciphertexts for any two plaintext
schedules `μ₀, μ₁` are `SubExpCircuitIndistinguishable`. -/
theorem idealEncVec_semanticSecurity_subExp_of_subExpPrimeDecisionLWE {p k L t : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (p κ))] {noise : BoundedPrimeNoise p} {ε : ℝ}
    (h : SubExpPrimeDecisionLWE p k noise ε)
    (hL : PolynomiallyBounded L)
    (hcop : ∀ κ, Nat.Coprime (t κ) (p κ))
    (μ₀ μ₁ : (κ : ℕ) → Fin (L κ) → ZMod (p κ)) :
    SubExpCircuitIndistinguishable (fun κ => encMatrixMaxLen (L κ) (k κ + 1) (p κ))
      (idealEncVecEnsemble k L p t noise.law μ₀)
      (idealEncVecEnsemble k L p t noise.law μ₁) :=
  (idealEncVec_subExp_uniform_of_subExpPrimeDecisionLWE h hL hcop μ₀).trans
    (idealEncVec_subExp_uniform_of_subExpPrimeDecisionLWE h hL hcop μ₁).symm

private theorem closeTo_eval_replicate_sampleModNat {k p prec : ℕ} [NeZero p] :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate k (ProbComp.sampleModNat (p.size + prec) p))).map
        fun xs => fun i : Fin k => (xs.getD i.val 0 : ZMod p))
      (PMF.uniformOfFintype (Fin k → ZMod p))
      ((k : ℝ≥0∞) / 2 ^ prec) := by
  have hlhs :
      ((ProbComp.eval (OracleComp.replicate k (ProbComp.sampleModNat (p.size + prec) p))).map
        fun xs => fun i : Fin k => (xs.getD i.val 0 : ZMod p)) =
      PMF.iid ((ProbComp.eval (ProbComp.sampleModNat (p.size + prec) p)).map
        (Nat.cast : ℕ → ZMod p)) k := by
    rw [ProbComp.eval_replicate_iid, PMF.map_comp, PMF.iid_map]
    congr 1 with v : 1
    funext i
    simp [List.getD_eq_getElem?_getD, i.isLt]
  rw [hlhs, ← PMF.iid_uniformOfFintype, ← mul_one_div]
  exact (closeTo_uniform_sampleModNat_residue p prec).symm.iid k

private theorem mem_support_replicate_sampleModNat {n p prec : ℕ} [NeZero p]
    {xs : List ℕ}
    (hxs : xs ∈ (ProbComp.eval (OracleComp.replicate n
      (ProbComp.sampleModNat (p.size + prec) p))).support) :
    xs.length = n ∧ ∀ x ∈ xs, x < p := by
  obtain ⟨hlen, hmem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hxs
  exact ⟨hlen, fun x hx => ProbComp.lt_of_mem_support_sampleModNat (NeZero.pos p) (hmem x hx)⟩

private theorem mem_support_encVec {k p t prec : ℕ} [NeZero p]
    (noise : ProbComp (ZMod p)) (s μs : List ℕ) {rs : List (List ℕ)}
    (hrs : rs ∈ (ProbComp.eval (encVec k p t prec noise s μs)).support) :
    rs.length = μs.length ∧ ∀ row ∈ rs, row.length = k + 1 ∧ ∀ x ∈ row, x < p := by
  have hpp : 0 < p := NeZero.pos p
  induction μs generalizing rs with
  | nil =>
    simp only [encVec, List.mapM_nil, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hrs
    subst hrs
    simp
  | cons m ms ih =>
    simp only [encVec, List.mapM_cons, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hrs
    obtain ⟨r0, hr0, rest, hrest, rfl⟩ := hrs
    obtain ⟨hlen, hall⟩ := ih hrest
    simp only [encOne, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr0
    obtain ⟨a, ha, _, _, rfl⟩ := hr0
    obtain ⟨halen, halt⟩ := mem_support_replicate_sampleModNat ha
    refine ⟨by simp [hlen], fun row hrow => ?_⟩
    rcases List.mem_cons.mp hrow with rfl | hrow
    · refine ⟨by simp [halen], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.mod_lt _ hpp
      · exact halt x hx
    · exact hall row hrow

private theorem mem_support_encVec_phase {l k p t prec : ℕ} [NeZero p]
    (samp : ProbComp (ZMod p)) (s : Fin k → ZMod p) (x : Fin l → ℤ) {rows : List (List ℕ)}
    (hrows : rows ∈ (ProbComp.eval (encVec k p t prec samp
      (List.ofFn fun j => (s j).val) (List.ofFn fun i => ((x i : ZMod p)).val))).support) :
    ∃ (cts : Fin l → List ℕ) (r : Fin l → ZMod p),
      rows = List.ofFn cts ∧
      (∀ i, r i ∈ (ProbComp.eval samp).support) ∧
      (∀ i, (cts i).length = k + 1) ∧
      (∀ i, phase s 1 ((cts i).map Nat.cast) = ((x i + t * (r i).valMinAbs : ℤ) : ZMod p)) := by
  induction l generalizing rows with
  | zero =>
    simp only [encVec, List.ofFn_zero, List.mapM_nil, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hrows
    subst hrows
    exact ⟨Fin.elim0, Fin.elim0, rfl, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ l ih =>
    simp only [encVec, List.ofFn_succ, List.mapM_cons, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hrows
    obtain ⟨r0, hr0, rest, hrest, rfl⟩ := hrows
    obtain ⟨cts, r, rfl, hrSupp, hlen, hph⟩ := ih (fun i => x i.succ) hrest
    simp only [encOne, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr0
    obtain ⟨a, ha, e0, he0, rfl⟩ := hr0
    obtain ⟨halen, _⟩ := mem_support_replicate_sampleModNat ha
    let c0 : List ℕ :=
      ((natDotMod p a (List.ofFn fun j => (s j).val) + t * e0.val + ((x 0 : ZMod p)).val) % p) :: a
    refine ⟨Fin.cons c0 cts, Fin.cons e0 r, by simp [List.ofFn_succ, c0],
      fun i => Fin.cases he0 hrSupp i,
      fun i => Fin.cases (by simp [c0, halen]) hlen i,
      fun i => Fin.cases ?_ hph i⟩
    have haEq : a.map (Nat.cast : ℕ → ZMod p) =
        List.ofFn fun j : Fin k => (a.getD j.val 0 : ZMod p) :=
      List.ext_getElem (by simp [halen]) fun j hj _ => by
        have hlt : j < a.length := by simpa only [List.length_map] using hj
        simp [List.getD_eq_getElem?_getD, hlt]
    have hsEq : (List.ofFn fun j => (s j).val).map (Nat.cast : ℕ → ZMod p) = List.ofFn s :=
      List.ext_getElem (by simp) fun _ _ _ => by simp
    have hct : c0.map (Nat.cast : ℕ → ZMod p) =
        freshCt t s (fun j => (a.getD j.val 0 : ZMod p)) (x 0) e0.valMinAbs := by
      simp only [c0, List.map_cons, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_zmod_val, natCast_natDotMod, haEq, hsEq, listDot_ofFn, freshCt,
        ZMod.coe_valMinAbs]
    simp only [Fin.cons_zero, hct, phase_freshCt]

/-- End-to-end BV11 decryption correctness for `keyGen`, `encVec`, `natEvalExpr`, and `natDec`:
for any key `s` in the support of `keyGen` and any ciphertext list `rows` in the support of
`encVec` encrypting `x` with noise supported within `[-B, B]`, evaluating `e` with `natEvalExpr`
and decrypting with `natDec` recovers `e.evalZMod t` whenever `2 * e.phaseBound (M + t * B) < p`. -/
theorem natDec_natEvalExpr_of_mem_support_encVec {l k p t prec M B : ℕ} [NeZero t]
    {samp : ProbComp (ZMod p)} {x : Fin l → ℤ} {s : List ℕ} {rows : List (List ℕ)}
    (e : ArithExpr l)
    (hs : s ∈ (ProbComp.eval (keyGen k p prec)).support)
    (hrows : rows ∈ (ProbComp.eval (encVec k p t prec samp s
      (List.ofFn fun i => ((x i : ZMod p)).val))).support)
    (hx : ∀ i, (x i).natAbs ≤ M)
    (hsamp : ∀ r ∈ (ProbComp.eval samp).support, (ZMod.valMinAbs r).natAbs ≤ B)
    (hbound : 2 * e.phaseBound (M + t * B) < p) :
    (natDec p t e.degree s (natEvalExpr k p e rows) : ZMod t) =
      e.evalZMod t (fun i => (x i : ZMod t)) := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨hslen, hslt⟩ := mem_support_replicate_sampleModNat hs
  let sVecZ : Fin k → ZMod p := fun j => (s.getD j.val 0 : ZMod p)
  have hsEq : s = List.ofFn fun j => (sVecZ j).val := by
    refine List.ext_getElem (by simp [hslen]) fun i hi _ => ?_
    simp only [sVecZ, List.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hslt s[i] (List.getElem_mem hi))]
  rw [hsEq] at hrows ⊢
  obtain ⟨cts, r, rfl, hrSupp, hlen, hph⟩ := mem_support_encVec_phase samp sVecZ x hrows
  rw [natCast_natDec, map_natCast_natEvalExpr]
  exact dec_evalCt sVecZ e (fun i => by simp [hlen i]) hph hx (fun i => hsamp (r i) (hrSupp i))
    hbound

private theorem encodeNatRows_eq_encMatrix_of_encVec {k L p t prec : ℕ} [NeZero p]
    (noise : ProbComp (ZMod p)) (s : List ℕ) (μ : Fin L → ZMod p) {rows : List (List ℕ)}
    (hrows : rows ∈ (ProbComp.eval (encVec k p t prec noise s
      (List.ofFn fun i => (μ i).val))).support) :
    encodeNatRows rows = encMatrix L (k + 1) p
      (fun i col => ((rows.getD i.val []).getD col.val 0 : ZMod p)) := by
  obtain ⟨hlen, hall⟩ := mem_support_encVec noise s _ hrows
  exact encodeNatRows_eq_encMatrix rows _ (by simpa using hlen) hall fun _ _ => rfl

private theorem length_mem_support_pptEncVec {k L p t prec : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : BoundedPrimeNoise p) (μ : (κ : ℕ) → Fin (L κ) → ZMod (p κ)) (κ : ℕ)
    {bs : List Bool} (hbs : bs ∈ (pptEncVecEnsemble k L p t prec noise μ κ).support) :
    bs.length ≤ encMatrixMaxLen (L κ) (k κ + 1) (p κ) := by
  simp only [pptEncVecEnsemble, pptEncVec, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hbs
  obtain ⟨s, _, rows, hrows, rfl⟩ := hbs
  rw [encodeNatRows_eq_encMatrix_of_encVec (noise.sample κ) s (μ κ) hrows]
  exact length_encMatrix_le _

private theorem closeTo_eval_encOne {k p t prec : ℕ} [NeZero p]
    {samp : ProbComp (ZMod p)} {law : PMF (ZMod p)} {δ : ℝ≥0∞}
    (hsamp : CloseTo (ProbComp.eval samp) law δ)
    (s : Fin k → ZMod p) (m : ZMod p) :
    CloseTo
      ((ProbComp.eval (encOne k p t prec samp (List.ofFn fun j => (s j).val) m.val)).map
        fun row => fun col : Fin (k + 1) => (row.getD col.val 0 : ZMod p))
      ((PMF.uniformOfFintype (Fin k → ZMod p)).bind fun a =>
        law.map fun e => Fin.cons (dotProduct a s + (t : ZMod p) * e + m) a)
      ((k : ℝ≥0∞) / 2 ^ prec + δ) := by
  convert (closeTo_eval_replicate_sampleModNat (k := k) (p := p) (prec := prec)).bind fun a _ =>
    hsamp.map (fun e => Fin.cons (α := fun _ => ZMod p)
      (dotProduct a s + (t : ZMod p) * e + m) a) using 1
  simp only [encOne, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind,
    PMF.pure_bind, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun a ha => ?_
  obtain ⟨halen, _⟩ := mem_support_replicate_sampleModNat ha
  congr 1 with e : 1
  congr 1
  funext col
  refine Fin.cases ?_ (fun j => by simp [Fin.cons_succ]) col
  have haEq : a.map (Nat.cast : ℕ → ZMod p) =
      List.ofFn fun j : Fin k => (a.getD j.val 0 : ZMod p) :=
    List.ext_getElem (by simp [halen]) fun i hi _ => by
      simp [List.getD_eq_getElem?_getD, show i < a.length by simpa using hi]
  have hsEq : (List.ofFn fun j => (s j).val).map (Nat.cast : ℕ → ZMod p) = List.ofFn s :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  simp only [Fin.val_zero, List.getD_cons_zero, Fin.cons_zero, ZMod.natCast_mod,
    Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, natCast_natDotMod, haEq, hsEq,
    listDot_ofFn]

private theorem closeTo_eval_encVec_rhs {k L p t : ℕ} [NeZero p]
    (law : PMF (ZMod p)) (s : Fin k → ZMod p) (ms : Fin (L + 1) → ZMod p) :
    (((PMF.uniformOfFintype (Fin k → ZMod p)).bind fun a0 =>
        law.map fun e0 =>
          Fin.cons (dotProduct a0 s + (t : ZMod p) * e0 + ms 0) a0).bind fun r0 =>
      ((PMF.uniformOfFintype (Matrix (Fin L) (Fin k) (ZMod p))).bind fun A =>
        (PMF.pi fun _ : Fin L => law).map fun e =>
          LWE.augmentedMatrix A (A *ᵥ s + (t : ZMod p) • e + fun i => ms i.succ)).map
        fun (M : Matrix (Fin L) (Fin (k + 1)) (ZMod p)) =>
          Matrix.of (Fin.cons (α := fun _ => Fin (k + 1) → ZMod p) r0 (fun i => M i))) =
    ((PMF.uniformOfFintype (Matrix (Fin (L + 1)) (Fin k) (ZMod p))).bind fun A =>
      (PMF.pi fun _ : Fin (L + 1) => law).map fun e =>
        LWE.augmentedMatrix A (A *ᵥ s + (t : ZMod p) • e + ms)) := by
  conv_rhs =>
    rw [← PMF.uniformOfFintype_map_equiv (Matrix.of : (Fin (L + 1) → Fin k → ZMod p) ≃ _),
      ← PMF.pi_uniformOfFintype, PMF.pi_fin_succ, PMF.pi_uniformOfFintype]
  rw [← PMF.uniformOfFintype_map_equiv (Matrix.of : (Fin L → Fin k → ZMod p) ≃ _), PMF.pi_fin_succ]
  pmf_swap with a0 A e0 e
  congr 1
  ext i col
  refine Fin.cases ?_ (fun i' => ?_) i <;>
    refine Fin.cases (by simp [LWE.augmentedMatrix, Matrix.mulVec, dotProduct])
      (fun j => by simp [LWE.augmentedMatrix, Fin.cons_succ]) col

private theorem closeTo_eval_encVec {k L p t prec : ℕ} [NeZero p]
    {samp : ProbComp (ZMod p)} {law : PMF (ZMod p)} {δ : ℝ≥0∞}
    (hsamp : CloseTo (ProbComp.eval samp) law δ)
    (s : Fin k → ZMod p) (ms : Fin L → ZMod p) :
    CloseTo
      ((ProbComp.eval (encVec k p t prec samp
        (List.ofFn fun j => (s j).val) (List.ofFn fun i => (ms i).val))).map
          fun rows => Matrix.of fun (i : Fin L) (col : Fin (k + 1)) =>
            ((rows.getD i.val []).getD col.val 0 : ZMod p))
      ((PMF.uniformOfFintype (Matrix (Fin L) (Fin k) (ZMod p))).bind fun A =>
        (PMF.pi fun _ : Fin L => law).map fun e =>
          LWE.augmentedMatrix A (A *ᵥ s + (t : ZMod p) • e + ms))
      (((L * k : ℕ) : ℝ≥0∞) / 2 ^ prec + (L : ℝ≥0∞) * δ) := by
  induction L with
  | zero =>
    rw [PMF.eq_of_subsingleton
      ((ProbComp.eval (encVec k p t prec samp _ _)).map _)
      ((PMF.uniformOfFintype (Matrix (Fin 0) (Fin k) (ZMod p))).bind _)]
    simpa only [zero_mul, Nat.cast_zero, ENNReal.zero_div, add_zero] using CloseTo.refl _
  | succ L ih =>
    let consRow : (Fin (k + 1) → ZMod p) → Matrix (Fin L) (Fin (k + 1)) (ZMod p) →
        Matrix (Fin (L + 1)) (Fin (k + 1)) (ZMod p) :=
      fun r0 M => Matrix.of (Fin.cons (α := fun _ => Fin (k + 1) → ZMod p) r0 (fun i => M i))
    rw [← closeTo_eval_encVec_rhs (t := t) law s ms]
    convert ((closeTo_eval_encOne (t := t) (prec := prec) hsamp s (ms 0)).bind
      fun r0 _ => (ih fun i => ms i.succ).map (consRow r0)).mono (le_of_eq ?_) using 1
    · simp only [encVec, List.ofFn_succ, List.mapM_cons, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
      congr 1 with r0 : 1; congr 1 with rows : 1; congr 1
      exact Matrix.ext fun i col =>
        Fin.cases (by simp [consRow]) (fun i' => by simp [consRow, Fin.cons_succ]) i
    · rw [Nat.add_mul, one_mul, Nat.cast_add, ENNReal.add_div, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      ac_rfl

/-- **Statistical closeness of strict-PPT `pptEncVecEnsemble` to ideal-coin `idealEncVecEnsemble`**:
the sampling error across the secret key, `L` random masks, and `L` noise draws is at most
`(k κ + L κ * k κ) / 2 ^ (prec κ) + L κ * noise.tvErr κ`. -/
theorem closeTo_pptEncVec_idealEncVec {k L p t prec : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : BoundedPrimeNoise p) (μ : (κ : ℕ) → Fin (L κ) → ZMod (p κ)) (κ : ℕ) :
    CloseTo (pptEncVecEnsemble k L p t prec noise μ κ)
      (idealEncVecEnsemble k L p t noise.law μ κ)
      ((((k κ + L κ * k κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec κ +
        (L κ : ℝ≥0) * noise.tvErr κ : ℝ≥0)) := by
  convert ((closeTo_eval_replicate_sampleModNat (k := k κ) (p := p κ) (prec := prec κ)).bind
    fun s _ =>
      (closeTo_eval_encVec (t := t κ) (prec := prec κ) (noise.sample_closeTo κ) s (μ κ)).map
        (encMatrix (L κ) (k κ + 1) (p κ))).mono ?_ using 1
  · simp only [pptEncVecEnsemble, pptEncVec, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun s hs => ?_
    obtain ⟨hslen, hslt⟩ := mem_support_replicate_sampleModNat hs
    have hsEq : (List.ofFn fun j : Fin (k κ) => ((s.getD j.val 0 : ZMod (p κ))).val) = s :=
      List.ext_getElem (by simp [hslen]) fun i hi _ => by
        have hilt : i < s.length := by omega
        simp [List.getD_eq_getElem?_getD, hilt,
          Nat.mod_eq_of_lt (hslt s[i] (List.getElem_mem hilt))]
    rw [hsEq]
    exact PMF.bind_congr_on_support _ _ _ fun rows hrows =>
      congrArg PMF.pure (encodeNatRows_eq_encMatrix_of_encVec (noise.sample κ) s (μ κ) hrows)
  · simp only [idealEncVecEnsemble, idealEncVecLaw, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  · simp only [ENNReal.coe_add, ENNReal.coe_div (pow_ne_zero _ two_ne_zero),
      ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_mul]
    rw [Nat.cast_add, ENNReal.add_div, add_assoc]

/-- Under `SubExpPrimeDecisionLWE`, strict-PPT multi-message BV11 encryption with precision
`prec κ = κ` and any `BoundedPrimeNoise p` is `NonuniformlyIndistinguishable` across message
schedules `μ₀, μ₁`. -/
theorem pptEncVec_nonuniformlyIndistinguishable_of_subExpPrimeDecisionLWE {p k L t : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (p κ))] {noise : BoundedPrimeNoise p} {ε : ℝ}
    (h : SubExpPrimeDecisionLWE p k noise ε)
    (hL : PolynomiallyBounded L)
    (hcop : ∀ κ, Nat.Coprime (t κ) (p κ))
    (μ₀ μ₁ : (κ : ℕ) → Fin (L κ) → ZMod (p κ)) :
    NonuniformlyIndistinguishable
      (pptEncVecEnsemble k L p t id noise μ₀)
      (pptEncVecEnsemble k L p t id noise μ₁) := by
  have ⟨_, _, hk, hratio, _, _, _⟩ := h
  have hpsize := polynomiallyBounded_size_of_subExpRatio hk noise.bound_poly hratio
  have hw := polynomiallyBounded_encMatrixMaxLen hL
    (by fun_prop : PolynomiallyBounded fun κ => k κ + 1) hpsize
  have hideal := (idealEncVec_semanticSecurity_subExp_of_subExpPrimeDecisionLWE h hL hcop μ₀ μ₁
    ).nonuniformlyIndistinguishable hw
  have hclose (μ : (κ : ℕ) → Fin (L κ) → ZMod (p κ)) :
      NonuniformlyIndistinguishable (pptEncVecEnsemble k L p t id noise μ)
        (idealEncVecEnsemble k L p t noise.law μ) := by
    intro adv _ test _
    have hneg : Negligible (fun κ =>
        (((k κ + L κ * k κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ) + (L κ : ℝ≥0) * noise.tvErr κ) := by
      have hg : Negligible (fun κ => ((2 : ℝ≥0) ^ κ)⁻¹) := by
        simpa only [inv_pow] using negligible_geometric (ratio := (2 : ℝ≥0)⁻¹) (by norm_num)
      have h1 : Negligible (fun κ => ((k κ + L κ * k κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ) := by
        simpa only [div_eq_mul_inv] using
          hg.polynomiallyBounded_mul (by fun_prop : PolynomiallyBounded fun κ => k κ + L κ * k κ)
      exact h1.add (noise.tvErr_negligible.polynomiallyBounded_mul hL)
    refine negligible_of_eventually_le hneg (Eventually.of_forall fun κ => ?_)
    have hct := closeTo_pptEncVec_idealEncVec (k := k) (t := t) (prec := id) noise μ κ
    simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, id] using
      Game.advantage_bind_le_of_closeTo hct (fun w => ProbComp.eval (test ((κ, adv κ), w)))
  exact (hclose μ₀).trans (hideal.trans (hclose μ₁).symm)

/-- Under `SubExpPrimeDecisionLWE`, whenever `noise.tvErr` decays exponentially (for example
`truncatedGaussianPrimeNoise` with `C = 8` or `uniformBoxPrimeNoise` with `C = 1`), strict-PPT
multi-message BV11 encryption with `prec κ = κ` achieves `SubExpCircuitIndistinguishable` semantic
security across message schedules `μ₀, μ₁`. -/
theorem pptEncVec_semanticSecurity_subExp_of_subExpPrimeDecisionLWE {p k L t : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (p κ))] {noise : BoundedPrimeNoise p} {ε : ℝ} {C : ℕ}
    (h : SubExpPrimeDecisionLWE p k noise ε)
    (hL : PolynomiallyBounded L)
    (hcop : ∀ κ, Nat.Coprime (t κ) (p κ))
    (htv : ∀ᶠ κ in atTop, noise.tvErr κ ≤ (C : ℝ≥0) / (2 : ℝ≥0) ^ κ)
    (μ₀ μ₁ : (κ : ℕ) → Fin (L κ) → ZMod (p κ)) :
    SubExpCircuitIndistinguishable (fun κ => encMatrixMaxLen (L κ) (k κ + 1) (p κ))
      (pptEncVecEnsemble k L p t id noise μ₀)
      (pptEncVecEnsemble k L p t id noise μ₁) := by
  have ⟨_, _, hk, _, _, _, _⟩ := h
  have hclose (μ : (κ : ℕ) → Fin (L κ) → ZMod (p κ)) :
      SubExpCircuitIndistinguishable (fun κ => encMatrixMaxLen (L κ) (k κ + 1) (p κ))
        (pptEncVecEnsemble k L p t id noise μ)
        (idealEncVecEnsemble k L p t noise.law μ) := by
    refine ⟨2, Nat.zero_lt_two,
      fun κ _ hbs => length_mem_support_pptEncVec noise μ κ hbs,
      fun κ _ hbs => by
        obtain ⟨M, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
        exact length_encMatrix_le M, ?_⟩
    have hpoly : PolynomiallyBounded fun κ => k κ + L κ * k κ + L κ * C := by fun_prop
    obtain ⟨C₀, K₀, hpolyBound⟩ := polynomiallyBounded_iff_le.mp hpoly
    filter_upwards [htv, Nat.eventually_mul_pow_le_two_pow_nthRoot Nat.zero_lt_two C₀ K₀,
      eventually_atTop.mpr ⟨4, fun κ hκ => hκ⟩] with κ htvκ hpolyLe hκ4 m hm
    have hmle : m ≤ Nat.nthRoot 2 κ := (Nat.le_nthRoot_iff two_ne_zero).2 hm
    have h2m : 2 * Nat.nthRoot 2 κ ≤ κ := by
      have hsq : Nat.nthRoot 2 κ ^ 2 ≤ κ := Nat.pow_nthRoot_le (Or.inl two_ne_zero)
      have hge2 : 2 ≤ Nat.nthRoot 2 κ :=
        (Nat.le_nthRoot_iff two_ne_zero).2 (by omega : 2 ^ 2 ≤ κ)
      nlinarith
    have hct := closeTo_pptEncVec_idealEncVec (k := k) (t := t) (prec := id) noise μ κ
    have hbound :
        (((((k κ + L κ * k κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ +
          (L κ : ℝ≥0) * noise.tvErr κ : ℝ≥0) : ℝ≥0∞)) ≤
          (((2 : ℝ≥0) ^ m)⁻¹ : ℝ≥0) := by
      simp only [ENNReal.coe_add, ENNReal.coe_div (pow_ne_zero _ two_ne_zero),
        ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_mul]
      have h1 : (((k κ + L κ * k κ : ℕ) : ℝ≥0∞) / 2 ^ κ + (L κ : ℝ≥0∞) * noise.tvErr κ) ≤
          ((k κ + L κ * k κ + L κ * C : ℕ) : ℝ≥0∞) / 2 ^ κ := by
        conv_rhs => rw [Nat.cast_add, ENNReal.add_div, Nat.cast_mul, mul_div_assoc]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (zero_le : (0 : ℝ≥0∞) ≤ _))
        have := ENNReal.coe_le_coe.mpr htvκ
        simpa only [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_natCast,
          ENNReal.coe_pow, ENNReal.coe_ofNat] using this
      refine h1.trans ?_
      have hnum : ((k κ + L κ * k κ + L κ * C : ℕ) : ℝ≥0∞) ≤ 2 ^ Nat.nthRoot 2 κ := by
        exact_mod_cast (hpolyBound κ).trans hpolyLe
      have hden : (2 : ℝ≥0∞) ^ (Nat.nthRoot 2 κ + m) ≤ 2 ^ κ :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc ((k κ + L κ * k κ + L κ * C : ℕ) : ℝ≥0∞) / 2 ^ κ
          ≤ 2 ^ Nat.nthRoot 2 κ / 2 ^ (Nat.nthRoot 2 κ + m) := ENNReal.div_le_div hnum hden
        _ = (((2 : ℝ≥0) ^ m)⁻¹ : ℝ≥0) := by
            rw [pow_add, ENNReal.div_eq_inv_mul,
              ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)),
              mul_comm ((2 : ℝ≥0∞) ^ Nat.nthRoot 2 κ)⁻¹, mul_assoc,
              ENNReal.inv_mul_cancel (by positivity) (by finiteness), mul_one]
            simp [ENNReal.coe_inv (pow_ne_zero _ two_ne_zero)]
    exact circuitIndistinguishableAt_of_closeTo
      (fun _ hbs => length_mem_support_pptEncVec noise μ κ hbs)
      (fun _ hbs => by
        obtain ⟨M, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
        exact length_encMatrix_le M)
      (hct.mono hbound)
  exact (hclose μ₀).trans
    ((idealEncVec_semanticSecurity_subExp_of_subExpPrimeDecisionLWE h hL hcop μ₀ μ₁).trans
      (hclose μ₁).symm)

end Cslib.Crypto.BV11
