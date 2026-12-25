/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.Leveled
public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Eval.Defs

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homomorphic Baby-Step/Giant-Step Polynomial Evaluation for BFV

Formalizes baby-step/giant-step polynomial evaluation both algebraically over an arbitrary
commutative semiring and homomorphically over scale-invariant BFV ciphertexts (background:
[Brakerski2012], [FanVercauteren2012]):

1. **Generic tables and algebraic correctness (`babyTableWith`, `giantTableWith`,
   `evalBabyChunkWith`, `evalGiantTreeWith`, `evalPolyBSGS`, `evalPolyBSGS_eq_eval`)**:
   stores baby-step powers `x ^ 0, …, x ^ k` (each `j ≥ 2` built via balanced split
   `⌊j / 2⌋ + (j - ⌊j / 2⌋)`) and giant-step powers `x ^ k, x ^ (2 k), …, x ^ (k * 2 ^ (r - 1))`
   (each built by squaring) in descending `List` tables, evaluates each baby-step chunk of length
   `k` as a scalar linear combination (skipping zero coefficients), and combines `2 ^ r` chunks in
   a binary tree of depth `r`.
2. **Exact integer-scalar scaling (`bfvScalarMul`, `bfvScalarMul_phase_and_noise_le`)**: multiplies
   a BFV ciphertext encrypting `m` with noise `≤ B` by any integer scalar `c : ℤ`, yielding an
   encryption of `(c : ZMod t) • m` with noise at most `c.natAbs * (B + q % t)` and zero
   relinearization or secret-bound growth.
3. **Homomorphic BSGS evaluation (`bfvPolyEvalBSGS`, `bfvPolyEvalBSGSNoise`,
   `bfvPolyEvalBSGS_phase_and_noise_le`, `bfvPolyEvalBSGS_decrypt_correct`)**: instantiates the
   exact same generic tables for both BFV ciphertexts (materializing `BFV.mul` and `+` outputs via
   `RLWE.materializeCiphertext`) and their worst-case `ℕ` noise bounds via the shared `BFV.mulNoise`
   and `BFV.mul_phaseRel_le` from `CslibFrontier.Crypto.Computational.RLWE.BFV.Leveled`, calling
   `evalPolyBSGS_eq_eval` directly as its plaintext semantics. When `¬ (2 < k ∨ (0 < k ∧ 0 < r))`,
   no relinearization key, secret bound, decomposition bound, or positivity hypothesis is required
   (no homomorphic multiplication is read), while `hph_in` is guarded by `1 < k * 2 ^ r →` (at
   `k = 2, r = 0`, `cs 1 • ct` still reads `ct`; at `k = 0`, every chunk and tree node is `0`; at
   `k = 1, r = 0`, `ct` is never read). `bfvScalarMul_phase_and_noise_le` and
   `bfvPolyEvalBSGS_phase_and_noise_le` hold for all `t : ℕ` (including `t = 0`).

## Scope

* All results are deterministic algebraic phase identities and worst-case base-`2 ^ b` gadget `ℓ_∞`
  bounds over `Ciphertext d q` and `Negacyclic (ZMod q) d`, built directly on `BFV.mul`,
  `BFV.PhaseRel`, `BFV.decrypt_correct_of_nat_bound`, and the shared `BFV.mulNoise` and
  `BFV.mul_phaseRel_le` from `CslibFrontier/Crypto/Computational/RLWE/BFV/Leveled.lean`.
* This evaluator does **not** compile into `BFV.circuitSignature`
  (`CslibFrontier/Crypto/Computational/RLWE/BFV/Leveled.lean`): that
  signature has no integer-scalar multiplication gate, whereas plaintext scalar scaling
  `bfvScalarMul` achieves noise `c.natAbs * (B + q % t)` without `BFV.mul`, relinearization, or
  secret-bound growth.
* This module does **not** certify non-scalar multiplication counts or subexpression sharing in
  `Cslib.Circuits` or in an arithmetic-query model. `bfvPolyEvalBSGS` wraps `BFV.mul` and `+` with
  `RLWE.materializeCiphertext` to avoid stacking unmemoized `Negacyclic` coefficient closures
  during direct evaluation, without proving asymptotic runtime certificates.
* `babyTableWith`, `giantTableWith`, `evalBabyChunkWith`, `evalGiantTreeWith`, `bfvScalarMul`,
  `bfvPolyEvalBSGS`, and `bfvPolyEvalBSGSNoise` are purely computable (`0` `noncomputable`
  definitions in the homomorphic path). `evalPolyBSGS` is `noncomputable` only because Mathlib's
  `Polynomial.coeff` is noncomputable.
* Runtime cost bounds, probabilistic/sub-Gaussian noise analysis, RNS variants, bootstrapping, and
  security reductions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.babyTableWith`, `Cslib.Crypto.RLWE.BFV.giantTableWith`,
  `Cslib.Crypto.RLWE.BFV.evalBabyChunkWith`, `Cslib.Crypto.RLWE.BFV.evalGiantTreeWith`: generic
  computable BSGS tables and evaluation combinators.
* `Cslib.Crypto.RLWE.BFV.evalPolyBSGS`: algebraic BSGS evaluation of `f : Polynomial R`.
* `Cslib.Crypto.RLWE.BFV.bfvScalarMul`: BFV plaintext integer-scalar multiplication.
* `Cslib.Crypto.RLWE.BFV.bfvPolyEvalBSGS`, `Cslib.Crypto.RLWE.BFV.bfvPolyEvalBSGSNoise`: computable
  homomorphic BFV BSGS evaluator and matching worst-case `ℕ` noise bound.

## Main results

* `Cslib.Crypto.RLWE.BFV.evalPolyBSGS_eq_eval`: `evalPolyBSGS k r f x = f.eval x` for any
  `CommSemiring R`, `k r : ℕ`, and `f : Polynomial R` supported below `k * 2 ^ r`.
* `Cslib.Crypto.RLWE.BFV.bfvScalarMul_phase_and_noise_le`: phase and noise bound
  `c.natAbs * (B + q % t)` for `bfvScalarMul`.
* `Cslib.Crypto.RLWE.BFV.bfvPolyEvalBSGS_phase_and_noise_le`: phase invariant and noise bound
  `≤ bfvPolyEvalBSGSNoise` for `bfvPolyEvalBSGS`.
* `Cslib.Crypto.RLWE.BFV.bfvPolyEvalBSGS_decrypt_correct`: exact decryption to
  `f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m`.

## References

Background references only.

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], Advances in Cryptology -- CRYPTO 2012, LNCS 7417, pp. 868--886,
  Springer, 2012.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto.RLWE

/-! ### 1. Generic BSGS Tables and Algebraic Correctness -/

/-- Descending table `[x ^ n, …, x ^ 1, x ^ 0]` of baby-step powers, computing each `j ≥ 2` as
`mul x ^ ⌊j / 2⌋ x ^ (j - ⌊j / 2⌋)`. -/
@[expose] def babyTableWith {α : Type*} (mul : α → α → α) (one x : α) : ℕ → List α
  | 0 => [one]
  | 1 => [x, one]
  | n + 2 =>
    let prev := babyTableWith mul one x (n + 1)
    let m := (n + 2) / 2
    let m' := (n + 2) - m
    mul (prev.getD (n + 1 - m) one) (prev.getD (n + 1 - m') one) :: prev

/-- Length of `babyTableWith mul one x n` is `n + 1`. -/
@[simp] theorem length_babyTableWith {α : Type*} (mul : α → α → α) (one x : α) :
    ∀ n : ℕ, (babyTableWith mul one x n).length = n + 1
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    simp only [babyTableWith, List.length_cons, length_babyTableWith mul one x (n + 1)]

/-- Descending table `[xk ^ (2 ^ (r - 1)), …, xk ^ 2, xk]` of giant-step powers, built by repeated
squaring (`[]` for `r = 0`). -/
@[expose] def giantTableWith {α : Type*} (mul : α → α → α) (xk : α) : ℕ → List α
  | 0 => []
  | 1 => [xk]
  | r + 2 =>
    let prev := giantTableWith mul xk (r + 1)
    let p := prev.headD xk
    mul p p :: prev

/-- Length of `giantTableWith mul xk r` is `r`. -/
@[simp] theorem length_giantTableWith {α : Type*} (mul : α → α → α) (xk : α) :
    ∀ r : ℕ, (giantTableWith mul xk r).length = r
  | 0 => rfl
  | 1 => rfl
  | r + 2 => by
    simp only [giantTableWith, List.length_cons, length_giantTableWith mul xk (r + 1)]

/-- Evaluates one baby-step chunk `∑ j < m, cs (base + j) • baby[j]`, skipping zero coefficients.
-/
@[expose] def evalBabyChunkWith {S α : Type*} [Zero S] [DecidableEq S]
    (add : α → α → α) (scale : S → α → α) (zero : α)
    (cs : ℕ → S) (baby : List α) (base : ℕ) : ℕ → α
  | 0 => zero
  | j + 1 =>
    let rest := evalBabyChunkWith add scale zero cs baby base j
    let c := cs (base + j)
    if c = 0 then rest else add rest (scale c (baby.getD (baby.length - 1 - j) zero))

/-- Binary giant-step evaluation tree combining `2 ^ r` baby-step chunks starting at `offset`
using the descending table `gs` of `x ^ (k * 2 ^ s)` powers. -/
@[expose] def evalGiantTreeWith {α : Type*} (add mul : α → α → α)
    (chunk : ℕ → α) (gs : List α) : ℕ → ℕ → α
  | 0, offset => chunk offset
  | r' + 1, offset =>
    let lo := evalGiantTreeWith add mul chunk gs r' offset
    let hi := evalGiantTreeWith add mul chunk gs r' (offset + 2 ^ r')
    add lo (mul (gs.getD (gs.length - 1 - r') lo) hi)

private theorem list_getD_congr_default {α : Type*} (l : List α) (i : ℕ) (d₁ d₂ : α)
    (h : i < l.length) : l.getD i d₁ = l.getD i d₂ := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem coeff_sum_monomial {R : Type*} [Semiring R] (N : ℕ) (cs : ℕ → R) (i : ℕ) :
    (∑ idx ∈ Finset.range N, Polynomial.monomial idx (cs idx)).coeff i =
      if i < N then cs i else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hi : i < N
  · rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro b _ hb
      exact Finsupp.single_eq_of_ne hb.symm
    · intro h
      exact absurd (Finset.mem_range.mpr hi) h
  · rw [Finset.sum_eq_zero]
    · simp [hi]
    · intro b hb
      have hb' := Finset.mem_range.mp hb
      exact Finsupp.single_eq_of_ne (by omega)

private theorem babyTableWith_rel {α β : Type*} {P : ℕ → α → β → Prop}
    (mul₁ : α → α → α) (mul₂ : β → β → β) (one₁ : α) (one₂ : β) (x₁ : α) (x₂ : β)
    (h0 : P 0 one₁ one₂) (h1 : P 1 x₁ x₂)
    (hmul : ∀ i j a₁ a₂ b₁ b₂, 1 ≤ i → 1 ≤ j →
      P i a₁ a₂ → P j b₁ b₂ → P (i + j) (mul₁ a₁ b₁) (mul₂ a₂ b₂)) :
    ∀ n j, j ≤ n →
      P j ((babyTableWith mul₁ one₁ x₁ n).getD (n - j) one₁)
          ((babyTableWith mul₂ one₂ x₂ n).getD (n - j) one₂)
  | 0, j, hj => by
    have : j = 0 := by omega
    subst this
    simpa [babyTableWith] using h0
  | 1, j, hj => by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simpa [babyTableWith] using h0
    · simpa [babyTableWith] using h1
  | n + 2, j, hj => by
    by_cases htop : j = n + 2
    · subst htop
      set m := (n + 2) / 2
      set m' := (n + 2) - m
      have hadd : m + m' = n + 2 := by omega
      have ih1 := babyTableWith_rel mul₁ mul₂ one₁ one₂ x₁ x₂ h0 h1 hmul (n + 1) m (by omega)
      have ih2 := babyTableWith_rel mul₁ mul₂ one₁ one₂ x₁ x₂ h0 h1 hmul (n + 1) m' (by omega)
      rw [← hadd]
      have hres := hmul m m' _ _ _ _ (by omega) (by omega) ih1 ih2
      simpa only [babyTableWith, hadd, Nat.sub_self, List.getD_cons_zero] using hres
    · have hsub : n + 2 - j = (n + 1 - j) + 1 := by omega
      simp only [babyTableWith, hsub, List.getD_cons_succ]
      exact babyTableWith_rel mul₁ mul₂ one₁ one₂ x₁ x₂ h0 h1 hmul (n + 1) j (by omega)

private theorem giantTableWith_rel {α β : Type*} {P : ℕ → α → β → Prop}
    (mul₁ : α → α → α) (mul₂ : β → β → β) (xk₁ : α) (xk₂ : β)
    (h0 : P 0 xk₁ xk₂)
    (hmul : ∀ s a₁ a₂ b₁ b₂, P s a₁ a₂ → P s b₁ b₂ → P (s + 1) (mul₁ a₁ b₁) (mul₂ a₂ b₂)) :
    ∀ r s, s < r →
      P s ((giantTableWith mul₁ xk₁ r).getD (r - 1 - s) xk₁)
          ((giantTableWith mul₂ xk₂ r).getD (r - 1 - s) xk₂)
  | 0, _, hs => absurd hs (Nat.not_lt_zero _)
  | 1, s, hs => by
    have : s = 0 := by omega
    subst this
    simpa [giantTableWith] using h0
  | r + 2, s, hs => by
    by_cases htop : s = r + 1
    · subst htop
      have ih := giantTableWith_rel mul₁ mul₂ xk₁ xk₂ h0 hmul (r + 1) r (by omega)
      have hhead₁ : (giantTableWith mul₁ xk₁ (r + 1)).headD xk₁ =
          (giantTableWith mul₁ xk₁ (r + 1)).getD 0 xk₁ := by
        cases giantTableWith mul₁ xk₁ (r + 1) <;> simp
      have hhead₂ : (giantTableWith mul₂ xk₂ (r + 1)).headD xk₂ =
          (giantTableWith mul₂ xk₂ (r + 1)).getD 0 xk₂ := by
        cases giantTableWith mul₂ xk₂ (r + 1) <;> simp
      have hz : r + 1 - 1 - r = 0 := by omega
      rw [hz] at ih
      have hidx : r + 2 - 1 - (r + 1) = 0 := by omega
      rw [hidx]
      simp only [giantTableWith, List.getD_cons_zero, hhead₁, hhead₂]
      exact hmul r _ _ _ _ ih ih
    · have hsub : r + 2 - 1 - s = (r + 1 - 1 - s) + 1 := by omega
      simp only [giantTableWith, hsub, List.getD_cons_succ]
      exact giantTableWith_rel mul₁ mul₂ xk₁ xk₂ h0 hmul (r + 1) s (by omega)

private theorem evalGiantTreeWith_rel3 {α β γ : Type*} {P : α → β → γ → Prop}
    (add₁ mul₁ : α → α → α) (add₂ mul₂ : β → β → β) (add₃ mul₃ : γ → γ → γ)
    (chunk₁ : ℕ → α) (chunk₂ : ℕ → β) (chunk₃ : ℕ → γ)
    (gs₁ : List α) (gs₂ : List β) (gs₃ : List γ) (d₁ : α) (d₂ : β) (d₃ : γ) (bound : ℕ)
    (hadd : ∀ a₁ a₂ b₁ b₂ c₁ c₂, P a₁ b₁ c₁ → P a₂ b₂ c₂ →
      P (add₁ a₁ a₂) (add₂ b₁ b₂) (add₃ c₁ c₂))
    (hmul : ∀ a₁ a₂ b₁ b₂ c₁ c₂, P a₁ b₁ c₁ → P a₂ b₂ c₂ →
      P (mul₁ a₁ a₂) (mul₂ b₁ b₂) (mul₃ c₁ c₂))
    (hchunk : ∀ offset, offset < bound → P (chunk₁ offset) (chunk₂ offset) (chunk₃ offset)) :
    ∀ r, r ≤ gs₁.length → r ≤ gs₂.length → r ≤ gs₃.length →
      (∀ u, u < r →
        P (gs₁.getD (gs₁.length - 1 - u) d₁)
          (gs₂.getD (gs₂.length - 1 - u) d₂)
          (gs₃.getD (gs₃.length - 1 - u) d₃)) →
      ∀ offset, offset + 2 ^ r ≤ bound →
        P (evalGiantTreeWith add₁ mul₁ chunk₁ gs₁ r offset)
          (evalGiantTreeWith add₂ mul₂ chunk₂ gs₂ r offset)
          (evalGiantTreeWith add₃ mul₃ chunk₃ gs₃ r offset)
  | 0, _, _, _, _, offset, hoff => by
    exact hchunk offset (by simpa using hoff)
  | r' + 1, hl₁, hl₂, hl₃, hgs, offset, hoff => by
    have hpow : 2 ^ (r' + 1) = 2 ^ r' + 2 ^ r' := by ring
    rw [hpow] at hoff
    have hlo_b : offset + 2 ^ r' ≤ bound := Nat.le_trans (Nat.add_le_add_left
      (Nat.le_add_right _ _) _) hoff
    have hhi_b : offset + 2 ^ r' + 2 ^ r' ≤ bound := by
      rwa [add_assoc]
    have hlo := evalGiantTreeWith_rel3 add₁ mul₁ add₂ mul₂ add₃ mul₃
      chunk₁ chunk₂ chunk₃ gs₁ gs₂ gs₃ d₁ d₂ d₃ bound hadd hmul hchunk r'
      (by omega) (by omega) (by omega) (fun u hu => hgs u (by omega)) offset hlo_b
    have hhi := evalGiantTreeWith_rel3 add₁ mul₁ add₂ mul₂ add₃ mul₃
      chunk₁ chunk₂ chunk₃ gs₁ gs₂ gs₃ d₁ d₂ d₃ bound hadd hmul hchunk r'
      (by omega) (by omega) (by omega) (fun u hu => hgs u (by omega))
      (offset + 2 ^ r') hhi_b
    have hg : P
        (gs₁.getD (gs₁.length - 1 - r') (evalGiantTreeWith add₁ mul₁ chunk₁ gs₁ r' offset))
        (gs₂.getD (gs₂.length - 1 - r') (evalGiantTreeWith add₂ mul₂ chunk₂ gs₂ r' offset))
        (gs₃.getD (gs₃.length - 1 - r') (evalGiantTreeWith add₃ mul₃ chunk₃ gs₃ r' offset)) := by
      rw [list_getD_congr_default gs₁ (gs₁.length - 1 - r') _ d₁ (by omega),
          list_getD_congr_default gs₂ (gs₂.length - 1 - r') _ d₂ (by omega),
          list_getD_congr_default gs₃ (gs₃.length - 1 - r') _ d₃ (by omega)]
      exact hgs r' (by omega)
    exact hadd _ _ _ _ _ _ hlo (hmul _ _ _ _ _ _ hg hhi)

private theorem babyTableWith_pow_eq {R : Type*} [CommSemiring R] (x : R) (k j : ℕ)
    (hj : j ≤ k) : (babyTableWith (· * ·) (1 : R) x k).getD (k - j) 0 = x ^ j := by
  have hlen : (babyTableWith (· * ·) (1 : R) x k).length = k + 1 := length_babyTableWith _ _ _ k
  have h1 := babyTableWith_rel (P := fun j a _ => a = x ^ j) (· * ·) (fun _ _ => ()) 1 () x ()
    (by simp) (by simp) (fun _ _ _ _ _ _ _ _ ha hb => by rw [ha, hb, pow_add]) k j hj
  exact (list_getD_congr_default _ (k - j) 0 1 (by omega)).trans h1

private theorem giantTableWith_pow_eq {R : Type*} [CommSemiring R] (x : R) (k r u : ℕ)
    (hu : u < r) :
    let gs := giantTableWith (· * ·) ((babyTableWith (· * ·) (1 : R) x k).getD 0 1) r
    gs.getD (gs.length - 1 - u) 0 = x ^ (k * 2 ^ u) := by
  have hlen_b : (babyTableWith (· * ·) (1 : R) x k).length = k + 1 := length_babyTableWith _ _ _ k
  have hxk : (babyTableWith (· * ·) (1 : R) x k).getD 0 1 = x ^ k := by
    have h := babyTableWith_pow_eq x k k le_rfl
    rwa [Nat.sub_self, list_getD_congr_default _ 0 0 1 (by omega)] at h
  have hlen_g := length_giantTableWith (· * ·)
    ((babyTableWith (· * ·) (1 : R) x k).getD 0 1) r
  have h1 := giantTableWith_rel (P := fun s a _ => a = x ^ (k * 2 ^ s)) (· * ·) (fun _ _ => ())
    ((babyTableWith (· * ·) (1 : R) x k).getD 0 1) () (by simpa only [pow_zero, mul_one] using hxk)
    (fun s _ _ _ _ ha hb => by
      rw [ha, hb, ← pow_add]
      congr 1
      ring) r u hu
  dsimp only
  rw [hlen_g, list_getD_congr_default _ (r - 1 - u) 0 _ (by omega)]
  exact h1

/-- Algebraic BSGS evaluation of `f : Polynomial R` at `x` using baby-step width `k` and giant-step
depth `r`. -/
noncomputable def evalPolyBSGS {R : Type*} [CommSemiring R] [DecidableEq R]
    (k r : ℕ) (f : Polynomial R) (x : R) : R :=
  let baby := babyTableWith (· * ·) (1 : R) x k
  let xk := baby.getD 0 1
  let gs := giantTableWith (· * ·) xk r
  let chunk := fun offset => evalBabyChunkWith (· + ·) (· * ·) (0 : R) f.coeff baby (offset * k) k
  evalGiantTreeWith (· + ·) (· * ·) chunk gs r 0

private theorem evalBabyChunkWith_eq_sum {R : Type*} [CommSemiring R] [DecidableEq R]
    (cs : ℕ → R) (x : R) (baby : List R) (k base : ℕ)
    (hlen : baby.length = k + 1)
    (hbaby : ∀ j, j ≤ k → baby.getD (k - j) 0 = x ^ j) :
    ∀ m, m ≤ k →
      evalBabyChunkWith (· + ·) (· * ·) (0 : R) cs baby base m =
        ∑ j ∈ Finset.range m, cs (base + j) * x ^ j
  | 0, _ => by simp [evalBabyChunkWith]
  | j + 1, hj => by
    have ih := evalBabyChunkWith_eq_sum cs x baby k base hlen hbaby j (by omega)
    rw [evalBabyChunkWith, Finset.sum_range_succ, ← ih]
    dsimp only
    have hidx : baby.length - 1 - j = k - j := by omega
    have hxj : baby.getD (baby.length - 1 - j) 0 = x ^ j := by
      rw [hidx]
      exact hbaby j (by omega)
    split_ifs with hc
    · simp [hc]
    · congr 1
      rw [hxj]

private theorem evalGiantTreeWith_eq_sum {R : Type*} [CommSemiring R]
    (chunk : ℕ → R) (cs : ℕ → R) (x : R) (gs : List R) (k : ℕ)
    (hchunk : ∀ offset, chunk offset = ∑ j ∈ Finset.range k, cs (offset * k + j) * x ^ j) :
    ∀ r, gs.length ≥ r →
      (∀ s, s < r → gs.getD (gs.length - 1 - s) 0 = x ^ (k * 2 ^ s)) →
      ∀ offset,
        evalGiantTreeWith (· + ·) (· * ·) chunk gs r offset =
          ∑ idx ∈ Finset.range (k * 2 ^ r), cs (offset * k + idx) * x ^ idx
  | 0, _, _, offset => by
    simp [evalGiantTreeWith, hchunk offset]
  | r' + 1, hlen, hgs, offset => by
    have ih_lo := evalGiantTreeWith_eq_sum chunk cs x gs k hchunk r' (by omega)
      (fun s hs => hgs s (by omega)) offset
    have ih_hi := evalGiantTreeWith_eq_sum chunk cs x gs k hchunk r' (by omega)
      (fun s hs => hgs s (by omega)) (offset + 2 ^ r')
    have hg : gs.getD (gs.length - 1 - r')
        (evalGiantTreeWith (· + ·) (· * ·) chunk gs r' offset) = x ^ (k * 2 ^ r') :=
      (list_getD_congr_default gs (gs.length - 1 - r') _ 0 (by omega)).trans (hgs r' (by omega))
    rw [evalGiantTreeWith]
    dsimp only
    rw [hg, ih_lo, ih_hi]
    have hpow : k * 2 ^ (r' + 1) = k * 2 ^ r' + k * 2 ^ r' := by ring
    rw [hpow, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hidx : (offset + 2 ^ r') * k + idx = offset * k + (k * 2 ^ r' + idx) := by ring
    rw [hidx, pow_add]
    ring

/-- Algebraic correctness of BSGS evaluation: for any `CommSemiring R` with decidable equality,
any `k r : ℕ`, and any `f : Polynomial R` supported below `k * 2 ^ r`,
`evalPolyBSGS k r f x = f.eval x`. -/
theorem evalPolyBSGS_eq_eval {R : Type*} [CommSemiring R] [DecidableEq R]
    {k r : ℕ} (f : Polynomial R) (x : R)
    (hsupp : ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0) :
    evalPolyBSGS k r f x = f.eval x := by
  set baby := babyTableWith (· * ·) (1 : R) x k
  have hlen_b : baby.length = k + 1 := length_babyTableWith (· * ·) 1 x k
  have hbaby0 : ∀ j, j ≤ k → baby.getD (k - j) 0 = x ^ j := babyTableWith_pow_eq x k
  set gs := giantTableWith (· * ·) (baby.getD 0 1) r
  have hlen_g : gs.length = r := length_giantTableWith (· * ·) _ r
  have hgs0 : ∀ s, s < r → gs.getD (gs.length - 1 - s) 0 = x ^ (k * 2 ^ s) :=
    giantTableWith_pow_eq x k r
  have hchunk : ∀ offset,
      evalBabyChunkWith (· + ·) (· * ·) (0 : R) f.coeff baby (offset * k) k =
        ∑ j ∈ Finset.range k, f.coeff (offset * k + j) * x ^ j :=
    fun offset => evalBabyChunkWith_eq_sum f.coeff x baby k (offset * k) hlen_b hbaby0 k le_rfl
  have heval := evalGiantTreeWith_eq_sum _ f.coeff x gs k hchunk r (by omega) hgs0 0
  rw [evalPolyBSGS]
  dsimp only
  rw [heval]
  simp only [zero_mul, zero_add]
  by_cases hf : f = 0
  · simp [hf]
  · have hdeg : f.natDegree < k * 2 ^ r :=
      (Polynomial.natDegree_lt_iff_degree_lt hf).mpr
        ((Polynomial.degree_lt_iff_coeff_zero f (k * 2 ^ r)).mpr hsupp)
    exact (Polynomial.eval_eq_sum_range' hdeg x).symm

/-! ### 2. BFV Integer-Scalar Plaintext Multiplication -/

/-- BFV plaintext integer-scalar multiplication `(c : ZMod q) • ct`. -/
@[expose] def bfvScalarMul {d q : ℕ} (c : ℤ) (ct : Ciphertext d q) : Ciphertext d q :=
  (c : ZMod q) • ct

/-- Integer-scalar scaling preserves `PhaseRel` modulo `t`: multiplying an encryption of `m` with
noise `≤ B` by `c : ℤ` yields an encryption of `(c : ZMod t) • m` with noise at most
`c.natAbs * (B + q % t)` (zero relinearization and zero secret-bound growth). -/
theorem bfvScalarMul_phase_and_noise_le {d t q B : ℕ}
    (s : Negacyclic (ZMod q) d) (c : ℤ) (ct : Ciphertext d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : PhaseRel t s ct (plainLift m) v) (hv : ∀ i : Fin d, |v.coeffs i| ≤ B) :
    ∃ v' : Negacyclic ℤ d,
      PhaseRel t s (bfvScalarMul c ct) (plainLift ((c : ZMod t) • m)) v' ∧
      ∀ i : Fin d, |v'.coeffs i| ≤ (c.natAbs * (B + q % t) : ℕ) := by
  rcases Nat.eq_zero_or_pos t with rfl | htPos
  · refine ⟨c • v, ?_, fun i => ?_⟩
    · simpa [bfvScalarMul, PhaseRel, delta] using phaseRel_smul c hph
    · simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_add,
        abs_mul, Int.abs_eq_natAbs c]
      nlinarith [hv i, Int.natCast_nonneg (q % 0), Int.natCast_nonneg c.natAbs]
  have : NeZero t := ⟨htPos.ne'⟩
  have ht : (0 : ℤ) < t := Int.natCast_pos.mpr htPos
  have hwrap : ∀ i : Fin d, ∃ w : ℤ,
      c * (plainLift m).coeffs i =
        (plainLift ((c : ZMod t) • m)).coeffs i + (t : ℤ) * w ∧ |w| ≤ (c.natAbs : ℤ) := by
    intro i
    have hm_lo := plainLift_nonneg m i
    have hm_hi := plainLift_le m i
    have hr_lo := plainLift_nonneg ((c : ZMod t) • m) i
    have hr_hi := plainLift_le ((c : ZMod t) • m) i
    have hmod : ((c * (plainLift m).coeffs i - (plainLift ((c : ZMod t) • m)).coeffs i : ℤ) :
        ZMod t) = 0 := by
      simp [coeffs_plainLift, Negacyclic.coeffs_smul]
    obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ t).mp hmod
    refine ⟨w, by linarith, ?_⟩
    have hc_abs : |c| = (c.natAbs : ℤ) := Int.abs_eq_natAbs c
    have hcm_le : |c * (plainLift m).coeffs i| ≤ (c.natAbs : ℤ) * ((t : ℤ) - 1) := by
      rw [abs_mul, hc_abs, abs_of_nonneg hm_lo]
      exact mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
    have hcm_b := abs_le.mp hcm_le
    have htw_hi : (t : ℤ) * w < ((c.natAbs : ℤ) + 1) * (t : ℤ) := by
      have : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
      nlinarith
    have htw_lo : -(((c.natAbs : ℤ) + 1) * (t : ℤ)) < (t : ℤ) * w := by
      have : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
      nlinarith
    have hw_hi : w < (c.natAbs : ℤ) + 1 := lt_of_mul_lt_mul_left (by linarith) ht.le
    have hw_lo : -((c.natAbs : ℤ) + 1) < w := lt_of_mul_lt_mul_left (by linarith) ht.le
    exact abs_le.mpr ⟨by omega, by omega⟩
  choose wf hwf hwb using hwrap
  let w : Negacyclic ℤ d := Negacyclic.ofCoeffs wf
  let v' : Negacyclic ℤ d := c • v - ((q % t : ℕ) : ℤ) • w
  refine ⟨v', ?_, fun i => ?_⟩
  · have heq : c • plainLift m = plainLift ((c : ZMod t) • m) + (t : ℤ) • w := by
      ext i
      rw [Negacyclic.coeffs_smul, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
        Pi.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      exact hwf i
    rw [bfvScalarMul, PhaseRel]
    have hsmul := phaseRel_smul c hph
    rw [PhaseRel, heq, smul_add, map_add, map_add, castPoly_delta_mul_t] at hsmul
    rw [hsmul]
    simp only [v', map_add, map_sub]
    abel
  · simp only [v', Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, w, Nat.cast_mul, Nat.cast_add]
    have h1 := abs_sub (c * v.coeffs i) (((q % t : ℕ) : ℤ) * wf i)
    rw [abs_mul, abs_mul, Int.abs_eq_natAbs c, abs_of_nonneg (Int.natCast_nonneg _)] at h1
    nlinarith [hv i, hwb i, Int.natCast_nonneg (q % t), Int.natCast_nonneg c.natAbs]

/-! ### 3. Homomorphic BFV BSGS Evaluation -/

/-- Computable homomorphic BFV BSGS evaluation of the integer polynomial with coefficient function
`cs : ℕ → ℤ` on ciphertext `ct` using baby-step width `k` and giant-step depth `r`, wrapping
`BFV.mul` and `+` with `RLWE.materializeCiphertext`. -/
@[expose] def bfvPolyEvalBSGS {d q : ℕ} (t b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (k r : ℕ) (cs : ℕ → ℤ) (ct : Ciphertext d q) : Ciphertext d q :=
  let mulCt (x y : Ciphertext d q) : Ciphertext d q :=
    materializeCiphertext (mul t b ℓ rlk x y)
  let addCt (x y : Ciphertext d q) : Ciphertext d q :=
    materializeCiphertext (x + y)
  let oneCt : Ciphertext d q := trivialCt t (plainLift (1 : Negacyclic (ZMod t) d))
  let baby := babyTableWith mulCt oneCt ct k
  let xk := baby.getD 0 oneCt
  let gs := giantTableWith mulCt xk r
  let chunk := fun offset =>
    evalBabyChunkWith addCt bfvScalarMul (trivialCt t (0 : Negacyclic ℤ d)) cs baby
      (offset * k) k
  evalGiantTreeWith addCt mulCt chunk gs r 0

/-- Computable worst-case `ℕ` noise bound matching `bfvPolyEvalBSGS` node-for-node by instantiating
the exact same generic table and tree combinators on `ℕ` using the shared `BFV.mulNoise`. -/
@[expose] def bfvPolyEvalBSGSNoise (d t q b ℓ B_ksk B_s B_in k r : ℕ) (cs : ℕ → ℤ) : ℕ :=
  let mulN := mulNoise d t q b ℓ B_ksk B_s
  let addN := fun B₁ B₂ => B₁ + B₂ + q % t
  let scaleN := fun (c : ℤ) B => c.natAbs * (B + q % t)
  let baby := babyTableWith mulN 0 B_in k
  let gs := giantTableWith mulN (baby.getD 0 0) r
  let chunk := fun offset => evalBabyChunkWith addN scaleN 0 cs baby (offset * k) k
  evalGiantTreeWith addN mulN chunk gs r 0

private theorem plainLift_zero_eq {d t : ℕ} :
    plainLift (0 : Negacyclic (ZMod t) d) = 0 := by
  ext i
  simp [plainLift]

private theorem phaseRel_add_le {d t q B₁ B₂ : ℕ} (s : Negacyclic (ZMod q) d)
    {ct₁ ct₂ : Ciphertext d q} {m₁ m₂ : Negacyclic (ZMod t) d}
    (h₁ : ∃ v₁, PhaseRel t s ct₁ (plainLift m₁) v₁ ∧ ∀ i, |v₁.coeffs i| ≤ B₁)
    (h₂ : ∃ v₂, PhaseRel t s ct₂ (plainLift m₂) v₂ ∧ ∀ i, |v₂.coeffs i| ≤ B₂) :
    ∃ v, PhaseRel t s (ct₁ + ct₂) (plainLift (m₁ + m₂)) v ∧
      ∀ i, |v.coeffs i| ≤ (B₁ + B₂ + q % t : ℕ) := by
  obtain ⟨v₁, hph₁, hv₁⟩ := h₁
  obtain ⟨v₂, hph₂, hv₂⟩ := h₂
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine ⟨v₁ + v₂, ?_, fun i => ?_⟩
    · simpa [PhaseRel, Ciphertext.phase_add, delta, map_add] using congrArg₂ (· + ·) hph₁ hph₂
    · simp only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add]
      linarith [abs_add_le (v₁.coeffs i) (v₂.coeffs i), hv₁ i, hv₂ i, Int.natCast_nonneg (q % 0)]
  have : NeZero t := ⟨ht.ne'⟩
  exact ⟨_, phase_add_noise_le s ct₁ ct₂ m₁ m₂ v₁ v₂ hph₁ hph₂ hv₁ hv₂⟩

private theorem babyTableWith_bfv_rel {d t q : ℕ}
    (b ℓ B_ksk B_s B_in k r : ℕ)
    (hq_pos : 2 < k ∨ (0 < k ∧ 0 < r) → 0 < q)
    (hq_decomp : 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ d) (hs : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey d q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ d)
    (hrlk : 2 < k ∨ (0 < k ∧ 0 < r) → IsKSK b (castPoly s) ((castPoly s) ^ 2) rlk e_rlk)
    (he : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (hph_in : 1 < k * 2 ^ r → ∃ v_in : Negacyclic ℤ d,
      PhaseRel t (castPoly s) ct (plainLift m) v_in ∧ ∀ i : Fin d, |v_in.coeffs i| ≤ B_in) :
    let mulCt (x y : Ciphertext d q) : Ciphertext d q :=
      materializeCiphertext (mul t b ℓ rlk x y)
    let oneCt : Ciphertext d q := trivialCt t (plainLift (1 : Negacyclic (ZMod t) d))
    let mulN := mulNoise d t q b ℓ B_ksk B_s
    ∀ j, j ≤ k → (2 < k ∨ (0 < k ∧ 0 < r) ∨ (1 < k * 2 ^ r ∧ j = 1) ∨ j = 0) →
      ∃ v, PhaseRel t (castPoly s)
        ((babyTableWith mulCt oneCt ct k).getD (k - j) oneCt) (plainLift (m ^ j)) v ∧
        ∀ i, |v.coeffs i| ≤ (babyTableWith mulN 0 B_in k).getD (k - j) 0 := by
  intro mulCt oneCt mulN j hj hneed
  have h0 : ∃ v, PhaseRel t (castPoly s) oneCt (plainLift (m ^ 0)) v ∧
      ∀ i : Fin d, |v.coeffs i| ≤ (0 : ℕ) :=
    ⟨0, by
      simpa [oneCt] using
        phaseRel_trivialCt (t := t) (q := q) (s := castPoly s)
          (plainLift (1 : Negacyclic (ZMod t) d)),
      fun _ => by simp⟩
  by_cases hmul : (2 < k ∨ (0 < k ∧ 0 < r)) ∧ 1 < k
  · obtain ⟨hm, hk1⟩ := hmul
    have h1k : 1 < k * 2 ^ r := by nlinarith [Nat.one_le_pow r 2 two_pos]
    have : NeZero q := ⟨(hq_pos hm).ne'⟩
    exact babyTableWith_rel
      (P := fun j ct' (B' : ℕ) => ∃ v, PhaseRel t (castPoly s) ct' (plainLift (m ^ j)) v ∧
        ∀ i, |v.coeffs i| ≤ B')
      mulCt mulN oneCt 0 ct B_in h0 (by simpa only [pow_one] using hph_in h1k)
      (fun i j _ _ _ _ _ _ hi hj => by
        dsimp only [mulCt]
        rw [materializeCiphertext_eq]
        simpa only [pow_add] using mul_phaseRel_le b ℓ B_ksk B_s _ _ (hq_decomp hm)
          s (hs hm) rlk e_rlk (hrlk hm) (he hm) hi hj) k j hj
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
        simpa [babyTableWith] using h0
    · have h1k : 1 < k * 2 ^ r := by
        rcases hneed with h | h | h | h
        · omega
        · nlinarith [Nat.one_lt_pow h.2.ne' Nat.one_lt_two]
        · exact h.1
        · omega
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;>
        simpa [babyTableWith] using hph_in h1k

private theorem evalBabyChunkWith_bfv_rel {d t q : ℕ}
    (s : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) (cs : ℕ → ℤ)
    (baby : List (Ciphertext d q)) (babyN : List ℕ) (k r base : ℕ)
    (hlen : baby.length = k + 1) (hlenN : babyN.length = k + 1)
    (hbaby : ∀ j, j ≤ k → (2 < k ∨ (0 < k ∧ 0 < r) ∨ (1 < k * 2 ^ r ∧ j = 1) ∨ j = 0) →
      ∃ v, PhaseRel t (castPoly s)
        (baby.getD (k - j) (trivialCt t (plainLift (1 : Negacyclic (ZMod t) d))))
        (plainLift (m ^ j)) v ∧ ∀ i, |v.coeffs i| ≤ babyN.getD (k - j) 0) :
    let addCt (x y : Ciphertext d q) : Ciphertext d q := materializeCiphertext (x + y)
    ∀ n, n ≤ k →
      ∃ v, PhaseRel t (castPoly s)
        (evalBabyChunkWith addCt bfvScalarMul (trivialCt t 0) cs baby base n)
        (plainLift (∑ j ∈ Finset.range n, (cs (base + j) : ZMod t) • m ^ j)) v ∧
        ∀ i, |v.coeffs i| ≤
          evalBabyChunkWith (fun B₁ B₂ => B₁ + B₂ + q % t) (fun c B => c.natAbs * (B + q % t))
            0 cs babyN base n
  | 0, _ => by
    refine ⟨0, ?_, fun _ => by simp [evalBabyChunkWith]⟩
    rw [Finset.range_zero, Finset.sum_empty, plainLift_zero_eq]
    simpa [evalBabyChunkWith] using
      phaseRel_trivialCt (t := t) (q := q) (s := castPoly s) (0 : Negacyclic ℤ d)
  | j + 1, hj => by
    have hlo := evalBabyChunkWith_bfv_rel s m cs baby babyN k r base hlen hlenN hbaby j (by omega)
    simp only [evalBabyChunkWith, Finset.sum_range_succ]
    split_ifs with hc
    · simpa [hc] using hlo
    · have hneed : 2 < k ∨ (0 < k ∧ 0 < r) ∨ (1 < k * 2 ^ r ∧ j = 1) ∨ j = 0 := by
        by_cases hj0 : j = 0
        · exact Or.inr (Or.inr (Or.inr hj0))
        · by_cases hj1 : j = 1
          · exact Or.inr (Or.inr (Or.inl ⟨by nlinarith [Nat.one_le_pow r 2 two_pos], hj1⟩))
          · exact Or.inl (by omega)
      have hidx : baby.length - 1 - j = k - j := by omega
      have hidxN : babyN.length - 1 - j = k - j := by omega
      obtain ⟨v_x, hph_x, hv_x⟩ := hbaby j (by omega) hneed
      have hph_x' : PhaseRel t (castPoly s)
          (baby.getD (baby.length - 1 - j) (trivialCt t 0)) (plainLift (m ^ j)) v_x := by
        rw [hidx, list_getD_congr_default baby (k - j) _ _ (by omega)]
        exact hph_x
      have hv_x' : ∀ i, |v_x.coeffs i| ≤ babyN.getD (babyN.length - 1 - j) 0 := by
        rwa [hidxN]
      have hsc := bfvScalarMul_phase_and_noise_le (castPoly s) (cs (base + j))
        _ (m ^ j) v_x hph_x' hv_x'
      rw [materializeCiphertext_eq]
      exact phaseRel_add_le (castPoly s) hlo hsc

private theorem evalGiantTreeWith_zero_ct {d q : ℕ} (t b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (gs : List (Ciphertext d q)) :
    ∀ r offset, evalGiantTreeWith
      (fun x y => materializeCiphertext (x + y))
      (fun x y => materializeCiphertext (mul t b ℓ rlk x y))
      (fun _ => trivialCt t (0 : Negacyclic ℤ d)) gs r offset = 0
  | 0, _ => by
    simp only [evalGiantTreeWith]
    exact Ciphertext.ext rfl (by simp [trivialCt])
  | r' + 1, offset => by
    rw [evalGiantTreeWith, evalGiantTreeWith_zero_ct t b ℓ rlk gs r' offset,
      evalGiantTreeWith_zero_ct t b ℓ rlk gs r' (offset + 2 ^ r'),
      materializeCiphertext_eq, materializeCiphertext_eq]
    have hcl0 : centerLiftPoly (0 : Negacyclic (ZMod q) d) = 0 :=
      Negacyclic.ext (funext fun _ => by simp [coeffs_centerLiftPoly])
    have hrs0 : roundScalePoly t q (0 : Negacyclic ℤ d) = 0 :=
      Negacyclic.ext (funext fun _ => by simp [coeffs_roundScalePoly])
    have hpd0 : polyDecomp b ℓ (0 : Negacyclic (ZMod q) d) = 0 :=
      funext fun _ => Negacyclic.ext (funext fun _ => by simp [coeffs_polyDecomp])
    rw [show mul t b ℓ rlk (gs.getD (gs.length - 1 - r') 0) 0 = 0 from by
      refine Ciphertext.ext ?_ ?_ <;> simp [mul, tensorMul, tensorMulInt, QuadCiphertext.map,
        relin, keySwitch, keySwitchWith, hcl0, hrs0, hpd0]]
    exact Ciphertext.ext (add_zero _) (add_zero _)

private theorem evalBabyChunk_range_eq {d t : ℕ} [DecidableEq (Negacyclic (ZMod t) d)]
    (cs : ℕ → ℤ) (m : Negacyclic (ZMod t) d) (k r offset : ℕ) (hoff : offset < 2 ^ r) :
    let f_t := ∑ idx ∈ Finset.range (k * 2 ^ r),
    Polynomial.monomial idx ((cs idx : ZMod t) • (1 : Negacyclic (ZMod t) d))
    evalBabyChunkWith (· + ·) (· * ·) 0 f_t.coeff
      (babyTableWith (· * ·) (1 : Negacyclic (ZMod t) d) m k) (offset * k) k =
      ∑ j ∈ Finset.range k, (cs (offset * k + j) : ZMod t) • m ^ j := by
  intro f_t
  rw [evalBabyChunkWith_eq_sum f_t.coeff m _ k (offset * k)
    (length_babyTableWith _ _ _ k) (babyTableWith_pow_eq m k) k le_rfl]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hlt : offset * k + j < k * 2 ^ r := by nlinarith [Finset.mem_range.mp hj]
  dsimp only [f_t]
  rw [coeff_sum_monomial]
  simp [hlt, one_mul]

private theorem evalPolyBSGS_monomial_sum {d t : ℕ} [DecidableEq (Negacyclic (ZMod t) d)]
    (cs : ℕ → ℤ) (m : Negacyclic (ZMod t) d) (k r : ℕ) :
    evalPolyBSGS k r
      (∑ idx ∈ Finset.range (k * 2 ^ r), Polynomial.monomial idx ((cs idx : ZMod t) • 1)) m =
      ∑ idx ∈ Finset.range (k * 2 ^ r), (cs idx : ZMod t) • m ^ idx := by
  rw [evalPolyBSGS_eq_eval _ m (fun i hi => by
      rw [coeff_sum_monomial]
      simp [show ¬ i < k * 2 ^ r by omega]),
    ← Polynomial.coe_evalRingHom, map_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, smul_mul_assoc, one_mul]

/-- Phase invariant and worst-case `ℕ` noise bound for homomorphic BFV BSGS evaluation (for all
`t : ℕ`, including `t = 0`): `hq_pos`, `hq_decomp`, `hs`, `hrlk`, and `he` are guarded by
`2 < k ∨ (0 < k ∧ 0 < r) →`, while `hph_in` is guarded by `1 < k * 2 ^ r →`. -/
theorem bfvPolyEvalBSGS_phase_and_noise_le {d t q : ℕ}
    (b ℓ B_ksk B_s B_in k r : ℕ) (cs : ℕ → ℤ)
    (hq_pos : 2 < k ∨ (0 < k ∧ 0 < r) → 0 < q)
    (hq_decomp : 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ d) (hs : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey d q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ d)
    (hrlk : 2 < k ∨ (0 < k ∧ 0 < r) → IsKSK b (castPoly s) ((castPoly s) ^ 2) rlk e_rlk)
    (he : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (hph_in : 1 < k * 2 ^ r → ∃ v_in : Negacyclic ℤ d,
      PhaseRel t (castPoly s) ct (plainLift m) v_in ∧ ∀ i : Fin d, |v_in.coeffs i| ≤ B_in) :
    ∃ v : Negacyclic ℤ d,
      PhaseRel t (castPoly s) (bfvPolyEvalBSGS t b ℓ rlk k r cs ct)
        (plainLift (∑ idx ∈ Finset.range (k * 2 ^ r), (cs idx : ZMod t) • m ^ idx)) v ∧
      ∀ i : Fin d, |v.coeffs i| ≤ bfvPolyEvalBSGSNoise d t q b ℓ B_ksk B_s B_in k r cs := by
  classical
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨0, ?_, fun _ => by simp⟩
    simpa only [bfvPolyEvalBSGS, evalBabyChunkWith, zero_mul, Finset.range_zero, Finset.sum_empty,
      plainLift_zero_eq, evalGiantTreeWith_zero_ct, show (0 : Ciphertext d q) = trivialCt t 0 from
        Ciphertext.ext rfl (by simp [trivialCt])] using phaseRel_trivialCt (s := castPoly s) 0
  let mulCt (x y : Ciphertext d q) := materializeCiphertext (mul t b ℓ rlk x y)
  let addCt (x y : Ciphertext d q) := materializeCiphertext (x + y)
  let oneCt : Ciphertext d q := trivialCt t (plainLift (1 : Negacyclic (ZMod t) d))
  let mulN := mulNoise d t q b ℓ B_ksk B_s
  let f_t := ∑ idx ∈ Finset.range (k * 2 ^ r),
    Polynomial.monomial idx ((cs idx : ZMod t) • (1 : Negacyclic (ZMod t) d))
  have hbaby := babyTableWith_bfv_rel b ℓ B_ksk B_s B_in k r hq_pos hq_decomp s hs rlk e_rlk
    hrlk he ct m hph_in
  let P (a : Negacyclic (ZMod t) d) (b : Ciphertext d q) (c : ℕ) :=
    ∃ v, PhaseRel t (castPoly s) b (plainLift a) v ∧ ∀ i : Fin d, |v.coeffs i| ≤ c
  have hchunk : ∀ offset < 2 ^ r, P
      (evalBabyChunkWith (· + ·) (· * ·) 0 f_t.coeff (babyTableWith (· * ·) 1 m k) (offset * k) k)
      (evalBabyChunkWith addCt bfvScalarMul (trivialCt t 0) cs (babyTableWith mulCt oneCt ct k)
        (offset * k) k)
      (evalBabyChunkWith (fun B₁ B₂ => B₁ + B₂ + q % t) (fun c B => c.natAbs * (B + q % t)) 0 cs
        (babyTableWith mulN 0 B_in k) (offset * k) k) := fun offset hoff => by
    rw [evalBabyChunk_range_eq cs m k r offset hoff]
    exact evalBabyChunkWith_bfv_rel s m cs _ _ k r (offset * k)
      (length_babyTableWith _ _ _ k) (length_babyTableWith _ _ _ k) hbaby k le_rfl
  rw [← evalPolyBSGS_monomial_sum cs m k r]
  by_cases hr0 : r = 0
  · subst hr0
    simpa [bfvPolyEvalBSGS, bfvPolyEvalBSGSNoise, evalPolyBSGS, evalGiantTreeWith,
      oneCt, mulCt, addCt, mulN, f_t, Polynomial.monomial] using hchunk 0 one_pos
  have hmul : 2 < k ∨ (0 < k ∧ 0 < r) := Or.inr ⟨Nat.pos_of_ne_zero hk0, Nat.pos_of_ne_zero hr0⟩
  have : NeZero q := ⟨(hq_pos hmul).ne'⟩
  have hmul_rel : ∀ {m₁ m₂ ct₁ ct₂ B₁ B₂}, P m₁ ct₁ B₁ → P m₂ ct₂ B₂ →
      P (m₁ * m₂) (mulCt ct₁ ct₂) (mulN B₁ B₂) := fun h₁ h₂ => by
    rw [show mulCt _ _ = _ from materializeCiphertext_eq _]
    exact mul_phaseRel_le b ℓ B_ksk B_s _ _ (hq_decomp hmul) s (hs hmul) rlk e_rlk (hrlk hmul)
      (he hmul) h₁ h₂
  have hgs_bfv := giantTableWith_rel (P := fun u ct' B' => P (m ^ (k * 2 ^ u)) ct' B') mulCt mulN
    ((babyTableWith mulCt oneCt ct k).getD 0 oneCt) ((babyTableWith mulN 0 B_in k).getD 0 0)
    (by simpa only [Nat.sub_self, pow_zero, mul_one] using
      hbaby k le_rfl (Or.inr (Or.inl ⟨Nat.pos_of_ne_zero hk0, Nat.pos_of_ne_zero hr0⟩)))
    (fun u _ _ _ _ ha hb => by
      simpa only [pow_add, show k * (2 ^ u * 2 ^ 1) = k * 2 ^ u + k * 2 ^ u by ring, mulN] using
        hmul_rel ha hb) r
  dsimp only [bfvPolyEvalBSGS, bfvPolyEvalBSGSNoise, evalPolyBSGS]
  exact evalGiantTreeWith_rel3 (P := P) (· + ·) (· * ·) addCt mulCt
    (fun B₁ B₂ => B₁ + B₂ + q % t) mulN _ _ _ _ _ _ 0 (trivialCt t 0) 0 (2 ^ r)
    (fun _ _ _ _ _ _ h₁ h₂ => by
      rw [show addCt _ _ = _ from materializeCiphertext_eq _]
      exact phaseRel_add_le (castPoly s) h₁ h₂)
    (fun _ _ _ _ _ _ h₁ h₂ => hmul_rel h₁ h₂) hchunk r (length_giantTableWith _ _ r).ge
    (length_giantTableWith _ _ r).ge (length_giantTableWith _ _ r).ge (fun u hu => by
      have hlt : r - 1 - u < r := by omega
      rw [giantTableWith_pow_eq m k r u hu, length_giantTableWith, length_giantTableWith,
        list_getD_congr_default _ _ _ ((babyTableWith mulCt oneCt ct k).getD 0 oneCt)
          ((length_giantTableWith _ _ r).symm ▸ hlt),
        list_getD_congr_default _ _ _ ((babyTableWith mulN 0 B_in k).getD 0 0)
          ((length_giantTableWith _ _ r).symm ▸ hlt)]
      exact hgs_bfv u hu) 0 (by simp)

/-- Decryption correctness of homomorphic BFV BSGS evaluation for any `f : Polynomial ℤ` supported
below `k * 2 ^ r`: `hq_decomp`, `hs`, `hrlk`, and `he` are guarded by
`2 < k ∨ (0 < k ∧ 0 < r) →`, while `hph_in` is guarded by `1 < k * 2 ^ r →`. -/
theorem bfvPolyEvalBSGS_decrypt_correct {d t q : ℕ} [NeZero t]
    (b ℓ B_ksk B_s B_in k r : ℕ) (f : Polynomial ℤ)
    (hsupp : ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0)
    (hq_decomp : 2 < k ∨ (0 < k ∧ 0 < r) → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ d) (hs : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey d q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ d)
    (hrlk : 2 < k ∨ (0 < k ∧ 0 < r) → IsKSK b (castPoly s) ((castPoly s) ^ 2) rlk e_rlk)
    (he : 2 < k ∨ (0 < k ∧ 0 < r) → ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (hph_in : 1 < k * 2 ^ r → ∃ v_in : Negacyclic ℤ d,
      PhaseRel t (castPoly s) ct (plainLift m) v_in ∧ ∀ i : Fin d, |v_in.coeffs i| ≤ B_in)
    (hdec : 2 * (t * bfvPolyEvalBSGSNoise d t q b ℓ B_ksk B_s B_in k r f.coeff +
      (q % t) * (t - 1)) < q) :
    decrypt t (castPoly s) (bfvPolyEvalBSGS t b ℓ rlk k r f.coeff ct) =
      f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m := by
  have hq_pos : 0 < q := by omega
  obtain ⟨v, hph, hv⟩ := bfvPolyEvalBSGS_phase_and_noise_le b ℓ B_ksk B_s B_in k r f.coeff
    (fun _ => hq_pos) hq_decomp s hs rlk e_rlk hrlk he ct m hph_in
  have hplain : (∑ idx ∈ Finset.range (k * 2 ^ r), (f.coeff idx : ZMod t) • m ^ idx) =
      f.eval₂ (Int.castRingHom (Negacyclic (ZMod t) d)) m := by
    by_cases hf : f = 0
    · simp [hf]
    · have hdeg : f.natDegree < k * 2 ^ r :=
        (Polynomial.natDegree_lt_iff_degree_lt hf).mpr
          ((Polynomial.degree_lt_iff_coeff_zero f (k * 2 ^ r)).mpr hsupp)
      rw [Polynomial.eval₂_eq_sum_range' (Int.castRingHom (Negacyclic (ZMod t) d)) hdeg]
      refine Finset.sum_congr rfl fun idx _ => ?_
      simp [Algebra.smul_def]
  rw [← hplain]
  exact decrypt_correct_of_nat_bound (castPoly s) _ _ v hph hv hdec

/-! ### 4. Concrete Non-Degenerate Witnesses -/

private def witBSGSCoeffs : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | 2 => -1
  | 3 => 1
  | 4 => 1
  | 5 => -1
  | 6 => 1
  | 7 => 1
  | _ => 0

private noncomputable def witBSGSPoly : Polynomial ℤ :=
  ∑ i ∈ Finset.range 8, Polynomial.monomial i (witBSGSCoeffs i)

private theorem coeff_witBSGSPoly (i : ℕ) : witBSGSPoly.coeff i = witBSGSCoeffs i := by
  rw [witBSGSPoly, coeff_sum_monomial]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [witBSGSCoeffs]
  | n + 8 => simp [witBSGSCoeffs, show ¬ n + 8 < 8 by omega]

private theorem witBSGS_mulN_le {B₁ B₂ : ℕ} (h₁ : B₁ ≤ 6000) (h₂ : B₂ ≤ 6000) :
    mulNoise 2 3 3145729 1 22 1 1 B₁ B₂ ≤ 16 * (B₁ + B₂) + 144 := by
  have htnb : tensorNoiseBound 2 3 3145729 1 B₁ B₂ ≤ (16 * (B₁ + B₂) + 100 : ℕ) := by
    simp only [tensorNoiseBound, scaledProdNoiseBound]
    cast_nlinarith [h₁, h₂]
  have hfl := Nat.floor_le_of_le htnb
  dsimp only [mulNoise]
  omega

private theorem witBSGS_s_bd (i : Fin 2) :
    |(Negacyclic.ofCoeffs (![0, 1] : Fin 2 → ℤ)).coeffs i| ≤ (1 : ℕ) := by
  fin_cases i <;> decide

private theorem witBSGS_one_bd (i : Fin 2) : |(1 : Negacyclic ℤ 2).coeffs i| ≤ (1 : ℕ) := by
  rw [Negacyclic.coeffs_one]
  split_ifs <;> decide

-- W1: Non-degenerate degree-7 homomorphic evaluation (`k = 2, r = 2`, depth 3) at `d = 2, t = 3,
-- q = 3145729` (`q % t = 1`), `b = 1, ℓ = 22`, secret `s = ![0, 1]` (`s ^ 2 = -1 ≠ s`), mask
-- `a = ![2048, 4096]` (all tensor `c₂` terms nonzero), input noise `v = 1`, and RLK built via
-- `RLWE.kskEncrypt` / `RLWE.isKSK_kskEncrypt` with mask `![1, 2]` and error `1`, decrypting to `X`.
private example :
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, 1]
    let a : Negacyclic (ZMod 3145729) 2 := Negacyclic.ofCoeffs ![2048, 4096]
    let rlk := kskEncrypt (d := 2) (q := 3145729) (ℓ := 22) 1 (castPoly s) ((castPoly s) ^ 2)
      (fun _ => Negacyclic.ofCoeffs ![1, 2]) (fun _ => 1)
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 2]
    let ct := encrypt 3 (castPoly s) a 1 m
    let out := witBSGSPoly.eval₂ (Int.castRingHom (Negacyclic (ZMod 3) 2)) m
    s ^ 2 ≠ s ∧
    decrypt 3 (castPoly s) (bfvPolyEvalBSGS 3 1 22 rlk 2 2 witBSGSPoly.coeff ct) = out ∧
    out = Negacyclic.ofCoeffs ![0, 1] ∧
    out ≠ 0 := by
  have hb2 : mulNoise 2 3 3145729 1 22 1 1 1 1 ≤ 176 :=
    (witBSGS_mulN_le (by decide) (by decide)).trans (by decide)
  have hg1 : mulNoise 2 3 3145729 1 22 1 1 (mulNoise 2 3 3145729 1 22 1 1 1 1)
      (mulNoise 2 3 3145729 1 22 1 1 1 1) ≤ 5776 :=
    (witBSGS_mulN_le (hb2.trans (by decide)) (hb2.trans (by decide))).trans (by omega)
  have hsupp : ∀ i, 2 * 2 ^ 2 ≤ i → witBSGSPoly.coeff i = 0 := fun i hi => by
    rw [coeff_witBSGSPoly]
    match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega | _ + 8 => rfl
  have hdec : 2 * (3 * bfvPolyEvalBSGSNoise 2 3 3145729 1 22 1 1 1 2 2 witBSGSPoly.coeff +
      (3145729 % 3) * (3 - 1)) < 3145729 := by
    change 2 * (3 * bfvPolyEvalBSGSNoise 2 3 3145729 1 22 1 1 1 2 2 (fun i => witBSGSPoly.coeff i) +
      (3145729 % 3) * (3 - 1)) < 3145729
    rw [funext coeff_witBSGSPoly]
    simp only [bfvPolyEvalBSGSNoise, evalGiantTreeWith, giantTableWith, babyTableWith,
      evalBabyChunkWith, witBSGSCoeffs, List.getD_cons_zero, List.getD_cons_succ, List.length_cons,
      List.length_nil, List.headD_cons, Nat.sub_self, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv,
      Nat.reducePow, Nat.reduceMul, Nat.reduceMod, Int.natAbs_one, Int.natAbs_neg,
      zero_add, add_zero, one_mul, mul_one]
    have hlo : mulNoise 2 3 3145729 1 22 1 1 (mulNoise 2 3 3145729 1 22 1 1 1 1) 7 ≤ 3072 :=
      (witBSGS_mulN_le (hb2.trans (by decide)) (B₂ := 7) (by decide)).trans (by omega)
    have hhi : mulNoise 2 3 3145729 1 22 1 1 (mulNoise 2 3 3145729 1 22 1 1 1 1) 5 ≤ 3040 :=
      (witBSGS_mulN_le (hb2.trans (by decide)) (B₂ := 5) (by decide)).trans (by omega)
    have htop := witBSGS_mulN_le (hg1.trans (by decide))
      (B₂ := 5 + mulNoise 2 3 3145729 1 22 1 1 (mulNoise 2 3 3145729 1 22 1 1 1 1) 5 + 1) (by omega)
    norm_num
    omega
  have hs_ne : (Negacyclic.ofCoeffs (![0, 1] : Fin 2 → ℤ)) ^ 2 ≠ Negacyclic.ofCoeffs ![0, 1] :=
    fun h => absurd (by simpa only [sq, Negacyclic.coeffs_mul] using congrArg (·.coeffs 0) h)
      (by decide)
  have hout : witBSGSPoly.eval₂ (Int.castRingHom (Negacyclic (ZMod 3) 2))
      (Negacyclic.ofCoeffs ![1, 2]) = Negacyclic.ofCoeffs ![0, 1] := by
    rw [Polynomial.eval₂_eq_sum_range' _ ((Polynomial.natDegree_lt_iff_degree_lt (fun h0 =>
      absurd (by simpa only [coeff_witBSGSPoly, witBSGSCoeffs] using congrArg (·.coeff 0) h0)
        (by decide))).mpr ((Polynomial.degree_lt_iff_coeff_zero witBSGSPoly 8).mpr hsupp))]
    ext i
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_witBSGSPoly, witBSGSCoeffs,
      eq_intCast, Negacyclic.coeffs_add, Negacyclic.coeffs_mul, Pi.add_apply, zero_add,
      pow_zero, pow_succ]
    fin_cases i <;> decide
  refine ⟨hs_ne, bfvPolyEvalBSGS_decrypt_correct 1 22 1 1 1 2 2 witBSGSPoly hsupp
    (fun _ => by decide) (Negacyclic.ofCoeffs ![0, 1]) (fun _ => witBSGS_s_bd) _ (fun _ => 1)
    (fun _ => isKSK_kskEncrypt 1 _ _ _ _) (fun _ _ => witBSGS_one_bd)
    _ _ (fun _ => ⟨1, phase_encrypt 3 _ _ 1 _, witBSGS_one_bd⟩) hdec, hout,
    fun h0 => absurd (congrArg (·.coeffs 1) (hout.symm.trans h0)) (by decide)⟩

-- W2: Zero-relinearization-key and unguarded-input boundary at `k = 1, r = 0`: evaluates nonzero
-- constant polynomial `2` even with an arbitrary dummy `rlk` and unverified `hq_decomp`, `hs`,
-- `hrlk`, `he`, and `hph_in`.
private example :
    ∀ (rlk : KeySwitchKey 2 3145729 0),
      let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, 1]
      let a : Negacyclic (ZMod 3145729) 2 := Negacyclic.ofCoeffs ![2048, 4096]
      let ct := encrypt 3 (castPoly s) a 1 (Negacyclic.ofCoeffs ![2, 1])
      let out := (Polynomial.C (2 : ℤ)).eval₂ (Int.castRingHom (Negacyclic (ZMod 3) 2))
        (Negacyclic.ofCoeffs ![2, 1])
      decrypt 3 (castPoly s) (bfvPolyEvalBSGS 3 0 0 rlk 1 0 (Polynomial.C (2 : ℤ)).coeff ct) =
        out ∧
      out = Negacyclic.ofCoeffs ![2, 0] ∧
      out ≠ 0 := by
  intro rlk
  have hdec : 2 * (3 * bfvPolyEvalBSGSNoise 2 3 3145729 0 0 0 0 0 1 0
      (Polynomial.C (2 : ℤ)).coeff + (3145729 % 3) * (3 - 1)) < 3145729 := by
    have hcoeff : (fun i => (Polynomial.C (2 : ℤ)).coeff i) = fun i => if i = 0 then 2 else 0 :=
      funext fun i => by rw [Polynomial.coeff_C]
    change 2 * (3 * bfvPolyEvalBSGSNoise 2 3 3145729 0 0 0 0 0 1 0
      (fun i => (Polynomial.C (2 : ℤ)).coeff i) + (3145729 % 3) * (3 - 1)) < 3145729
    rw [hcoeff]
    decide
  have hout : (Polynomial.C (2 : ℤ)).eval₂ (Int.castRingHom (Negacyclic (ZMod 3) 2))
      (Negacyclic.ofCoeffs ![2, 1]) = Negacyclic.ofCoeffs ![2, 0] := by
    ext i
    rw [Polynomial.eval₂_C]
    fin_cases i <;> decide
  refine ⟨bfvPolyEvalBSGS_decrypt_correct 0 0 0 0 0 1 0 (Polynomial.C (2 : ℤ))
    (fun i hi => by
      have hi0 : i ≠ 0 := by omega
      simp only [Polynomial.coeff_C, hi0, ↓reduceIte])
    (fun h => by simp at h) (Negacyclic.ofCoeffs ![0, 1]) (fun h => by simp at h)
    rlk Fin.elim0 (fun h => by simp at h) (fun h => by simp at h) _ _
    (fun h => by simp at h) hdec, hout, ?_⟩
  rw [hout]
  intro h0
  have h0' := congrArg (fun p => p.coeffs 0) h0
  exact absurd h0' (by decide)

-- W3: Pure baby-step mode (`r = 0, k = 3`) evaluating `1 + X + 2 * X ^ 2` at `m = ![1, 1]` with
-- `s = ![0, 1]`, `a = ![2048, 4096]`, RLK mask `![1, 2]`, and error `1`, decrypting to `![2, 2]`.
private example :
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, 1]
    let a : Negacyclic (ZMod 3145729) 2 := Negacyclic.ofCoeffs ![2048, 4096]
    let rlk := kskEncrypt (d := 2) (q := 3145729) (ℓ := 22) 1 (castPoly s) ((castPoly s) ^ 2)
      (fun _ => Negacyclic.ofCoeffs ![1, 2]) (fun _ => 1)
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 1]
    let ct := encrypt 3 (castPoly s) a 1 m
    let f : Polynomial ℤ := Polynomial.C 1 + Polynomial.X + Polynomial.C 2 * Polynomial.X ^ 2
    let out := f.eval₂ (Int.castRingHom (Negacyclic (ZMod 3) 2)) m
    decrypt 3 (castPoly s) (bfvPolyEvalBSGS 3 1 22 rlk 3 0 f.coeff ct) = out ∧
    out = Negacyclic.ofCoeffs ![2, 2] ∧
    out ≠ 0 := by
  set f : Polynomial ℤ := Polynomial.C 1 + Polynomial.X + Polynomial.C 2 * Polynomial.X ^ 2
  have hfc : (fun i => f.coeff i) = fun i => match i with | 0 => 1 | 1 => 1 | 2 => 2 | _ => 0 :=
    funext fun i => by
      match i with
      | 0 => simp [f]
      | 1 => simp [f, Polynomial.coeff_one]
      | 2 => simp [f, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      | n + 3 => simp [f, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow,
          show n + 3 ≠ 1 by omega, show n + 3 ≠ 2 by omega]
  have hdec : 2 * (3 * bfvPolyEvalBSGSNoise 2 3 3145729 1 22 1 1 1 3 0 f.coeff +
      (3145729 % 3) * (3 - 1)) < 3145729 := by
    change 2 * (3 * bfvPolyEvalBSGSNoise 2 3 3145729 1 22 1 1 1 3 0 (fun i => f.coeff i) +
      (3145729 % 3) * (3 - 1)) < 3145729
    rw [hfc]
    simp only [bfvPolyEvalBSGSNoise, evalGiantTreeWith, babyTableWith, evalBabyChunkWith,
      List.getD_cons_zero, List.getD_cons_succ, List.length_cons, List.length_nil,
      Nat.sub_self, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.reduceMod,
      Int.natAbs_one, zero_add, add_zero, one_mul, mul_one]
    have hb2 := witBSGS_mulN_le (B₁ := 1) (B₂ := 1) (by decide) (by decide)
    norm_num
    omega
  have hout : f.eval₂ (Int.castRingHom (Negacyclic (ZMod 3) 2)) (Negacyclic.ofCoeffs ![1, 1]) =
      Negacyclic.ofCoeffs ![2, 2] := by
    ext i
    simp only [f, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X, Polynomial.eval₂_X_pow]
    simp only [eq_intCast, Negacyclic.coeffs_add, Negacyclic.coeffs_mul, Pi.add_apply, sq]
    fin_cases i <;> decide
  refine ⟨bfvPolyEvalBSGS_decrypt_correct 1 22 1 1 1 3 0 f
    (fun i hi => by
      change (fun j => f.coeff j) i = 0
      rw [hfc]
      match i with | 0 | 1 | 2 => omega | _ + 3 => rfl)
    (fun _ => by decide) (Negacyclic.ofCoeffs ![0, 1]) (fun _ => witBSGS_s_bd) _ (fun _ => 1)
    (fun _ => isKSK_kskEncrypt 1 _ _ _ _) (fun _ _ => witBSGS_one_bd)
    _ _ (fun _ => ⟨1, phase_encrypt 3 _ _ 1 _, witBSGS_one_bd⟩) hdec, hout,
    fun h0 => absurd (congrArg (·.coeffs 0) (hout.symm.trans h0)) (by decide)⟩

-- W4: Linear baby-step boundary (`k = 2, r = 0, b = 0, ℓ = 0`): evaluates `1 + 2 * X` at
-- `m = ![2, 1]` with arbitrary dummy `rlk` and unverified `hq_decomp`, `hs`, `hrlk`, and `he`.
private example :
    ∀ (rlk : KeySwitchKey 2 3145729 0),
      let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, 1]
      let a : Negacyclic (ZMod 3145729) 2 := Negacyclic.ofCoeffs ![2048, 4096]
      let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
      let ct := encrypt 3 (castPoly s) a 1 m
      let f : Polynomial ℤ := Polynomial.C 1 + Polynomial.C 2 * Polynomial.X
      let out := f.eval₂ (Int.castRingHom (Negacyclic (ZMod 3) 2)) m
      decrypt 3 (castPoly s) (bfvPolyEvalBSGS 3 0 0 rlk 2 0 f.coeff ct) = out ∧
      out = Negacyclic.ofCoeffs ![2, 2] ∧
      out ≠ 0 := by
  intro rlk
  set f : Polynomial ℤ := Polynomial.C 1 + Polynomial.C 2 * Polynomial.X
  have hfc : (fun i => f.coeff i) = fun i => match i with | 0 => 1 | 1 => 2 | _ => 0 :=
    funext fun i => by
      match i with
      | 0 => simp [f]
      | 1 => simp [f, Polynomial.coeff_one, Polynomial.coeff_X]
      | n + 2 => simp [f, Polynomial.coeff_one, Polynomial.coeff_X, show n + 2 ≠ 1 by omega]
  have hdec : 2 * (3 * bfvPolyEvalBSGSNoise 2 3 3145729 0 0 0 0 1 2 0 f.coeff +
      (3145729 % 3) * (3 - 1)) < 3145729 := by
    change 2 * (3 * bfvPolyEvalBSGSNoise 2 3 3145729 0 0 0 0 1 2 0 (fun i => f.coeff i) +
      (3145729 % 3) * (3 - 1)) < 3145729
    rw [hfc]
    decide
  have hout : f.eval₂ (Int.castRingHom (Negacyclic (ZMod 3) 2)) (Negacyclic.ofCoeffs ![2, 1]) =
      Negacyclic.ofCoeffs ![2, 2] := by
    ext i
    rw [show f = Polynomial.C (1 : ℤ) + Polynomial.C (2 : ℤ) * Polynomial.X from rfl,
      Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C,
      Polynomial.eval₂_X, map_one, map_ofNat,
      show (2 : Negacyclic (ZMod 3) 2) = 1 + 1 from one_add_one_eq_two.symm]
    simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_mul, Negacyclic.coeffs_one, Pi.add_apply]
    fin_cases i <;> decide
  refine ⟨bfvPolyEvalBSGS_decrypt_correct 0 0 0 0 1 2 0 f
    (fun i hi => by
      change (fun j => f.coeff j) i = 0
      rw [hfc]
      match i with | 0 | 1 => omega | _ + 2 => rfl)
    (fun h => by simp at h) (Negacyclic.ofCoeffs ![0, 1]) (fun h => by simp at h)
    rlk Fin.elim0 (fun h => by simp at h) (fun h => by simp at h)
    _ _ (fun _ => ⟨1, phase_encrypt 3 _ _ 1 _, witBSGS_one_bd⟩) hdec, hout,
    fun h0 => absurd (congrArg (·.coeffs 0) (hout.symm.trans h0)) (by decide)⟩

end Cslib.Crypto.RLWE.BFV
