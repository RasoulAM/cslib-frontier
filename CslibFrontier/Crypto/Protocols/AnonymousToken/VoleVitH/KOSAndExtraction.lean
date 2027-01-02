/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.VOLE.KOSExtractor
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import CslibFrontier.Foundations.FieldTheory.OreStickelbergerRabin.NormalBasis
public import CslibFrontier.Probability.HashFamily.Polynomial
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.FieldTheory.Finite.CodeArithmetic
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 5-Key KOS Interpolation, Binary Small-VOLE Extraction, and Bitness Counterexample

Formalizes the 5-key KOS consistency check, straight-line binary small-VOLE extraction, and a
concrete bitness-necessity counterexample for VOLE-in-the-Head (VitH) proofs (following Jonathan
Katz's December 2026 MOLE security definitions and proofs draft, IETF MOLE work with comments from
Chris Patton, and Flamini et al., `eprint.iacr.org/2026/870`, building on [BaumEtAl2026FAEST]):

1. **5-Key KOS Linear Hash, Exact `eta` Bound, and `VOLE.KOSExtractor` Instantiation**:
   * `VithKosKey`, `vithKosHashLinear`: `F(Y)_j = Phi_{k_{j+1}}(Y) + lam_j * Phi_{k_0}(Y)` for
     `j < 4`, with `lam_0..lam_3, k_0..k_3 ∈ F` and a 64-bit key `k_4 ∈ K64` injected via
     `emb64 : K64 ↪ F`.
   * `vithBracket`, `vithBracket_eq_kosAffineDefect`, `vithKosHash_bracket_eq`: characteristic-2
     equivalence with `VOLE.kosAffineDefect` and mask cancellation `F([Y]) = [T]`.
   * `vithKosEta`, `toOuterMeasure_vithKosHash_eq_le_eta`: proves
     `Pr[F(Y) = t] ≤ N⁻⁴ + ((m - 1) / N)⁴ * min(1, (m - 1) / |K64|)` for every `Y ≠ 0`.
   * `vithCheckMap`, `vithKosCheckLinear`, `VithKosOpening`,
     `toOuterMeasure_hasKOSBadTriple_vith_le`, `exists_unique_kosLine_of_not_hasKOSBadTriple`:
     instantiates `VOLE.KOSExtractor` directly on
     `H(key)(Y, T) := T + vithKosHashLinear emb64 key m Y`, deriving both the
     `(openings.length.choose 3) * eta` bad-triple bound and unique affine-line interpolation
     directly from `VOLE.toOuterMeasure_hasKOSBadTriple_le` and
     `VOLE.kosExtract_eval_eq_of_not_hasKOSBadTriple`.
2. **Straight-Line Binary Small-VOLE Extraction under Explicit Bitness Constraints**:
   * `HasBitnessConstraints`: explicit hypothesis `C_0(w) = ... = C_{M-1}(w) = 0 → w ∈ {0, 1}^n`,
     discharged by `hasBitnessConstraints_of_bitPolys` when each wire has `w_j * (w_j + 1) = 0`.
   * `vithCandidateWitness`, `extract_binary_smallVole_of_bitness`: proves straight-line binary
     extraction (`∃ i₀ : Fin τ, w* = d + u^(i₀) + corr_{i₀}`) over any `[Module (ZMod 2) F]`
     field directly from `HasBitnessConstraints` and two distinct challenges `δ ≠ δ'`, without
     rewinding.
3. **17-Block CRT Bitness-Necessity Counterexample**:
   * Constructs 17 kernel-verified pairwise-coprime monic binary polynomials of degrees
     `(8, 7, ..., 7)` (total degree `120`, matching `FAEST-EM-128f`'s `(τ = 17, λ = 128)`
     parameters and `(8, 7, ..., 7)` block widths; note that `FAEST-EM-128f` itself in
     `CslibFrontier/Crypto/Protocols/FAEST/Challenge.lean` splits the 120 non-grinding challenge
     bits into contiguous slices rather than CRT residues) partitioned into `I_0 = {0..7}`
     (`deg P_0 = 57`) and `I_1 = {8..16}` (`deg P_1 = 63`) inside `BinaryField 128`.
   * Builds the explicit `ZMod 2`-linear CRT challenge embedding `crt17W` (`crt17W_injective`) and
     non-binary slope `crt17CounterSlope ∉ {0, 1}`, and proves `bitness_counterexample_crt17`:
     all hypotheses (`hWinj`, `hsat`, `hne`, `hsmall`) of `extract_binary_smallVole_of_bitness`
     hold on a `57`-dimensional `ZMod 2`-subspace (with `u` bound directly through `crt17W`, also
     satisfying the KOS affine check), while `HasBitnessConstraints` fails and every binary
     candidate witness `w^(i)` (`i : Fin 17`) fails both the constraint `C_0` and the conclusion
     of `extract_binary_smallVole_of_bitness`.

## Main definitions

* `VithKosKey`, `vithKosHashLinear`, `vithCheckMap`, `vithKosCheckLinear`, `vithBracket`,
  `vithKosEta`, `VithKosOpening`: 5-key KOS hash, combined check map, 3-point bracket, `eta`
  bound, and opening record.
* `zmod2ToField`, `HasBitnessConstraints`, `vithCandidateWitness`: binary embedding, explicit
  bitness-constraint predicate, and straight-line candidate witness.
* `crt17BlockDeg`, `Crt17BlockChal`, `crt17ModCodes`, `crt17ModPoly`, `crt17P0Poly`, `crt17P1Poly`,
  `crt17FieldEval`, `crt17CounterSlope`, `crt17Decomp`, `crt17Equiv`, `crt17W`,
  `crt17RawCounterMap`, `crt17CounterMap`, `crt17CounterSubspace`: 17-block CRT challenge-embedding
  counterexample at `(τ = 17, λ = 128)`.

## Main results

* `vithBracket_eq_kosAffineDefect`, `vithKosHash_bracket_eq`: characteristic-2 equivalence with
  `VOLE.kosAffineDefect` and mask cancellation.
* `toOuterMeasure_vithKosHash_eq_le_eta`, `toOuterMeasure_hasKOSBadTriple_vith_le`,
  `exists_unique_kosLine_of_not_hasKOSBadTriple`: exact 5-key `eta` bound, `choose 3` union bound,
  and affine-line extraction via `VOLE.KOSExtractor`.
* `hasBitnessConstraints_of_bitPolys`, `extract_binary_smallVole_of_bitness`: straight-line binary
  extraction under `HasBitnessConstraints`.
* `crt17ModPoly_pairwise_coprime`, `crt17Decomp_bijective`, `crt17W_injective`,
  `crt17CounterSlope_not_binary`, `crt17CounterSubspace_finrank`, `crt17W_counterMask_eq`,
  `bitness_counterexample_crt17`: non-vacuous `57`-dimensional refutation of the
  dropped-`HasBitnessConstraints` version of `extract_binary_smallVole_of_bitness`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleVitH

open Finset Cslib Cslib.Probability Cslib.Crypto.Protocols.VOLE
open Cslib.FieldTheory.OreStickelberger
open scoped BigOperators ENNReal Polynomial

/-! ### 1. 5-Key KOS Linear Hash, Exact `eta` Bound, and `VOLE.KOSExtractor` Instantiation -/

section VithKOS

/-- Five-key KOS challenge `(lam_0..lam_3, k_0, k_1..k_3, k_4)`: four multipliers
`lam : Fin 4 → F`, primary key `k0 : F`, three full-field secondary keys `kMain : Fin 3 → F`,
and one 64-bit secondary key `k4 : K64` embedded into `F`. -/
@[ext]
structure VithKosKey (F K64 : Type) where
  /-- Independent multipliers `lam_0, lam_1, lam_2, lam_3 ∈ F`. -/
  lam : Fin 4 → F
  /-- Shared primary polynomial-hash key `k_0 ∈ F`. -/
  k0 : F
  /-- Full-field secondary polynomial-hash keys `k_1, k_2, k_3 ∈ F`. -/
  kMain : Fin 3 → F
  /-- Zero-extended 64-bit secondary polynomial-hash key `k_4 ∈ K64`. -/
  k4 : K64
  deriving DecidableEq

/-- Canonical product equivalence for `VithKosKey F K64`. -/
@[expose] def vithKosKeyEquiv (F K64 : Type) :
    VithKosKey F K64 ≃ (Fin 4 → F) × (F × (Fin 3 → F) × K64) where
  toFun k := (k.lam, (k.k0, k.kMain, k.k4))
  invFun := fun (lam, k0, kMain, k4) => ⟨lam, k0, kMain, k4⟩
  left_inv k := by
    cases k
    rfl
  right_inv := fun (_, _, _, _) => rfl

instance instFintypeVithKosKey (F K64 : Type) [Fintype F] [Fintype K64] :
    Fintype (VithKosKey F K64) :=
  Fintype.ofEquiv _ (vithKosKeyEquiv F K64).symm

instance instNonemptyVithKosKey (F K64 : Type) [Nonempty F] [Nonempty K64] :
    Nonempty (VithKosKey F K64) :=
  ⟨⟨fun _ => Classical.arbitrary F, Classical.arbitrary F, fun _ => Classical.arbitrary F,
    Classical.arbitrary K64⟩⟩

private theorem card_vithKosKey (F K64 : Type) [Fintype F] [Fintype K64] :
    Fintype.card (VithKosKey F K64) = Fintype.card F ^ 8 * Fintype.card K64 := by
  rw [Fintype.card_congr (vithKosKeyEquiv F K64)]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  ring

/-- Secondary evaluation point `k_{j+1}` (`k_1, k_2, k_3` for `j < 3` and `emb64 k_4` for
`j = 3`). -/
@[expose] def VithKosKey.kSec {F K64 : Type} (emb64 : K64 ↪ F)
    (key : VithKosKey F K64) (j : Fin 4) : F :=
  if hj : j.val < 3 then key.kMain ⟨j.val, hj⟩ else emb64 key.k4

/-- Five-key KOS linear map `F : F^m →ₗ[F] F^4`, defined by
`F(Y)_j = Phi_{k_{j+1}}(Y) + lam_j * Phi_{k_0}(Y)`. -/
@[expose] def vithKosHashLinear {F K64 : Type} [Field F] (emb64 : K64 ↪ F)
    (key : VithKosKey F K64) (m : ℕ) : (Fin m → F) →ₗ[F] (Fin 4 → F) where
  toFun Y j := coeffPolyHash (key.kSec emb64 j) Y + key.lam j * coeffPolyHash key.k0 Y
  map_add' X Y := funext fun j => by
    simp only [Pi.add_apply, coeffPolyHash_add]
    ring
  map_smul' c Y := funext fun j => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, coeffPolyHash_smul]
    ring

/-- Coordinate formula for `vithKosHashLinear`. -/
@[simp] theorem vithKosHashLinear_apply {F K64 : Type} [Field F]
    (emb64 : K64 ↪ F) (key : VithKosKey F K64) (m : ℕ) (Y : Fin m → F) (j : Fin 4) :
    vithKosHashLinear emb64 key m Y j =
      coeffPolyHash (key.kSec emb64 j) Y + key.lam j * coeffPolyHash key.k0 Y := rfl

/-- Three-point collinearity bracket
`[B] = (z_2 + z_3) • B_1 + (z_3 + z_1) • B_2 + (z_1 + z_2) • B_3`. -/
@[expose] def vithBracket {F V : Type*} [Add F] [Add V] [SMul F V]
    (z₁ z₂ z₃ : F) (B₁ B₂ B₃ : V) : V :=
  (z₂ + z₃) • B₁ + (z₃ + z₁) • B₂ + (z₁ + z₂) • B₃

/-- Over any characteristic-2 field, `vithBracket` equals `VOLE.kosAffineDefect` identically. -/
theorem vithBracket_eq_kosAffineDefect {F V : Type*} [Field F] [CharP F 2]
    [AddCommGroup V] [Module F V] (z₁ z₂ z₃ : F) (B₁ B₂ B₃ : V) :
    vithBracket z₁ z₂ z₃ B₁ B₂ B₃ = kosAffineDefect (z₁, B₁) (z₂, B₂) (z₃, B₃) := by
  have h2F : (2 : F) = 0 := CharTwo.two_eq_zero
  have h2V : ∀ v : V, (2 : F) • v = 0 := fun v => by rw [h2F, zero_smul]
  have hdiff : vithBracket z₁ z₂ z₃ B₁ B₂ B₃ - kosAffineDefect (z₁, B₁) (z₂, B₂) (z₃, B₃) =
      (2 : F) • (z₂ • B₁ + z₃ • B₂ + z₁ • B₃) := by
    simp only [vithBracket, kosAffineDefect]
    module
  rw [h2V] at hdiff
  exact sub_eq_zero.mp hdiff

/-- **Mask cancellation under the 3-point bracket**: if three openings satisfy
`T_r + Flin Y_r = Vtilde + z_r • Utilde` over characteristic 2, then `Flin [Y] = [T]`. -/
theorem vithKosHash_bracket_eq {F V W : Type*} [Field F] [CharP F 2]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (Flin : V →ₗ[F] W) (Utilde Vtilde : W)
    {z₁ z₂ z₃ : F} {Y₁ Y₂ Y₃ : V} {T₁ T₂ T₃ : W}
    (h₁ : T₁ + Flin Y₁ = Vtilde + z₁ • Utilde)
    (h₂ : T₂ + Flin Y₂ = Vtilde + z₂ • Utilde)
    (h₃ : T₃ + Flin Y₃ = Vtilde + z₃ • Utilde) :
    Flin (vithBracket z₁ z₂ z₃ Y₁ Y₂ Y₃) = vithBracket z₁ z₂ z₃ T₁ T₂ T₃ := by
  have h2W : ∀ w : W, (2 : F) • w = 0 := fun w => by rw [CharTwo.two_eq_zero, zero_smul]
  have hsum : vithBracket z₁ z₂ z₃ T₁ T₂ T₃ + Flin (vithBracket z₁ z₂ z₃ Y₁ Y₂ Y₃) = 0 := by
    have hlin : vithBracket z₁ z₂ z₃ T₁ T₂ T₃ + Flin (vithBracket z₁ z₂ z₃ Y₁ Y₂ Y₃) =
        (z₂ + z₃) • (T₁ + Flin Y₁) + (z₃ + z₁) • (T₂ + Flin Y₂) +
        (z₁ + z₂) • (T₃ + Flin Y₃) := by
      simp only [vithBracket, map_add, map_smul]
      module
    rw [hlin, h₁, h₂, h₃]
    have hcomb :
        (z₂ + z₃) • (Vtilde + z₁ • Utilde) + (z₃ + z₁) • (Vtilde + z₂ • Utilde) +
        (z₁ + z₂) • (Vtilde + z₃ • Utilde) =
        (2 : F) • ((z₁ + z₂ + z₃) • Vtilde + (z₁ * z₂ + z₁ * z₃ + z₂ * z₃) • Utilde) := by
      module
    rw [hcomb, h2W]
  have h2add : ∀ w : W, w + w = 0 := fun w => by
    have := h2W w
    rwa [two_smul] at this
  calc Flin (vithBracket z₁ z₂ z₃ Y₁ Y₂ Y₃)
      = (vithBracket z₁ z₂ z₃ T₁ T₂ T₃ + vithBracket z₁ z₂ z₃ T₁ T₂ T₃) +
          Flin (vithBracket z₁ z₂ z₃ Y₁ Y₂ Y₃) := by rw [h2add, zero_add]
    _ = vithBracket z₁ z₂ z₃ T₁ T₂ T₃ +
          (vithBracket z₁ z₂ z₃ T₁ T₂ T₃ + Flin (vithBracket z₁ z₂ z₃ Y₁ Y₂ Y₃)) := by abel
    _ = vithBracket z₁ z₂ z₃ T₁ T₂ T₃ := by rw [hsum, add_zero]

/-- Five-key KOS collision bound `eta`:
`eta(N, m, K64card) = N⁻⁴ + ((m - 1) / N)⁴ * min(1, (m - 1) / K64card)`. -/
@[expose] noncomputable def vithKosEta (N m K64card : ℕ) : ℝ :=
  ((N : ℝ) ^ 4)⁻¹ +
    (((m - 1 : ℕ) : ℝ) / (N : ℝ)) ^ 4 *
      min 1 (((m - 1 : ℕ) : ℝ) / (K64card : ℝ))

private theorem vithKosEta_nonneg (N m K64card : ℕ) : 0 ≤ vithKosEta N m K64card := by
  unfold vithKosEta
  have hmin : (0 : ℝ) ≤ min 1 (((m - 1 : ℕ) : ℝ) / (K64card : ℝ)) :=
    le_min zero_le_one (by positivity)
  positivity

private def deltaLast {F : Type*} [Zero F] (m' : ℕ) (c : F) : Fin (m' + 1) → F :=
  fun i => if i.val = m' then c else 0

private theorem coeffPolyHash_deltaLast {F : Type*} [Field F] (k : F) (m' : ℕ) (c : F) :
    coeffPolyHash k (deltaLast m' c) = c := by
  rw [coeffPolyHash_eq_polynomialHash_rev, polynomialHash,
    Finset.sum_eq_single (0 : Fin (m' + 1))]
  · simp [deltaLast]
  · intro j _ hj0
    have hj : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
    have hne : m' - j.val ≠ m' := by omega
    simp [deltaLast, Fin.val_rev, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem card_filter_coeffPolyHash_eq_le {F S : Type*} [Field F] [Fintype S] [Nonempty S]
    [DecidableEq F] (emb : S ↪ F) {m' : ℕ} {Y : Fin (m' + 1) → F}
    (hnonconst : ∃ i : Fin (m' + 1), i.val < m' ∧ Y i ≠ 0) (c : F) :
    (Finset.univ.filter fun s : S => coeffPolyHash (emb s) Y = c).card ≤ m' := by
  let Y' : Fin (m' + 1) → F := Y - deltaLast m' c
  have hY'ne : Y' ≠ 0 := by
    obtain ⟨i, hi, hYi⟩ := hnonconst
    intro h0
    have := congrFun h0 i
    simp [Y', deltaLast, Nat.ne_of_lt hi, hYi] at this
  have hU := isUniversalHash_coeffPolyHash_of_embedding emb (m' + 1) Y' 0 hY'ne
  rw [PMF.toOuterMeasure_uniformOfFintype, ← div_eq_mul_inv, Nat.add_sub_cancel,
    ENNReal.div_le_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    ENNReal.div_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)] at hU
  have hfilt : (Finset.univ.filter fun s : S => coeffPolyHash (emb s) Y = c) =
      Finset.univ.filter fun s : S =>
        coeffPolyHash (emb s) Y' = coeffPolyHash (emb s) (0 : Fin (m' + 1) → F) := by
    ext s
    have hlin : coeffPolyHash (emb s) Y' = coeffPolyHash (emb s) Y - c := by
      have h := (coeffPolyHashLinear (emb s) (m' + 1)).map_sub Y (deltaLast m' c)
      simpa [coeffPolyHashLinear_apply, coeffPolyHash_deltaLast] using h
    simp [hlin, sub_eq_zero]
  rw [hfilt]
  exact_mod_cast hU

/-- **Exact 5-key KOS collision bound (`eta`)**: for any nonzero vector `Y : Fin m → F` and any
target `t : Fin 4 → F`, a uniform 5-key challenge `key ← VithKosKey F K64` satisfies `F(Y) = t`
with probability at most `vithKosEta |F| m |K64|`. -/
theorem toOuterMeasure_vithKosHash_eq_le_eta {F K64 : Type} [Field F] [Fintype F]
    [Fintype K64] [Nonempty K64] (emb64 : K64 ↪ F) {m : ℕ}
    {Y : Fin m → F} (hY : Y ≠ 0) (t : Fin 4 → F) :
    ((PMF.uniformOfFintype (VithKosKey F K64)).toOuterMeasure
        {key | vithKosHashLinear emb64 key m Y = t}).toReal ≤
      vithKosEta (Fintype.card F) m (Fintype.card K64) := by
  classical
  cases m with
  | zero => exact absurd (funext fun i => i.elim0) hY
  | succ m' =>
    set N := Fintype.card F
    set K := Fintype.card K64
    let A := Finset.univ.filter fun key : VithKosKey F K64 =>
      vithKosHashLinear emb64 key (m' + 1) Y = t ∧ coeffPolyHash key.k0 Y ≠ 0
    let B := Finset.univ.filter fun key : VithKosKey F K64 =>
      vithKosHashLinear emb64 key (m' + 1) Y = t ∧ coeffPolyHash key.k0 Y = 0
    have hsplit : (Finset.univ.filter fun key : VithKosKey F K64 =>
        vithKosHashLinear emb64 key (m' + 1) Y = t).card ≤ A.card + B.card := by
      refine (Finset.card_le_card fun key hk => ?_).trans (Finset.card_union_le A B)
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hk ⊢
      tauto
    have hA_le : A.card ≤ N ^ 4 * K := by
      refine (Finset.card_le_card_of_injOn (fun key : VithKosKey F K64 =>
          (key.k0, key.kMain, key.k4)) (fun _ _ => Finset.mem_univ _) ?_).trans_eq ?_
      · rintro ⟨l₁, k0₁, kM₁, k4₁⟩ h₁ ⟨l₂, k0₂, kM₂, k4₂⟩ h₂ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        have ⟨h1e, h1n⟩ := (Finset.mem_filter.mp h₁).2
        have h2e := (Finset.mem_filter.mp h₂).2.1
        refine VithKosKey.ext (funext fun j => ?_) rfl rfl rfl
        have he := (congrFun h1e j).trans (congrFun h2e j).symm
        simp only [vithKosHashLinear_apply] at he
        exact mul_right_cancel₀ h1n (add_left_cancel he)
      · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, N, K]
        ring
    have hB_le : B.card ≤ N ^ 4 * m' ^ 4 * min K m' := by
      by_cases hnc : ∃ i : Fin (m' + 1), i.val < m' ∧ Y i ≠ 0
      · let S0 := Finset.univ.filter fun k0 : F => coeffPolyHash k0 Y = 0
        let Sj : Fin 3 → Finset F := fun j =>
          Finset.univ.filter fun k : F => coeffPolyHash k Y = t j.castSucc
        let S4 := Finset.univ.filter fun k4 : K64 => coeffPolyHash (emb64 k4) Y = t 3
        calc B.card ≤ ((Finset.univ : Finset (Fin 4 → F)) ×ˢ
                (S0 ×ˢ (Fintype.piFinset Sj ×ˢ S4))).card := by
              refine Finset.card_le_card_of_injOn (vithKosKeyEquiv F K64) ?_
                (fun _ _ _ _ h => (vithKosKeyEquiv F K64).injective h)
              intro key hkey
              have ⟨h1, h0⟩ := (Finset.mem_filter.mp hkey).2
              simp only [Finset.mem_coe, vithKosKeyEquiv, Equiv.coe_fn_mk, Finset.mem_product,
                Finset.mem_univ, true_and, Fintype.mem_piFinset, S0, Sj, S4, Finset.mem_filter]
              refine ⟨h0, fun j => ?_, ?_⟩
              · simpa [vithKosHashLinear_apply, h0, VithKosKey.kSec, j.isLt] using
                  congrFun h1 j.castSucc
              · simpa [vithKosHashLinear_apply, h0, VithKosKey.kSec] using congrFun h1 3
          _ = N ^ 4 * (S0.card * ((∏ j : Fin 3, (Sj j).card) * S4.card)) := by
              simp [Finset.card_product, Fintype.card_piFinset, N]
          _ ≤ N ^ 4 * (m' * ((∏ _j : Fin 3, m') * min K m')) := by
              gcongr
              · exact card_filter_coeffPolyHash_eq_le (Function.Embedding.refl F) hnc 0
              · exact card_filter_coeffPolyHash_eq_le (Function.Embedding.refl F) hnc _
              · exact le_min ((Finset.card_filter_le _ _).trans_eq (by simp [K]))
                  (card_filter_coeffPolyHash_eq_le emb64 hnc (t 3))
          _ = N ^ 4 * m' ^ 4 * min K m' := by
              simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              ring
      · push Not at hnc
        set c := Y ⟨m', Nat.lt_succ_self m'⟩
        have hYeq : Y = deltaLast m' c := funext fun i => by
          by_cases hi : i.val = m'
          · simpa [deltaLast, hi, c] using congrArg Y (Fin.ext hi)
          · simp [deltaLast, hi, hnc i (by omega)]
        have hcne : c ≠ 0 := fun hc0 => hY (funext fun i => by
          rw [hYeq, hc0]
          simp [deltaLast])
        have hBempty : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun key hk => by
          have h0 := (Finset.mem_filter.mp hk).2.2
          rw [hYeq, coeffPolyHash_deltaLast] at h0
          exact hcne h0
        simp [hBempty]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr Fintype.card_pos
    rw [PMF.toOuterMeasure_uniformOfFintype_toReal, card_vithKosKey, Nat.cast_mul, Nat.cast_pow,
      div_le_iff₀ (by positivity)]
    refine (show ((Finset.univ.filter fun key : VithKosKey F K64 =>
        vithKosHashLinear emb64 key (m' + 1) Y = t).card : ℝ) ≤
        ((N ^ 4 * K + N ^ 4 * m' ^ 4 * min K m' : ℕ) : ℝ) by
      exact_mod_cast hsplit.trans (Nat.add_le_add hA_le hB_le)).trans_eq ?_
    change ((N ^ 4 * K + N ^ 4 * m' ^ 4 * min K m' : ℕ) : ℝ) =
      vithKosEta N (m' + 1) K * ((N : ℝ) ^ 8 * K)
    unfold vithKosEta
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.mono_cast.map_min,
      add_mul, div_eq_mul_inv, mul_pow, inv_pow]
    have hN4 : ((N : ℝ) ^ 4)⁻¹ * (N : ℝ) ^ 8 = (N : ℝ) ^ 4 := by
      rw [show (N : ℝ) ^ 8 = (N : ℝ) ^ 4 * (N : ℝ) ^ 4 by ring, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero 4 hNpos.ne'), one_mul]
    have hKmin : min (1 : ℝ) ((m' : ℝ) * (K : ℝ)⁻¹) * K = min (K : ℝ) m' := by
      rw [min_mul_of_nonneg _ _ hKpos.le, one_mul, mul_assoc, inv_mul_cancel₀ hKpos.ne', mul_one]
    rw [← mul_assoc, hN4,
      show (m' : ℝ) ^ 4 * ((N : ℝ) ^ 4)⁻¹ * min 1 ((m' : ℝ) * (K : ℝ)⁻¹) * ((N : ℝ) ^ 8 * K) =
        (((N : ℝ) ^ 4)⁻¹ * (N : ℝ) ^ 8) * (m' : ℝ) ^ 4 *
          (min 1 ((m' : ℝ) * (K : ℝ)⁻¹) * K) by ring,
      hN4, hKmin]

/-- An opening triple `(chal, resp, tag)` recorded for a 5-key KOS consistency check. -/
@[ext]
structure VithKosOpening (F : Type) (m : ℕ) where
  /-- Field challenge `z ∈ F`. -/
  chal : F
  /-- Response vector `Y ∈ F^m`. -/
  resp : Fin m → F
  /-- Consistency tag `T ∈ F^4`. -/
  tag : Fin 4 → F

/-- Convert a `VithKosOpening` into a `(chal, (resp, tag))` opening for `VOLE.KOSExtractor`. -/
@[expose] def VithKosOpening.toPair {F : Type} {m : ℕ} (p : VithKosOpening F m) :
    F × ((Fin m → F) × (Fin 4 → F)) :=
  (p.chal, (p.resp, p.tag))

/-- Combined KOS check linear map `(Y, T) ↦ T + Flin Y` pairing a response `Y` with its tag `T`
for direct instantiation of `VOLE.KOSExtractor`. -/
@[expose] def vithCheckMap {F : Type} [Field F] {m : ℕ}
    (Flin : (Fin m → F) →ₗ[F] (Fin 4 → F)) :
    ((Fin m → F) × (Fin 4 → F)) →ₗ[F] (Fin 4 → F) where
  toFun p := p.2 + Flin p.1
  map_add' p q := by
    simp only [Prod.snd_add, Prod.fst_add, map_add]
    abel
  map_smul' c p := by
    simp only [Prod.smul_snd, Prod.smul_fst, map_smul, RingHom.id_apply, smul_add]

/-- Five-key KOS consistency linear map `(Y, T) ↦ T + vithKosHashLinear emb64 key m Y`. -/
@[expose] def vithKosCheckLinear {F K64 : Type} [Field F] (emb64 : K64 ↪ F)
    (key : VithKosKey F K64) (m : ℕ) :
    ((Fin m → F) × (Fin 4 → F)) →ₗ[F] (Fin 4 → F) :=
  vithCheckMap (vithKosHashLinear emb64 key m)

private theorem isUniversalHash_vithKosCheckLinear {F K64 : Type} [Field F] [Fintype F]
    [Fintype K64] [Nonempty K64] (emb64 : K64 ↪ F) (m : ℕ) :
    IsUniversalHash (PMF.uniformOfFintype (VithKosKey F K64))
      (fun key p => vithKosCheckLinear emb64 key m p)
      (ENNReal.ofReal (vithKosEta (Fintype.card F) m (Fintype.card K64))) := by
  intro p q hpq
  have hset : {key : VithKosKey F K64 |
      vithKosCheckLinear emb64 key m p = vithKosCheckLinear emb64 key m q} =
      {key | vithKosHashLinear emb64 key m (p.1 - q.1) = q.2 - p.2} := by
    ext key
    simp only [Set.mem_ofPred_eq, vithKosCheckLinear, vithCheckMap, LinearMap.coe_mk, AddHom.coe_mk,
      map_sub]
    constructor
    · intro h
      rw [sub_eq_iff_eq_add]
      calc vithKosHashLinear emb64 key m p.1
          = (p.2 + vithKosHashLinear emb64 key m p.1) - p.2 := (add_sub_cancel_left _ _).symm
        _ = (q.2 + vithKosHashLinear emb64 key m q.1) - p.2 := by rw [h]
        _ = q.2 - p.2 + vithKosHashLinear emb64 key m q.1 := by abel
    · intro h
      calc p.2 + vithKosHashLinear emb64 key m p.1
          = p.2 + (q.2 - p.2 + vithKosHashLinear emb64 key m q.1) := by rw [eq_add_of_sub_eq h]
        _ = q.2 + vithKosHashLinear emb64 key m q.1 := by abel
  rw [hset]
  by_cases hY : p.1 = q.1
  · have hT : p.2 ≠ q.2 := fun hT => hpq (Prod.ext hY hT)
    have hemp : {key : VithKosKey F K64 |
        vithKosHashLinear emb64 key m (p.1 - q.1) = q.2 - p.2} = ∅ := by
      ext key
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hY, sub_self, map_zero]
      exact (sub_ne_zero.mpr hT.symm).symm
    rw [hemp, MeasureTheory.measure_empty]
    exact zero_le
  · exact (ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _)
      (vithKosEta_nonneg _ _ _)).mpr
      (toOuterMeasure_vithKosHash_eq_le_eta emb64 (sub_ne_zero.mpr hY) (q.2 - p.2))

/-- **KOS triple union bound (via `VOLE.KOSExtractor`)**: over a uniform 5-key challenge
`key ← VithKosKey F K64`, `VOLE.HasKOSBadTriple` holds on `openings` under `vithKosCheckLinear`
with probability at most `(openings.length.choose 3) * vithKosEta |F| m |K64|`. -/
theorem toOuterMeasure_hasKOSBadTriple_vith_le {F K64 : Type} [Field F] [Fintype F]
    [Fintype K64] [Nonempty K64] (emb64 : K64 ↪ F) {m : ℕ}
    (openings : List (VithKosOpening F m)) :
    ((PMF.uniformOfFintype (VithKosKey F K64)).toOuterMeasure
        {key | HasKOSBadTriple (vithKosCheckLinear emb64 key m)
          (openings.map VithKosOpening.toPair)}).toReal ≤
      (openings.length.choose 3 : ℝ) * vithKosEta (Fintype.card F) m (Fintype.card K64) := by
  have h := toOuterMeasure_hasKOSBadTriple_le (isUniversalHash_vithKosCheckLinear emb64 m)
    (openings.map VithKosOpening.toPair)
  rw [List.length_map] at h
  ennreal_to_real at h
  rw [ENNReal.toReal_ofReal (vithKosEta_nonneg _ _ _), mul_comm] at h
  exact h

/-- **Affine-line interpolation outside `VOLE.HasKOSBadTriple`**: instantiating
`VOLE.kosExtract_eval_eq_of_not_hasKOSBadTriple` via `vithCheckMap Flin`, whenever `openings`
has a unique response per challenge and `¬ HasKOSBadTriple (vithCheckMap Flin) ...`, any
`(Utilde, Vtilde)` accepting at least two distinct challenges yields a unique
`line : KOSLine (Fin m → F)` matching every accepted opening in `openings`. -/
theorem exists_unique_kosLine_of_not_hasKOSBadTriple {F : Type} [Field F] {m : ℕ}
    (Flin : (Fin m → F) →ₗ[F] (Fin 4 → F))
    {openings : List (VithKosOpening F m)}
    (hgraph : ∀ p ∈ openings, ∀ q ∈ openings, p.chal = q.chal → p.resp = q.resp)
    (hnobad : ¬ HasKOSBadTriple (vithCheckMap Flin) (openings.map VithKosOpening.toPair))
    (Utilde Vtilde : Fin 4 → F)
    {p₀ p₁ : VithKosOpening F m}
    (hp₀ : p₀ ∈ openings) (hp₁ : p₁ ∈ openings) (hne : p₀.chal ≠ p₁.chal)
    (hacc₀ : p₀.tag + Flin p₀.resp = Vtilde + p₀.chal • Utilde)
    (hacc₁ : p₁.tag + Flin p₁.resp = Vtilde + p₁.chal • Utilde) :
    ∃! line : KOSLine (Fin m → F),
      ∀ p ∈ openings, p.tag + Flin p.resp = Vtilde + p.chal • Utilde →
        line.eval p.chal = p.resp := by
  classical
  let target : KOSLine (Fin 4 → F) := ⟨Utilde, Vtilde⟩
  let acc : List (VithKosOpening F m) :=
    openings.filter fun p => decide (p.tag + Flin p.resp = Vtilde + p.chal • Utilde)
  have hacc_mem : ∀ p, p ∈ acc ↔ p ∈ openings ∧ p.tag + Flin p.resp = Vtilde + p.chal • Utilde :=
    fun p => by simp [acc]
  have hgraph_acc : IsResponseGraph (acc.map VithKosOpening.toPair) := by
    intro a ha b hb hchal
    obtain ⟨pa, hpa, rfl⟩ := List.mem_map.mp ha
    obtain ⟨pb, hpb, rfl⟩ := List.mem_map.mp hb
    obtain ⟨hpa_mem, hpa_acc⟩ := (hacc_mem pa).mp hpa
    obtain ⟨hpb_mem, hpb_acc⟩ := (hacc_mem pb).mp hpb
    have hchal' : pa.chal = pb.chal := hchal
    have hresp : pa.resp = pb.resp := hgraph pa hpa_mem pb hpb_mem hchal'
    have htag : pa.tag = pb.tag := by
      have heq : pa.tag + Flin pa.resp = pb.tag + Flin pa.resp := by
        rw [hpa_acc, hchal', ← hpb_acc, hresp]
      exact add_right_cancel heq
    exact Prod.ext hresp htag
  have hnobad_acc : ¬ HasKOSBadTriple (vithCheckMap Flin) (acc.map VithKosOpening.toPair) := by
    rintro ⟨a₀, ha₀, a₁, ha₁, a₂, ha₂, hne01, hne02, hne12, hdef, hzero⟩
    have lift : ∀ a ∈ acc.map VithKosOpening.toPair, a ∈ openings.map VithKosOpening.toPair := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      exact List.mem_map_of_mem ((hacc_mem p).mp hp).1
    exact hnobad ⟨a₀, lift a₀ ha₀, a₁, lift a₁ ha₁, a₂, lift a₂ ha₂,
      hne01, hne02, hne12, hdef, hzero⟩
  let fullLine := kosExtract (vithCheckMap Flin) (acc.map VithKosOpening.toPair) target
  let line : KOSLine (Fin m → F) := ⟨Prod.fst fullLine.slope, Prod.fst fullLine.intercept⟩
  have heval : ∀ p ∈ openings, p.tag + Flin p.resp = Vtilde + p.chal • Utilde →
      line.eval p.chal = p.resp := by
    intro p hp hacc
    have hfull := kosExtract_eval_eq_of_not_hasKOSBadTriple (vithCheckMap Flin) hgraph_acc
      hnobad_acc target (List.mem_map_of_mem ((hacc_mem p).mpr ⟨hp, hacc⟩))
      (by simpa [vithCheckMap, VithKosOpening.toPair, target, KOSLine.eval, add_comm] using hacc)
    simpa [line, KOSLine.eval, VithKosOpening.toPair] using congrArg Prod.fst hfull
  refine ⟨line, heval, fun line' hline' =>
    KOSLine.eq_of_eval_eq hne
      ((hline' p₀ hp₀ hacc₀).trans (heval p₀ hp₀ hacc₀).symm)
      ((hline' p₁ hp₁ hacc₁).trans (heval p₁ hp₁ hacc₁).symm)⟩

end VithKOS

/-! ### 2. Straight-Line Binary Small-VOLE Extraction under Explicit Bitness Constraints -/

section BinarySmallVOLE

/-- Canonical bit embedding `ZMod 2 →+* F` into any characteristic-2 field `F`. -/
@[expose] def zmod2ToField {F : Type*} [Field F] [CharP F 2] : ZMod 2 →+* F :=
  ZMod.castHom dvd_rfl F

/-- Every image of `zmod2ToField` is binary (`0` or `1`). -/
theorem zmod2ToField_eq_zero_or_one {F : Type*} [Field F] [CharP F 2] (b : ZMod 2) :
    zmod2ToField (F := F) b = 0 ∨ zmod2ToField (F := F) b = 1 := by
  fin_cases b
  · exact Or.inl (map_zero _)
  · exact Or.inr (map_one _)

/-- **Explicit Bitness-Constraint Hypothesis**: every field assignment `w : Fin n → F`
simultaneously annihilating all constraint polynomials `C_0, ..., C_{M-1}` must be binary
(`w j ∈ {0, 1}` for all `j : Fin n`). Required for straight-line binary small-VOLE extraction. -/
@[expose] def HasBitnessConstraints {F : Type*} [CommSemiring F] {n M : ℕ}
    (C : Fin M → MvPolynomial (Fin n) F) : Prop :=
  ∀ w : Fin n → F, (∀ r : Fin M, MvPolynomial.eval w (C r) = 0) →
    ∀ j : Fin n, w j = 0 ∨ w j = 1

/-- Including the degree-2 bitness polynomials `w_j * (w_j + 1) = 0` for every witness wire `j`
discharges `HasBitnessConstraints` over any characteristic-2 field. -/
theorem hasBitnessConstraints_of_bitPolys {F : Type*} [Field F] [CharP F 2] {n M : ℕ}
    (C : Fin M → MvPolynomial (Fin n) F)
    (hbits : ∀ j : Fin n, ∃ r : Fin M,
      C r = MvPolynomial.X j * (MvPolynomial.X j + 1)) :
    HasBitnessConstraints C := by
  intro w hzero j
  obtain ⟨r, hr⟩ := hbits j
  have hev := hzero r
  rw [hr, map_mul, map_add, MvPolynomial.eval_X, map_one, mul_eq_zero] at hev
  rcases hev with h0 | h1
  · exact Or.inl h0
  · right
    have h2 := CharTwo.add_self_eq_zero (1 : F)
    calc w j = (w j + 1) + 1 := by rw [add_assoc, h2, add_zero]
      _ = 1 := by rw [h1, zero_add]

/-- Candidate witness `w^(i) = d + u^(i) + corr_i ∈ {0, 1}^n` for repetition `i : Fin τ`. -/
@[expose] def vithCandidateWitness {τ n : ℕ}
    (d : Fin n → ZMod 2) (u corr : Fin τ → Fin n → ZMod 2) (i : Fin τ) : Fin n → ZMod 2 :=
  fun j => d j + u i j + corr i j

/-- **Straight-Line Binary Small-VOLE Extraction under `HasBitnessConstraints`**:
suppose the extracted affine slope `s : Fin n → F` satisfies:
1. `w* = s + d` vanishes on all constraints `C_0, ..., C_{M-1}`,
2. `HasBitnessConstraints C`,
3. there exist two distinct raw challenges `δ ≠ δ'` at which the small-VOLE reconstruction
   difference `W((u^(i)_j + corr_{i,j}) • (δ_i + δ'_i))` equals `s_j * W(δ + δ')`, where `W` is an
   injective `F_2`-linear map into `F`.

Then there exists a single repetition index `i₀ : Fin τ` (working simultaneously for all
`j : Fin n`) such that `w* = zmod2ToField ∘ vithCandidateWitness d u corr i₀`. No rewinding and no
enumeration of the accepted challenge set are needed. -/
theorem extract_binary_smallVole_of_bitness {F : Type} [Field F] [CharP F 2] [Module (ZMod 2) F]
    {τ n M : ℕ} {BlockChal : Fin τ → Type}
    [∀ i, AddCommGroup (BlockChal i)] [∀ i, Module (ZMod 2) (BlockChal i)]
    (W : (∀ i : Fin τ, BlockChal i) →ₗ[ZMod 2] F) (hWinj : Function.Injective W)
    (C : Fin M → MvPolynomial (Fin n) F)
    (hbit : HasBitnessConstraints C)
    (d : Fin n → ZMod 2) (u corr : Fin τ → Fin n → ZMod 2)
    (s : Fin n → F)
    (hsat : ∀ r : Fin M, MvPolynomial.eval (fun j => s j + zmod2ToField (d j)) (C r) = 0)
    (δ δ' : ∀ i : Fin τ, BlockChal i) (hne : δ ≠ δ')
    (hsmall : ∀ j : Fin n,
      s j * W (δ + δ') = W (fun i => (u i j + corr i j) • (δ i + δ' i))) :
    ∃ i₀ : Fin τ, ∀ j : Fin n,
      s j + zmod2ToField (d j) = zmod2ToField (vithCandidateWitness d u corr i₀ j) := by
  have h2F : ∀ x : F, x + x = 0 := CharTwo.add_self_eq_zero
  have hsum_ne : δ + δ' ≠ 0 := by
    intro h0
    apply hne
    funext i
    have hi := congrFun h0 i
    simp only [Pi.add_apply, Pi.zero_apply] at hi
    have h2b : ∀ x : BlockChal i, x + x = 0 := fun x => by
      have : ((1 : ZMod 2) + 1) • x = 0 := by
        rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
      rwa [add_smul, one_smul] at this
    calc δ i = δ i + (δ' i + δ' i) := by rw [h2b, add_zero]
      _ = (δ i + δ' i) + δ' i := by abel
      _ = δ' i := by rw [hi, zero_add]
  have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin τ, (δ + δ') i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hsum_ne (funext hall)
  refine ⟨i₀, fun j => ?_⟩
  have hwbin : s j + zmod2ToField (d j) = 0 ∨ s j + zmod2ToField (d j) = 1 := hbit _ hsat j
  have hsbin : ∃ sb : ZMod 2, s j = zmod2ToField sb := by
    rcases hwbin with h0 | h1
    · refine ⟨d j, ?_⟩
      calc s j = (s j + zmod2ToField (d j)) + zmod2ToField (d j) := by
              rw [add_assoc, h2F, add_zero]
        _ = zmod2ToField (d j) := by rw [h0, zero_add]
    · refine ⟨d j + 1, ?_⟩
      rw [map_add, map_one]
      calc s j = (s j + zmod2ToField (d j)) + zmod2ToField (d j) := by
              rw [add_assoc, h2F, add_zero]
        _ = 1 + zmod2ToField (d j) := by rw [h1]
        _ = zmod2ToField (d j) + 1 := add_comm _ _
  obtain ⟨sb, hsb⟩ := hsbin
  have hsmul : s j * W (δ + δ') = W (sb • (δ + δ')) := by
    rw [hsb, map_smul]
    rcases ZMod.eq_zero_or_one sb with rfl | rfl <;> simp
  have hvec : sb • (δ + δ') = fun i => (u i j + corr i j) • (δ i + δ' i) :=
    hWinj (hsmul.symm.trans (hsmall j))
  have hcoord := congrFun hvec i₀
  simp only [Pi.smul_apply, Pi.add_apply] at hcoord
  have hsb_eq : sb = u i₀ j + corr i₀ j := by
    by_contra hneq
    have hdiff : sb + (u i₀ j + corr i₀ j) = 1 := by
      generalize hb : u i₀ j + corr i₀ j = b at hneq ⊢
      rcases ZMod.eq_zero_or_one sb with rfl | rfl <;>
        rcases ZMod.eq_zero_or_one b with rfl | rfl <;> simp_all
    have hzero : (sb + (u i₀ j + corr i₀ j)) • (δ i₀ + δ' i₀) = 0 := by
      rw [add_smul, hcoord]
      have : ((1 : ZMod 2) + 1) • ((u i₀ j + corr i₀ j) • (δ i₀ + δ' i₀)) = 0 := by
        rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
      rwa [add_smul, one_smul] at this
    rw [hdiff, one_smul] at hzero
    exact hi₀ hzero
  simp only [hsb, hsb_eq, vithCandidateWitness, map_add]
  abel

end BinarySmallVOLE

/-! ### 3. Concrete 17-Block CRT Bitness-Necessity Counterexample (`57`-Dim Subspace) -/

section BitnessCounterexample

/-- Block degree `(8, 7, ..., 7)` for each of the 17 CRT challenge blocks (total degree `120`,
matching the `(τ = 17, λ = 128)` parameters and block widths of `FAEST-EM-128f`; note that
`FAEST-EM-128f` itself in `CslibFrontier/Crypto/Protocols/FAEST/Challenge.lean` uses contiguous
bit slices rather than CRT residue blocks). -/
@[expose] def crt17BlockDeg (i : Fin 17) : ℕ :=
  if i.val = 0 then 8 else 7

/-- Block challenge space `Fin (crt17BlockDeg i) → ZMod 2` for CRT block `i : Fin 17`. -/
abbrev Crt17BlockChal (i : Fin 17) : Type :=
  Fin (crt17BlockDeg i) → ZMod 2

/-- Concrete 17 pairwise-coprime monic binary polynomial codes of degrees `(8, 7, ..., 7)`
(`8 + 16 * 7 = 120`, `I_0 = {0..7}` sum `57`, `I_1 = {8..16}` sum `63`). -/
@[expose] def crt17ModCodes : Fin 17 → ℕ :=
  ![283, 131, 137, 143, 145, 157, 167, 171,
    185, 191, 193, 203, 211, 213, 229, 239, 241]

/-- Monic `(ZMod 2)[X]` modulus `M_i` for `i : Fin 17`. -/
@[expose] noncomputable def crt17ModPoly (i : Fin 17) : (ZMod 2)[X] :=
  polyOfCode (crt17ModCodes i)

private theorem crt17ModCodes_all_coprime :
    ∀ i j : Fin 17, i ≠ j →
      checkPairCoprime (crt17ModCodes i) (crt17ModCodes j) = true := by
  decide +kernel

/-- All 17 CRT counterexample moduli are pairwise coprime in `(ZMod 2)[X]`. -/
theorem crt17ModPoly_pairwise_coprime :
    ∀ i j : Fin 17, i ≠ j → IsCoprime (crt17ModPoly i) (crt17ModPoly j) :=
  fun i j hij => isCoprime_of_checkPairCoprime (crt17ModCodes_all_coprime i j hij)

private theorem crt17ModPoly_monic_and_natDegree (i : Fin 17) :
    (crt17ModPoly i).Monic ∧ (crt17ModPoly i).natDegree = crt17BlockDeg i := by
  have hne : crt17ModCodes i ≠ 0 := by fin_cases i <;> decide
  refine ⟨monic_of_ne_zero (polyOfCode_ne_zero_and_natDegree hne).1, ?_⟩
  rw [crt17ModPoly, natDegree_polyOfCode hne, crt17BlockDeg]
  fin_cases i <;> decide

/-- Product `P_0 = ∏_{i ∈ I_0} M_i` (`I_0 = {0..7}`) of degree `57`. -/
@[expose] noncomputable def crt17P0Poly : (ZMod 2)[X] :=
  ∏ i : Fin 8, crt17ModPoly ⟨i.val, by omega⟩

/-- Product `P_1 = ∏_{i ∈ I_1} M_i` (`I_1 = {8..16}`) of degree `63`. -/
@[expose] noncomputable def crt17P1Poly : (ZMod 2)[X] :=
  ∏ i : Fin 9, crt17ModPoly ⟨i.val + 8, by omega⟩

private theorem crt17P0Poly_monic_and_natDegree :
    crt17P0Poly.Monic ∧ crt17P0Poly.natDegree = 57 := by
  have hmon : ∀ i : Fin 8, (crt17ModPoly ⟨i.val, by omega⟩).Monic :=
    fun i => (crt17ModPoly_monic_and_natDegree _).1
  refine ⟨Polynomial.monic_prod_of_monic _ _ fun i _ => hmon i, ?_⟩
  rw [crt17P0Poly, Polynomial.natDegree_prod_of_monic _ _ fun i _ => hmon i]
  simp_rw [fun i : Fin 8 => (crt17ModPoly_monic_and_natDegree ⟨i.val, by omega⟩).2]
  decide

private theorem crt17P1Poly_monic_and_natDegree :
    crt17P1Poly.Monic ∧ crt17P1Poly.natDegree = 63 := by
  have hmon : ∀ i : Fin 9, (crt17ModPoly ⟨i.val + 8, by omega⟩).Monic :=
    fun i => (crt17ModPoly_monic_and_natDegree _).1
  refine ⟨Polynomial.monic_prod_of_monic _ _ fun i _ => hmon i, ?_⟩
  rw [crt17P1Poly, Polynomial.natDegree_prod_of_monic _ _ fun i _ => hmon i]
  simp_rw [fun i : Fin 9 => (crt17ModPoly_monic_and_natDegree ⟨i.val + 8, by omega⟩).2]
  decide

private theorem crt17P0_add_P1_natDegree : (crt17P0Poly + crt17P1Poly).natDegree = 63 := by
  have hlt : crt17P0Poly.natDegree < crt17P1Poly.natDegree := by
    rw [crt17P0Poly_monic_and_natDegree.2, crt17P1Poly_monic_and_natDegree.2]
    decide
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, crt17P1Poly_monic_and_natDegree.2]

/-- Canonical field evaluation `(ZMod 2)[X] →+* BinaryField 128` via reduction modulo
`leastIrreducible 128`. -/
@[expose] noncomputable def crt17FieldEval : (ZMod 2)[X] →+* BinaryField 128 :=
  AdjoinRoot.mk (leastIrreducible 128)

private theorem crt17FieldEval_ne_zero_of_natDegree_lt {p : (ZMod 2)[X]} (hp0 : p ≠ 0)
    (hdeg : p.natDegree < 128) : crt17FieldEval p ≠ 0 := by
  intro h0
  have hdvd : leastIrreducible 128 ∣ p := AdjoinRoot.mk_eq_zero.mp h0
  have hle : (leastIrreducible 128).natDegree ≤ p.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hp0
  rw [natDegree_leastIrreducible (by decide : (128 : ℕ) ≠ 0)] at hle
  omega

private theorem crt17P0_add_P1_ne_zero : crt17P0Poly + crt17P1Poly ≠ 0 := by
  intro h0
  have hdeg := crt17P0_add_P1_natDegree
  rw [h0, Polynomial.natDegree_zero] at hdeg
  omega

private theorem crt17FieldEval_P0_add_P1_ne_zero :
    crt17FieldEval crt17P0Poly + crt17FieldEval crt17P1Poly ≠ 0 := by
  rw [← map_add]
  refine crt17FieldEval_ne_zero_of_natDegree_lt crt17P0_add_P1_ne_zero ?_
  rw [crt17P0_add_P1_natDegree]
  decide

/-- Non-binary slope `s = W(P_0) / (W(P_0) + W(P_1)) ∈ BinaryField 128`. -/
@[expose] noncomputable def crt17CounterSlope : BinaryField 128 :=
  crt17FieldEval crt17P0Poly * (crt17FieldEval crt17P0Poly + crt17FieldEval crt17P1Poly)⁻¹

/-- `crt17CounterSlope` is strictly non-binary (`s ≠ 0` and `s ≠ 1` in `BinaryField 128`). -/
theorem crt17CounterSlope_not_binary :
    crt17CounterSlope ≠ 0 ∧ crt17CounterSlope ≠ 1 := by
  have hp0_ne : crt17FieldEval crt17P0Poly ≠ 0 := by
    refine crt17FieldEval_ne_zero_of_natDegree_lt crt17P0Poly_monic_and_natDegree.1.ne_zero ?_
    rw [crt17P0Poly_monic_and_natDegree.2]
    decide
  have hp1_ne : crt17FieldEval crt17P1Poly ≠ 0 := by
    refine crt17FieldEval_ne_zero_of_natDegree_lt crt17P1Poly_monic_and_natDegree.1.ne_zero ?_
    rw [crt17P1Poly_monic_and_natDegree.2]
    decide
  have hsum_ne := crt17FieldEval_P0_add_P1_ne_zero
  refine ⟨mul_ne_zero hp0_ne (inv_ne_zero hsum_ne), ?_⟩
  intro h1
  have heq : crt17FieldEval crt17P0Poly =
      crt17FieldEval crt17P0Poly + crt17FieldEval crt17P1Poly := by
    have := congrArg (· * (crt17FieldEval crt17P0Poly + crt17FieldEval crt17P1Poly)) h1
    simpa [crt17CounterSlope, mul_assoc, inv_mul_cancel₀ hsum_ne] using this
  exact hp1_ne (add_left_cancel (heq.symm.trans (add_zero _).symm))

private theorem coeffVecToPoly_add {d : ℕ} (v w : Fin d → ZMod 2) :
    coeffVecToPoly (v + w) = coeffVecToPoly v + coeffVecToPoly w := by
  ext k
  simp only [Polynomial.coeff_add, coeff_coeffVecToPoly, Pi.add_apply]
  split_ifs <;> simp

private theorem coeffVecToPoly_zero {d : ℕ} :
    coeffVecToPoly (0 : Fin d → ZMod 2) = 0 := by
  ext k
  simp [coeff_coeffVecToPoly]

private theorem coeffVecToPoly_inj {d : ℕ} :
    Function.Injective (coeffVecToPoly (F := ZMod 2) (d := d)) := by
  intro v w h
  funext i
  simpa [coeff_coeffVecToPoly, i.isLt] using
    congrArg (fun p : (ZMod 2)[X] => p.coeff i.val) h

/-- Forward CRT decomposition mapping a `120`-bit polynomial coefficient vector to its `17`
residue blocks modulo `crt17ModPoly i`. -/
@[expose] noncomputable def crt17Decomp :
    (Fin 120 → ZMod 2) →ₗ[ZMod 2] (∀ i : Fin 17, Crt17BlockChal i) where
  toFun r i k := (coeffVecToPoly r %ₘ crt17ModPoly i).coeff k.val
  map_add' r₁ r₂ := funext fun i => funext fun k => by
    simp only [Pi.add_apply, coeffVecToPoly_add, Polynomial.add_modByMonic, Polynomial.coeff_add]
  map_smul' c r := funext fun i => funext fun k => by
    rcases ZMod.eq_zero_or_one c with rfl | rfl
    · simp [coeffVecToPoly_zero]
    · simp

/-- The 17-block CRT decomposition `crt17Decomp` is bijective (hence a `ZMod 2`-linear
equivalence). -/
theorem crt17Decomp_bijective : Function.Bijective crt17Decomp := by
  have hinj : Function.Injective crt17Decomp := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    have hdvd_i : ∀ i : Fin 17, crt17ModPoly i ∣ coeffVecToPoly r := fun i => by
      have hmon := (crt17ModPoly_monic_and_natDegree i).1
      rw [← Polynomial.modByMonic_eq_zero_iff_dvd hmon]
      ext k
      by_cases hk : k < crt17BlockDeg i
      · exact congrFun (congrFun hr i) ⟨k, hk⟩
      · have hdeg := Polynomial.degree_modByMonic_lt (coeffVecToPoly r) hmon
        rw [Polynomial.degree_eq_natDegree hmon.ne_zero,
          (crt17ModPoly_monic_and_natDegree i).2] at hdeg
        exact Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hdeg (WithBot.coe_le_coe.mpr (not_lt.mp hk)))
    have hdvd_all : (∏ i : Fin 17, crt17ModPoly i) ∣ coeffVecToPoly r :=
      Finset.prod_dvd_of_coprime (fun i _ j _ hij => crt17ModPoly_pairwise_coprime i j hij)
        (fun i _ => hdvd_i i)
    have hpoly0 : coeffVecToPoly r = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hdvd_all hne
      have hprod_deg : (∏ i : Fin 17, crt17ModPoly i).natDegree = 120 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ =>
          (crt17ModPoly_monic_and_natDegree i).1]
        simp_rw [fun i : Fin 17 => (crt17ModPoly_monic_and_natDegree i).2]
        decide
      have hlt := coeffVecToPoly_natDegree_lt r hne
      omega
    exact coeffVecToPoly_inj (hpoly0.trans coeffVecToPoly_zero.symm)
  refine (Fintype.bijective_iff_injective_and_card crt17Decomp).mpr ⟨hinj, ?_⟩
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi]
  simp only [Crt17BlockChal, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    Finset.prod_pow_eq_pow_sum]
  decide

/-- `ZMod 2`-linear CRT equivalence between `120`-bit coefficient vectors and `17`-block CRT
challenge vectors of widths `(8, 7, ..., 7)`. -/
@[expose] noncomputable def crt17Equiv :
    (Fin 120 → ZMod 2) ≃ₗ[ZMod 2] (∀ i : Fin 17, Crt17BlockChal i) :=
  LinearEquiv.ofBijective crt17Decomp crt17Decomp_bijective

/-- Explicit `ZMod 2`-linear CRT challenge embedding
`W : (∀ i : Fin 17, Crt17BlockChal i) →ₗ[ZMod 2] BinaryField 128`, reconstructing the degree-`<120`
CRT polynomial and reducing modulo `leastIrreducible 128`. -/
@[expose] noncomputable def crt17W :
    (∀ i : Fin 17, Crt17BlockChal i) →ₗ[ZMod 2] BinaryField 128 where
  toFun b := crt17FieldEval (coeffVecToPoly (crt17Equiv.symm b))
  map_add' b₁ b₂ := by
    rw [map_add, coeffVecToPoly_add, map_add]
  map_smul' c b := by
    rcases ZMod.eq_zero_or_one c with rfl | rfl
    · simp [coeffVecToPoly_zero]
    · simp

/-- The CRT challenge embedding `crt17W` is injective (`hWinj` of
`extract_binary_smallVole_of_bitness`). -/
theorem crt17W_injective : Function.Injective crt17W := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  have hpoly0 : coeffVecToPoly (crt17Equiv.symm b) = 0 := by
    by_contra hne
    have hlt : (coeffVecToPoly (crt17Equiv.symm b)).natDegree < 128 :=
      lt_trans (coeffVecToPoly_natDegree_lt _ hne) (by decide : 120 < 128)
    exact crt17FieldEval_ne_zero_of_natDegree_lt hne hlt hb
  have hvec0 : crt17Equiv.symm b = 0 := coeffVecToPoly_inj (hpoly0.trans coeffVecToPoly_zero.symm)
  simpa using congrArg crt17Equiv hvec0

/-- Raw `120`-bit coefficient-vector embedding `q ↦ (P_0 + P_1) * coeffVecToPoly q`. -/
@[expose] noncomputable def crt17RawCounterMap :
    (Fin 57 → ZMod 2) →ₗ[ZMod 2] (Fin 120 → ZMod 2) where
  toFun q := fun k => ((crt17P0Poly + crt17P1Poly) * coeffVecToPoly q).coeff k.val
  map_add' q₁ q₂ := funext fun k => by
    simp only [Pi.add_apply, coeffVecToPoly_add, mul_add, Polynomial.coeff_add]
  map_smul' c q := funext fun k => by
    rcases ZMod.eq_zero_or_one c with rfl | rfl
    · simp [coeffVecToPoly_zero]
    · simp

private theorem coeffVecToPoly_crt17RawCounterMap (q : Fin 57 → ZMod 2) :
    coeffVecToPoly (crt17RawCounterMap q) = (crt17P0Poly + crt17P1Poly) * coeffVecToPoly q := by
  ext k
  rw [coeff_coeffVecToPoly]
  split_ifs with hk
  · rfl
  · symm
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    by_cases hq : coeffVecToPoly q = 0
    · simp only [hq, mul_zero, Polynomial.natDegree_zero]
      omega
    · have hd1 := crt17P0_add_P1_natDegree
      have hd2 := coeffVecToPoly_natDegree_lt q hq
      have hmul := Polynomial.natDegree_mul crt17P0_add_P1_ne_zero hq
      omega

/-- Linear embedding `q ↦ crt17Equiv ((P_0 + P_1) * coeffVecToPoly q)` mapping `Fin 57 → ZMod 2`
into `∀ i : Fin 17, Crt17BlockChal i`. -/
@[expose] noncomputable def crt17CounterMap :
    (Fin 57 → ZMod 2) →ₗ[ZMod 2] (∀ i : Fin 17, Crt17BlockChal i) :=
  crt17Equiv.toLinearMap.comp crt17RawCounterMap

private theorem crt17CounterMap_injective : Function.Injective crt17CounterMap := by
  intro q₁ q₂ heq
  have hraw : crt17RawCounterMap q₁ = crt17RawCounterMap q₂ := crt17Equiv.injective heq
  have hp := congrArg coeffVecToPoly hraw
  rw [coeffVecToPoly_crt17RawCounterMap, coeffVecToPoly_crt17RawCounterMap] at hp
  exact coeffVecToPoly_inj (mul_left_cancel₀ crt17P0_add_P1_ne_zero hp)

/-- The `57`-dimensional `ZMod 2`-subspace of `17`-block CRT challenges witnessing the necessity
of `HasBitnessConstraints` in `extract_binary_smallVole_of_bitness`. -/
@[expose] noncomputable def crt17CounterSubspace :
    Submodule (ZMod 2) (∀ i : Fin 17, Crt17BlockChal i) :=
  LinearMap.range crt17CounterMap

/-- Exact `ZMod 2`-dimension of `crt17CounterSubspace` is `57`. -/
theorem crt17CounterSubspace_finrank :
    Module.finrank (ZMod 2) crt17CounterSubspace = 57 := by
  rw [crt17CounterSubspace,
    ← LinearEquiv.finrank_eq (LinearEquiv.ofInjective crt17CounterMap crt17CounterMap_injective),
    Module.finrank_fin_fun]

/-- On every block challenge `δ ∈ crt17CounterSubspace`, zeroing the `I_0 = {0..7}` blocks and
retaining the `I_1 = {8..16}` blocks multiplies `crt17W δ` by the non-binary field slope
`crt17CounterSlope`. -/
theorem crt17W_counterMask_eq {δ : ∀ i : Fin 17, Crt17BlockChal i}
    (hδ : δ ∈ crt17CounterSubspace) :
    crt17CounterSlope * crt17W δ =
      crt17W (fun i => (if i.val < 8 then (0 : ZMod 2) else 1) • δ i) := by
  obtain ⟨q, rfl⟩ := hδ
  let r₁ : Fin 120 → ZMod 2 := fun k => (crt17P0Poly * coeffVecToPoly q).coeff k.val
  have hr₁_poly : coeffVecToPoly r₁ = crt17P0Poly * coeffVecToPoly q := by
    ext k
    rw [coeff_coeffVecToPoly]
    split_ifs with hk
    · rfl
    · symm
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      by_cases hq : coeffVecToPoly q = 0
      · simp only [hq, mul_zero, Polynomial.natDegree_zero]
        omega
      · have hd0 := crt17P0Poly_monic_and_natDegree.2
        have hdq := coeffVecToPoly_natDegree_lt q hq
        have hmul := Polynomial.natDegree_mul crt17P0Poly_monic_and_natDegree.1.ne_zero hq
        omega
  have hcrt_eq : crt17Equiv r₁ =
      fun i => (if i.val < 8 then (0 : ZMod 2) else 1) • crt17CounterMap q i := by
    funext i k
    change (coeffVecToPoly r₁ %ₘ crt17ModPoly i).coeff k.val = _
    have hmon := (crt17ModPoly_monic_and_natDegree i).1
    by_cases hi : i.val < 8
    · have hdvd : crt17ModPoly i ∣ coeffVecToPoly r₁ := by
        rw [hr₁_poly]
        exact dvd_mul_of_dvd_left
          (Finset.dvd_prod_of_mem (fun m : Fin 8 => crt17ModPoly ⟨m.val, by omega⟩)
            (Finset.mem_univ (⟨i.val, hi⟩ : Fin 8))) _
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hmon).mpr hdvd]
      simp [hi]
    · have hdvd : crt17ModPoly i ∣
          (coeffVecToPoly r₁ - coeffVecToPoly (crt17RawCounterMap q)) := by
        rw [hr₁_poly, coeffVecToPoly_crt17RawCounterMap,
          show crt17P0Poly * coeffVecToPoly q - (crt17P0Poly + crt17P1Poly) * coeffVecToPoly q =
            crt17P1Poly * (-coeffVecToPoly q) by ring]
        have hmem : crt17ModPoly i ∣ crt17P1Poly := by
          unfold crt17P1Poly
          have hidx : (⟨i.val - 8, by omega⟩ : Fin 9).val + 8 = i.val := by
            dsimp
            omega
          simpa only [Fin.eta, hidx] using
            Finset.dvd_prod_of_mem (fun m : Fin 9 => crt17ModPoly ⟨m.val + 8, by omega⟩)
              (Finset.mem_univ (⟨i.val - 8, by omega⟩ : Fin 9))
        exact dvd_mul_of_dvd_left hmem _
      have hmod : coeffVecToPoly r₁ %ₘ crt17ModPoly i =
          coeffVecToPoly (crt17RawCounterMap q) %ₘ crt17ModPoly i := by
        have h0 := (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mpr hdvd
        rw [Polynomial.sub_modByMonic] at h0
        exact sub_eq_zero.mp h0
      rw [hmod]
      simp [hi, crt17CounterMap, crt17Equiv, crt17Decomp]
  have hWr₁ : crt17W (fun i => (if i.val < 8 then (0 : ZMod 2) else 1) • crt17CounterMap q i) =
      crt17FieldEval (crt17P0Poly * coeffVecToPoly q) := by
    rw [← hcrt_eq]
    simp only [crt17W, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply, hr₁_poly]
  have hWδ : crt17W (crt17CounterMap q) =
      crt17FieldEval ((crt17P0Poly + crt17P1Poly) * coeffVecToPoly q) := by
    simp only [crt17W, crt17CounterMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, coeffVecToPoly_crt17RawCounterMap]
  rw [hWr₁, hWδ, map_mul, map_mul, map_add, crt17CounterSlope]
  calc crt17FieldEval crt17P0Poly *
          (crt17FieldEval crt17P0Poly + crt17FieldEval crt17P1Poly)⁻¹ *
          ((crt17FieldEval crt17P0Poly + crt17FieldEval crt17P1Poly) *
            crt17FieldEval (coeffVecToPoly q))
      = crt17FieldEval crt17P0Poly *
          ((crt17FieldEval crt17P0Poly + crt17FieldEval crt17P1Poly)⁻¹ *
            (crt17FieldEval crt17P0Poly + crt17FieldEval crt17P1Poly)) *
          crt17FieldEval (coeffVecToPoly q) := by ring
    _ = crt17FieldEval crt17P0Poly * crt17FieldEval (coeffVecToPoly q) := by
          rw [inv_mul_cancel₀ crt17FieldEval_P0_add_P1_ne_zero, mul_one]

/-- **Concrete 17-Block CRT Counterexample Refuting the Dropped-`HasBitnessConstraints` Statement
of `extract_binary_smallVole_of_bitness`**:

Take `F = BinaryField 128`, `τ = 17`, `n = 1`, `M = 1`, explicit injective CRT embedding
`crt17W` (`crt17W_injective`), single degree-1 constraint `C_0(w) = w_0 + s` where
`s = crt17CounterSlope ∉ {0, 1}`, and `d = 0`, `u^(i) = 0` on `I_0 = {0..7}`, `u^(i) = 1` on
`I_1 = {8..16}`, `corr_i = 0`. Then:
1. `crt17W` is injective (`hWinj`) and `w* = s + d` satisfies `C` (`hsat`);
2. `crt17CounterSubspace` has `ZMod 2`-dimension `57` (`2 ^ 57` block challenges `δ`), and for
   every `δ ∈ crt17CounterSubspace`, `u` directly satisfies the small-VOLE linear equation
   `s j * crt17W δ = crt17W (fun i => (u i j + corr i j) • δ i)` and the KOS affine check
   `Tδ + Flin Yδ = Vtilde + crt17W δ • Utilde`;
3. in particular, there exist distinct `δ ≠ δ'` (`hne`) satisfying `hsmall` of
   `extract_binary_smallVole_of_bitness`;
4. yet `¬ HasBitnessConstraints C`, the conclusion of `extract_binary_smallVole_of_bitness` is
   false (`¬ ∃ i₀, ∀ j, s j + zmod2ToField (d j) =
   zmod2ToField (vithCandidateWitness d u corr i₀ j)`), and every binary candidate witness `w^(i)`
   (`i : Fin 17`) fails `C 0`. -/
theorem bitness_counterexample_crt17
    (Flin : (Fin 1 → BinaryField 128) →ₗ[BinaryField 128] (Fin 4 → BinaryField 128))
    (R S_mask : Fin 4 → BinaryField 128) (vStar : Fin 1 → BinaryField 128) :
    let C : Fin 1 → MvPolynomial (Fin 1) (BinaryField 128) :=
      fun _ => MvPolynomial.X 0 + MvPolynomial.C crt17CounterSlope
    let d : Fin 1 → ZMod 2 := fun _ => 0
    let u : Fin 17 → Fin 1 → ZMod 2 := fun i _ => if i.val < 8 then 0 else 1
    let corr : Fin 17 → Fin 1 → ZMod 2 := fun _ _ => 0
    let s : Fin 1 → BinaryField 128 := fun _ => crt17CounterSlope
    let Utilde : Fin 4 → BinaryField 128 := R + Flin s
    let Vtilde : Fin 4 → BinaryField 128 := S_mask + Flin vStar
    Function.Injective crt17W ∧
    (∀ r : Fin 1, MvPolynomial.eval (fun j => s j + zmod2ToField (d j)) (C r) = 0) ∧
    Module.finrank (ZMod 2) crt17CounterSubspace = 57 ∧
    (∀ δ ∈ crt17CounterSubspace,
      (∀ j : Fin 1, s j * crt17W δ = crt17W (fun i => (u i j + corr i j) • δ i)) ∧
      let Yδ : Fin 1 → BinaryField 128 :=
        fun j => vStar j + crt17W (fun i => (u i j + corr i j) • δ i)
      let Tδ : Fin 4 → BinaryField 128 := S_mask + crt17W δ • R
      Tδ + Flin Yδ = Vtilde + crt17W δ • Utilde) ∧
    (∃ δ δ' : ∀ i : Fin 17, Crt17BlockChal i, δ ≠ δ' ∧
      ∀ j : Fin 1, s j * crt17W (δ + δ') = crt17W (fun i => (u i j + corr i j) • (δ i + δ' i))) ∧
    ¬ HasBitnessConstraints C ∧
    (¬ ∃ i₀ : Fin 17, ∀ j : Fin 1,
      s j + zmod2ToField (d j) = zmod2ToField (vithCandidateWitness d u corr i₀ j)) ∧
    (∀ i : Fin 17,
      MvPolynomial.eval (fun j => zmod2ToField (vithCandidateWitness d u corr i j)) (C 0) ≠ 0) := by
  intro C d u corr s Utilde Vtilde
  have hsat : ∀ r : Fin 1, MvPolynomial.eval (fun j => s j + zmod2ToField (d j)) (C r) = 0 := by
    intro r
    simp only [C, s, d, map_zero, add_zero, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C]
    exact CharTwo.add_self_eq_zero _
  have hsub_small : ∀ δ ∈ crt17CounterSubspace,
      ∀ j : Fin 1, s j * crt17W δ = crt17W (fun i => (u i j + corr i j) • δ i) := by
    intro δ hδ j
    simpa only [s, u, corr, add_zero] using crt17W_counterMask_eq hδ
  have hnot_bin := crt17CounterSlope_not_binary
  refine ⟨crt17W_injective, hsat, crt17CounterSubspace_finrank, ?_, ?_, ?_, ?_, ?_⟩
  · intro δ hδ
    refine ⟨hsub_small δ hδ, ?_⟩
    have hYeq : (fun j : Fin 1 => vStar j + crt17W (fun i => (u i j + corr i j) • δ i)) =
        vStar + crt17W δ • s := funext fun j => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hsub_small δ hδ j, mul_comm]
    dsimp only
    rw [hYeq, map_add, map_smul]
    dsimp only [Utilde, Vtilde]
    rw [smul_add]
    abel
  · refine ⟨0, crt17CounterMap (fun _ => 1), ?_, ?_⟩
    · intro h0
      have hq : (0 : Fin 57 → ZMod 2) = fun _ => 1 :=
        crt17CounterMap_injective (by simpa only [map_zero] using h0)
      exact zero_ne_one (congrFun hq 0)
    · intro j
      have h := hsub_small (crt17CounterMap (fun _ => 1)) ⟨fun _ => 1, rfl⟩ j
      simpa only [zero_add, Pi.zero_apply] using h
  · intro hbit
    have h01 := hbit (fun j => s j + zmod2ToField (d j)) hsat 0
    simp only [s, d, map_zero, add_zero] at h01
    exact h01.elim hnot_bin.1 hnot_bin.2
  · rintro ⟨i₀, hi₀⟩
    have h0 := hi₀ 0
    simp only [s, d, map_zero, add_zero] at h0
    rcases zmod2ToField_eq_zero_or_one (F := BinaryField 128)
        (vithCandidateWitness d u corr i₀ 0) with hb | hb
    · exact hnot_bin.1 (h0.trans hb)
    · exact hnot_bin.2 (h0.trans hb)
  · intro i hev
    simp only [C, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C] at hev
    rcases zmod2ToField_eq_zero_or_one (F := BinaryField 128)
        (vithCandidateWitness d u corr i 0) with h0 | h1
    · rw [h0, zero_add] at hev
      exact hnot_bin.1 hev
    · rw [h1] at hev
      have h2 := CharTwo.add_self_eq_zero (1 : BinaryField 128)
      exact hnot_bin.2 (by
        calc crt17CounterSlope = (1 + crt17CounterSlope) + 1 := by
                rw [add_comm 1, add_assoc, h2, add_zero]
          _ = 1 := by rw [hev, zero_add])

end BitnessCounterexample

end Cslib.Crypto.AnonymousToken.VoleVitH
