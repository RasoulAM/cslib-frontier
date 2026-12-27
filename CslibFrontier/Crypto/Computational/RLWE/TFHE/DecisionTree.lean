/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrap
public import CslibFrontier.Init

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Oblivious Homomorphic Decision Trees and Weighted Forests over TFHE

Formalizes deterministic algebraic correctness and worst-case `ℓ_∞` noise bounds for oblivious
arbitrary-shape binary decision trees and weighted tree ensembles (random forests / GBDT-style
linear combinations) over encrypted integer feature vectors using TFHE programmable bootstrapping
and circuit bootstrapping (background: [ChillottiGamaGeorgievaIzabachene2016],
[ChillottiGamaGeorgievaIzabachene2017], [GentrySahaiWaters2013]):

1. **Plaintext trees, weighted forests, and path validity** (`DecisionTree`, `DecisionTree.depth`,
   `DecisionTree.eval`, `DecisionForest`, `DecisionForest.eval`, `ValidDecisionTree`,
   `ValidDecisionForest`): arbitrary-shape binary decision trees over `numFeat` integer features
   and weighted ensembles with an integer bias. `ValidDecisionTree` bounds `x feat - thresh` to
   `[-M, M)` along the taken evaluation path.
2. **Homomorphic threshold comparison** (`lweThresholdCmp`, `lweThresholdCmp_phase_and_noise_le`):
   shifts an encrypted feature encoded at half-torus scale `⌊q / (2 * M)⌋` by
   `⌊q / (4 * M)⌋ - thresh * ⌊q / (2 * M)⌋` to center every integer bin with symmetric margin, then
   runs one `TFHE.pbs` with `constSignLUT d q (q / 4 : ℕ)` to produce a quarter-modulus `±(q / 4)`
   LWE ciphertext encrypting `decide (thresh ≤ x feat)` with noise bounded by `pbsNoiseBound`.
3. **Oblivious decision-tree evaluation** (`tfheDecisionTree`, `tfheDecisionTreeLWE`,
   `tfheDecisionTreeNoise`, `tfheDecisionTree_phase_and_noise_le`,
   `tfheDecisionTree_decode_correct`): recurses on `t : DecisionTree numFeat`, placing noiseless
   scaled leaf values at leaves and combining subtrees at internal nodes via `circuitBootstrap`
   (reusing `cbk.bk` from the threshold comparison) and `materializeCiphertext ∘ rgswCMux`. Output
   noise grows linearly in `t.depth` (`t.depth * B_cmux`), independent of node count or imbalance.
4. **Weighted random forest / GBDT ensemble evaluation** (`tfheDecisionForest`,
   `tfheDecisionForestNoise`, `tfheDecisionForest_phase_and_noise_le`,
   `tfheDecisionForest_decode_correct`): accumulates
   `F.bias * ⌊q / P_out⌋ + ∑ k, F.weights k * ct_k`
   via `Fin.foldl` with `materializeLWECt`, bounding noise by
   `∑ k, (F.weights k).natAbs * tfheDecisionTreeNoise ... (F.trees k)` and recovering
   `(F.eval x : ZMod P_out)` via `ZMod.modulusSwitch P_out`.

## Scope

* All definitions are computable (`0` `noncomputable` definitions), and all theorems are
  deterministic algebraic phase identities and worst-case `ℓ_∞` noise bounds over
  `Negacyclic (ZMod q) d` and `LWECiphertext n q`. No probabilistic noise distribution, security
  reduction, circular-security claim, or asymptotic runtime claim is proved.
* Both subtrees at every internal node and every tree in `F.trees` (including any zero-weight tree)
  are evaluated obliviously; `ValidDecisionTree` is required only along the taken path because
  `phase_rgswCMux_bool` imposes no phase assumption on the unselected branch. `tfheDecisionTree`
  threads `cts : Vector (LWECiphertext n q) numFeat`, wraps every `rgswCMux` result in
  `materializeCiphertext`, and `tfheDecisionForest` wraps every fold update in `materializeLWECt`
  while binding each tree ciphertext once.
* `lweThresholdCmp` uses `constSignLUT d q (q / 4 : ℕ)` directly so its output amplitude matches
  `circuitBootstrap` without `Odd q` (only the `circuitBootstrap` stage in `tfheDecisionTree`
  requires `Odd q` for `2⁻¹ : ZMod q`). `tfheDecisionTree` passes `cbk.bk` to `lweThresholdCmp` so
  both stages share a single bootstrapping key.
* `tfheDecisionTree_phase_and_noise_le` guards its key/modulus/input bundle on `t.depth ≠ 0 →`,
  and `tfheDecisionForest_phase_and_noise_le` guards its bundle on
  `(∃ k, (F.trees k).depth ≠ 0) →`, permitting `q = 0` and arbitrary keys on leaf-only trees or
  empty forests. Both decoding theorems derive `0 < q` from their `hbudget` hypothesis and recover
  signed integer outputs modulo `P_out` via `ZMod.modulusSwitch_scale_add_eq`.
* Witness `W1a` verifies an unbalanced depth-2 tree over `2` features at `q = 2 ^ 28 + 1`, `d = 16`,
  `n = 1`, `s_in = ![true]`, `S = negacyclicX`, nonzero masks, and nonzero input/BK/KS/PFKS errors,
  decoding all three distinct leaves (`1`, `2`, `3` in `ZMod 8`). Witness `W1b` verifies a 2-tree
  weighted forest (`weights = ![2, -1]`, `bias = 1`) producing a negative output (`-1 : ZMod 16`)
  and a positive output (`5 : ZMod 16`). Witness `W2` checks `q = 0` with a `depth = 0` leaf-only
  tree and an empty `numTrees = 0` forest.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.DecisionTree`, `Cslib.Crypto.RLWE.TFHE.DecisionTree.depth`,
  `Cslib.Crypto.RLWE.TFHE.DecisionTree.eval`: arbitrary-shape binary decision tree over integer
  features, its depth, and its plaintext evaluation.
* `Cslib.Crypto.RLWE.TFHE.DecisionForest`, `Cslib.Crypto.RLWE.TFHE.DecisionForest.eval`: weighted
  decision-tree ensemble with integer weights and bias, and its plaintext evaluation.
* `Cslib.Crypto.RLWE.TFHE.ValidDecisionTree`, `Cslib.Crypto.RLWE.TFHE.ValidDecisionForest`:
  path-wise feature-threshold gap validity predicates bounding `x feat - thresh` to `[-M, M)`.
* `Cslib.Crypto.RLWE.TFHE.lweThresholdCmp`: half-bin-shifted `TFHE.pbs` threshold comparison
  returning a quarter-modulus `±(q / 4)` LWE bit ciphertext.
* `Cslib.Crypto.RLWE.TFHE.tfheDecisionTree`, `Cslib.Crypto.RLWE.TFHE.tfheDecisionTreeLWE`,
  `Cslib.Crypto.RLWE.TFHE.tfheDecisionTreeNoise`: oblivious RLWE/LWE decision-tree evaluators and
  depth-linear worst-case `ℓ_∞` noise bound.
* `Cslib.Crypto.RLWE.TFHE.tfheDecisionForest`, `Cslib.Crypto.RLWE.TFHE.tfheDecisionForestNoise`:
  materialized weighted decision-forest evaluator and its weighted depth-linear `ℓ_∞` noise bound.

## Main results

* `Cslib.Crypto.RLWE.TFHE.lweThresholdCmp_phase_and_noise_le`: exact quarter-modulus sign phase
  and `pbsNoiseBound` error bound for `lweThresholdCmp` under the integer half-bin margin.
* `Cslib.Crypto.RLWE.TFHE.tfheDecisionTree_phase_and_noise_le`: phase identity and depth-linear
  noise bound `tfheDecisionTreeNoise` for `tfheDecisionTree`, guarded on `t.depth ≠ 0 →`.
* `Cslib.Crypto.RLWE.TFHE.tfheDecisionTree_decode_correct`: `ZMod.modulusSwitch P_out` recovery of
  `(t.eval x : ZMod P_out)` from `tfheDecisionTreeLWE`.
* `Cslib.Crypto.RLWE.TFHE.tfheDecisionForest_phase_and_noise_le`: phase identity and weighted
  depth-linear noise bound `tfheDecisionForestNoise` for `tfheDecisionForest`, guarded on
  `(∃ k, (F.trees k).depth ≠ 0) →`.
* `Cslib.Crypto.RLWE.TFHE.tfheDecisionForest_decode_correct`: `ZMod.modulusSwitch P_out` recovery
  of `(F.eval x : ZMod P_out)` from `tfheDecisionForest`.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Packed Homomorphic Operations
  and Efficient Circuit Bootstrapping for TFHE*][ChillottiGamaGeorgievaIzabachene2017],
  ASIACRYPT 2017, LNCS 10624, pp. 377–408.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE
open scoped BigOperators _root_.Matrix

/-! ### 1. Decision Trees, Weighted Forests, and Path Validity -/

/-- Arbitrary-shape binary decision tree over `numFeat` integer-valued features with integer leaf
values. -/
inductive DecisionTree (numFeat : ℕ) : Type where
  /-- Leaf returning the constant integer value `val`. -/
  | leaf (val : ℤ)
  /-- Internal threshold node branching left when `x feat < thresh` and right otherwise. -/
  | node (feat : Fin numFeat) (thresh : ℤ) (left right : DecisionTree numFeat)

/-- Maximum root-to-leaf path length of a `DecisionTree`. -/
@[expose] def DecisionTree.depth {numFeat : ℕ} : DecisionTree numFeat → ℕ
  | .leaf _ => 0
  | .node _ _ left right => 1 + max left.depth right.depth

/-- Plaintext evaluation of a `DecisionTree` on an integer feature vector `x`. -/
@[expose] def DecisionTree.eval {numFeat : ℕ} : DecisionTree numFeat → (Fin numFeat → ℤ) → ℤ
  | .leaf val, _ => val
  | .node feat thresh left right, x => if x feat < thresh then left.eval x else right.eval x

/-- Weighted ensemble of `numTrees` binary decision trees over `numFeat` integer features with
integer weights and an additive integer bias. -/
@[ext]
structure DecisionForest (numFeat numTrees : ℕ) where
  /-- Component decision trees in the ensemble. -/
  trees : Fin numTrees → DecisionTree numFeat
  /-- Integer weight applied to each tree output. -/
  weights : Fin numTrees → ℤ
  /-- Additive integer bias term. -/
  bias : ℤ

/-- Plaintext evaluation `F.bias + ∑ k, F.weights k * (F.trees k).eval x` of a weighted
`DecisionForest`. -/
@[expose] def DecisionForest.eval {numFeat numTrees : ℕ}
    (F : DecisionForest numFeat numTrees) (x : Fin numFeat → ℤ) : ℤ :=
  F.bias + ∑ k : Fin numTrees, F.weights k * (F.trees k).eval x

/-- Path-wise range validity for a `DecisionTree`: at every internal node visited by `x`, the
feature-threshold gap satisfies `-(M : ℤ) ≤ x feat - thresh ∧ x feat - thresh < M`. -/
@[expose] def ValidDecisionTree {numFeat : ℕ} (M : ℕ) :
    DecisionTree numFeat → (Fin numFeat → ℤ) → Prop
  | .leaf _, _ => True
  | .node feat thresh left right, x =>
    -(M : ℤ) ≤ x feat - thresh ∧ x feat - thresh < (M : ℤ) ∧
      if x feat < thresh then ValidDecisionTree M left x else ValidDecisionTree M right x

/-- Range validity for a `DecisionForest`: every constituent tree satisfies `ValidDecisionTree` on
`x`. -/
@[expose] def ValidDecisionForest {numFeat numTrees : ℕ} (M : ℕ)
    (F : DecisionForest numFeat numTrees) (x : Fin numFeat → ℤ) : Prop :=
  ∀ k : Fin numTrees, ValidDecisionTree M (F.trees k) x

/-! ### 2. Homomorphic Threshold Comparison -/

/-- **Homomorphic threshold comparison (`lweThresholdCmp`)**: shifts an encrypted feature encoded
at scale `⌊q / (2 * M)⌋` by `⌊q / (4 * M)⌋ - thresh * ⌊q / (2 * M)⌋` for symmetric half-bin
centering, then applies one `TFHE.pbs` with `constSignLUT d q (q / 4 : ℕ)` to output a
quarter-modulus `±(q / 4)` LWE encryption of `decide (thresh ≤ x_f)`. -/
@[expose] def lweThresholdCmp {d q ℓ_br ℓ_ks n : ℕ} [NeZero d]
    (M b_br b_ks : ℕ) (bk : Fin n → RGSWCiphertext d q ℓ_br)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (thresh : ℤ)
    (ct : LWECiphertext n q) : LWECiphertext n q :=
  let shift : ZMod q :=
    ((q / (4 * M) : ℕ) : ZMod q) - ((thresh * (q / (2 * M) : ℕ) : ℤ) : ZMod q)
  pbs b_br b_ks bk ksk (constSignLUT d q (q / 4 : ℕ)) ⟨ct.mask, ct.body + shift⟩

private theorem threshold_modSwitch_lt_d {n d q M B_in : ℕ} [NeZero d]
    (s_in : Fin n → Bool) (z e_in μ_ms : ℤ)
    (hlo : -(M : ℤ) ≤ z) (hhi : z < (M : ℤ)) (he : |e_in| ≤ (B_in : ℤ))
    (hms : |(μ_ms : ℚ) - (2 * d : ℚ) / q *
        (z * (q / (2 * M) : ℕ) + (q / (4 * M) : ℕ) + e_in : ℤ)| ≤
      (1 + (BitString.weight s_in : ℚ)) / 2)
    (hmargin : d * (4 * M * B_in + 2 * M * (q % (2 * M)) + q % (4 * M)) +
        M * q * (1 + BitString.weight s_in) < d * q) :
    decide ((μ_ms : ZMod (2 * d)).val < d) = decide (0 ≤ z) := by
  have hM : 0 < M := by omega
  have hd : 0 < d := NeZero.pos d
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at hmargin
  have : NeZero (2 * d) := ⟨by omega⟩
  set μ_q : ℤ := z * (q / (2 * M) : ℕ) + (q / (4 * M) : ℕ) + e_in
  set r₁ : ℤ := ((q % (2 * M) : ℕ) : ℤ)
  set r₂ : ℤ := ((q % (4 * M) : ℕ) : ℤ)
  set err : ℤ := 2 * z * r₁ + r₂ - 4 * M * e_in
  set E : ℤ := 2 * (M : ℤ) * q * μ_ms - 4 * M * d * μ_q
  have hZ : |E| ≤ (M : ℤ) * q * (1 + BitString.weight s_in) := by
    have hq0 : (q : ℚ) ≠ 0 := by positivity
    have hmul : (0 : ℚ) ≤ 2 * M * q := by positivity
    have hkey : (2 * (M : ℚ) * q) * ((μ_ms : ℚ) - (2 * d : ℚ) / q * (μ_q : ℚ)) = (E : ℚ) := by
      simp only [E]
      field_simp
      push_cast
      ring
    exact_mod_cast (abs_le.mpr
      ⟨by linarith [hkey ▸ mul_le_mul_of_nonneg_left (abs_le.mp hms).1 hmul],
       by linarith [hkey ▸ mul_le_mul_of_nonneg_left (abs_le.mp hms).2 hmul]⟩ :
      |(E : ℚ)| ≤ (M : ℚ) * q * (1 + BitString.weight s_in))
  have herr : |err| ≤ 4 * (M : ℤ) * B_in + 2 * M * r₁ + r₂ := by
    have h1 := abs_mul (2 * z) r₁
    have h2 := abs_mul (4 * (M : ℤ)) e_in
    rw [abs_mul 2 z, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2),
      abs_of_nonneg (Int.natCast_nonneg _)] at h1
    rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ 4 * M)] at h2
    nlinarith [abs_sub (2 * z * r₁ + r₂) (4 * M * e_in), abs_add_le (2 * z * r₁) r₂,
      abs_of_nonneg (Int.natCast_nonneg (q % (4 * M))), abs_le.mpr ⟨hlo, by omega⟩,
      Int.natCast_nonneg (q % (2 * M))]
  have hbound : |2 * (M : ℤ) * μ_ms - d * (2 * z + 1)| < d := by
    have hmZ : (d : ℤ) * (4 * M * B_in + 2 * M * r₁ + r₂) +
        M * q * (1 + BitString.weight s_in) < d * q := by
      simpa only [r₁, r₂, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
        Int.ofNat_lt.mpr hmargin
    have hda : |(d : ℤ) * err| ≤ d * (4 * M * B_in + 2 * M * r₁ + r₂) :=
      (by simp [abs_mul] : |(d : ℤ) * err| = d * |err|) ▸
        mul_le_mul_of_nonneg_left herr (Int.natCast_nonneg d)
    have h1 : (2 * (M : ℤ)) * (q / (2 * M) : ℕ) = q - r₁ := eq_sub_of_add_eq (by
      exact_mod_cast Nat.div_add_mod q (2 * M) : (2 * (M : ℤ)) * _ + (q % (2 * M) : ℕ) = q)
    have h2 : (4 * (M : ℤ)) * (q / (4 * M) : ℕ) = q - r₂ := eq_sub_of_add_eq (by
      exact_mod_cast Nat.div_add_mod q (4 * M) : (4 * (M : ℤ)) * _ + (q % (4 * M) : ℕ) = q)
    have hsub : |(2 * (M : ℤ) * μ_ms - d * (2 * z + 1)) * q| < (d : ℤ) * q :=
      (show (2 * (M : ℤ) * μ_ms - d * (2 * z + 1)) * q = E - d * err by
        simp only [E, err, μ_q]
        linear_combination (d : ℤ) * (2 * z * h1 + h2)) ▸ by linarith [abs_sub E (d * err)]
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg q)] at hsub
    nlinarith
  obtain ⟨hl, hr⟩ := abs_lt.mp hbound
  have h2d : ((2 * d : ℕ) : ℤ) = 2 * d := by norm_cast
  by_cases hz : 0 ≤ z
  · have hval : (((μ_ms : ZMod (2 * d)).val : ℕ) : ℤ) = μ_ms := by
      rw [ZMod.val_intCast, h2d, Int.emod_eq_of_lt (by nlinarith) (by nlinarith)]
    simp [hz, show (μ_ms : ZMod (2 * d)).val < d by nlinarith]
  · have hval : (((μ_ms : ZMod (2 * d)).val : ℕ) : ℤ) = μ_ms + 2 * d := by
      rw [ZMod.val_intCast, h2d, ← Int.add_emod_right μ_ms (2 * d),
        Int.emod_eq_of_lt (by nlinarith) (by nlinarith)]
    simp [hz, show ¬ (μ_ms : ZMod (2 * d)).val < d by nlinarith]

/-- **Correctness of `lweThresholdCmp`**: given an LWE encryption of `x_f` at scale
`⌊q / (2 * M)⌋` with integer noise `|e_in| ≤ B_in` and gap `-(M : ℤ) ≤ x_f - thresh < M`, under the
integer half-bin margin `lweThresholdCmp` outputs a quarter-modulus `±(q / 4)` encryption of
`decide (thresh ≤ x_f)` with input-independent noise bounded by `pbsNoiseBound`. -/
theorem lweThresholdCmp_phase_and_noise_le {d q ℓ_br ℓ_ks n : ℕ} [NeZero d]
    (M b_br b_ks B_br B_ks B_in : ℕ)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (e₀ e₁ : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_br S s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_br)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_br)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_ks)
    (ct : LWECiphertext n q) (x_f thresh e_in : ℤ)
    (hct : ct.phase (binarySecret q s_in) =
      ((x_f * (q / (2 * M) : ℕ) + e_in : ℤ) : ZMod q))
    (hlo : -(M : ℤ) ≤ x_f - thresh) (hhi : x_f - thresh < (M : ℤ))
    (he_in : |e_in| ≤ B_in)
    (hmargin : d * (4 * M * B_in + 2 * M * (q % (2 * M)) + q % (4 * M)) +
        M * q * (1 + BitString.weight s_in) < d * q) :
    ∃ e_out : ℤ,
      (lweThresholdCmp M b_br b_ks bk ksk thresh ct).phase (binarySecret q s_in) =
        (if decide (thresh ≤ x_f) then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) +
          (e_out : ZMod q) ∧
      |e_out| ≤ (pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks : ℕ) := by
  have hd : 0 < d := NeZero.pos d
  have hM : 0 < M := by omega
  have : NeZero q := ⟨(Nat.pos_of_ne_zero fun h => by simp [h] at hmargin).ne'⟩
  let shift : ZMod q :=
    ((q / (4 * M) : ℕ) : ZMod q) - ((thresh * (q / (2 * M) : ℕ) : ℤ) : ZMod q)
  set μ_q : ℤ := (x_f - thresh) * (q / (2 * M) : ℕ) + (q / (4 * M) : ℕ) + e_in
  have hshift : (⟨ct.mask, ct.body + shift⟩ : LWECiphertext n q).phase (binarySecret q s_in) =
      (μ_q : ZMod q) := by
    change ct.body + shift - ct.mask ⬝ᵥ binarySecret q s_in = (μ_q : ZMod q)
    rw [show ct.body + shift - ct.mask ⬝ᵥ binarySecret q s_in =
        ct.phase (binarySecret q s_in) + shift by
      rw [LWECiphertext.phase]
      ring, hct]
    simp only [shift, μ_q, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    ring
  obtain ⟨μ_ms, e_out, _, hms_bd, hpbs_ph, hpbs_bd⟩ := phase_pbs b_br b_ks B_br B_ks hq_br hq_ks
    S s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk (constSignLUT d q (q / 4 : ℕ))
    (isNegacyclicLUT_constSignLUT (q / 4 : ℕ)) ⟨ct.mask, ct.body + shift⟩ μ_q hshift
  have hcmp := threshold_modSwitch_lt_d s_in (x_f - thresh) e_in μ_ms hlo hhi he_in hms_bd hmargin
  have hsign : constSignLUT d q (q / 4 : ℕ) (μ_ms : ZMod (2 * d)) =
      if decide (thresh ≤ x_f) then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q) := by
    unfold constSignLUT
    have heq : decide ((μ_ms : ZMod (2 * d)).val < d) = decide (thresh ≤ x_f) := by
      rw [hcmp]
      exact decide_eq_decide.mpr (by omega)
    by_cases h : (μ_ms : ZMod (2 * d)).val < d <;> simp [h] at heq ⊢ <;> simp [heq]
  exact ⟨e_out, by simpa only [lweThresholdCmp, hsign] using hpbs_ph, hpbs_bd⟩

/-! ### 3. Oblivious Decision-Tree Evaluation -/

/-- Worst-case `ℓ_∞` noise bound for `tfheDecisionTree`: grows strictly linearly in `t.depth`,
independent of node count or tree imbalance. -/
@[expose] def tfheDecisionTreeNoise
    (n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf b_out ℓ_out : ℕ) {numFeat : ℕ}
    (t : DecisionTree numFeat) : ℕ :=
  t.depth * (2 * ℓ_out * d * (2 ^ b_out - 1) *
    circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf)

/-- **Oblivious RLWE decision-tree evaluation (`tfheDecisionTree`)**: places scaled integer leaf
values at leaves and recursively combines both subtrees at each internal node using
`lweThresholdCmp` (reusing `cbk.bk`), `circuitBootstrap`, and `materializeCiphertext ∘ rgswCMux`. -/
@[expose] def tfheDecisionTree {numFeat n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (M P_out b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (t : DecisionTree numFeat) (cts : Vector (LWECiphertext n q) numFeat) :
    Ciphertext d q :=
  match t with
  | .leaf val => ⟨0, ((val * (q / P_out : ℕ) : ℤ) : ZMod q) • 1⟩
  | .node feat thresh left right =>
    let ct_bit := lweThresholdCmp M b_br b_ks cbk.bk ksk thresh (cts[feat.val])
    let sel := circuitBootstrap b_br b_pf b_out ℓ_out cbk ct_bit
    let ct_L := tfheDecisionTree M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk left cts
    let ct_R := tfheDecisionTree M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk right cts
    materializeCiphertext (rgswCMux b_out ℓ_out sel ct_L ct_R)

/-- Sample-extracted LWE output of `tfheDecisionTree` under `(castPoly S).coeffs`. -/
@[expose] def tfheDecisionTreeLWE {numFeat n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (M P_out b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (t : DecisionTree numFeat) (cts : Vector (LWECiphertext n q) numFeat) :
    LWECiphertext d q :=
  sampleExtract (tfheDecisionTree M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk t cts)

/-- **Phase identity and depth-linear noise bound for `tfheDecisionTree`**: under `t.depth ≠ 0 →`
guarded key, modulus, feature-encryption, and margin hypotheses, and path-wise validity
`ValidDecisionTree M t x`, `tfheDecisionTree` encrypts `t.eval x * ⌊q / P_out⌋` with additive
integer noise bounded by `tfheDecisionTreeNoise ... t`. -/
theorem tfheDecisionTree_phase_and_noise_le {numFeat n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (M P_out b_br b_ks b_pf b_out ℓ_out B_S B_br B_ks B_pf B_in : ℕ)
    (s_in : Fin n → Bool) (S : Negacyclic ℤ d)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d)
    (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d)
    (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (t : DecisionTree numFeat) (cts : Vector (LWECiphertext n q) numFeat)
    (x : Fin numFeat → ℤ) (e_in : Fin numFeat → ℤ)
    (hvalid : ValidDecisionTree M t x)
    (hguard : t.depth ≠ 0 →
      Odd q ∧ q ≤ 2 ^ (ℓ_br * b_br) ∧ q ≤ 2 ^ (ℓ_ks * b_ks) ∧
      q ≤ 2 ^ (ℓ_pf * b_pf) ∧ q ≤ 2 ^ (ℓ_out * b_out) ∧
      (∀ r : Fin d, |S.coeffs r| ≤ B_S) ∧
      IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1 ∧
      (∀ k j r, |(e_br0 k j).coeffs r| ≤ B_br) ∧
      (∀ k j r, |(e_br1 k j).coeffs r| ≤ B_br) ∧
      (∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ B_pf) ∧
      (∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ B_pf) ∧
      IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk ∧
      (∀ j r, |e_ksk j r| ≤ B_ks) ∧
      (∀ f : Fin numFeat, (cts[f.val]).phase (binarySecret q s_in) =
        ((x f * (q / (2 * M) : ℕ) + e_in f : ℤ) : ZMod q)) ∧
      (∀ f : Fin numFeat, |e_in f| ≤ B_in) ∧
      d * (4 * M * B_in + 2 * M * (q % (2 * M)) + q % (4 * M)) +
        M * q * (1 + BitString.weight s_in) < d * q ∧
      d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
        q * (1 + BitString.weight s_in) < d * q) :
    ∃ e_tree : Negacyclic ℤ d,
      (tfheDecisionTree M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk t cts).phase (castPoly S) =
        ((t.eval x * (q / P_out : ℕ) : ℤ) : ZMod q) • 1 + castPoly e_tree ∧
      ∀ i : Fin d, |e_tree.coeffs i| ≤
        tfheDecisionTreeNoise n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf b_out ℓ_out t := by
  induction t with
  | leaf val =>
    exact ⟨0, by simp [tfheDecisionTree, DecisionTree.eval, Ciphertext.phase],
      fun i => by simp [tfheDecisionTreeNoise, DecisionTree.depth]⟩
  | node feat thresh left right ihL ihR =>
    obtain ⟨hq_odd, hq_br, hq_ks, hq_pf, hq_out, hS, hcbk, hbr0, hbr1, hm0, hb0, hm1, hb1,
      hksk, hks, hcts, he_in, hmcmp, hmcb⟩ := hguard (by simp [DecisionTree.depth])
    have : NeZero q := ⟨hq_odd.pos.ne'⟩
    obtain ⟨hlo, hhi, hsub⟩ := hvalid
    obtain ⟨e_bit, hbit_ph, hbit_bd⟩ := lweThresholdCmp_phase_and_noise_le M b_br b_ks B_br B_ks
      B_in hq_br hq_ks (castPoly S) s_in cbk.bk e_br0 e_br1 hcbk.1 hbr0 hbr1 ksk e_ksk hksk hks
      (cts[feat.val]) (x feat) thresh (e_in feat) (hcts feat) hlo hhi (he_in feat) hmcmp
    obtain ⟨e₀, e₁, hrgsw, he₀, he₁⟩ := isRGSW_circuitBootstrap b_br b_pf b_out ℓ_out B_S B_br
      B_pf (pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks) hq_odd hq_br hq_pf s_in S hS cbk
      e_br0 e_br1 em0 em1 eb0 eb1 hcbk hbr0 hbr1 hm0 hb0 hm1 hb1
      (lweThresholdCmp M b_br b_ks cbk.bk ksk thresh (cts[feat.val]))
      (decide (thresh ≤ x feat)) e_bit hbit_ph hbit_bd hmcb
    set ct_L := tfheDecisionTree M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk left cts
    set ct_R := tfheDecisionTree M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk right cts
    set sel := circuitBootstrap b_br b_pf b_out ℓ_out cbk
      (lweThresholdCmp M b_br b_ks cbk.bk ksk thresh (cts[feat.val]))
    obtain ⟨hcmux_ph, hcmux_bd⟩ := phase_rgswCMux_bool b_out ℓ_out
      (circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf) hq_out (castPoly S)
      (decide (thresh ≤ x feat)) sel e₀ e₁ hrgsw he₀ he₁ ct_L ct_R
    set e_ext := rgswExtNoise b_out ℓ_out (ct_R - ct_L) e₀ e₁
    set B_cmux := 2 * ℓ_out * d * (2 ^ b_out - 1) *
      circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf
    have hstep {child : DecisionTree numFeat} {e_child : Negacyclic ℤ d}
        (hd : child.depth ≤ max left.depth right.depth)
        (hbd : ∀ i, |e_child.coeffs i| ≤ child.depth * B_cmux) (i : Fin d) :
        |(e_child + e_ext).coeffs i| ≤
          tfheDecisionTreeNoise n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf b_out ℓ_out
            (.node feat thresh left right) := by
      have h2' : |e_ext.coeffs i| ≤ (B_cmux : ℤ) := by
        simpa only [B_cmux, Nat.cast_mul, Nat.cast_ofNat] using hcmux_bd i
      have h3 := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hd) (Int.natCast_nonneg B_cmux)
      rw [Negacyclic.coeffs_add, Pi.add_apply, show (tfheDecisionTreeNoise n d b_br ℓ_br B_br
            B_S b_pf ℓ_pf B_pf b_out ℓ_out (.node feat thresh left right) : ℤ) =
          (max left.depth right.depth : ℕ) * (B_cmux : ℤ) + B_cmux by
        simp only [tfheDecisionTreeNoise, DecisionTree.depth, B_cmux, Nat.cast_add, Nat.cast_mul,
          Nat.cast_one]
        ring]
      linarith [abs_add_le (e_child.coeffs i) (e_ext.coeffs i), hbd i, h2', h3]
    by_cases hcmp : x feat < thresh
    · obtain ⟨e_L, hL_ph, hL_bd⟩ := ihL (by simpa only [hcmp, ↓reduceIte] using hsub)
        (fun _ => hguard (by simp [DecisionTree.depth]))
      refine ⟨e_L + e_ext, ?_, hstep (le_max_left _ _) hL_bd⟩
      rw [tfheDecisionTree, materializeCiphertext_eq, hcmux_ph,
        show decide (thresh ≤ x feat) = false from decide_eq_false (by omega)]
      simpa only [Bool.false_eq_true, ↓reduceIte, DecisionTree.eval, hcmp, map_add, add_assoc] using
        congrArg (· + castPoly e_ext) hL_ph
    · obtain ⟨e_R, hR_ph, hR_bd⟩ := ihR (by simpa only [hcmp, ↓reduceIte] using hsub)
        (fun _ => hguard (by simp [DecisionTree.depth]))
      refine ⟨e_R + e_ext, ?_, hstep (le_max_right _ _) hR_bd⟩
      rw [tfheDecisionTree, materializeCiphertext_eq, hcmux_ph,
        show decide (thresh ≤ x feat) = true from decide_eq_true (by omega)]
      simpa only [↓reduceIte, DecisionTree.eval, hcmp, map_add, add_assoc] using
        congrArg (· + castPoly e_ext) hR_ph

/-- **End-to-end decoding correctness for `tfheDecisionTreeLWE`**: recovers
`(t.eval x : ZMod P_out)` via `ZMod.modulusSwitch P_out` under the signed noise-and-truncation
budget `hbudget`. -/
theorem tfheDecisionTree_decode_correct {numFeat n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (M P_out b_br b_ks b_pf b_out ℓ_out B_S B_br B_ks B_pf B_in B_M : ℕ)
    (s_in : Fin n → Bool) (S : Negacyclic ℤ d)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d)
    (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d)
    (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (t : DecisionTree numFeat) (cts : Vector (LWECiphertext n q) numFeat)
    (x : Fin numFeat → ℤ) (e_in : Fin numFeat → ℤ)
    (hvalid : ValidDecisionTree M t x) (hB_M : |t.eval x| ≤ B_M)
    (hbudget : 2 * (P_out * tfheDecisionTreeNoise n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf
        b_out ℓ_out t + (q % P_out) * B_M) < q)
    (hguard : t.depth ≠ 0 →
      Odd q ∧ q ≤ 2 ^ (ℓ_br * b_br) ∧ q ≤ 2 ^ (ℓ_ks * b_ks) ∧
      q ≤ 2 ^ (ℓ_pf * b_pf) ∧ q ≤ 2 ^ (ℓ_out * b_out) ∧
      (∀ r : Fin d, |S.coeffs r| ≤ B_S) ∧
      IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1 ∧
      (∀ k j r, |(e_br0 k j).coeffs r| ≤ B_br) ∧
      (∀ k j r, |(e_br1 k j).coeffs r| ≤ B_br) ∧
      (∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ B_pf) ∧
      (∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ B_pf) ∧
      IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk ∧
      (∀ j r, |e_ksk j r| ≤ B_ks) ∧
      (∀ f : Fin numFeat, (cts[f.val]).phase (binarySecret q s_in) =
        ((x f * (q / (2 * M) : ℕ) + e_in f : ℤ) : ZMod q)) ∧
      (∀ f : Fin numFeat, |e_in f| ≤ B_in) ∧
      d * (4 * M * B_in + 2 * M * (q % (2 * M)) + q % (4 * M)) +
        M * q * (1 + BitString.weight s_in) < d * q ∧
      d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
        q * (1 + BitString.weight s_in) < d * q) :
    ZMod.modulusSwitch P_out
      ((tfheDecisionTreeLWE M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk t cts).phase
        (castPoly S).coeffs) = ((t.eval x : ℤ) : ZMod P_out) := by
  obtain ⟨e_tree, hph, hbd⟩ := tfheDecisionTree_phase_and_noise_le M P_out b_br b_ks b_pf
    b_out ℓ_out B_S B_br B_ks B_pf B_in s_in S cbk ksk e_br0 e_br1 em0 em1 eb0 eb1 e_ksk
    t cts x e_in hvalid hguard
  rw [tfheDecisionTreeLWE, phase_sampleExtract, hph, Negacyclic.coeffs_add, Pi.add_apply,
    Negacyclic.coeffs_smul, Pi.smul_apply, Negacyclic.coeffs_one,
    Fin.val_zero, ite_eq_left rfl, smul_eq_mul, mul_one, coeffs_mapPoly, Int.coe_castRingHom,
    ← Int.cast_add, mul_comm (t.eval x)]
  exact ZMod.modulusSwitch_scale_add_eq hB_M (hbd 0) hbudget

/-! ### 4. Weighted Random Forest / GBDT Ensemble Evaluation -/

/-- Worst-case `ℓ_∞` noise bound for `tfheDecisionForest`: weighted sum of the depth-linear
`tfheDecisionTreeNoise` bounds across all constituent trees. -/
@[expose] def tfheDecisionForestNoise
    (n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf b_out ℓ_out : ℕ) {numFeat numTrees : ℕ}
    (F : DecisionForest numFeat numTrees) : ℕ :=
  ∑ k : Fin numTrees, (F.weights k).natAbs *
    tfheDecisionTreeNoise n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf b_out ℓ_out (F.trees k)

/-- **Oblivious weighted decision-forest evaluation (`tfheDecisionForest`)**: initializes an LWE
accumulator to the noiseless scaled bias `F.bias * ⌊q / P_out⌋` and folds
`acc + F.weights k • tfheDecisionTreeLWE ... (F.trees k) cts` over `k : Fin numTrees`, binding each
tree ciphertext once and materializing every accumulator mask via `materializeLWECt`. -/
@[expose] def tfheDecisionForest {numFeat numTrees n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (M P_out b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (F : DecisionForest numFeat numTrees) (cts : Vector (LWECiphertext n q) numFeat) :
    LWECiphertext d q :=
  Fin.foldl numTrees
    (fun acc k =>
      let ct_k := tfheDecisionTreeLWE M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk (F.trees k) cts
      let w : ZMod q := (F.weights k : ZMod q)
      materializeLWECt ⟨fun i => acc.mask i + w * ct_k.mask i, acc.body + w * ct_k.body⟩)
    ⟨fun _ => 0, ((F.bias * (q / P_out : ℕ) : ℤ) : ZMod q)⟩

/-- **Phase identity and weighted depth-linear noise bound for `tfheDecisionForest`**: under
`(∃ k, (F.trees k).depth ≠ 0) →`-guarded key, modulus, feature-encryption, and margin hypotheses,
and `ValidDecisionForest M F x`, `tfheDecisionForest` encrypts `F.eval x * ⌊q / P_out⌋` under
`(castPoly S).coeffs` with additive integer noise bounded by `tfheDecisionForestNoise ... F`. -/
theorem tfheDecisionForest_phase_and_noise_le
    {numFeat numTrees n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (M P_out b_br b_ks b_pf b_out ℓ_out B_S B_br B_ks B_pf B_in : ℕ)
    (s_in : Fin n → Bool) (S : Negacyclic ℤ d)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d)
    (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d)
    (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (F : DecisionForest numFeat numTrees) (cts : Vector (LWECiphertext n q) numFeat)
    (x : Fin numFeat → ℤ) (e_in : Fin numFeat → ℤ)
    (hvalid : ValidDecisionForest M F x)
    (hguard : (∃ k : Fin numTrees, (F.trees k).depth ≠ 0) →
      Odd q ∧ q ≤ 2 ^ (ℓ_br * b_br) ∧ q ≤ 2 ^ (ℓ_ks * b_ks) ∧
      q ≤ 2 ^ (ℓ_pf * b_pf) ∧ q ≤ 2 ^ (ℓ_out * b_out) ∧
      (∀ r : Fin d, |S.coeffs r| ≤ B_S) ∧
      IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1 ∧
      (∀ k j r, |(e_br0 k j).coeffs r| ≤ B_br) ∧
      (∀ k j r, |(e_br1 k j).coeffs r| ≤ B_br) ∧
      (∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ B_pf) ∧
      (∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ B_pf) ∧
      IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk ∧
      (∀ j r, |e_ksk j r| ≤ B_ks) ∧
      (∀ f : Fin numFeat, (cts[f.val]).phase (binarySecret q s_in) =
        ((x f * (q / (2 * M) : ℕ) + e_in f : ℤ) : ZMod q)) ∧
      (∀ f : Fin numFeat, |e_in f| ≤ B_in) ∧
      d * (4 * M * B_in + 2 * M * (q % (2 * M)) + q % (4 * M)) +
        M * q * (1 + BitString.weight s_in) < d * q ∧
      d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
        q * (1 + BitString.weight s_in) < d * q) :
    ∃ e_forest : ℤ,
      (tfheDecisionForest M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk F cts).phase
        (castPoly S).coeffs =
        ((F.eval x * (q / P_out : ℕ) : ℤ) : ZMod q) + (e_forest : ZMod q) ∧
      |e_forest| ≤
        tfheDecisionForestNoise n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf b_out ℓ_out F := by
  induction numTrees with
  | zero =>
    refine ⟨0, ?_, by simp [tfheDecisionForestNoise]⟩
    simp [tfheDecisionForest, DecisionForest.eval, LWECiphertext.phase, dotProduct]
  | succ m ih =>
    obtain ⟨trees, weights, bias⟩ := F
    let F_prev : DecisionForest numFeat m := ⟨Fin.init trees, Fin.init weights, bias⟩
    obtain ⟨e_prev, hprev_ph, hprev_bd⟩ := ih F_prev (fun k => hvalid k.castSucc)
      (fun ⟨k, hk⟩ => hguard ⟨k.castSucc, hk⟩)
    obtain ⟨e_tree, htree_ph, htree_bd⟩ := tfheDecisionTree_phase_and_noise_le M P_out b_br b_ks
      b_pf b_out ℓ_out B_S B_br B_ks B_pf B_in s_in S cbk ksk e_br0 e_br1 em0 em1 eb0 eb1 e_ksk
      (trees (Fin.last m)) cts x e_in (hvalid (Fin.last m))
      (fun hd => hguard ⟨Fin.last m, hd⟩)
    have hlwe_ph :
        (tfheDecisionTreeLWE M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk
          (trees (Fin.last m)) cts).phase (castPoly S).coeffs =
        (((trees (Fin.last m)).eval x * (q / P_out : ℕ) : ℤ) : ZMod q) +
          (e_tree.coeffs 0 : ZMod q) := by
      rw [tfheDecisionTreeLWE, phase_sampleExtract, htree_ph, Negacyclic.coeffs_add, Pi.add_apply,
        Negacyclic.coeffs_smul, Pi.smul_apply, Negacyclic.coeffs_one, Fin.val_zero, ite_eq_left rfl,
        smul_eq_mul, mul_one, coeffs_mapPoly, Int.coe_castRingHom]
    refine ⟨e_prev + weights (Fin.last m) * e_tree.coeffs 0, ?_, ?_⟩
    · set acc := tfheDecisionForest M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk F_prev cts
      set cur := tfheDecisionTreeLWE M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk
        (trees (Fin.last m)) cts
      rw [show tfheDecisionForest M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk
            ⟨trees, weights, bias⟩ cts =
          materializeLWECt ⟨fun i => acc.mask i + (weights (Fin.last m) : ZMod q) * cur.mask i,
            acc.body + (weights (Fin.last m) : ZMod q) * cur.body⟩ from Fin.foldl_succ_last _ _,
        materializeLWECt_eq]
      have hstep :
          (⟨fun i => acc.mask i + (weights (Fin.last m) : ZMod q) * cur.mask i,
            acc.body + (weights (Fin.last m) : ZMod q) * cur.body⟩ : LWECiphertext d q).phase
            (castPoly S).coeffs =
          acc.phase (castPoly S).coeffs +
            (weights (Fin.last m) : ZMod q) * cur.phase (castPoly S).coeffs := by
        simp only [LWECiphertext.phase, dotProduct, add_mul, mul_assoc, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        ring
      rw [hstep, hprev_ph, hlwe_ph]
      simp only [DecisionForest.eval, F_prev, Fin.init, Fin.sum_univ_castSucc, add_mul,
        Int.cast_add, Int.cast_mul]
      ring
    · have hterm : |weights (Fin.last m) * e_tree.coeffs 0| ≤
          ((weights (Fin.last m)).natAbs *
            tfheDecisionTreeNoise n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf b_out ℓ_out
              (trees (Fin.last m)) : ℕ) := by
        rw [abs_mul, Nat.cast_mul, ← Int.natCast_natAbs]
        exact mul_le_mul_of_nonneg_left (htree_bd 0) (Int.natCast_nonneg _)
      simp only [tfheDecisionForestNoise, F_prev, Fin.init, Fin.sum_univ_castSucc,
        Nat.cast_add] at hprev_bd ⊢
      linarith [abs_add_le e_prev (weights (Fin.last m) * e_tree.coeffs 0), hprev_bd, hterm]

/-- **End-to-end decoding correctness for `tfheDecisionForest`**: recovers
`(F.eval x : ZMod P_out)` via `ZMod.modulusSwitch P_out` under the signed noise-and-truncation
budget `hbudget`. -/
theorem tfheDecisionForest_decode_correct
    {numFeat numTrees n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (M P_out b_br b_ks b_pf b_out ℓ_out B_S B_br B_ks B_pf B_in B_M : ℕ)
    (s_in : Fin n → Bool) (S : Negacyclic ℤ d)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d)
    (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d)
    (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (F : DecisionForest numFeat numTrees) (cts : Vector (LWECiphertext n q) numFeat)
    (x : Fin numFeat → ℤ) (e_in : Fin numFeat → ℤ)
    (hvalid : ValidDecisionForest M F x) (hB_M : |F.eval x| ≤ B_M)
    (hbudget : 2 * (P_out * tfheDecisionForestNoise n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf
        b_out ℓ_out F + (q % P_out) * B_M) < q)
    (hguard : (∃ k : Fin numTrees, (F.trees k).depth ≠ 0) →
      Odd q ∧ q ≤ 2 ^ (ℓ_br * b_br) ∧ q ≤ 2 ^ (ℓ_ks * b_ks) ∧
      q ≤ 2 ^ (ℓ_pf * b_pf) ∧ q ≤ 2 ^ (ℓ_out * b_out) ∧
      (∀ r : Fin d, |S.coeffs r| ≤ B_S) ∧
      IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1 ∧
      (∀ k j r, |(e_br0 k j).coeffs r| ≤ B_br) ∧
      (∀ k j r, |(e_br1 k j).coeffs r| ≤ B_br) ∧
      (∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ B_pf) ∧
      (∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ B_pf) ∧
      IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk ∧
      (∀ j r, |e_ksk j r| ≤ B_ks) ∧
      (∀ f : Fin numFeat, (cts[f.val]).phase (binarySecret q s_in) =
        ((x f * (q / (2 * M) : ℕ) + e_in f : ℤ) : ZMod q)) ∧
      (∀ f : Fin numFeat, |e_in f| ≤ B_in) ∧
      d * (4 * M * B_in + 2 * M * (q % (2 * M)) + q % (4 * M)) +
        M * q * (1 + BitString.weight s_in) < d * q ∧
      d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
        q * (1 + BitString.weight s_in) < d * q) :
    ZMod.modulusSwitch P_out
      ((tfheDecisionForest M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk F cts).phase
        (castPoly S).coeffs) = ((F.eval x : ℤ) : ZMod P_out) := by
  obtain ⟨e_forest, hph, hbd⟩ := tfheDecisionForest_phase_and_noise_le M P_out b_br b_ks b_pf
    b_out ℓ_out B_S B_br B_ks B_pf B_in s_in S cbk ksk e_br0 e_br1 em0 em1 eb0 eb1 e_ksk
    F cts x e_in hvalid hguard
  rw [hph, ← Int.cast_add, mul_comm (F.eval x)]
  exact ZMod.modulusSwitch_scale_add_eq hB_M hbd hbudget

/-! ### 5. Closed Non-Vacuous and Boundary Witnesses -/

private abbrev dtWitQ : ℕ := 2 ^ 28 + 1
private abbrev dtWitD : ℕ := 16
private abbrev dtWitL : ℕ := 29
private abbrev dtWitSIn : Fin 1 → Bool := ![true]
private def dtWitS : Negacyclic ℤ dtWitD := negacyclicX
private def dtWitE : Negacyclic ℤ dtWitD := Negacyclic.ofCoeffs fun _ => 1

private def dtWitCBK : CircuitBootKey 1 dtWitD dtWitQ dtWitL dtWitL :=
  let a : Negacyclic (ZMod dtWitQ) dtWitD := 1
  let sC : Negacyclic (ZMod dtWitQ) dtWitD := castPoly dtWitS
  { bk := fun i => rgswEncrypt 1 sC (if dtWitSIn i then 1 else 0)
      (fun _ => a) (fun _ => a) (fun _ => dtWitE) (fun _ => dtWitE)
    pfksMask :=
      { maskKeys := fun i => ⟨fun j =>
          ⟨a, a * sC + (2 ^ j.val : ZMod dtWitQ) • (sC.coeffs i • (-sC)) + castPoly dtWitE⟩⟩
        bodyKey := ⟨fun j =>
          ⟨a, a * sC + (2 ^ j.val : ZMod dtWitQ) • (-sC) + castPoly dtWitE⟩⟩ }
    pfksBody :=
      { maskKeys := fun i => ⟨fun j =>
          ⟨a, a * sC + (2 ^ j.val : ZMod dtWitQ) •
            (sC.coeffs i • (1 : Negacyclic (ZMod dtWitQ) dtWitD)) + castPoly dtWitE⟩⟩
        bodyKey := ⟨fun j =>
          ⟨a, a * sC + (2 ^ j.val : ZMod dtWitQ) • (1 : Negacyclic (ZMod dtWitQ) dtWitD) +
            castPoly dtWitE⟩⟩ } }

private def dtWitKSK : LWEKeySwitchKey dtWitD 1 dtWitQ dtWitL where
  entries i j :=
    ⟨![1], (1 : ZMod dtWitQ) + (2 ^ j.val : ZMod dtWitQ) *
      (castPoly (q := dtWitQ) dtWitS).coeffs i + 1⟩

private def dtWitEnc (x : Fin 2 → ℤ) : Vector (LWECiphertext 1 dtWitQ) 2 :=
  Vector.ofFn fun f => ⟨![1], 1 + ((x f * (dtWitQ / 8 : ℕ) + 1 : ℤ) : ZMod dtWitQ)⟩

private def dtWitTree1 : DecisionTree 2 :=
  .node 0 2 (.leaf 1) (.node 1 1 (.leaf 2) (.leaf 3))

private def dtWitTree2 : DecisionTree 2 :=
  .node 1 1 (.leaf (-2)) (.leaf 4)

private theorem dtWitBundle (x : Fin 2 → ℤ) :
    Odd dtWitQ ∧ dtWitQ ≤ 2 ^ (dtWitL * 1) ∧ dtWitQ ≤ 2 ^ (dtWitL * 1) ∧
    dtWitQ ≤ 2 ^ (dtWitL * 1) ∧ dtWitQ ≤ 2 ^ (dtWitL * 1) ∧
    (∀ r : Fin dtWitD, |dtWitS.coeffs r| ≤ 1) ∧
    IsCircuitBootKey 1 1 dtWitSIn (castPoly dtWitS) dtWitCBK
      (fun _ _ => dtWitE) (fun _ _ => dtWitE) (fun _ _ => dtWitE) (fun _ _ => dtWitE)
      (fun _ => dtWitE) (fun _ => dtWitE) ∧
    (∀ (_ : Fin 1) (_ : Fin dtWitL) (r : Fin dtWitD), |dtWitE.coeffs r| ≤ 1) ∧
    (∀ (_ : Fin 1) (_ : Fin dtWitL) (r : Fin dtWitD), |dtWitE.coeffs r| ≤ 1) ∧
    (∀ (_ : Fin dtWitD) (_ : Fin dtWitL) (r : Fin dtWitD), |dtWitE.coeffs r| ≤ 1) ∧
    (∀ (_ : Fin dtWitL) (r : Fin dtWitD), |dtWitE.coeffs r| ≤ 1) ∧
    (∀ (_ : Fin dtWitD) (_ : Fin dtWitL) (r : Fin dtWitD), |dtWitE.coeffs r| ≤ 1) ∧
    (∀ (_ : Fin dtWitL) (r : Fin dtWitD), |dtWitE.coeffs r| ≤ 1) ∧
    IsLWEKeySwitchKey 1 (binarySecret dtWitQ dtWitSIn) (castPoly dtWitS).coeffs dtWitKSK
      (fun _ _ => 1) ∧
    (∀ (_ : Fin dtWitD) (_ : Fin dtWitL), |(1 : ℤ)| ≤ 1) ∧
    (∀ f : Fin 2, ((dtWitEnc x)[f.val]).phase (binarySecret dtWitQ dtWitSIn) =
      ((x f * (dtWitQ / (2 * 4) : ℕ) + 1 : ℤ) : ZMod dtWitQ)) ∧
    (∀ _ : Fin 2, |(1 : ℤ)| ≤ 1) ∧
    dtWitD * (4 * 4 * 1 + 2 * 4 * (dtWitQ % (2 * 4)) + dtWitQ % (4 * 4)) +
      4 * dtWitQ * (1 + BitString.weight dtWitSIn) < dtWitD * dtWitQ ∧
    dtWitD * (4 * pbsNoiseBound 1 dtWitD 1 dtWitL 1 1 dtWitL 1 + dtWitQ % 4) +
      dtWitQ * (1 + BitString.weight dtWitSIn) < dtWitD * dtWitQ := by
  have he : ∀ r : Fin dtWitD, |dtWitE.coeffs r| ≤ (1 : ℕ) := fun r => by simp [dtWitE]
  have hS : ∀ r : Fin dtWitD, |dtWitS.coeffs r| ≤ (1 : ℕ) := fun r => by
    simp only [dtWitS, negacyclicX, coeffs_negacyclicMonomial]
    split_ifs <;> simp
  have hw : BitString.weight dtWitSIn = 1 := by simp [dtWitSIn, BitString.weight_eq_sum_toNat]
  have hcbk : IsCircuitBootKey 1 1 dtWitSIn (castPoly dtWitS) dtWitCBK
      (fun _ _ => dtWitE) (fun _ _ => dtWitE) (fun _ _ => dtWitE) (fun _ _ => dtWitE)
      (fun _ => dtWitE) (fun _ => dtWitE) := by
    refine ⟨fun i => isRGSW_rgswEncrypt 1 (castPoly dtWitS) (if dtWitSIn i then 1 else 0)
        (fun _ => 1) (fun _ => 1) _ _,
      ⟨fun i j => ?_, fun j => ?_⟩, ⟨fun i j => ?_, fun j => ?_⟩⟩ <;>
    · simp only [dtWitCBK, Ciphertext.phase, one_mul, mul_one]
      abel
  have hksk : IsLWEKeySwitchKey 1 (binarySecret dtWitQ dtWitSIn) (castPoly dtWitS).coeffs dtWitKSK
      (fun _ _ => 1) := fun i j => by
    simp [dtWitKSK, LWECiphertext.phase, binarySecret, dtWitSIn, dotProduct]
    ring
  have hcts : ∀ f : Fin 2, ((dtWitEnc x)[f.val]).phase (binarySecret dtWitQ dtWitSIn) =
      ((x f * (dtWitQ / (2 * 4) : ℕ) + 1 : ℤ) : ZMod dtWitQ) := fun f => by
    simp [dtWitEnc, LWECiphertext.phase, binarySecret, dtWitSIn, dotProduct]
  refine ⟨⟨2 ^ 27, by norm_num [dtWitQ]⟩, by norm_num [dtWitQ, dtWitL],
    by norm_num [dtWitQ, dtWitL], by norm_num [dtWitQ, dtWitL], by norm_num [dtWitQ, dtWitL],
    hS, hcbk, fun _ _ => he, fun _ _ => he, fun _ _ => he, fun _ => he, fun _ _ => he,
    fun _ => he, hksk, fun _ _ => by norm_num, hcts, fun _ => by norm_num,
    by rw [hw]
       norm_num [dtWitQ, dtWitD],
    by rw [hw]
       norm_num [dtWitQ, dtWitD, pbsNoiseBound]⟩

-- Witness 1a: Closed unbalanced depth-2 decision tree over 2 features at `q = 2^28 + 1`, `d = 16`,
-- `n = 1`, `s_in = ![true]`, `S = negacyclicX`, nonzero masks `1`, and nonzero fresh/BK/KS/PFKS
-- errors `1`, decoding all three distinct leaves (`1`, `2`, `3` in `ZMod 8`).
private example :
    dtWitTree1.depth = 2 ∧
    (1 : ZMod 8) ≠ 2 ∧ (2 : ZMod 8) ≠ 3 ∧ (1 : ZMod 8) ≠ 3 ∧
    ZMod.modulusSwitch 8
      ((tfheDecisionTreeLWE 4 8 1 1 1 1 dtWitL dtWitCBK dtWitKSK dtWitTree1
        (dtWitEnc ![1, 0])).phase (castPoly dtWitS).coeffs) = (1 : ZMod 8) ∧
    ZMod.modulusSwitch 8
      ((tfheDecisionTreeLWE 4 8 1 1 1 1 dtWitL dtWitCBK dtWitKSK dtWitTree1
        (dtWitEnc ![2, 0])).phase (castPoly dtWitS).coeffs) = (2 : ZMod 8) ∧
    ZMod.modulusSwitch 8
      ((tfheDecisionTreeLWE 4 8 1 1 1 1 dtWitL dtWitCBK dtWitKSK dtWitTree1
        (dtWitEnc ![3, 2])).phase (castPoly dtWitS).coeffs) = (3 : ZMod 8) := by
  have hdec (x : Fin 2 → ℤ) (hv : ValidDecisionTree 4 dtWitTree1 x)
      (hb : |dtWitTree1.eval x| ≤ 3) :=
    tfheDecisionTree_decode_correct 4 8 1 1 1 1 dtWitL 1 1 1 1 1 3 dtWitSIn dtWitS dtWitCBK
      dtWitKSK (fun _ _ => dtWitE) (fun _ _ => dtWitE) (fun _ _ => dtWitE) (fun _ _ => dtWitE)
      (fun _ => dtWitE) (fun _ => dtWitE) (fun _ _ => 1) dtWitTree1 (dtWitEnc x) x (fun _ => 1)
      hv hb (by norm_num [tfheDecisionTreeNoise, circuitBootNoiseBound, dtWitTree1,
        DecisionTree.depth, dtWitQ, dtWitD, dtWitL]) (fun _ => dtWitBundle x)
  have h1 := hdec ![1, 0] (by simp [ValidDecisionTree, dtWitTree1])
    (by simp [dtWitTree1, DecisionTree.eval])
  have h2 := hdec ![2, 0] (by simp [ValidDecisionTree, dtWitTree1])
    (by simp [dtWitTree1, DecisionTree.eval])
  have h3 := hdec ![3, 2] (by simp [ValidDecisionTree, dtWitTree1])
    (by simp [dtWitTree1, DecisionTree.eval])
  refine ⟨rfl, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · simpa [dtWitTree1, DecisionTree.eval] using h1
  · simpa [dtWitTree1, DecisionTree.eval] using h2
  · simpa [dtWitTree1, DecisionTree.eval] using h3

-- Witness 1b: Closed 2-tree weighted forest (`weights = ![2, -1]`, `bias = 1`) with nonzero masks
-- and errors, decoding both a negative output (`-1 : ZMod 16`) and a positive output
-- (`5 : ZMod 16`).
private example :
    let F : DecisionForest 2 2 := ⟨![dtWitTree1, dtWitTree2], ![2, -1], 1⟩
    F.eval ![1, 2] = -1 ∧ F.eval ![1, 0] = 5 ∧
    ZMod.modulusSwitch 16
      ((tfheDecisionForest 4 16 1 1 1 1 dtWitL dtWitCBK dtWitKSK F (dtWitEnc ![1, 2])).phase
        (castPoly dtWitS).coeffs) = (-1 : ZMod 16) ∧
    ZMod.modulusSwitch 16
      ((tfheDecisionForest 4 16 1 1 1 1 dtWitL dtWitCBK dtWitKSK F (dtWitEnc ![1, 0])).phase
        (castPoly dtWitS).coeffs) = (5 : ZMod 16) := by
  let F : DecisionForest 2 2 := ⟨![dtWitTree1, dtWitTree2], ![2, -1], 1⟩
  have hev1 : F.eval ![1, 2] = -1 := by
    simp [F, DecisionForest.eval, dtWitTree1, dtWitTree2, DecisionTree.eval, Fin.sum_univ_two]
  have hev2 : F.eval ![1, 0] = 5 := by
    simp [F, DecisionForest.eval, dtWitTree1, dtWitTree2, DecisionTree.eval, Fin.sum_univ_two]
  have hdec (x : Fin 2 → ℤ) (hv : ValidDecisionForest 4 F x) (hb : |F.eval x| ≤ 6) :=
    tfheDecisionForest_decode_correct 4 16 1 1 1 1 dtWitL 1 1 1 1 1 6 dtWitSIn dtWitS dtWitCBK
      dtWitKSK (fun _ _ => dtWitE) (fun _ _ => dtWitE) (fun _ _ => dtWitE) (fun _ _ => dtWitE)
      (fun _ => dtWitE) (fun _ => dtWitE) (fun _ _ => 1) F (dtWitEnc x) x (fun _ => 1) hv hb
      (by norm_num [tfheDecisionForestNoise, tfheDecisionTreeNoise, circuitBootNoiseBound, F,
        dtWitTree1, dtWitTree2, DecisionTree.depth, Fin.sum_univ_two, dtWitQ, dtWitD, dtWitL])
      (fun _ => dtWitBundle x)
  have h1 := hdec ![1, 2] (fun k => by fin_cases k <;> simp [F, ValidDecisionTree, dtWitTree1,
    dtWitTree2]) (by
      rw [hev1]
      norm_num)
  have h2 := hdec ![1, 0] (fun k => by fin_cases k <;> simp [F, ValidDecisionTree, dtWitTree1,
    dtWitTree2]) (by
      rw [hev2]
      norm_num)
  exact ⟨hev1, hev2, by simpa [hev1] using h1, by simpa [hev2] using h2⟩

-- Witness 2: Closed zero-binder degenerate witness at `q = 0`, `numFeat = 0`, `depth = 0` leaf
-- tree, and empty `numTrees = 0` forest returning the bias term with zero noise.
private example :
    let cbk : CircuitBootKey 0 1 0 0 0 :=
      { bk := Fin.elim0
        pfksMask := { maskKeys := fun _ => ⟨Fin.elim0⟩, bodyKey := ⟨Fin.elim0⟩ }
        pfksBody := { maskKeys := fun _ => ⟨Fin.elim0⟩, bodyKey := ⟨Fin.elim0⟩ } }
    let ksk : LWEKeySwitchKey 1 0 0 0 := ⟨fun _ => Fin.elim0⟩
    let t : DecisionTree 0 := .leaf 7
    let F : DecisionForest 0 0 := ⟨Fin.elim0, Fin.elim0, 5⟩
    let cts : Vector (LWECiphertext 0 0) 0 := Vector.emptyWithCapacity 0
    (∃ e : Negacyclic ℤ 1,
      (tfheDecisionTree 0 0 0 0 0 0 0 cbk ksk t cts).phase (castPoly 0) =
        ((t.eval Fin.elim0 * (0 / 0 : ℕ) : ℤ) : ZMod 0) • 1 + castPoly e ∧
      ∀ i : Fin 1, |e.coeffs i| ≤ 0) ∧
    (∃ e : ℤ,
      (tfheDecisionForest 0 0 0 0 0 0 0 cbk ksk F cts).phase (castPoly 0).coeffs =
        ((F.eval Fin.elim0 * (0 / 0 : ℕ) : ℤ) : ZMod 0) + (e : ZMod 0) ∧ |e| ≤ 0) := by
  intro cbk ksk t F cts
  exact ⟨tfheDecisionTree_phase_and_noise_le 0 0 0 0 0 0 0 0 0 0 0 0 Fin.elim0 0 cbk ksk
      Fin.elim0 Fin.elim0 (fun _ => Fin.elim0) (fun _ => Fin.elim0) Fin.elim0 Fin.elim0
      (fun _ => Fin.elim0) t cts Fin.elim0 Fin.elim0 trivial (fun h => (h rfl).elim),
    tfheDecisionForest_phase_and_noise_le 0 0 0 0 0 0 0 0 0 0 0 0 Fin.elim0 0 cbk ksk
      Fin.elim0 Fin.elim0 (fun _ => Fin.elim0) (fun _ => Fin.elim0) Fin.elim0 Fin.elim0
      (fun _ => Fin.elim0) F cts Fin.elim0 Fin.elim0 (fun k => k.elim0) (fun ⟨k, _⟩ => k.elim0)⟩

end Cslib.Crypto.RLWE.TFHE
