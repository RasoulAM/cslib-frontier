/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.AffineComb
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

1. **Plaintext trees, weighted forests, and path validity** (`ThresholdQuery`, `ThresholdTree`,
   `thresholdPred`, `DecisionForest`, `DecisionForest.eval`, `ValidDecisionTree`,
   `ValidDecisionForest`): reuses `Cslib.DecisionTree` (`eval`, `depth`, `queries`) over
   feature-threshold queries with integer leaves, plus weighted ensembles with an integer bias.
   `ValidDecisionTree` bounds `x q.feat - q.thresh` to `[-M, M)` along
   `t.queries (thresholdPred x)`.
2. **Homomorphic threshold comparison** (`lweThresholdCmp`, `lweThresholdCmp_phase_and_noise_le`):
   shifts an encrypted feature encoded at half-torus scale `⌊q / (2 * M)⌋` by
   `⌊q / (4 * M)⌋ - thresh * ⌊q / (2 * M)⌋` to center every integer bin with symmetric margin, runs
   one materialized `TFHE.pbs` with `constSignLUT d q (q / 4 : ℕ)` to produce a quarter-modulus
   `±(q / 4)` LWE ciphertext encrypting `decide (thresh ≤ x feat)` with noise bounded by
   `pbsNoiseBound`, using the sharp 4-endpoint margin
   `d * (4 * M * B_in + q % (4 * M)) + M * q * (1 + BitString.weight s_in) < d * q`.
3. **Bundled evaluation preconditions and oblivious decision-tree evaluation**
   (`ValidDecisionTreeEval`, `tfheDecisionTree`, `tfheDecisionTreeLWE`, `tfheDecisionTreeNoise`,
   `tfheDecisionTree_phase_and_noise_le`, `tfheDecisionTree_decode_correct`): recurses on
   `t : ThresholdTree numFeat`, placing noiseless scaled leaf values at leaves and combining
   subtrees at internal nodes via `circuitBootstrap` (reusing `cbk.bk` from the threshold
   comparison) and `materializeCiphertext ∘ rgswCMux`. Output noise grows linearly in `t.depth`
   (`t.depth * B_cmux`), independent of node count or imbalance.
4. **Weighted random forest / GBDT ensemble evaluation** (`tfheDecisionForest`,
   `tfheDecisionForestNoise`, `tfheDecisionForest_phase_and_noise_le`,
   `tfheDecisionForest_decode_correct`): delegates to `TFHE.lweAffineComb`
   (`CslibFrontier/Crypto/Computational/RLWE/TFHE/AffineComb.lean`) to compute
   `F.bias * ⌊q / P_out⌋ + ∑ k, F.weights k * ct_k`, skipping zero-weight trees, bounding noise by
   `∑ k, (F.weights k).natAbs * tfheDecisionTreeNoise ... (F.trees k)`, and recovering
   `(F.eval x : ZMod P_out)` via `ZMod.modulusSwitch P_out`.

## Scope

* All definitions are computable (`0` `noncomputable` definitions), and all theorems are
  deterministic algebraic phase identities and worst-case `ℓ_∞` noise bounds over
  `Negacyclic (ZMod q) d` and `LWECiphertext n q`. No probabilistic noise distribution, security
  reduction, circular-security claim, or asymptotic runtime claim is proved.
* Tree structure, thresholds, leaves, weights, and bias are plaintext; "oblivious" denotes
  input-independent evaluation of both subtrees at every internal node (rather than a formal
  privacy theorem or level-symmetric trees). `ValidDecisionTree` is required only along the taken
  path `t.queries (thresholdPred x)` because `phase_rgswCMux_bool` imposes no phase assumption on
  the unselected branch. `tfheDecisionTree` threads `cts : Vector (LWECiphertext n q) numFeat`,
  wraps `lweThresholdCmp` in `materializeLWECt` and every `rgswCMux` result in
  `materializeCiphertext`, and `tfheDecisionForest` delegates to `TFHE.lweAffineComb`, skipping
  zero-weight trees and materializing every accumulator update.
* `lweThresholdCmp` uses `constSignLUT d q (q / 4 : ℕ)` directly so its output amplitude matches
  `circuitBootstrap` without `Odd q` (only the `circuitBootstrap` stage in `tfheDecisionTree`
  requires `Odd q` for `2⁻¹ : ZMod q`). `tfheDecisionTree` passes `cbk.bk` to `lweThresholdCmp` so
  both stages share a single bootstrapping key.
* `tfheDecisionTree_phase_and_noise_le` guards `ValidDecisionTreeEval` on `t.depth ≠ 0 →`,
  `ValidDecisionForest` guards on `F.weights k ≠ 0 →`, and `tfheDecisionForest_phase_and_noise_le`
  guards `ValidDecisionTreeEval` on `(∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) →`, permitting
  `q = 0` and arbitrary keys on leaf-only trees or empty/zero-weight forests. Both decoding
  theorems derive `0 < q` from their `hbudget` hypothesis and recover signed integer outputs modulo
  `P_out` via `ZMod.modulusSwitch_scale_add_eq`.
* Witness `W1a` verifies an unbalanced depth-2 tree over `2` features at `q = 2 ^ 28 + 1`, `d = 16`,
  `n = 1`, `s_in = ![true]`, `S = negacyclicX`, nonzero masks, and nonzero input/BK/KS/PFKS errors,
  decoding all three distinct leaves (`1`, `2`, `3` in `ZMod 8`) including an out-of-range
  unselected branch (`![1, 100]`). Witness `W1b` verifies a 2-tree weighted forest
  (`weights = ![2, -1]`, `bias = 1`) producing a negative output (`-1 : ZMod 16`) and a positive
  output (`5 : ZMod 16`). Witness `W2` checks `q = 0` with a `depth = 0` leaf-only tree and an empty
  `numTrees = 0` forest.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.ThresholdQuery`, `Cslib.Crypto.RLWE.TFHE.ThresholdTree`,
  `Cslib.Crypto.RLWE.TFHE.thresholdPred`: feature-threshold query, `Cslib.DecisionTree` alias,
  and Boolean comparison predicate.
* `Cslib.Crypto.RLWE.TFHE.DecisionForest`, `Cslib.Crypto.RLWE.TFHE.DecisionForest.eval`: weighted
  decision-tree ensemble with integer weights and bias, and its plaintext evaluation.
* `Cslib.Crypto.RLWE.TFHE.ValidDecisionTree`, `Cslib.Crypto.RLWE.TFHE.ValidDecisionForest`:
  path-wise feature-threshold gap validity predicates bounding `x q.feat - q.thresh` to `[-M, M)`.
* `Cslib.Crypto.RLWE.TFHE.lweThresholdCmp`: materialized half-bin-shifted `TFHE.pbs` threshold
  comparison returning a quarter-modulus `±(q / 4)` LWE bit ciphertext.
* `Cslib.Crypto.RLWE.TFHE.ValidDecisionTreeEval`: bundled named-field key, modulus,
  feature-encryption, and margin hypotheses for tree and forest evaluation.
* `Cslib.Crypto.RLWE.TFHE.tfheDecisionTree`, `Cslib.Crypto.RLWE.TFHE.tfheDecisionTreeLWE`,
  `Cslib.Crypto.RLWE.TFHE.tfheDecisionTreeNoise`: oblivious RLWE/LWE decision-tree evaluators and
  depth-linear worst-case `ℓ_∞` noise bound.
* `Cslib.Crypto.RLWE.TFHE.tfheDecisionForest`, `Cslib.Crypto.RLWE.TFHE.tfheDecisionForestNoise`:
  materialized weighted decision-forest evaluator and its weighted depth-linear `ℓ_∞` noise bound.

## Main results

* `Cslib.Crypto.RLWE.TFHE.lweThresholdCmp_phase_and_noise_le`: exact quarter-modulus sign phase
  and `pbsNoiseBound` error bound for `lweThresholdCmp` under the 4-endpoint half-bin margin.
* `Cslib.Crypto.RLWE.TFHE.tfheDecisionTree_phase_and_noise_le`: phase identity and depth-linear
  noise bound `tfheDecisionTreeNoise` for `tfheDecisionTree`, guarded on `t.depth ≠ 0 →`.
* `Cslib.Crypto.RLWE.TFHE.tfheDecisionTree_decode_correct`: `ZMod.modulusSwitch P_out` recovery of
  `(t.eval (thresholdPred x) : ZMod P_out)` from `tfheDecisionTreeLWE`.
* `Cslib.Crypto.RLWE.TFHE.tfheDecisionForest_phase_and_noise_le`: phase identity and weighted
  depth-linear noise bound `tfheDecisionForestNoise` for `tfheDecisionForest`, guarded on
  `(∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) →`.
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

/-! ### 1. Threshold Trees, Weighted Forests, and Path Validity -/

/-- Threshold query comparing integer feature `feat` against integer threshold `thresh`. -/
@[ext]
structure ThresholdQuery (numFeat : ℕ) where
  /-- Index of the queried feature. -/
  feat : Fin numFeat
  /-- Integer comparison threshold. -/
  thresh : ℤ
  deriving DecidableEq

/-- Arbitrary-shape binary decision tree over `numFeat` integer-valued features with integer leaf
values, reusing `Cslib.DecisionTree`. -/
abbrev ThresholdTree (numFeat : ℕ) : Type :=
  Cslib.DecisionTree (ThresholdQuery numFeat) ℤ

/-- Boolean threshold predicate routing `x q.feat < q.thresh` to `false` (`ifFalse`) and
`q.thresh ≤ x q.feat` to `true` (`ifTrue`). -/
@[expose] def thresholdPred {numFeat : ℕ} (x : Fin numFeat → ℤ)
    (q : ThresholdQuery numFeat) : Bool :=
  decide (q.thresh ≤ x q.feat)

/-- Weighted ensemble of `numTrees` threshold decision trees over `numFeat` integer features with
integer weights and an additive integer bias. -/
@[ext]
structure DecisionForest (numFeat numTrees : ℕ) where
  /-- Component decision trees in the ensemble. -/
  trees : Fin numTrees → ThresholdTree numFeat
  /-- Integer weight applied to each tree output. -/
  weights : Fin numTrees → ℤ
  /-- Additive integer bias term. -/
  bias : ℤ

/-- Plaintext evaluation `F.bias + ∑ k, F.weights k * (F.trees k).eval (thresholdPred x)` of a
weighted `DecisionForest`. -/
@[expose] def DecisionForest.eval {numFeat numTrees : ℕ}
    (F : DecisionForest numFeat numTrees) (x : Fin numFeat → ℤ) : ℤ :=
  F.bias + ∑ k : Fin numTrees, F.weights k * (F.trees k).eval (thresholdPred x)

/-- Path-wise range validity for a `ThresholdTree`: for every query `q` along the evaluation path
`t.queries (thresholdPred x)`, `-(M : ℤ) ≤ x q.feat - q.thresh ∧ x q.feat - q.thresh < M`. -/
@[expose] def ValidDecisionTree {numFeat : ℕ} (M : ℕ)
    (t : ThresholdTree numFeat) (x : Fin numFeat → ℤ) : Prop :=
  ∀ q ∈ t.queries (thresholdPred x), -(M : ℤ) ≤ x q.feat - q.thresh ∧ x q.feat - q.thresh < (M : ℤ)

/-- Range validity for a `DecisionForest`: every nonzero-weight constituent tree satisfies
`ValidDecisionTree` on `x`. -/
@[expose] def ValidDecisionForest {numFeat numTrees : ℕ} (M : ℕ)
    (F : DecisionForest numFeat numTrees) (x : Fin numFeat → ℤ) : Prop :=
  ∀ k : Fin numTrees, F.weights k ≠ 0 → ValidDecisionTree M (F.trees k) x

/-! ### 2. Homomorphic Threshold Comparison -/

/-- **Homomorphic threshold comparison (`lweThresholdCmp`)**: shifts an encrypted feature encoded
at scale `⌊q / (2 * M)⌋` by `⌊q / (4 * M)⌋ - thresh * ⌊q / (2 * M)⌋` for symmetric half-bin
centering, then applies one materialized `TFHE.pbs` with `constSignLUT d q (q / 4 : ℕ)` to output a
quarter-modulus `±(q / 4)` LWE encryption of `decide (thresh ≤ x_f)`. -/
@[expose] def lweThresholdCmp {d q ℓ_br ℓ_ks n : ℕ} [NeZero d]
    (M b_br b_ks : ℕ) (bk : Fin n → RGSWCiphertext d q ℓ_br)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (thresh : ℤ)
    (ct : LWECiphertext n q) : LWECiphertext n q :=
  let shift : ZMod q :=
    ((q / (4 * M) : ℕ) : ZMod q) - ((thresh * (q / (2 * M) : ℕ) : ℤ) : ZMod q)
  materializeLWECt (pbs b_br b_ks bk ksk (constSignLUT d q (q / 4 : ℕ)) ⟨ct.mask, ct.body + shift⟩)

private theorem threshold_int_setup {n d q M : ℕ} (hq : 0 < q)
    (s_in : Fin n → Bool) (z e_in μ_ms : ℤ)
    (hms : |(μ_ms : ℚ) - (2 * d : ℚ) / q *
        (z * (q / (2 * M) : ℕ) + (q / (4 * M) : ℕ) + e_in : ℤ)| ≤
      (1 + (BitString.weight s_in : ℚ)) / 2) :
    let μ_q : ℤ := z * (q / (2 * M) : ℕ) + (q / (4 * M) : ℕ) + e_in
    let r₁ : ℤ := ((q % (2 * M) : ℕ) : ℤ)
    let r₂ : ℤ := ((q % (4 * M) : ℕ) : ℤ)
    let E : ℤ := 2 * (M : ℤ) * q * μ_ms - 4 * M * d * μ_q
    |E| ≤ (M : ℤ) * q * (1 + BitString.weight s_in) ∧ r₁ ≤ r₂ ∧ r₁ ≤ q ∧
      4 * (M : ℤ) * μ_q = 2 * z * (q - r₁) + (q - r₂) + 4 * M * e_in := by
  intro μ_q r₁ r₂ E
  have hZ : |E| ≤ (M : ℤ) * q * (1 + BitString.weight s_in) := by
    have hqQ : (q : ℚ) ≠ 0 := by positivity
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
  have hr1_le_r2 : r₁ ≤ r₂ := Int.ofNat_le.mpr <|
    (Nat.mod_mod_of_dvd q ⟨2, by ring⟩).symm.trans_le (Nat.mod_le (q % (4 * M)) (2 * M))
  have h1 : (2 * (M : ℤ)) * (q / (2 * M) : ℕ) = q - r₁ := eq_sub_of_add_eq (by
    exact_mod_cast Nat.div_add_mod q (2 * M) : (2 * (M : ℤ)) * _ + (q % (2 * M) : ℕ) = q)
  have h2 : (4 * (M : ℤ)) * (q / (4 * M) : ℕ) = q - r₂ := eq_sub_of_add_eq (by
    exact_mod_cast Nat.div_add_mod q (4 * M) : (4 * (M : ℤ)) * _ + (q % (4 * M) : ℕ) = q)
  exact ⟨hZ, hr1_le_r2, Int.ofNat_le.mpr (Nat.mod_le q (2 * M)), by
    simp only [μ_q]
    linear_combination 2 * z * h1 + h2⟩

private theorem threshold_modSwitch_lt_d {n d q M B_in : ℕ} [NeZero d]
    (s_in : Fin n → Bool) (z e_in μ_ms : ℤ)
    (hlo : -(M : ℤ) ≤ z) (hhi : z < (M : ℤ)) (he : |e_in| ≤ (B_in : ℤ))
    (hms : |(μ_ms : ℚ) - (2 * d : ℚ) / q *
        (z * (q / (2 * M) : ℕ) + (q / (4 * M) : ℕ) + e_in : ℤ)| ≤
      (1 + (BitString.weight s_in : ℚ)) / 2)
    (hmargin : d * (4 * M * B_in + q % (4 * M)) +
        M * q * (1 + BitString.weight s_in) < d * q) :
    decide ((μ_ms : ZMod (2 * d)).val < d) = decide (0 ≤ z) := by
  have hM : 0 < M := by omega
  have hd : 0 < d := NeZero.pos d
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at hmargin
  have : NeZero (2 * d) := ⟨by omega⟩
  set μ_q : ℤ := z * (q / (2 * M) : ℕ) + (q / (4 * M) : ℕ) + e_in
  set r₁ : ℤ := ((q % (2 * M) : ℕ) : ℤ)
  set r₂ : ℤ := ((q % (4 * M) : ℕ) : ℤ)
  set E : ℤ := 2 * (M : ℤ) * q * μ_ms - 4 * M * d * μ_q
  obtain ⟨hZ, hr1_le_r2, hr1_le_q, hμ_eq⟩ := threshold_int_setup hq s_in z e_in μ_ms hms
  have hmZ : (d : ℤ) * (4 * M * B_in + r₂) + M * q * (1 + BitString.weight s_in) < d * q := by
    simpa only [r₂, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      Int.ofNat_lt.mpr hmargin
  have hE_abs := abs_le.mp hZ
  have he_abs := abs_le.mp he
  have h2d : ((2 * d : ℕ) : ℤ) = 2 * d := by norm_cast
  have hr1_nn : (0 : ℤ) ≤ r₁ := Int.natCast_nonneg _
  have hr2_nn : (0 : ℤ) ≤ r₂ := Int.natCast_nonneg _
  have hE_eq : 2 * (M : ℤ) * q * μ_ms = E + d * (4 * M * μ_q) := by
    dsimp only [E]
    ring
  have hMq : 0 < 2 * (M : ℤ) * q := by positivity
  have heM : -4 * (M : ℤ) * B_in ≤ 4 * M * e_in ∧ 4 * M * e_in ≤ 4 * M * B_in :=
    ⟨by nlinarith only [he_abs.1, hM], by nlinarith only [he_abs.2, hM]⟩
  have hdm {u v : ℤ} (h : u ≤ v) : (d : ℤ) * u ≤ d * v :=
    mul_le_mul_of_nonneg_left h (Int.natCast_nonneg d)
  by_cases hz : 0 ≤ z
  · have hzqr : 0 ≤ 2 * z * (q - r₁) ∧ 2 * z * (q - r₁) ≤ (2 * (M : ℤ) - 2) * q :=
      ⟨by nlinarith only [hz, hr1_le_q], by nlinarith only [hz, hhi, hr1_nn, hq]⟩
    have hpos : 0 < μ_ms := pos_of_mul_pos_right (by
      linarith [hE_eq, hE_abs.1, hdm (by linarith [hμ_eq, heM.1, hzqr.1] :
        q - r₂ - 4 * (M : ℤ) * B_in ≤ 4 * M * μ_q), hmZ]) hMq.le
    have hlt : μ_ms < d := lt_of_mul_lt_mul_left (by
      have hsub : (d : ℤ) * ((2 * M - 1) * q + 4 * M * B_in) =
          (2 * (M : ℤ) * q) * d - d * q + d * (4 * M * B_in) := by ring
      linarith [hE_eq, hE_abs.2, hdm (by linarith [hμ_eq, heM.2, hzqr.2, hr2_nn] :
        4 * (M : ℤ) * μ_q ≤ (2 * M - 1) * q + 4 * M * B_in), hmZ, hsub,
        mul_nonneg (Int.natCast_nonneg d) hr2_nn]) hMq.le
    have hval : (((μ_ms : ZMod (2 * d)).val : ℕ) : ℤ) = μ_ms := by
      rw [ZMod.val_intCast, h2d, Int.emod_eq_of_lt (by omega) (by omega)]
    simp [hz, show (μ_ms : ZMod (2 * d)).val < d by omega]
  · have hzqr : -2 * (M : ℤ) * (q - r₁) ≤ 2 * z * (q - r₁) ∧
        2 * z * (q - r₁) ≤ -2 * (q - r₁) :=
      ⟨by nlinarith only [hlo, hr1_le_q], by nlinarith only [hz, hr1_le_q]⟩
    have hneg : μ_ms < 0 := lt_of_mul_lt_mul_left (by
      linarith [hE_eq, hE_abs.2, hdm (by linarith [hμ_eq, heM.2, hzqr.2, hr1_le_r2] :
        4 * (M : ℤ) * μ_q ≤ -q + r₂ + 4 * M * B_in), hmZ]) hMq.le
    have hgt : -(d : ℤ) < μ_ms := lt_of_mul_lt_mul_left (by
      have hsub : (d : ℤ) * (-(2 * (M : ℤ) - 1) * q - r₂ - 4 * M * B_in) =
          (2 * (M : ℤ) * q) * (-(d : ℤ)) + d * q - d * (4 * M * B_in + r₂) := by ring
      linarith [hE_eq, hE_abs.1, hdm (by
        linarith [hμ_eq, heM.1, hzqr.1, mul_nonneg (by positivity : (0 : ℤ) ≤ 2 * M) hr1_nn] :
          -(2 * (M : ℤ) - 1) * q - r₂ - 4 * M * B_in ≤ 4 * M * μ_q), hmZ, hsub]) hMq.le
    have hval : (((μ_ms : ZMod (2 * d)).val : ℕ) : ℤ) = μ_ms + 2 * d := by
      rw [ZMod.val_intCast, h2d, ← Int.add_emod_right μ_ms (2 * d),
        Int.emod_eq_of_lt (by omega) (by omega)]
    simp [hz, show ¬ (μ_ms : ZMod (2 * d)).val < d by omega]

/-- **Correctness of `lweThresholdCmp`**: given an LWE encryption of `x_f` at scale
`⌊q / (2 * M)⌋` with integer noise `|e_in| ≤ B_in` and gap `-(M : ℤ) ≤ x_f - thresh < M`, under the
4-endpoint half-bin margin `lweThresholdCmp` outputs a quarter-modulus `±(q / 4)` encryption of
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
    (hmargin : d * (4 * M * B_in + q % (4 * M)) +
        M * q * (1 + BitString.weight s_in) < d * q) :
    ∃ e_out : ℤ,
      (lweThresholdCmp M b_br b_ks bk ksk thresh ct).phase (binarySecret q s_in) =
        (if decide (thresh ≤ x_f) then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) +
          (e_out : ZMod q) ∧
      |e_out| ≤ (pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks : ℕ) := by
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
  exact ⟨e_out, by simpa only [lweThresholdCmp, materializeLWECt_eq, hsign] using hpbs_ph, hpbs_bd⟩

/-! ### 3. Evaluation Preconditions and Oblivious Decision-Tree Evaluation -/

/-- Bundled named-field key, modulus, feature-encryption, and margin preconditions for oblivious
TFHE decision-tree and weighted-forest evaluation under output secret key `S`. -/
structure ValidDecisionTreeEval {numFeat n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (M b_br b_ks b_pf b_out ℓ_out B_S B_br B_ks B_pf B_in : ℕ)
    (s_in : Fin n → Bool) (S : Negacyclic ℤ d)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d)
    (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d)
    (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (cts : Vector (LWECiphertext n q) numFeat)
    (x e_in : Fin numFeat → ℤ) : Prop where
  /-- Modulus `q` is odd (required by `circuitBootstrap` for `2⁻¹ : ZMod q`). -/
  q_odd : Odd q
  /-- Gadget decomposition bound for the bootstrapping key. -/
  q_le_br : q ≤ 2 ^ (ℓ_br * b_br)
  /-- Gadget decomposition bound for the LWE key-switching key. -/
  q_le_ks : q ≤ 2 ^ (ℓ_ks * b_ks)
  /-- Gadget decomposition bound for the private functional key-switching keys. -/
  q_le_pf : q ≤ 2 ^ (ℓ_pf * b_pf)
  /-- Gadget decomposition bound for the output RGSW ciphertext. -/
  q_le_out : q ≤ 2 ^ (ℓ_out * b_out)
  /-- Coefficient `ℓ_∞` bound on the RLWE output secret key `S`. -/
  secret_le : ∀ r : Fin d, |S.coeffs r| ≤ B_S
  /-- Validity of the circuit-bootstrapping key bundle under `s_in` and `castPoly S`. -/
  cbk_valid : IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1
  /-- Coefficient `ℓ_∞` bound on the first bootstrapping-key error polynomials. -/
  e_br0_le : ∀ k j r, |(e_br0 k j).coeffs r| ≤ B_br
  /-- Coefficient `ℓ_∞` bound on the second bootstrapping-key error polynomials. -/
  e_br1_le : ∀ k j r, |(e_br1 k j).coeffs r| ≤ B_br
  /-- Coefficient `ℓ_∞` bound on the first PFKS mask error polynomials. -/
  em0_le : ∀ i j r, |(em0 i j).coeffs r| ≤ B_pf
  /-- Coefficient `ℓ_∞` bound on the first PFKS body error polynomials. -/
  eb0_le : ∀ j r, |(eb0 j).coeffs r| ≤ B_pf
  /-- Coefficient `ℓ_∞` bound on the second PFKS mask error polynomials. -/
  em1_le : ∀ i j r, |(em1 i j).coeffs r| ≤ B_pf
  /-- Coefficient `ℓ_∞` bound on the second PFKS body error polynomials. -/
  eb1_le : ∀ j r, |(eb1 j).coeffs r| ≤ B_pf
  /-- Validity of the LWE key-switching key from `(castPoly S).coeffs` to `binarySecret q s_in`. -/
  ksk_valid : IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk
  /-- Entry `ℓ_∞` bound on the LWE key-switching key errors. -/
  e_ksk_le : ∀ j r, |e_ksk j r| ≤ B_ks
  /-- Input feature ciphertexts encrypt `x f` at half-torus scale `⌊q / (2 * M)⌋`. -/
  cts_phase : ∀ f : Fin numFeat, (cts[f.val]).phase (binarySecret q s_in) =
    ((x f * (q / (2 * M) : ℕ) + e_in f : ℤ) : ZMod q)
  /-- Input feature ciphertext noise bound. -/
  e_in_le : ∀ f : Fin numFeat, |e_in f| ≤ B_in
  /-- Sharp 4-endpoint half-bin margin for `lweThresholdCmp`. -/
  cmp_margin : d * (4 * M * B_in + q % (4 * M)) + M * q * (1 + BitString.weight s_in) < d * q
  /-- Quarter-modulus sign-preservation margin for `circuitBootstrap`. -/
  cb_margin : d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
    q * (1 + BitString.weight s_in) < d * q

/-- Worst-case `ℓ_∞` noise bound for `tfheDecisionTree`: grows strictly linearly in `t.depth`,
independent of node count or tree imbalance. -/
@[expose] def tfheDecisionTreeNoise
    (n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf b_out ℓ_out : ℕ) {numFeat : ℕ}
    (t : ThresholdTree numFeat) : ℕ :=
  t.depth * (2 * ℓ_out * d * (2 ^ b_out - 1) *
    circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf)

/-- **Oblivious RLWE decision-tree evaluation (`tfheDecisionTree`)**: places scaled integer leaf
values at leaves and recursively combines both subtrees at each internal node using
`lweThresholdCmp` (reusing `cbk.bk`), `circuitBootstrap`, and `materializeCiphertext ∘ rgswCMux`. -/
@[expose] def tfheDecisionTree {numFeat n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (M P_out b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (t : ThresholdTree numFeat) (cts : Vector (LWECiphertext n q) numFeat) :
    Ciphertext d q :=
  match t with
  | .leaf val => ⟨0, ((val * (q / P_out : ℕ) : ℤ) : ZMod q) • 1⟩
  | .node query left right =>
    let ct_bit := lweThresholdCmp M b_br b_ks cbk.bk ksk query.thresh (cts[query.feat.val])
    let sel := circuitBootstrap b_br b_pf b_out ℓ_out cbk ct_bit
    let ct_L := tfheDecisionTree M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk left cts
    let ct_R := tfheDecisionTree M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk right cts
    materializeCiphertext (rgswCMux b_out ℓ_out sel ct_L ct_R)

/-- Sample-extracted LWE output of `tfheDecisionTree` under `(castPoly S).coeffs`. -/
@[expose] def tfheDecisionTreeLWE {numFeat n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (M P_out b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (t : ThresholdTree numFeat) (cts : Vector (LWECiphertext n q) numFeat) :
    LWECiphertext d q :=
  sampleExtract (tfheDecisionTree M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk t cts)

/-- **Phase identity and depth-linear noise bound for `tfheDecisionTree`**: under `t.depth ≠ 0 →`
guarded `ValidDecisionTreeEval` and path-wise validity `ValidDecisionTree M t x`,
`tfheDecisionTree` encrypts `t.eval (thresholdPred x) * ⌊q / P_out⌋` with additive integer noise
bounded by `tfheDecisionTreeNoise ... t`. -/
theorem tfheDecisionTree_phase_and_noise_le {numFeat n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (M P_out b_br b_ks b_pf b_out ℓ_out B_S B_br B_ks B_pf B_in : ℕ)
    (s_in : Fin n → Bool) (S : Negacyclic ℤ d)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d)
    (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d)
    (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (t : ThresholdTree numFeat) (cts : Vector (LWECiphertext n q) numFeat)
    (x : Fin numFeat → ℤ) (e_in : Fin numFeat → ℤ)
    (hvalid : ValidDecisionTree M t x)
    (hguard : t.depth ≠ 0 →
      ValidDecisionTreeEval M b_br b_ks b_pf b_out ℓ_out B_S B_br B_ks B_pf B_in
        s_in S cbk ksk e_br0 e_br1 em0 em1 eb0 eb1 e_ksk cts x e_in) :
    ∃ e_tree : Negacyclic ℤ d,
      (tfheDecisionTree M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk t cts).phase (castPoly S) =
        ((t.eval (thresholdPred x) * (q / P_out : ℕ) : ℤ) : ZMod q) • 1 + castPoly e_tree ∧
      ∀ i : Fin d, |e_tree.coeffs i| ≤
        tfheDecisionTreeNoise n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf b_out ℓ_out t := by
  induction t with
  | leaf val =>
    exact ⟨0, by simp [tfheDecisionTree, Ciphertext.phase],
      fun _ => by simp [tfheDecisionTreeNoise]⟩
  | node query left right ihL ihR =>
    have hg := hguard (by simp [Cslib.DecisionTree.depth])
    have : NeZero q := ⟨hg.q_odd.pos.ne'⟩
    obtain ⟨hlo, hhi⟩ := hvalid query (by simp [Cslib.DecisionTree.queries])
    obtain ⟨e_bit, hbit_ph, hbit_bd⟩ := lweThresholdCmp_phase_and_noise_le M b_br b_ks B_br B_ks
      B_in hg.q_le_br hg.q_le_ks (castPoly S) s_in cbk.bk e_br0 e_br1 hg.cbk_valid.1 hg.e_br0_le
      hg.e_br1_le ksk e_ksk hg.ksk_valid hg.e_ksk_le (cts[query.feat.val]) (x query.feat)
      query.thresh (e_in query.feat) (hg.cts_phase query.feat) hlo hhi (hg.e_in_le query.feat)
      hg.cmp_margin
    obtain ⟨e₀, e₁, hrgsw, he₀, he₁⟩ := isRGSW_circuitBootstrap b_br b_pf b_out ℓ_out B_S B_br
      B_pf (pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks) hg.q_odd hg.q_le_br hg.q_le_pf s_in S
      hg.secret_le cbk e_br0 e_br1 em0 em1 eb0 eb1 hg.cbk_valid hg.e_br0_le hg.e_br1_le hg.em0_le
      hg.eb0_le hg.em1_le hg.eb1_le _ (decide (query.thresh ≤ x query.feat)) e_bit hbit_ph hbit_bd
      hg.cb_margin
    set ct_L := tfheDecisionTree M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk left cts
    set ct_R := tfheDecisionTree M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk right cts
    obtain ⟨hcmux_ph, hcmux_bd⟩ := phase_rgswCMux_bool b_out ℓ_out
      (circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf) hg.q_le_out (castPoly S)
      (decide (query.thresh ≤ x query.feat)) _ e₀ e₁ hrgsw he₀ he₁ ct_L ct_R
    set e_ext := rgswExtNoise b_out ℓ_out (ct_R - ct_L) e₀ e₁
    set B_cmux := 2 * ℓ_out * d * (2 ^ b_out - 1) *
      circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf
    have hstep {child : ThresholdTree numFeat} {e_child : Negacyclic ℤ d}
        (hd : child.depth ≤ max left.depth right.depth)
        (hbd : ∀ i, |e_child.coeffs i| ≤ child.depth * B_cmux) (i : Fin d) :
        |(e_child + e_ext).coeffs i| ≤ tfheDecisionTreeNoise n d b_br ℓ_br B_br B_S b_pf ℓ_pf
          B_pf b_out ℓ_out (.node query left right) := by
      have h2' : |e_ext.coeffs i| ≤ (B_cmux : ℤ) := by
        simpa only [B_cmux, Nat.cast_mul, Nat.cast_ofNat] using hcmux_bd i
      have h3 := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hd) (Int.natCast_nonneg B_cmux)
      rw [Negacyclic.coeffs_add, Pi.add_apply, show (tfheDecisionTreeNoise n d b_br ℓ_br B_br
            B_S b_pf ℓ_pf B_pf b_out ℓ_out (.node query left right) : ℤ) =
          (max left.depth right.depth : ℕ) * (B_cmux : ℤ) + B_cmux by
        simp only [tfheDecisionTreeNoise, Cslib.DecisionTree.depth, B_cmux, Nat.cast_add,
          Nat.cast_mul, Nat.cast_one]
        ring]
      linarith [abs_add_le (e_child.coeffs i) (e_ext.coeffs i), hbd i, h2', h3]
    by_cases hcmp : x query.feat < query.thresh
    · have hf : thresholdPred x query = false := decide_eq_false (by omega)
      obtain ⟨e_L, hL_ph, hL_bd⟩ := ihL (fun q' hq' => hvalid q' (by
          simp [Cslib.DecisionTree.queries, hf, hq'])) (fun _ => hg)
      refine ⟨e_L + e_ext, ?_, hstep (le_max_left _ _) hL_bd⟩
      rw [tfheDecisionTree, materializeCiphertext_eq, hcmux_ph,
        show decide (query.thresh ≤ x query.feat) = false from hf]
      simpa only [Bool.false_eq_true, ↓reduceIte, Cslib.DecisionTree.eval, hf, Bool.cond_false,
        map_add, add_assoc] using congrArg (· + castPoly e_ext) hL_ph
    · have ht : thresholdPred x query = true := decide_eq_true (by omega)
      obtain ⟨e_R, hR_ph, hR_bd⟩ := ihR (fun q' hq' => hvalid q' (by
          simp [Cslib.DecisionTree.queries, ht, hq'])) (fun _ => hg)
      refine ⟨e_R + e_ext, ?_, hstep (le_max_right _ _) hR_bd⟩
      rw [tfheDecisionTree, materializeCiphertext_eq, hcmux_ph,
        show decide (query.thresh ≤ x query.feat) = true from ht]
      simpa only [↓reduceIte, Cslib.DecisionTree.eval, ht, Bool.cond_true,
        map_add, add_assoc] using congrArg (· + castPoly e_ext) hR_ph

/-- **End-to-end decoding correctness for `tfheDecisionTreeLWE`**: recovers
`(t.eval (thresholdPred x) : ZMod P_out)` via `ZMod.modulusSwitch P_out` under the signed
noise-and-truncation budget `hbudget`. -/
theorem tfheDecisionTree_decode_correct {numFeat n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (M P_out b_br b_ks b_pf b_out ℓ_out B_S B_br B_ks B_pf B_in B_M : ℕ)
    (s_in : Fin n → Bool) (S : Negacyclic ℤ d)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d)
    (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d)
    (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (t : ThresholdTree numFeat) (cts : Vector (LWECiphertext n q) numFeat)
    (x : Fin numFeat → ℤ) (e_in : Fin numFeat → ℤ)
    (hvalid : ValidDecisionTree M t x) (hB_M : |t.eval (thresholdPred x)| ≤ B_M)
    (hbudget : 2 * (P_out * tfheDecisionTreeNoise n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf
        b_out ℓ_out t + (q % P_out) * B_M) < q)
    (hguard : t.depth ≠ 0 →
      ValidDecisionTreeEval M b_br b_ks b_pf b_out ℓ_out B_S B_br B_ks B_pf B_in
        s_in S cbk ksk e_br0 e_br1 em0 em1 eb0 eb1 e_ksk cts x e_in) :
    ZMod.modulusSwitch P_out
      ((tfheDecisionTreeLWE M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk t cts).phase
        (castPoly S).coeffs) = ((t.eval (thresholdPred x) : ℤ) : ZMod P_out) := by
  obtain ⟨e_tree, hph, hbd⟩ := tfheDecisionTree_phase_and_noise_le M P_out b_br b_ks b_pf
    b_out ℓ_out B_S B_br B_ks B_pf B_in s_in S cbk ksk e_br0 e_br1 em0 em1 eb0 eb1 e_ksk
    t cts x e_in hvalid hguard
  rw [tfheDecisionTreeLWE, phase_sampleExtract, hph, Negacyclic.coeffs_add, Pi.add_apply,
    Negacyclic.coeffs_smul, Pi.smul_apply, Negacyclic.coeffs_one,
    Fin.val_zero, ite_eq_left rfl, smul_eq_mul, mul_one, coeffs_mapPoly, Int.coe_castRingHom,
    ← Int.cast_add, mul_comm (t.eval (thresholdPred x))]
  exact ZMod.modulusSwitch_scale_add_eq hB_M (hbd 0) hbudget

/-! ### 4. Weighted Random Forest / GBDT Ensemble Evaluation -/

/-- Worst-case `ℓ_∞` noise bound for `tfheDecisionForest`: weighted sum of the depth-linear
`tfheDecisionTreeNoise` bounds across all constituent trees. -/
@[expose] def tfheDecisionForestNoise
    (n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf b_out ℓ_out : ℕ) {numFeat numTrees : ℕ}
    (F : DecisionForest numFeat numTrees) : ℕ :=
  ∑ k : Fin numTrees, (F.weights k).natAbs *
    tfheDecisionTreeNoise n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf b_out ℓ_out (F.trees k)

/-- **Oblivious weighted decision-forest evaluation (`tfheDecisionForest`)**: delegates to
`TFHE.lweAffineComb` to compute `F.bias * ⌊q / P_out⌋ + ∑ k, F.weights k * ct_k`, skipping
zero-weight trees and materializing every accumulator update via `materializeLWECt`. -/
@[expose] def tfheDecisionForest {numFeat numTrees n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (M P_out b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (F : DecisionForest numFeat numTrees) (cts : Vector (LWECiphertext n q) numFeat) :
    LWECiphertext d q :=
  lweAffineComb P_out F.weights F.bias
    (fun k => tfheDecisionTreeLWE M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk (F.trees k) cts)

/-- **Phase identity and weighted depth-linear noise bound for `tfheDecisionForest`**: under
`(∃ k, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) →`-guarded `ValidDecisionTreeEval` and
`ValidDecisionForest M F x`, `tfheDecisionForest` encrypts `F.eval x * ⌊q / P_out⌋` under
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
    (hguard : (∃ k : Fin numTrees, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) →
      ValidDecisionTreeEval M b_br b_ks b_pf b_out ℓ_out B_S B_br B_ks B_pf B_in
        s_in S cbk ksk e_br0 e_br1 em0 em1 eb0 eb1 e_ksk cts x e_in) :
    ∃ e_forest : ℤ,
      (tfheDecisionForest M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk F cts).phase
        (castPoly S).coeffs =
        ((F.eval x * (q / P_out : ℕ) : ℤ) : ZMod q) + (e_forest : ZMod q) ∧
      |e_forest| ≤
        tfheDecisionForestNoise n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf b_out ℓ_out F := by
  have htree (k : Fin numTrees) (hw : F.weights k ≠ 0) :=
    tfheDecisionTree_phase_and_noise_le M P_out b_br b_ks b_pf b_out ℓ_out B_S B_br B_ks B_pf B_in
      s_in S cbk ksk e_br0 e_br1 em0 em1 eb0 eb1 e_ksk (F.trees k) cts x e_in
      (hvalid k hw) (fun hd => hguard ⟨k, hw, hd⟩)
  let e_vec (k : Fin numTrees) : ℤ :=
    if hw : F.weights k ≠ 0 then (htree k hw).choose.coeffs 0 else 0
  refine ⟨∑ k : Fin numTrees, F.weights k * e_vec k, ?_, ?_⟩
  · simpa only [tfheDecisionForest, DecisionForest.eval, Int.cast_add] using
      phase_lweAffineComb P_out (castPoly S).coeffs F.weights F.bias
        (fun k => tfheDecisionTreeLWE M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk (F.trees k) cts)
        (fun k => (F.trees k).eval (thresholdPred x)) e_vec fun k hw => by
          have hspec := congrArg (fun p : Negacyclic (ZMod q) d => p.coeffs 0)
            (htree k hw).choose_spec.1
          dsimp only [e_vec]
          rw [dite_eq_left hw, tfheDecisionTreeLWE, phase_sampleExtract, hspec]
          simp [Negacyclic.coeffs_one]
  · rw [tfheDecisionForestNoise, Nat.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    by_cases hw : F.weights k = 0
    · simp [hw]
    · dsimp only [e_vec]
      rw [dite_eq_left hw, abs_mul, Nat.cast_mul, ← Int.natCast_natAbs (F.weights k)]
      exact mul_le_mul_of_nonneg_left ((htree k hw).choose_spec.2 0) (Int.natCast_nonneg _)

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
    (hguard : (∃ k : Fin numTrees, F.weights k ≠ 0 ∧ (F.trees k).depth ≠ 0) →
      ValidDecisionTreeEval M b_br b_ks b_pf b_out ℓ_out B_S B_br B_ks B_pf B_in
        s_in S cbk ksk e_br0 e_br1 em0 em1 eb0 eb1 e_ksk cts x e_in) :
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
  let mkKSK (t : Negacyclic (ZMod dtWitQ) dtWitD) :=
    kskEncrypt 1 sC t (fun _ => a) (fun _ => dtWitE)
  { bk := fun i => rgswEncrypt 1 sC (if dtWitSIn i then 1 else 0)
      (fun _ => a) (fun _ => a) (fun _ => dtWitE) (fun _ => dtWitE)
    pfksMask := { maskKeys := fun i => mkKSK (sC.coeffs i • (-sC)), bodyKey := mkKSK (-sC) }
    pfksBody := { maskKeys := fun i => mkKSK (sC.coeffs i • 1), bodyKey := mkKSK 1 } }

private def dtWitKSK : LWEKeySwitchKey dtWitD 1 dtWitQ dtWitL where
  entries i j :=
    ⟨![1], (1 : ZMod dtWitQ) + (2 ^ j.val : ZMod dtWitQ) *
      (castPoly (q := dtWitQ) dtWitS).coeffs i + 1⟩

private def dtWitEnc (x : Fin 2 → ℤ) : Vector (LWECiphertext 1 dtWitQ) 2 :=
  Vector.ofFn fun f => ⟨![1], 1 + ((x f * (dtWitQ / 8 : ℕ) + 1 : ℤ) : ZMod dtWitQ)⟩

private def dtWitTree1 : ThresholdTree 2 :=
  .node ⟨0, 2⟩ (.leaf 1) (.node ⟨1, 1⟩ (.leaf 2) (.leaf 3))

private def dtWitTree2 : ThresholdTree 2 :=
  .node ⟨1, 1⟩ (.leaf (-2)) (.leaf 4)

private theorem dtWitBundle (x : Fin 2 → ℤ) :
    ValidDecisionTreeEval 4 1 1 1 1 dtWitL 1 1 1 1 1
      dtWitSIn dtWitS dtWitCBK dtWitKSK
      (fun _ _ => dtWitE) (fun _ _ => dtWitE) (fun _ _ => dtWitE) (fun _ _ => dtWitE)
      (fun _ => dtWitE) (fun _ => dtWitE) (fun _ _ => 1) (dtWitEnc x) x (fun _ => 1) := by
  have he : ∀ r : Fin dtWitD, |dtWitE.coeffs r| ≤ (1 : ℕ) := fun r => by simp [dtWitE]
  have hS : ∀ r : Fin dtWitD, |dtWitS.coeffs r| ≤ (1 : ℕ) := fun r => by
    simp only [dtWitS, negacyclicX, coeffs_negacyclicMonomial]
    split_ifs <;> simp
  have hw : BitString.weight dtWitSIn = 1 := by simp [dtWitSIn, BitString.weight_eq_sum_toNat]
  have hcbk : IsCircuitBootKey 1 1 dtWitSIn (castPoly dtWitS) dtWitCBK
      (fun _ _ => dtWitE) (fun _ _ => dtWitE) (fun _ _ => dtWitE) (fun _ _ => dtWitE)
      (fun _ => dtWitE) (fun _ => dtWitE) :=
    ⟨fun i => isRGSW_rgswEncrypt 1 (castPoly dtWitS) (if dtWitSIn i then 1 else 0)
        (fun _ => 1) (fun _ => 1) _ _,
     ⟨fun _ => isKSK_kskEncrypt 1 _ _ _ _, isKSK_kskEncrypt 1 _ _ _ _⟩,
     ⟨fun _ => isKSK_kskEncrypt 1 _ _ _ _, isKSK_kskEncrypt 1 _ _ _ _⟩⟩
  have hksk : IsLWEKeySwitchKey 1 (binarySecret dtWitQ dtWitSIn) (castPoly dtWitS).coeffs dtWitKSK
      (fun _ _ => 1) := fun i j => by
    simp [dtWitKSK, LWECiphertext.phase, binarySecret, dtWitSIn, dotProduct]
    ring
  have hcts : ∀ f : Fin 2, ((dtWitEnc x)[f.val]).phase (binarySecret dtWitQ dtWitSIn) =
      ((x f * (dtWitQ / (2 * 4) : ℕ) + 1 : ℤ) : ZMod dtWitQ) := fun f => by
    simp [dtWitEnc, LWECiphertext.phase, binarySecret, dtWitSIn, dotProduct]
  exact ⟨⟨2 ^ 27, by norm_num [dtWitQ]⟩, by norm_num [dtWitQ, dtWitL],
    by norm_num [dtWitQ, dtWitL], by norm_num [dtWitQ, dtWitL], by norm_num [dtWitQ, dtWitL],
    hS, hcbk, fun _ _ => he, fun _ _ => he, fun _ _ => he, fun _ => he, fun _ _ => he,
    fun _ => he, hksk, fun _ _ => by norm_num, hcts, fun _ => by norm_num,
    by rw [hw]
       norm_num [dtWitQ, dtWitD],
    by rw [hw]
       norm_num [dtWitQ, dtWitD, pbsNoiseBound]⟩

-- Witness 1a: Closed unbalanced depth-2 tree over 2 features at `q = 2^28 + 1`, `d = 16`, `n = 1`,
-- `s_in = ![true]`, `S = negacyclicX`, nonzero masks `1`, and nonzero fresh/BK/KS/PFKS errors `1`,
-- decoding all three distinct leaves (`1`, `2`, `3` in `ZMod 8`) including an out-of-range
-- unselected branch (`![1, 100]`).
private example :
    dtWitTree1.depth = 2 ∧
    (1 : ZMod 8) ≠ 2 ∧ (2 : ZMod 8) ≠ 3 ∧ (1 : ZMod 8) ≠ 3 ∧
    ZMod.modulusSwitch 8
      ((tfheDecisionTreeLWE 4 8 1 1 1 1 dtWitL dtWitCBK dtWitKSK dtWitTree1
        (dtWitEnc ![1, 100])).phase (castPoly dtWitS).coeffs) = (1 : ZMod 8) ∧
    ZMod.modulusSwitch 8
      ((tfheDecisionTreeLWE 4 8 1 1 1 1 dtWitL dtWitCBK dtWitKSK dtWitTree1
        (dtWitEnc ![2, 0])).phase (castPoly dtWitS).coeffs) = (2 : ZMod 8) ∧
    ZMod.modulusSwitch 8
      ((tfheDecisionTreeLWE 4 8 1 1 1 1 dtWitL dtWitCBK dtWitKSK dtWitTree1
        (dtWitEnc ![3, 2])).phase (castPoly dtWitS).coeffs) = (3 : ZMod 8) := by
  have hdec (x : Fin 2 → ℤ) (hv : ValidDecisionTree 4 dtWitTree1 x)
      (hb : |dtWitTree1.eval (thresholdPred x)| ≤ 3) :=
    tfheDecisionTree_decode_correct 4 8 1 1 1 1 dtWitL 1 1 1 1 1 3 dtWitSIn dtWitS dtWitCBK
      dtWitKSK (fun _ _ => dtWitE) (fun _ _ => dtWitE) (fun _ _ => dtWitE) (fun _ _ => dtWitE)
      (fun _ => dtWitE) (fun _ => dtWitE) (fun _ _ => 1) dtWitTree1 (dtWitEnc x) x (fun _ => 1)
      hv hb (by norm_num [tfheDecisionTreeNoise, circuitBootNoiseBound, dtWitTree1,
        Cslib.DecisionTree.depth, dtWitQ, dtWitD, dtWitL]) (fun _ => dtWitBundle x)
  have h1 := hdec ![1, 100] (by simp [ValidDecisionTree, dtWitTree1, Cslib.DecisionTree.queries,
      thresholdPred]) (by simp [dtWitTree1, Cslib.DecisionTree.eval, thresholdPred])
  have h2 := hdec ![2, 0] (by simp [ValidDecisionTree, dtWitTree1, Cslib.DecisionTree.queries,
      thresholdPred]) (by simp [dtWitTree1, Cslib.DecisionTree.eval, thresholdPred])
  have h3 := hdec ![3, 2] (by simp [ValidDecisionTree, dtWitTree1, Cslib.DecisionTree.queries,
      thresholdPred]) (by simp [dtWitTree1, Cslib.DecisionTree.eval, thresholdPred])
  refine ⟨rfl, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · simpa [dtWitTree1, Cslib.DecisionTree.eval, thresholdPred] using h1
  · simpa [dtWitTree1, Cslib.DecisionTree.eval, thresholdPred] using h2
  · simpa [dtWitTree1, Cslib.DecisionTree.eval, thresholdPred] using h3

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
    simp [F, DecisionForest.eval, dtWitTree1, dtWitTree2, Cslib.DecisionTree.eval, thresholdPred,
      Fin.sum_univ_two]
  have hev2 : F.eval ![1, 0] = 5 := by
    simp [F, DecisionForest.eval, dtWitTree1, dtWitTree2, Cslib.DecisionTree.eval, thresholdPred,
      Fin.sum_univ_two]
  have hdec (x : Fin 2 → ℤ) (hv : ValidDecisionForest 4 F x) (hb : |F.eval x| ≤ 6) :=
    tfheDecisionForest_decode_correct 4 16 1 1 1 1 dtWitL 1 1 1 1 1 6 dtWitSIn dtWitS dtWitCBK
      dtWitKSK (fun _ _ => dtWitE) (fun _ _ => dtWitE) (fun _ _ => dtWitE) (fun _ _ => dtWitE)
      (fun _ => dtWitE) (fun _ => dtWitE) (fun _ _ => 1) F (dtWitEnc x) x (fun _ => 1) hv hb
      (by norm_num [tfheDecisionForestNoise, tfheDecisionTreeNoise, circuitBootNoiseBound, F,
        dtWitTree1, dtWitTree2, Cslib.DecisionTree.depth, Fin.sum_univ_two, dtWitQ, dtWitD, dtWitL])
      (fun _ => dtWitBundle x)
  have h1 := hdec ![1, 2] (fun k _ => by fin_cases k <;>
    simp [F, ValidDecisionTree, dtWitTree1, dtWitTree2, Cslib.DecisionTree.queries, thresholdPred])
    (by
      rw [hev1]
      norm_num)
  have h2 := hdec ![1, 0] (fun k _ => by fin_cases k <;>
    simp [F, ValidDecisionTree, dtWitTree1, dtWitTree2, Cslib.DecisionTree.queries, thresholdPred])
    (by
      rw [hev2]
      norm_num)
  exact ⟨hev1, hev2, by simpa [hev1] using h1, by simpa [hev2] using h2⟩

-- Witness 2: Closed zero-binder degenerate witness at `q = 0`, `numFeat = 0`, `depth = 0` leaf
-- tree, and empty `numTrees = 0` forest returning the scaled bias term (`0` at `q = 0`) with zero
-- noise.
private example :
    let cbk : CircuitBootKey 0 1 0 0 0 :=
      { bk := Fin.elim0
        pfksMask := { maskKeys := fun _ => ⟨Fin.elim0⟩, bodyKey := ⟨Fin.elim0⟩ }
        pfksBody := { maskKeys := fun _ => ⟨Fin.elim0⟩, bodyKey := ⟨Fin.elim0⟩ } }
    let ksk : LWEKeySwitchKey 1 0 0 0 := ⟨fun _ => Fin.elim0⟩
    let t : ThresholdTree 0 := .leaf 7
    let F : DecisionForest 0 0 := ⟨Fin.elim0, Fin.elim0, 5⟩
    let cts : Vector (LWECiphertext 0 0) 0 := Vector.emptyWithCapacity 0
    (∃ e : Negacyclic ℤ 1,
      (tfheDecisionTree 0 0 0 0 0 0 0 cbk ksk t cts).phase (castPoly 0) =
        ((t.eval (thresholdPred Fin.elim0) * (0 / 0 : ℕ) : ℤ) : ZMod 0) • 1 + castPoly e ∧
      ∀ i : Fin 1, |e.coeffs i| ≤ 0) ∧
    (∃ e : ℤ,
      (tfheDecisionForest 0 0 0 0 0 0 0 cbk ksk F cts).phase (castPoly 0).coeffs =
        ((F.eval Fin.elim0 * (0 / 0 : ℕ) : ℤ) : ZMod 0) + (e : ZMod 0) ∧ |e| ≤ 0) := by
  intro cbk ksk t F cts
  exact ⟨tfheDecisionTree_phase_and_noise_le 0 0 0 0 0 0 0 0 0 0 0 0 Fin.elim0 0 cbk ksk
      Fin.elim0 Fin.elim0 (fun _ => Fin.elim0) (fun _ => Fin.elim0) Fin.elim0 Fin.elim0
      (fun _ => Fin.elim0) t cts Fin.elim0 Fin.elim0 (fun _ h => nomatch h)
      (fun h => (h rfl).elim),
    tfheDecisionForest_phase_and_noise_le 0 0 0 0 0 0 0 0 0 0 0 0 Fin.elim0 0 cbk ksk
      Fin.elim0 Fin.elim0 (fun _ => Fin.elim0) (fun _ => Fin.elim0) Fin.elim0 Fin.elim0
      (fun _ => Fin.elim0) F cts Fin.elim0 Fin.elim0 (fun k => k.elim0) (fun ⟨k, _⟩ => k.elim0)⟩

end Cslib.Crypto.RLWE.TFHE
