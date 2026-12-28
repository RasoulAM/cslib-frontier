/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrapNoise
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.TreePBS
public import CslibFrontier.Crypto.Game

import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decryption-Failure and Sub-Gaussian Tail Analysis for TFHE `Tree-PBS`

Companion to `CslibFrontier/Crypto/Computational/RLWE/TFHE/TreePBS.lean` and
`CslibFrontier/Crypto/Computational/RLWE/TFHE/CircuitBootstrapNoise.lean`, defining key-sampling
laws, probabilistic decryption-failure games, union bounds, independent sub-Gaussian key-tail
specializations, and exact `= 1` failure-separation theorems for TFHE tree-based large-precision
programmable bootstrapping (`treeSelectLWE` and `treePBS`, background:
[GuimaraesBorinAranha2021], [ChillottiGamaGeorgievaIzabachene2016],
[ChillottiGamaGeorgievaIzabachene2017], [GentrySahaiWaters2013], [Hoeffding1963],
[Vershynin2018]):

1. **Key-sampling laws (`treePFKSLaw`, `treePBSEvalKeyLaw`)**: composes `bkLaw`, `lweKskLaw`, and
   `B` independent `pfksKeyLaw` draws targeting `treeBlockPoly B d q j` via `PMF.piFin`, together
   with guarded outer-measure union bounds (`toOuterMeasure_treePFKSLaw_bind_le`,
   `toOuterMeasure_treePBSEvalKeyLaw_bind_le`) reusing `toOuterMeasure_rgswVec_bind_le`,
   `toOuterMeasure_pfksKeyLaw_bind_le`, and `toOuterMeasure_lweKskLaw_bind_le`.
2. **Encrypted selection failure game (`treeSelectFailureGame`)**: samples `(s_in, S)`, fresh
   uniform-mask encryptions of `B` input values `vals` and selector `μ_q`, and evaluation keys from
   `treePBSEvalKeyLaw`, runs `treeSelectLWE`, and checks `ZMod.modulusSwitch p` against `outMsg`.
   Proves `succProbability_treeSelectFailureGame_le` (preserving the disjoint-block `1 * B_in`
   noise bound from `treeSelectNoiseBound` and constraining only the selected coordinate
   `inErrLaws idx`), its sub-Gaussian specialization
   `succProbability_treeSelectFailureGame_le_of_subgaussian`, and shifted-selector exact `= 1`
   failure `succProbability_treeSelectFailureGame_eq_one` (constraining only `inErrLaws idx'`).
3. **End-to-end `Tree-PBS` failure game (`treePBSFailureGame`)**: samples `(s_in, S)`, `k` fresh
   uniform-mask digit ciphertexts encrypting `μ_q i + e_dig i`, and evaluation keys from
   `treePBSEvalKeyLaw`, runs `treePBS`, and checks `ZMod.modulusSwitch p` against `outMsg`. Proves
   `succProbability_treePBSFailureGame_le`, its independent sub-Gaussian key-tail specialization
   `succProbability_treePBSFailureGame_le_of_subgaussian`, shifted-digit exact `= 1` failure
   `succProbability_treePBSFailureGame_eq_one`, and rounding-boundary exact `= 1` failure
   `succProbability_treePBSFailureGame_halfStep_eq_one` (using `ZMod.modulusSwitch_halfStep_eq_one`
   and `ZMod.modulusSwitch_halfStep_ne_zero`).

## Scope

* All upper bounds lift the deterministic worst-case `ℓ_∞` guarantees of `treeSelectLWE_correct`,
  `treePBS_correct`, and `treePBS_decode_correct` under independent sampling of masks, digit
  errors, and key errors conditional on `(s_in, S)`. No variance-based blind-rotation or PFKS
  noise bound is proved here.
* **Arbitrary positive modulus and divisor radix**: unlike `wopPBS` and
  `CslibFrontier/Crypto/Computational/RLWE/TFHE/LargePrecisionNoise.lean`, every theorem here
  works for arbitrary `q > 0` (including even / power-of-two moduli, with no `Odd q` requirement)
  and every radix `B` satisfying `B ∣ d` (ruling out over-radix collapse and positive-half dead
  zones). The main `_le`, `_le_of_subgaussian`,
  `_eq_one`, and `_halfStep_eq_one` theorems drop `[NeZero q]` by deriving it from `hbudget` (or
  `hp` and `hB_lt`, without requiring `0 < E`), and guard `s_in`, `bk`, `ksk`, and `pfks`
  hypotheses and tail charges on `W < n`, `k ≠ 0`, `n ≠ 0`, `n ≠ 0 ∨ 2 ≤ k`, and `2 ≤ k`.
* **No short-circuiting**: neither `treeSelectFailureGame` nor `treePBSFailureGame`
  short-circuits to `PMF.pure false` on degenerate regimes (`k = 0`, `k = 1`, `n = 0`). The
  underlying `treeSelectLWE` and `treePBS` algorithms execute directly.
* **Total-division convention**: the sub-Gaussian specializations impose no positivity hypothesis
  on `(σ_bk, σ_ks, σ_pf : ℝ≥0)`. At `σ = 0`, Lean's division gives `-t ^ 2 / 0 = 0`, yielding the
  trivial per-coordinate tail `2 * exp 0 = 2`.
* Contrast with sibling modules:
  - `CslibFrontier/Crypto/Computational/RLWE/TFHE/TreePBS.lean` contains the computable
    algorithms and deterministic algebraic correctness proofs.
  - `CslibFrontier/Crypto/Computational/RLWE/TFHE/CircuitBootstrapNoise.lean` treats
    `LWE → RGSW` circuit bootstrapping and encrypted-selector `cmuxTree` games under `Odd q`.
  - `CslibFrontier/Crypto/Computational/RLWE/TFHE/VerticalPackingNoise.lean` and
    `CslibFrontier/Crypto/Computational/RLWE/TFHE/LargePrecisionNoise.lean` treat `circuitBootstrap`
    + `cmuxTree` / `verticalPack` games under `Odd q`.
* Computational hardness assumptions, circular security, and runtime certificates are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.TreePBSEvalKey`: named evaluation-key bundle grouping `bk`, `ksk`, and
  `pfks`.
* `Cslib.Crypto.RLWE.TFHE.treePFKSLaw`: independent product law of `B` `PrivFuncKSKey`s targeting
  `treeBlockPoly B d q j` via `pfksKeyLaw`.
* `Cslib.Crypto.RLWE.TFHE.treePBSEvalKeyLaw`: joint sampling law of `TreePBSEvalKey` composing
  `bkLaw`, `treePFKSLaw`, and `lweKskLaw`.
* `Cslib.Crypto.RLWE.TFHE.treeSelectFailureGame`: probabilistic decoding-failure game for
  `treeSelectLWE` with noisy input and selector LWE ciphertexts.
* `Cslib.Crypto.RLWE.TFHE.treePBSFailureGame`: probabilistic decoding-failure game for `treePBS`
  over arbitrary lookup tables `table : (Fin k → Fin B) → ZMod q`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.toOuterMeasure_treePFKSLaw_bind_le`: `B`-tail union bound for
  continuations sampling `pfks` from `treePFKSLaw`.
* `Cslib.Crypto.RLWE.TFHE.toOuterMeasure_treePBSEvalKeyLaw_bind_le`: guarded three-family union
  bound for continuations sampling `(bk, ksk, pfks)` from `treePBSEvalKeyLaw`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_treeSelectFailureGame_le`: union bound for
  `treeSelectFailureGame` constraining only `inErrLaws idx`, with `W < n`-guarded `s_in` tail and
  `n ≠ 0`-guarded bootstrapping-key tail.
* `Cslib.Crypto.RLWE.TFHE.succProbability_treeSelectFailureGame_le_of_subgaussian`: independent
  sub-Gaussian key-tail specialization of `succProbability_treeSelectFailureGame_le`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_treeSelectFailureGame_eq_one`: exact `= 1` failure when a
  shifted selector selects an alternate entry `idx'` decoding to `outMsg' ≠ outMsg` (constraining
  only `inErrLaws idx'`).
* `Cslib.Crypto.RLWE.TFHE.succProbability_treePBSFailureGame_le`: union bound for
  `treePBSFailureGame` guarded on `k ≠ 0`, `W < n`, `n ≠ 0`, `n ≠ 0 ∨ 2 ≤ k`, and `2 ≤ k`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_treePBSFailureGame_le_of_subgaussian`: independent
  sub-Gaussian key-tail specialization of `succProbability_treePBSFailureGame_le`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_treePBSFailureGame_eq_one`: exact `= 1` failure when
  shifted digit errors select an alternate entry `idx'` decoding to `outMsg' ≠ outMsg`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_treePBSFailureGame_halfStep_eq_one`: exact `= 1`
  failure at `q = 2 * p * E` (`1 < p`) when `table idx = E + treePBSNoiseBound ... k` and
  `treePBSNoiseBound ... k < E`.

## References

Background references only.

* [Ilaria Chillotti, Nicolas Gama, Mariya Georgieva, and Malika Izabachène, *Faster Fully
  Homomorphic Encryption: Bootstrapping in Less Than 0.1 Seconds*, Advances in Cryptology –
  ASIACRYPT 2016, LNCS 10031, pp. 3–33, Springer, 2016][ChillottiGamaGeorgievaIzabachene2016].
* [Ilaria Chillotti, Nicolas Gama, Mariya Georgieva, and Malika Izabachène, *Faster Packed
  Homomorphic Operations and Efficient Circuit Bootstrapping for TFHE*, Advances in Cryptology –
  ASIACRYPT 2017, LNCS 10624, pp. 377–408, Springer, 2017][ChillottiGamaGeorgievaIzabachene2017].
* [Craig Gentry, Amit Sahai, and Brent Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*, Advances in Cryptology – CRYPTO
  2013, LNCS 8042, pp. 75–92, Springer, 2013][GentrySahaiWaters2013].
* [Antonio Guimarães, Edson Borin, and Diego F. Aranha, *Revisiting the functional bootstrap in
  TFHE*, IACR Transactions on Cryptographic Hardware and Embedded Systems 2021(2), pp. 229–253,
  2021][GuimaraesBorinAranha2021].
* [Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of
  the American Statistical Association 58(301), pp. 13–30, 1963][Hoeffding1963].
* [Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge Series in Statistical and Probabilistic Mathematics 47, Cambridge University
  Press, 2018][Vershynin2018].
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open ProbabilityTheory
open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability
open scoped NNReal ENNReal

/-! ### 1. Shared Helpers and `Tree-PBS` Key-Sampling Laws -/

private theorem toOuterMeasure_piFin_not_forall_le {α : Type} {m : ℕ}
    (laws : Fin m → PMF α) (good : Fin m → α → Prop) (δ : Fin m → ℝ≥0)
    (h : ∀ j : Fin m, (laws j).toOuterMeasure {x | ¬ good j x} ≤ δ j) :
    (PMF.piFin laws).toOuterMeasure {x | ¬ ∀ j, good j (x j)} ≤
      ((∑ j : Fin m, δ j : ℝ≥0) : ℝ≥0∞) := by
  have heq : {x : Fin m → α | ¬ ∀ j, good j (x j)} = {x | ∃ j, ¬ good j (x j)} := by
    ext x
    simp
  rw [heq]
  exact (PMF.toOuterMeasure_piFin_exists_le laws fun j => {x | ¬ good j x}).trans <| by
    push_cast
    exact Finset.sum_le_sum fun j _ => h j

private theorem unpack_bk_witness {n d q ℓ_br : ℕ} {act : Prop}
    {b_g B_rgsw : ℕ} {S : Negacyclic (ZMod q) d} {s_in : Fin n → Bool}
    {bk : Fin n → RGSWCiphertext d q ℓ_br}
    (himp : n ≠ 0 → act)
    (hbk : act → ∃ e₀ e₁ : Fin n → Fin ℓ_br → Negacyclic ℤ d,
      IsBootstrappingKey b_g S s_in bk e₀ e₁ ∧
      (∀ i j r, |(e₀ i j).coeffs r| ≤ B_rgsw) ∧
      (∀ i j r, |(e₁ i j).coeffs r| ≤ B_rgsw)) :
    ∃ e₀ e₁ : Fin n → Fin ℓ_br → Negacyclic ℤ d,
      IsBootstrappingKey b_g S s_in bk e₀ e₁ ∧
      (∀ i j r, |(e₀ i j).coeffs r| ≤ B_rgsw) ∧
      (∀ i j r, |(e₁ i j).coeffs r| ≤ B_rgsw) := by
  by_cases hn : n ≠ 0
  · exact hbk (himp hn)
  · have hn0 : n = 0 := not_not.mp hn
    subst hn0
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩

private theorem sum_toNNReal_pfks_tail (n d ℓ_pf B B_pfks : ℕ) (σ_pf : ℝ≥0) :
    ∑ _j : Fin B, Real.toNNReal (((n + 1) * ℓ_pf * d : ℝ) *
        (2 * Real.exp (-((B_pfks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pf : ℝ) ^ 2)))) =
      Real.toNNReal ((B * ((n + 1) * ℓ_pf * d) : ℝ) *
        (2 * Real.exp (-((B_pfks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pf : ℝ) ^ 2)))) := by
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Real.toNNReal_natCast,
    ← Real.toNNReal_mul (Nat.cast_nonneg B)]
  congr 1
  ring

/-- Evaluation-key bundle for `treeSelectLWE` and `treePBS`, grouping the RGSW bootstrapping key
`bk`, the LWE key-switching key `ksk`, and the `B ∣ d`-validated private functional key-switching
bundle `pfks : TreePFKSKey n d q ℓ_pf B`. -/
structure TreePBSEvalKey (n d q ℓ_br ℓ_ks ℓ_pf B : ℕ) where
  /-- RGSW bootstrapping key encrypting `s_in` under `S`. -/
  bk : Fin n → RGSWCiphertext d q ℓ_br
  /-- LWE key-switching key mapping `S.coeffs` back to `s_in`. -/
  ksk : LWEKeySwitchKey d n q ℓ_ks
  /-- `B ∣ d`-validated private functional key-switching keys targeting
  `treeBlockPoly B d q dvd j`. -/
  pfks : TreePFKSKey n d q ℓ_pf B

/-- Independent sampling distribution of a `TreePFKSKey` targeting the disjoint block indicator
polynomials `treeBlockPoly B d q hBd j`, reusing `pfksKeyLaw`. -/
@[expose] noncomputable def treePFKSLaw {n d q ℓ_pf B : ℕ} [NeZero q] (hBd : B ∣ d) (b_pf : ℕ)
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → ZMod q)
    (pfksErrLaws : Fin B →
      PMF ((Fin n → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d))) :
    PMF (TreePFKSKey n d q ℓ_pf B) :=
  (PMF.piFin fun j => pfksKeyLaw b_pf S s_in (treeBlockPoly B d q hBd j) (pfksErrLaws j)).map
    (TreePFKSKey.mk hBd)

/-- Joint sampling distribution of `TreePBSEvalKey` for `treeSelectLWE` and `treePBS`, drawing
`bk` via `bkLaw`, `pfks` via `treePFKSLaw hBd`, and `ksk` via `lweKskLaw` independently conditional
on `(s_in, S)`. -/
@[expose] noncomputable def treePBSEvalKeyLaw {n d q ℓ_br ℓ_ks ℓ_pf B : ℕ} [NeZero q]
    (hBd : B ∣ d) (b_g b_ks b_pf : ℕ) (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (pfksErrLaws : Fin B →
      PMF ((Fin n → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d))) :
    PMF (TreePBSEvalKey n d q ℓ_br ℓ_ks ℓ_pf B) := do
  let bk ← bkLaw b_g S s_in bkErrLaw
  let pfks ← treePFKSLaw hBd b_pf S (binarySecret q s_in) pfksErrLaws
  let ksk ← lweKskLaw b_ks (binarySecret q s_in) S.coeffs kskErrLaw
  pure ⟨bk, ksk, pfks⟩

/-- `B`-tail union bound for continuations sampling `pfks` from `treePFKSLaw hBd`. -/
theorem toOuterMeasure_treePFKSLaw_bind_le {n d q ℓ_pf B : ℕ} [NeZero q] (hBd : B ∣ d)
    (b_pf B_pfks : ℕ) (S : Negacyclic (ZMod q) d) (s_in : Fin n → ZMod q)
    (pfksErrLaws : Fin B →
      PMF ((Fin n → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (δ_pf : Fin B → ℝ≥0) (δ_rest : ℝ≥0) (ev : Set Bool)
    (cont : TreePFKSKey n d q ℓ_pf B → PMF Bool)
    (hpf : ∀ j : Fin B, (pfksErrLaws j).toOuterMeasure
      {err | ¬ ((∀ i r c, |(err.1 i r).coeffs c| ≤ B_pfks) ∧
        ∀ r c, |(err.2 r).coeffs c| ≤ B_pfks)} ≤ δ_pf j)
    (hgood : ∀ pfks,
      (∃ (e_m : Fin B → Fin n → Fin ℓ_pf → Negacyclic ℤ d)
        (e_b : Fin B → Fin ℓ_pf → Negacyclic ℤ d),
        (∀ j : Fin B,
          IsPrivFuncKSK b_pf S s_in (treeBlockPoly B d q pfks.dvd j) (pfks.keys j)
            (e_m j) (e_b j)) ∧
        (∀ j i r c, |(e_m j i r).coeffs c| ≤ B_pfks) ∧
        (∀ j r c, |(e_b j r).coeffs c| ≤ B_pfks)) →
      (cont pfks).toOuterMeasure ev ≤ δ_rest) :
    ((treePFKSLaw hBd b_pf S s_in pfksErrLaws).bind cont).toOuterMeasure ev ≤
      ↑((∑ j : Fin B, δ_pf j) + δ_rest) := by
  classical
  let good (j : Fin B) (k : PrivFuncKSKey n d q ℓ_pf) : Prop :=
    ∃ e_m e_b, IsPrivFuncKSK b_pf S s_in (treeBlockPoly B d q hBd j) k e_m e_b ∧
      (∀ i r c, |(e_m i r).coeffs c| ≤ B_pfks) ∧ ∀ r c, |(e_b r).coeffs c| ≤ B_pfks
  have hbad_j (j : Fin B) :
      (pfksKeyLaw b_pf S s_in (treeBlockPoly B d q hBd j) (pfksErrLaws j)).toOuterMeasure
        {k | ¬ good j k} ≤ δ_pf j := by
    have hmap :
        (pfksKeyLaw b_pf S s_in (treeBlockPoly B d q hBd j) (pfksErrLaws j)).toOuterMeasure
          {k | ¬ good j k} =
        ((pfksKeyLaw b_pf S s_in (treeBlockPoly B d q hBd j) (pfksErrLaws j)).bind fun k =>
          PMF.pure (decide (¬ good j k))).toOuterMeasure {true} := by
      have h1 :
          (pfksKeyLaw b_pf S s_in (treeBlockPoly B d q hBd j) (pfksErrLaws j)).toOuterMeasure
            {k | ¬ good j k} =
          ((pfksKeyLaw b_pf S s_in (treeBlockPoly B d q hBd j) (pfksErrLaws j)).map fun k =>
            decide (¬ good j k)).toOuterMeasure {true} := by
        rw [PMF.toOuterMeasure_map_apply]
        congr 1
        ext k
        simp
      rw [h1, _root_.PMF.map]
      rfl
    rw [hmap]
    simpa only [add_zero] using
      toOuterMeasure_pfksKeyLaw_bind_le b_pf B_pfks S s_in (treeBlockPoly B d q hBd j)
        (pfksErrLaws j) (δ_pf j) 0 {true} (fun k => PMF.pure (decide (¬ good j k))) (hpf j)
        fun k hk => by
          have hg : good j k := hk
          simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq,
            hg, not_true_eq_false, ↓reduceIte]
          exact zero_le
  have htail := toOuterMeasure_piFin_not_forall_le
    (fun j => pfksKeyLaw b_pf S s_in (treeBlockPoly B d q hBd j) (pfksErrLaws j)) good δ_pf hbad_j
  unfold treePFKSLaw
  rw [PMF.bind_map]
  refine ThresholdFHE.toOuterMeasure_bind_tail_le _ (fun keys => cont ⟨hBd, keys⟩)
    (fun keys => ∀ j, good j (keys j)) ev htail fun keys hok => ?_
  choose e_m e_b hksk hem heb using hok
  exact hgood ⟨hBd, keys⟩ ⟨e_m, e_b, hksk, hem, heb⟩

/-- Guarded three-family union bound for continuations sampling `(bk, ksk, pfks)` from
`treePBSEvalKeyLaw hBd`, dropping the `bk`, `pfks`, or `ksk` tail charge whenever its corresponding
guard (`actBk`, `actPf`, `actKs`) is false. -/
theorem toOuterMeasure_treePBSEvalKeyLaw_bind_le {n d q ℓ_br ℓ_ks ℓ_pf B : ℕ} [NeZero q]
    (hBd : B ∣ d) (b_g b_ks b_pf B_rgsw B_lweks B_pfks : ℕ)
    (actBk actKs actPf : Prop) [Decidable actBk] [Decidable actKs] [Decidable actPf]
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (pfksErrLaws : Fin B →
      PMF ((Fin n → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (δ_bk δ_ks : ℝ≥0) (δ_pf : Fin B → ℝ≥0) (ev : Set Bool)
    (cont : (Fin n → RGSWCiphertext d q ℓ_br) → LWEKeySwitchKey d n q ℓ_ks →
      TreePFKSKey n d q ℓ_pf B → PMF Bool)
    (hbk : actBk → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_rgsw ∧ |(err.2 i j).coeffs r| ≤ B_rgsw} ≤ δ_bk)
    (hks : actKs → kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ks)
    (hpf : actPf → ∀ j : Fin B, (pfksErrLaws j).toOuterMeasure
      {err | ¬ ((∀ i r c, |(err.1 i r).coeffs c| ≤ B_pfks) ∧
        ∀ r c, |(err.2 r).coeffs c| ≤ B_pfks)} ≤ δ_pf j)
    (hgood : ∀ bk ksk pfks,
      (actBk → ∃ e₀ e₁ : Fin n → Fin ℓ_br → Negacyclic ℤ d,
        IsBootstrappingKey b_g S s_in bk e₀ e₁ ∧
        (∀ i j r, |(e₀ i j).coeffs r| ≤ B_rgsw) ∧
        (∀ i j r, |(e₁ i j).coeffs r| ≤ B_rgsw)) →
      (actKs → ∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
        IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk ∧
        ∀ j r, |e_ksk j r| ≤ B_lweks) →
      (actPf → ∃ (e_m : Fin B → Fin n → Fin ℓ_pf → Negacyclic ℤ d)
        (e_b : Fin B → Fin ℓ_pf → Negacyclic ℤ d),
        (∀ j : Fin B,
          IsPrivFuncKSK b_pf S (binarySecret q s_in) (treeBlockPoly B d q pfks.dvd j)
            (pfks.keys j) (e_m j) (e_b j)) ∧
        (∀ j i r c, |(e_m j i r).coeffs c| ≤ B_pfks) ∧
        (∀ j r c, |(e_b j r).coeffs c| ≤ B_pfks)) →
      (cont bk ksk pfks).toOuterMeasure ev ≤ 0) :
    ((treePBSEvalKeyLaw hBd b_g b_ks b_pf S s_in bkErrLaw kskErrLaw pfksErrLaws).bind
      fun ek => cont ek.bk ek.ksk ek.pfks).toOuterMeasure ev ≤
      ↑((if actBk then δ_bk else 0) + (if actKs then δ_ks else 0) +
        (if actPf then ∑ j : Fin B, δ_pf j else 0)) := by
  have step_ks bk pfks
      (hbk' : actBk → ∃ e₀ e₁ : Fin n → Fin ℓ_br → Negacyclic ℤ d,
        IsBootstrappingKey b_g S s_in bk e₀ e₁ ∧
        (∀ i j r, |(e₀ i j).coeffs r| ≤ B_rgsw) ∧ ∀ i j r, |(e₁ i j).coeffs r| ≤ B_rgsw)
      (hpf' : actPf → ∃ (e_m : Fin B → Fin n → Fin ℓ_pf → Negacyclic ℤ d)
        (e_b : Fin B → Fin ℓ_pf → Negacyclic ℤ d),
        (∀ j, IsPrivFuncKSK b_pf S (binarySecret q s_in) (treeBlockPoly B d q pfks.dvd j)
          (pfks.keys j) (e_m j) (e_b j)) ∧
        (∀ j i r c, |(e_m j i r).coeffs c| ≤ B_pfks) ∧ ∀ j r c, |(e_b j r).coeffs c| ≤ B_pfks) :
      ((lweKskLaw b_ks (binarySecret q s_in) S.coeffs kskErrLaw).bind
        fun ksk => cont bk ksk pfks).toOuterMeasure ev ≤ ↑(if actKs then δ_ks else 0) := by
    by_cases hA : actKs
    · simpa only [hA, ↓reduceIte] using
        toOuterMeasure_lweKskLaw_bind_le b_ks B_lweks (binarySecret q s_in) S.coeffs kskErrLaw
          δ_ks ev (fun ksk => cont bk ksk pfks) (hks hA)
          fun ksk hk => hgood bk ksk pfks hbk' (fun _ => hk) hpf'
    · simpa only [hA, ↓reduceIte, ENNReal.coe_zero] using
        PMF.toOuterMeasure_bind_le _ _ ev fun ksk =>
          hgood bk ksk pfks hbk' (fun h => (hA h).elim) hpf'
  have step_pf bk
      (hbk' : actBk → ∃ e₀ e₁ : Fin n → Fin ℓ_br → Negacyclic ℤ d,
        IsBootstrappingKey b_g S s_in bk e₀ e₁ ∧
        (∀ i j r, |(e₀ i j).coeffs r| ≤ B_rgsw) ∧ ∀ i j r, |(e₁ i j).coeffs r| ≤ B_rgsw) :
      ((treePFKSLaw hBd b_pf S (binarySecret q s_in) pfksErrLaws).bind fun pfks =>
        (lweKskLaw b_ks (binarySecret q s_in) S.coeffs kskErrLaw).bind fun ksk =>
          cont bk ksk pfks).toOuterMeasure ev ≤
        ↑((if actPf then ∑ j : Fin B, δ_pf j else 0) + (if actKs then δ_ks else 0)) := by
    by_cases hP : actPf
    · simpa only [hP, ↓reduceIte] using
        toOuterMeasure_treePFKSLaw_bind_le hBd b_pf B_pfks S (binarySecret q s_in) pfksErrLaws
          δ_pf (if actKs then δ_ks else 0) ev _ (hpf hP)
          fun pfks hpf' => step_ks bk pfks hbk' (fun _ => hpf')
    · simpa only [hP, ↓reduceIte, zero_add] using
        PMF.toOuterMeasure_bind_le _ _ ev fun pfks => step_ks bk pfks hbk' (fun h => (hP h).elim)
  have hassoc :
      ((treePBSEvalKeyLaw hBd b_g b_ks b_pf S s_in bkErrLaw kskErrLaw pfksErrLaws).bind
        fun ek => cont ek.bk ek.ksk ek.pfks) =
      (bkLaw b_g S s_in bkErrLaw).bind fun bk =>
        (treePFKSLaw hBd b_pf S (binarySecret q s_in) pfksErrLaws).bind fun pfks =>
          (lweKskLaw b_ks (binarySecret q s_in) S.coeffs kskErrLaw).bind fun ksk =>
            cont bk ksk pfks := by
    simp only [treePBSEvalKeyLaw, Bind.bind, Pure.pure, PMF.bind_bind, PMF.pure_bind]
  rw [hassoc]
  by_cases hB : actBk
  · refine (toOuterMeasure_rgswVec_bind_le b_g B_rgsw S (fun i => if s_in i then 1 else 0) bkErrLaw
      δ_bk ((if actPf then ∑ j : Fin B, δ_pf j else 0) + (if actKs then δ_ks else 0)) ev _
      (hbk hB) fun bk hbk' => step_pf bk (fun _ => hbk')).trans_eq ?_
    simp only [hB, ↓reduceIte]
    congr 1
    ring
  · refine (PMF.toOuterMeasure_bind_le _ _ ev fun bk =>
      step_pf bk (fun h => (hB h).elim)).trans_eq ?_
    simp only [hB, ↓reduceIte, zero_add]
    congr 1
    ring

/-! ### 2. `treeSelectLWE` Decoding-Failure Game -/

/-- Probabilistic decoding-failure game for `treeSelectLWE`: samples binary LWE secret `s_in`,
RLWE secret `S`, fresh uniform-mask encryptions of `vals : Fin B → ZMod q` and selector
`(μ_q + e_sel : ℤ)`, and evaluation keys from `treePBSEvalKeyLaw hBd`, runs `treeSelectLWE`, and
reports `true` iff `ZMod.modulusSwitch p` disagrees with `outMsg`. -/
@[expose] noncomputable def treeSelectFailureGame {n d ℓ_br ℓ_ks ℓ_pf B p : ℕ} [NeZero d]
    (hBd : B ∣ d) (q : ℕ) [NeZero q] (b_g b_ks b_pf : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaws : Fin B → PMF ℤ) (selErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (pfksErrLaws : Fin B →
      PMF ((Fin n → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (vals : Fin B → ZMod q) (μ_q : ℤ) (outMsg : ZMod p) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let a_cts ← PMF.uniformOfFintype (Fin B → Fin n → ZMod q)
  let e_cts ← PMF.piFin inErrLaws
  let a_sel ← PMF.uniformOfFintype (Fin n → ZMod q)
  let e_sel ← selErrLaw
  let ek ← treePBSEvalKeyLaw hBd b_g b_ks b_pf S s_in bkErrLaw kskErrLaw pfksErrLaws
  let cts (j : Fin B) := lweEncrypt (binarySecret q s_in) (a_cts j) (vals j + (e_cts j : ZMod q))
  let ct_sel := lweEncrypt (binarySecret q s_in) a_sel ((μ_q + e_sel : ℤ) : ZMod q)
  let ct_out := treeSelectLWE b_g b_ks b_pf ek.bk ek.ksk ek.pfks cts ct_sel
  pure (decide (ZMod.modulusSwitch p (ct_out.phase (binarySecret q s_in)) ≠ outMsg))

private theorem selector_tol_add_err {d q : ℕ} (μ_q e_sel : ℤ) (B_sel : ℕ) (m : ZMod (2 * d))
    (tol : ℚ) (htol : |(2 * d : ℚ) / q * μ_q - (m.val : ℚ)| ≤ tol) (he : |e_sel| ≤ (B_sel : ℤ)) :
    |(2 * d : ℚ) / q * (μ_q + e_sel) - (m.val : ℚ)| ≤ tol + (2 * d : ℚ) / q * B_sel := by
  have hcoef : (0 : ℚ) ≤ (2 * d : ℚ) / q := by positivity
  have hrew : (2 * d : ℚ) / q * ((μ_q : ℚ) + e_sel) - (m.val : ℚ) =
      ((2 * d : ℚ) / q * μ_q - (m.val : ℚ)) + (2 * d : ℚ) / q * e_sel := by ring
  rw [hrew]
  refine (abs_add_le _ _).trans (add_le_add htol ?_)
  rw [abs_mul, abs_of_nonneg hcoef]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast he) hcoef

private theorem toOuterMeasure_treeSelect_bind_le {n d q ℓ_br ℓ_ks ℓ_pf B : ℕ}
    [NeZero d] [NeZero q] (hBd : B ∣ d)
    (b_g b_ks b_pf B_rgsw B_lweks B_pfks B_in B_sel W : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaws : Fin B → PMF ℤ) (selErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (pfksErrLaws : Fin B →
      PMF ((Fin n → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (vals : Fin B → ZMod q) (idx : Fin B) (m : ZMod (2 * d)) (shift μ_q : ℤ) (tol : ℚ)
    (htol : |(2 * d : ℚ) / q * (μ_q + shift) - (m.val : ℚ)| ≤ tol)
    (hflat : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ tol + (2 * d : ℚ) / q * B_sel + (1 + (W : ℚ)) / 2 →
      idx.val * (d / B) ≤ (m + (δ : ZMod (2 * d))).val ∧
        (m + (δ : ZMod (2 * d))).val < (idx.val + 1) * (d / B))
    (δ_sIn δ_sel δ_bk δ_ks δ_in : ℝ≥0) (δ_pf : Fin B → ℝ≥0) (ev : Set Bool) (pred : ZMod q → Bool)
    (hsIn : W < n → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hin : (inErrLaws idx).toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hsel : selErrLaw.toOuterMeasure {e | ¬ |e - shift| ≤ (B_sel : ℤ)} ≤ δ_sel)
    (hbk : n ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_rgsw ∧ |(err.2 i j).coeffs r| ≤ B_rgsw} ≤ δ_bk)
    (hks : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ks)
    (hpf : ∀ j : Fin B, (pfksErrLaws j).toOuterMeasure
      {err | ¬ ((∀ i r c, |(err.1 i r).coeffs c| ≤ B_pfks) ∧
        ∀ r c, |(err.2 r).coeffs c| ≤ B_pfks)} ≤ δ_pf j)
    (hclean : ∀ ph : ZMod q, ∀ e_out : ℤ,
      ph = vals idx + (e_out : ZMod q) →
      |e_out| ≤ (treeSelectNoiseBound n d B b_pf ℓ_pf B_pfks b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks
        B_in : ℕ) →
      pred ph ∉ ev) :
    ((do
      let s_in ← sInLaw
      let S ← sRLWELaw
      let a_cts ← PMF.uniformOfFintype (Fin B → Fin n → ZMod q)
      let e_cts ← PMF.piFin inErrLaws
      let a_sel ← PMF.uniformOfFintype (Fin n → ZMod q)
      let e_sel ← selErrLaw
      let ek ← treePBSEvalKeyLaw hBd b_g b_ks b_pf S s_in bkErrLaw kskErrLaw pfksErrLaws
      let cts (j : Fin B) :=
        lweEncrypt (binarySecret q s_in) (a_cts j) (vals j + (e_cts j : ZMod q))
      let ct_sel := lweEncrypt (binarySecret q s_in) a_sel ((μ_q + e_sel : ℤ) : ZMod q)
      let ct_out := treeSelectLWE b_g b_ks b_pf ek.bk ek.ksk ek.pfks cts ct_sel
      pure (pred (ct_out.phase (binarySecret q s_in)))).toOuterMeasure ev) ≤
      ↑((if W < n then δ_sIn else 0) + δ_in + δ_sel +
        (if n ≠ 0 then δ_bk else 0) + δ_ks + ∑ j : Fin B, δ_pf j) := by
  let δ_ek : ℝ≥0 := (if n ≠ 0 then δ_bk else 0) + δ_ks + ∑ j : Fin B, δ_pf j
  have hin_idx : (PMF.piFin inErrLaws).toOuterMeasure {e | ¬ |e idx| ≤ (B_in : ℤ)} ≤ δ_in :=
    (PMF.toOuterMeasure_map_apply (fun e => e idx) (PMF.piFin inErrLaws) _).symm.trans_le
      ((PMF.piFin_map_eval inErrLaws idx).symm ▸ hin)
  refine (ThresholdFHE.toOuterMeasure_guard_bind_le sInLaw _ (¬ W < n)
      (fun s => BitString.weight s ≤ W) δ_sIn (δ_in + (δ_sel + δ_ek)) ev
      (fun h => hsIn (not_not.mp h)) fun s_in hs_in =>
    PMF.toOuterMeasure_bind_le sRLWELaw _ ev fun S =>
    PMF.toOuterMeasure_bind_le _ _ ev fun a_cts =>
    ThresholdFHE.toOuterMeasure_bind_tail_le _ _ _ ev hin_idx
      (err := δ_sel + δ_ek) fun e_cts he_cts =>
    PMF.toOuterMeasure_bind_le _ _ ev fun a_sel =>
    ThresholdFHE.toOuterMeasure_bind_tail_le selErrLaw _ _ ev hsel
      (err := δ_ek) fun e_sel he_sel => ?_).trans_eq ?_
  · refine (toOuterMeasure_treePBSEvalKeyLaw_bind_le hBd b_g b_ks b_pf B_rgsw B_lweks B_pfks
      (n ≠ 0) True True S s_in bkErrLaw kskErrLaw pfksErrLaws δ_bk δ_ks δ_pf ev
      (fun bk ksk pfks => PMF.pure (pred ((treeSelectLWE b_g b_ks b_pf bk ksk pfks
        (fun j => lweEncrypt (binarySecret q s_in) (a_cts j) (vals j + (e_cts j : ZMod q)))
        (lweEncrypt (binarySecret q s_in) a_sel ((μ_q + e_sel : ℤ) : ZMod q))).phase
        (binarySecret q s_in))))
      hbk (fun _ => hks) (fun _ => hpf) fun bk ksk pfks hbk' hksk' hpfks' => ?_).trans_eq
      (by simp only [↓reduceIte, δ_ek])
    obtain ⟨e₀, e₁, hbk0, he₀, he₁⟩ := unpack_bk_witness id hbk'
    obtain ⟨e_ksk, hksk0, he_ksk⟩ := hksk' trivial
    obtain ⟨e_m, e_b, hpf0, hem, heb⟩ := hpfks' trivial
    obtain ⟨e_out, hph, hbd⟩ := treeSelectLWE_correct b_g b_ks b_pf B_rgsw B_lweks B_pfks B_in
      hq_g hq_ks hq_pf S s_in bk e₀ e₁ hbk0 he₀ he₁ ksk e_ksk hksk0 he_ksk pfks e_m e_b hpf0 hem
      heb (fun j => lweEncrypt (binarySecret q s_in) (a_cts j) (vals j + (e_cts j : ZMod q)))
      (fun j => if j = idx then vals idx else vals j + (e_cts j : ZMod q))
      (fun j => if j = idx then e_cts idx else 0)
      (fun j => by by_cases hj : j = idx <;> simp [hj, phase_lweEncrypt])
      (fun j => by by_cases hj : j = idx <;> simp [hj, he_cts])
      (lweEncrypt (binarySecret q s_in) a_sel ((μ_q + e_sel : ℤ) : ZMod q))
      idx m (μ_q + e_sel) (tol + (2 * d : ℚ) / q * B_sel) (phase_lweEncrypt _ _ _)
      (by
        rw [show ((μ_q + e_sel : ℤ) : ℚ) = ((μ_q + shift : ℤ) : ℚ) + ((e_sel - shift : ℤ) : ℚ)
          from by exact_mod_cast (by ring : (μ_q + e_sel : ℤ) = (μ_q + shift) + (e_sel - shift))]
        exact selector_tol_add_err (μ_q + shift) (e_sel - shift) B_sel m tol
          (by simpa only [Int.cast_add] using htol) he_sel)
      fun δ hδ => hflat δ (hδ.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
        (add_le_add le_rfl (by
          have hW_s : BitString.weight s_in ≤ W :=
            if hW : W < n then hs_in (not_not.mpr hW)
            else (BitString.weight_le_length s_in).trans (not_lt.mp hW)
          exact_mod_cast hW_s)) (by norm_num))))
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (by
      simpa only [↓reduceIte, Int.cast_add] using
        hclean _ e_out (by simpa only [↓reduceIte, Int.cast_add] using hph) hbd)]
  · have hif : (if ¬ W < n then 0 else δ_sIn) = if W < n then δ_sIn else 0 := by
      by_cases hW : W < n <;> simp [hW]
    congr 1
    rw [hif]
    dsimp only [δ_ek]
    ring

/-- Union bound on `treeSelectFailureGame`: preserves the disjoint-block `1 * B_in` noise term in
`treeSelectNoiseBound`, constrains only the selected input-error law `inErrLaws idx`, derives
`NeZero q` from `hbudget`, guards `hsIn` and `δ_sIn` on `W < n`, and guards `hq_g`, `hbk`, and
`δ_bk` on `n ≠ 0`. -/
theorem succProbability_treeSelectFailureGame_le {n d q ℓ_br ℓ_ks ℓ_pf B p : ℕ}
    [NeZero d] [NeZero p] (hBd : B ∣ d)
    (b_g b_ks b_pf B_rgsw B_lweks B_pfks B_in B_sel W : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaws : Fin B → PMF ℤ) (selErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (pfksErrLaws : Fin B →
      PMF ((Fin n → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (vals : Fin B → ZMod q) (idx : Fin B) (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ)
    (outMsg : ZMod p)
    (htol : |(2 * d : ℚ) / q * μ_q - (m.val : ℚ)| ≤ tol)
    (hflat : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ tol + (2 * d : ℚ) / q * B_sel + (1 + (W : ℚ)) / 2 →
      idx.val * (d / B) ≤ (m + (δ : ZMod (2 * d))).val ∧
        (m + (δ : ZMod (2 * d))).val < (idx.val + 1) * (d / B))
    (hval : vals idx = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget :
      2 * p * treeSelectNoiseBound n d B b_pf ℓ_pf B_pfks b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks
        B_in + 2 * (p - 1) * (q % p) < q)
    (δ_sIn δ_in δ_sel δ_bk δ_ks : ℝ≥0) (δ_pf : Fin B → ℝ≥0)
    (hsIn : W < n → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hin : (inErrLaws idx).toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hsel : selErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_sel : ℤ)} ≤ δ_sel)
    (hbk : n ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_rgsw ∧ |(err.2 i j).coeffs r| ≤ B_rgsw} ≤ δ_bk)
    (hks : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ks)
    (hpf : ∀ j : Fin B, (pfksErrLaws j).toOuterMeasure
      {err | ¬ ((∀ i r c, |(err.1 i r).coeffs c| ≤ B_pfks) ∧
        ∀ r c, |(err.2 r).coeffs c| ≤ B_pfks)} ≤ δ_pf j) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
    (treeSelectFailureGame hBd q b_g b_ks b_pf sInLaw sRLWELaw inErrLaws selErrLaw bkErrLaw
      kskErrLaw pfksErrLaws vals μ_q outMsg).succProbability ≤
      (if W < n then δ_sIn else 0) + δ_in + δ_sel +
        (if n ≠ 0 then δ_bk else 0) + δ_ks + ∑ j : Fin B, δ_pf j := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  unfold treeSelectFailureGame
  exact toOuterMeasure_treeSelect_bind_le hBd b_g b_ks b_pf B_rgsw B_lweks B_pfks B_in B_sel W
    sInLaw sRLWELaw inErrLaws selErrLaw bkErrLaw kskErrLaw pfksErrLaws hq_g hq_ks hq_pf vals idx
    m 0 μ_q tol (by simpa only [Int.cast_zero, add_zero] using htol) hflat δ_sIn δ_sel δ_bk δ_ks
    δ_in δ_pf {true} (fun ph => decide (ZMod.modulusSwitch p ph ≠ outMsg)) hsIn hin
    (by simpa only [sub_zero] using hsel) hbk hks hpf fun ph e_out hph hbd => by
      have hdec : ZMod.modulusSwitch p ph = outMsg := by
        rw [hph, hval, ← Int.cast_add, mul_comm (outMsg.val : ℤ)]
        exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hbd hbudget
      simp [hdec]

/-- Exact `= 1` failure of `treeSelectFailureGame` under a shifted selector-error distribution:
when the selected input error `inErrLaws idx'` and all selector and key laws are supported on
their bounds and selector errors shifted by `shift : ℤ` select an alternate entry `idx'` encoding
`outMsg' ≠ outMsg`, the decoding-failure probability is `1`. -/
theorem succProbability_treeSelectFailureGame_eq_one {n d q ℓ_br ℓ_ks ℓ_pf B p : ℕ}
    [NeZero d] [NeZero p] (hBd : B ∣ d)
    (b_g b_ks b_pf B_rgsw B_lweks B_pfks B_in B_sel' W : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaws : Fin B → PMF ℤ) (selErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (pfksErrLaws : Fin B →
      PMF ((Fin n → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (vals : Fin B → ZMod q) (idx' : Fin B) (m' : ZMod (2 * d)) (shift μ_q : ℤ) (tol' : ℚ)
    (outMsg outMsg' : ZMod p) (hne : outMsg' ≠ outMsg)
    (htol' : |(2 * d : ℚ) / q * (μ_q + shift) - (m'.val : ℚ)| ≤ tol')
    (hflat' : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ tol' + (2 * d : ℚ) / q * B_sel' + (1 + (W : ℚ)) / 2 →
      idx'.val * (d / B) ≤ (m' + (δ : ZMod (2 * d))).val ∧
        (m' + (δ : ZMod (2 * d))).val < (idx'.val + 1) * (d / B))
    (hval' : vals idx' = (((outMsg'.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget :
      2 * p * treeSelectNoiseBound n d B b_pf ℓ_pf B_pfks b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks
        B_in + 2 * (p - 1) * (q % p) < q)
    (hsIn_supp : W < n → ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hin_supp : ∀ e ∈ (inErrLaws idx').support, |e| ≤ (B_in : ℤ))
    (hsel_supp : ∀ e ∈ selErrLaw.support, |e - shift| ≤ (B_sel' : ℤ))
    (hbk_supp : n ≠ 0 → ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_rgsw ∧ |(err.2 i j).coeffs r| ≤ B_rgsw)
    (hks_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
    (hpf_supp : ∀ j : Fin B, ∀ err ∈ (pfksErrLaws j).support,
      (∀ i r c, |(err.1 i r).coeffs c| ≤ B_pfks) ∧ ∀ r c, |(err.2 r).coeffs c| ≤ B_pfks) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
    (treeSelectFailureGame hBd q b_g b_ks b_pf sInLaw sRLWELaw inErrLaws selErrLaw bkErrLaw
      kskErrLaw pfksErrLaws vals μ_q outMsg).succProbability = 1 := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold treeSelectFailureGame
  refine (toOuterMeasure_treeSelect_bind_le hBd b_g b_ks b_pf B_rgsw B_lweks B_pfks B_in B_sel' W
    sInLaw sRLWELaw inErrLaws selErrLaw bkErrLaw kskErrLaw pfksErrLaws hq_g hq_ks hq_pf vals idx'
    m' shift μ_q tol' htol' hflat' 0 0 0 0 0 (fun _ => 0) {false}
    (fun ph => decide (ZMod.modulusSwitch p ph ≠ outMsg))
    (fun hW => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hsIn_supp hW))
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hin_supp)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hsel_supp)
    (fun hn => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hbk_supp hn))
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hks_supp)
    (fun j => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hpf_supp j))
    fun ph e_out hph hbd => by
      have hdec : ZMod.modulusSwitch p ph = outMsg' := by
        rw [hph, hval', ← Int.cast_add, mul_comm (outMsg'.val : ℤ)]
        exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hbd hbudget
      simp [hdec, hne]).trans_eq (by simp)

/-- Independent sub-Gaussian key-tail specialization of `succProbability_treeSelectFailureGame_le`,
constraining only `inErrLaws idx` and reusing `bkErrLawOfCoeff_tail_subgaussian_le`,
`kskErrLaw_tail_subgaussian_le`, and `pfksErrLaw_tail_subgaussian_le` (with no positivity assumption
on `σ_bk`, `σ_ks`, or `σ_pf`). -/
theorem succProbability_treeSelectFailureGame_le_of_subgaussian
    {n d q ℓ_br ℓ_ks ℓ_pf B p : ℕ} [NeZero d] [NeZero p] (hBd : B ∣ d)
    {Ω_bk Ω_ks Ω_pf : Type*}
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    [Finite Ω_pf] [MeasurableSpace Ω_pf] [MeasurableSingletonClass Ω_pf]
    (b_g b_ks b_pf B_rgsw B_lweks B_pfks B_in B_sel W : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaws : Fin B → PMF ℤ) (selErrLaw : PMF ℤ)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (val_pf : Ω_pf → ℤ) (μ_pf : Fin B → Fin (n + 1) × Fin ℓ_pf × Fin d → PMF Ω_pf) (σ_pf : ℝ≥0)
    (hsub_bk : n ≠ 0 → ∀ i idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
    (hsub_ks : ∀ jr, HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (hsub_pf : ∀ j idx,
      HasSubgaussianMGF (fun x => (val_pf x : ℝ)) (σ_pf ^ 2) (μ_pf j idx).toMeasure)
    (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (vals : Fin B → ZMod q) (idx : Fin B) (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ)
    (outMsg : ZMod p)
    (htol : |(2 * d : ℚ) / q * μ_q - (m.val : ℚ)| ≤ tol)
    (hflat : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ tol + (2 * d : ℚ) / q * B_sel + (1 + (W : ℚ)) / 2 →
      idx.val * (d / B) ≤ (m + (δ : ZMod (2 * d))).val ∧
        (m + (δ : ZMod (2 * d))).val < (idx.val + 1) * (d / B))
    (hval : vals idx = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget :
      2 * p * treeSelectNoiseBound n d B b_pf ℓ_pf B_pfks b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks
        B_in + 2 * (p - 1) * (q % p) < q)
    (δ_sIn δ_in δ_sel : ℝ≥0)
    (hsIn : W < n → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hin : (inErrLaws idx).toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hsel : selErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_sel : ℤ)} ≤ δ_sel) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
    (treeSelectFailureGame hBd q b_g b_ks b_pf sInLaw sRLWELaw inErrLaws selErrLaw
      (bkErrLawOfCoeff val_bk μ_bk)
      ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r)))
      (fun j => pfksErrLawOfCoeff val_pf (μ_pf j)) vals μ_q outMsg).succProbability ≤
      (if W < n then δ_sIn else 0) + δ_in + δ_sel +
        (if n ≠ 0 then Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
          (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) else 0) +
        Real.toNNReal ((d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_lweks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) +
        Real.toNNReal ((B * ((n + 1) * ℓ_pf * d) : ℝ) *
          (2 * Real.exp (-((B_pfks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pf : ℝ) ^ 2)))) := by
  have h := succProbability_treeSelectFailureGame_le hBd b_g b_ks b_pf B_rgsw B_lweks B_pfks B_in
    B_sel W sInLaw sRLWELaw inErrLaws selErrLaw _ _ _ hq_g hq_ks hq_pf vals idx m μ_q tol outMsg
    htol hflat hval hbudget δ_sIn δ_in δ_sel _ _
    (fun _ => Real.toNNReal (((n + 1) * ℓ_pf * d : ℝ) *
      (2 * Real.exp (-((B_pfks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pf : ℝ) ^ 2)))))
    hsIn hin hsel
    (fun hn => bkErrLawOfCoeff_tail_subgaussian_le val_bk μ_bk σ_bk B_rgsw (hsub_bk hn))
    (kskErrLaw_tail_subgaussian_le val_ks μ_ks σ_ks B_lweks hsub_ks)
    (fun j => pfksErrLaw_tail_subgaussian_le val_pf (μ_pf j) σ_pf B_pfks (hsub_pf j))
  exact h.trans_eq (by rw [sum_toNNReal_pfks_tail])

/-! ### 3. End-to-End `treePBS` Failure Game, Sub-Gaussian Tails, and Exact `= 1` Separation -/

/-- Probabilistic decoding-failure game for `treePBS`: samples binary LWE secret `s_in`, RLWE
secret `S`, `k` independent uniform-mask digit ciphertexts encrypting `(μ_q i + e_dig i : ℤ)`, and
evaluation keys from `treePBSEvalKeyLaw`, runs `treePBS` on `table`, and reports `true` iff
`ZMod.modulusSwitch p` disagrees with `outMsg`. No short-circuiting is performed at `k = 0`,
`k = 1`, or `n = 0`. -/
@[expose] noncomputable def treePBSFailureGame {n d ℓ_br ℓ_ks ℓ_pf B k p : ℕ} [NeZero d]
    (hBd : B ∣ d) (q : ℕ) [NeZero q] (b_g b_ks b_pf : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (digErrLaws : Fin k → PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (pfksErrLaws : Fin B →
      PMF ((Fin n → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (μ_q : Fin k → ℤ) (table : (Fin k → Fin B) → ZMod q) (outMsg : ZMod p) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let a_dig ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
  let e_dig ← PMF.piFin digErrLaws
  let ek ← treePBSEvalKeyLaw hBd b_g b_ks b_pf S s_in bkErrLaw kskErrLaw pfksErrLaws
  let digits (i : Fin k) :=
    lweEncrypt (binarySecret q s_in) (a_dig i) ((μ_q i + e_dig i : ℤ) : ZMod q)
  let ct_out := treePBS b_g b_ks b_pf ek.bk ek.ksk ek.pfks digits table
  pure (decide (ZMod.modulusSwitch p (ct_out.phase (binarySecret q s_in)) ≠ outMsg))

private theorem toOuterMeasure_treePBS_step_le {n d q ℓ_br ℓ_ks ℓ_pf B k : ℕ} [NeZero d] [NeZero q]
    (hBd : B ∣ d) (b_g b_ks b_pf B_rgsw B_lweks B_pfks W : ℕ) (B_dig : Fin k → ℕ)
    (s_in : Fin n → Bool) (hs_in : k ≠ 0 → BitString.weight s_in ≤ W)
    (S : Negacyclic (ZMod q) d) (a_dig : Fin k → Fin n → ZMod q) (e_dig : Fin k → ℤ)
    (shift μ_q : Fin k → ℤ) (he_dig : ∀ i, |e_dig i - shift i| ≤ (B_dig i : ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (pfksErrLaws : Fin B →
      PMF ((Fin n → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (hq_g : k ≠ 0 → n ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g))
    (hq_ks : k ≠ 0 → (n ≠ 0 ∨ 2 ≤ k) → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : 2 ≤ k → q ≤ 2 ^ (ℓ_pf * b_pf))
    (table : (Fin k → Fin B) → ZMod q) (idx : Fin k → Fin B)
    (m : Fin k → ZMod (2 * d)) (tol : Fin k → ℚ)
    (htol : ∀ i : Fin k, |(2 * d : ℚ) / q * (μ_q i + shift i) - ((m i).val : ℚ)| ≤ tol i)
    (hflat : ∀ i : Fin k, ∀ δ : ℤ,
      |(δ : ℚ)| ≤ tol i + (2 * d : ℚ) / q * B_dig i + (1 + (W : ℚ)) / 2 →
      (idx i).val * (d / B) ≤ (m i + (δ : ZMod (2 * d))).val ∧
        (m i + (δ : ZMod (2 * d))).val < ((idx i).val + 1) * (d / B))
    (δ_bk δ_ks : ℝ≥0) (δ_pf : Fin B → ℝ≥0) (ev : Set Bool) (pred : ZMod q → Bool)
    (hbk : k ≠ 0 → n ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_rgsw ∧ |(err.2 i j).coeffs r| ≤ B_rgsw} ≤ δ_bk)
    (hks : k ≠ 0 → (n ≠ 0 ∨ 2 ≤ k) →
      kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ks)
    (hpf : 2 ≤ k → ∀ j : Fin B, (pfksErrLaws j).toOuterMeasure
      {err | ¬ ((∀ i r c, |(err.1 i r).coeffs c| ≤ B_pfks) ∧
        ∀ r c, |(err.2 r).coeffs c| ≤ B_pfks)} ≤ δ_pf j)
    (hclean : ∀ ph : ZMod q, ∀ e_out : ℤ,
      ph = table idx + (e_out : ZMod q) →
      |e_out| ≤ (treePBSNoiseBound n d B b_pf ℓ_pf B_pfks b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks k :
        ℕ) →
      pred ph ∉ ev) :
    ((treePBSEvalKeyLaw hBd b_g b_ks b_pf S s_in bkErrLaw kskErrLaw pfksErrLaws).bind fun ek =>
      PMF.pure (pred ((treePBS b_g b_ks b_pf ek.bk ek.ksk ek.pfks
        (fun i => lweEncrypt (binarySecret q s_in) (a_dig i) ((μ_q i + e_dig i : ℤ) : ZMod q))
        table).phase (binarySecret q s_in)))).toOuterMeasure ev ≤
      ↑((if k ≠ 0 ∧ n ≠ 0 then δ_bk else 0) +
        (if k ≠ 0 ∧ (n ≠ 0 ∨ 2 ≤ k) then δ_ks else 0) +
        (if 2 ≤ k then ∑ j : Fin B, δ_pf j else 0)) := by
  refine toOuterMeasure_treePBSEvalKeyLaw_bind_le hBd b_g b_ks b_pf B_rgsw B_lweks B_pfks
    (k ≠ 0 ∧ n ≠ 0) (k ≠ 0 ∧ (n ≠ 0 ∨ 2 ≤ k)) (2 ≤ k) S s_in bkErrLaw kskErrLaw pfksErrLaws
    δ_bk δ_ks δ_pf ev
    (fun bk ksk pfks => PMF.pure (pred ((treePBS b_g b_ks b_pf bk ksk pfks
      (fun i => lweEncrypt (binarySecret q s_in) (a_dig i) ((μ_q i + e_dig i : ℤ) : ZMod q))
      table).phase (binarySecret q s_in))))
    (fun h => hbk h.1 h.2) (fun h => hks h.1 h.2) hpf
    fun bk ksk pfks hbk' hksk' hpfks' => ?_
  by_cases hk : k = 0
  · subst hk
    simp only [treePBS, LWECiphertext.phase, dotProduct, PMF.toOuterMeasure_pure_apply]
    have hidx : table Fin.elim0 = table idx + ((0 : ℤ) : ZMod q) := by
      simp [Subsingleton.elim Fin.elim0 idx]
    simp [hclean _ 0 hidx (by simp [treePBSNoiseBound])]
  · obtain ⟨e₀, e₁, hbk0, he₀, he₁⟩ := unpack_bk_witness (fun hn => ⟨hk, hn⟩) hbk'
    let e_ksk : Fin d → Fin ℓ_ks → ℤ :=
      if h : k ≠ 0 ∧ (n ≠ 0 ∨ 2 ≤ k) then (hksk' h).choose else fun _ _ => 0
    let e_m : Fin B → Fin n → Fin ℓ_pf → Negacyclic ℤ d :=
      if h : 2 ≤ k then (hpfks' h).choose else fun _ _ _ => 0
    let e_b : Fin B → Fin ℓ_pf → Negacyclic ℤ d :=
      if h : 2 ≤ k then (hpfks' h).choose_spec.choose else fun _ _ => 0
    obtain ⟨e_out, hph, hbd⟩ := treePBS_correct b_g b_ks b_pf B_rgsw B_lweks B_pfks
      (fun _ => NeZero.pos q) hq_g hq_ks hq_pf S s_in bk e₀ e₁ (fun _ => hbk0) (fun _ => he₀)
      (fun _ => he₁) ksk e_ksk
      (fun hk' hact => by
        have h : k ≠ 0 ∧ (n ≠ 0 ∨ 2 ≤ k) := ⟨hk', hact⟩
        change IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk
          (if h' : k ≠ 0 ∧ (n ≠ 0 ∨ 2 ≤ k) then (hksk' h').choose else fun _ _ => 0)
        rw [dite_eq_left h]
        exact (hksk' h).choose_spec.1)
      (fun hk' hact j r => by
        have h : k ≠ 0 ∧ (n ≠ 0 ∨ 2 ≤ k) := ⟨hk', hact⟩
        change |(if h' : k ≠ 0 ∧ (n ≠ 0 ∨ 2 ≤ k) then (hksk' h').choose else fun _ _ => 0) j r| ≤ _
        rw [dite_eq_left h]
        exact (hksk' h).choose_spec.2 j r)
      pfks e_m e_b
      (fun hk2 j => by
        simpa only [e_m, e_b, hk2, ↓reduceDIte] using (hpfks' hk2).choose_spec.choose_spec.1 j)
      (fun hk2 j i r c => by
        simpa only [e_m, hk2, ↓reduceDIte] using (hpfks' hk2).choose_spec.choose_spec.2.1 j i r c)
      (fun hk2 j r c => by
        simpa only [e_b, hk2, ↓reduceDIte] using (hpfks' hk2).choose_spec.choose_spec.2.2 j r c)
      (fun i => lweEncrypt (binarySecret q s_in) (a_dig i) ((μ_q i + e_dig i : ℤ) : ZMod q))
      table idx m (fun i => μ_q i + e_dig i) (fun i => tol i + (2 * d : ℚ) / q * B_dig i)
      (fun _ => phase_lweEncrypt _ _ _)
      (fun i => by
        have hrew : ((μ_q i + e_dig i : ℤ) : ℚ) =
            ((μ_q i + shift i : ℤ) : ℚ) + ((e_dig i - shift i : ℤ) : ℚ) := by
          push_cast
          ring
        rw [hrew]
        exact selector_tol_add_err (μ_q i + shift i) (e_dig i - shift i) (B_dig i) (m i) (tol i)
          (by simpa only [Int.cast_add] using htol i) (he_dig i))
      (fun i δ hδ => hflat i δ (hδ.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
        (add_le_add le_rfl (by exact_mod_cast hs_in hk)) (by norm_num)))))
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (by
      simpa only [Int.cast_add] using hclean _ e_out hph hbd)]

private theorem toOuterMeasure_treePBS_bind_le {n d q ℓ_br ℓ_ks ℓ_pf B k : ℕ} [NeZero d] [NeZero q]
    (hBd : B ∣ d) (b_g b_ks b_pf B_rgsw B_lweks B_pfks W : ℕ) (B_dig : Fin k → ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (digErrLaws : Fin k → PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (pfksErrLaws : Fin B →
      PMF ((Fin n → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (hq_g : k ≠ 0 → n ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g))
    (hq_ks : k ≠ 0 → (n ≠ 0 ∨ 2 ≤ k) → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : 2 ≤ k → q ≤ 2 ^ (ℓ_pf * b_pf))
    (shift μ_q : Fin k → ℤ) (table : (Fin k → Fin B) → ZMod q)
    (idx : Fin k → Fin B) (m : Fin k → ZMod (2 * d)) (tol : Fin k → ℚ)
    (htol : ∀ i : Fin k, |(2 * d : ℚ) / q * (μ_q i + shift i) - ((m i).val : ℚ)| ≤ tol i)
    (hflat : ∀ i : Fin k, ∀ δ : ℤ,
      |(δ : ℚ)| ≤ tol i + (2 * d : ℚ) / q * B_dig i + (1 + (W : ℚ)) / 2 →
      (idx i).val * (d / B) ≤ (m i + (δ : ZMod (2 * d))).val ∧
        (m i + (δ : ZMod (2 * d))).val < ((idx i).val + 1) * (d / B))
    (δ_sIn : ℝ≥0) (δ_dig : Fin k → ℝ≥0) (δ_bk δ_ks : ℝ≥0) (δ_pf : Fin B → ℝ≥0)
    (ev : Set Bool) (pred : ZMod q → Bool)
    (hsIn : k ≠ 0 → W < n → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hdig : ∀ i : Fin k, (digErrLaws i).toOuterMeasure {e | ¬ |e - shift i| ≤ (B_dig i : ℤ)} ≤
      δ_dig i)
    (hbk : k ≠ 0 → n ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_rgsw ∧ |(err.2 i j).coeffs r| ≤ B_rgsw} ≤ δ_bk)
    (hks : k ≠ 0 → (n ≠ 0 ∨ 2 ≤ k) →
      kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ks)
    (hpf : 2 ≤ k → ∀ j : Fin B, (pfksErrLaws j).toOuterMeasure
      {err | ¬ ((∀ i r c, |(err.1 i r).coeffs c| ≤ B_pfks) ∧
        ∀ r c, |(err.2 r).coeffs c| ≤ B_pfks)} ≤ δ_pf j)
    (hclean : ∀ ph : ZMod q, ∀ e_out : ℤ,
      ph = table idx + (e_out : ZMod q) →
      |e_out| ≤ (treePBSNoiseBound n d B b_pf ℓ_pf B_pfks b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks k :
        ℕ) →
      pred ph ∉ ev) :
    ((do
      let s_in ← sInLaw
      let S ← sRLWELaw
      let a_dig ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
      let e_dig ← PMF.piFin digErrLaws
      let ek ← treePBSEvalKeyLaw hBd b_g b_ks b_pf S s_in bkErrLaw kskErrLaw pfksErrLaws
      let digits (i : Fin k) :=
        lweEncrypt (binarySecret q s_in) (a_dig i) ((μ_q i + e_dig i : ℤ) : ZMod q)
      let ct_out := treePBS b_g b_ks b_pf ek.bk ek.ksk ek.pfks digits table
      pure (pred (ct_out.phase (binarySecret q s_in)))).toOuterMeasure ev) ≤
      ↑((if k ≠ 0 ∧ W < n then δ_sIn else 0) + (∑ i : Fin k, δ_dig i) +
        (if k ≠ 0 ∧ n ≠ 0 then δ_bk else 0) +
        (if k ≠ 0 ∧ (n ≠ 0 ∨ 2 ≤ k) then δ_ks else 0) +
        (if 2 ≤ k then ∑ j : Fin B, δ_pf j else 0)) := by
  let δ_ek : ℝ≥0 := (if k ≠ 0 ∧ n ≠ 0 then δ_bk else 0) +
    (if k ≠ 0 ∧ (n ≠ 0 ∨ 2 ≤ k) then δ_ks else 0) +
    (if 2 ≤ k then ∑ j : Fin B, δ_pf j else 0)
  have hdig_all := toOuterMeasure_piFin_not_forall_le digErrLaws
    (fun i e => |e - shift i| ≤ (B_dig i : ℤ)) δ_dig hdig
  refine (ThresholdFHE.toOuterMeasure_guard_bind_le sInLaw _ (¬ (k ≠ 0 ∧ W < n))
    (fun s => BitString.weight s ≤ W) δ_sIn ((∑ i : Fin k, δ_dig i) + δ_ek) ev
    (fun h => hsIn (not_not.mp h).1 (not_not.mp h).2) fun s_in hs_in =>
    PMF.toOuterMeasure_bind_le sRLWELaw _ ev fun S =>
    PMF.toOuterMeasure_bind_le _ _ ev fun a_dig =>
    ThresholdFHE.toOuterMeasure_bind_tail_le _ _ _ ev hdig_all (err := δ_ek) fun e_dig he_dig =>
      toOuterMeasure_treePBS_step_le hBd b_g b_ks b_pf B_rgsw B_lweks B_pfks W B_dig s_in
        (fun hk => if hW : W < n then hs_in (not_not.mpr ⟨hk, hW⟩)
          else (BitString.weight_le_length s_in).trans (not_lt.mp hW)) S
        a_dig e_dig shift μ_q he_dig bkErrLaw kskErrLaw pfksErrLaws hq_g hq_ks hq_pf table idx m
        tol htol hflat δ_bk δ_ks δ_pf ev pred hbk hks hpf hclean).trans_eq ?_
  have hif : (if ¬ (k ≠ 0 ∧ W < n) then 0 else δ_sIn) =
      if k ≠ 0 ∧ W < n then δ_sIn else 0 := by
    by_cases h : k ≠ 0 ∧ W < n <;> simp [h]
  congr 1
  rw [hif]
  dsimp only [δ_ek]
  ring

/-- Union bound on `treePBSFailureGame`: works for arbitrary `q > 0` (including even /
power-of-two moduli, with no `Odd q` requirement) and every divisor radix `hBd : B ∣ d`,
derives `NeZero q` from `hbudget`, and guards `s_in`, `bk`, `ksk`, and `pfks` hypotheses and tail
charges on `k ≠ 0`, `W < n`, `n ≠ 0`, `n ≠ 0 ∨ 2 ≤ k`, and `2 ≤ k`. -/
theorem succProbability_treePBSFailureGame_le {n d q ℓ_br ℓ_ks ℓ_pf B k p : ℕ}
    [NeZero d] [NeZero p] (hBd : B ∣ d)
    (b_g b_ks b_pf B_rgsw B_lweks B_pfks W : ℕ) (B_dig : Fin k → ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (digErrLaws : Fin k → PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (pfksErrLaws : Fin B →
      PMF ((Fin n → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (hq_g : k ≠ 0 → n ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g))
    (hq_ks : k ≠ 0 → (n ≠ 0 ∨ 2 ≤ k) → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : 2 ≤ k → q ≤ 2 ^ (ℓ_pf * b_pf))
    (μ_q : Fin k → ℤ) (table : (Fin k → Fin B) → ZMod q)
    (idx : Fin k → Fin B) (m : Fin k → ZMod (2 * d)) (tol : Fin k → ℚ) (outMsg : ZMod p)
    (htol : ∀ i : Fin k, |(2 * d : ℚ) / q * μ_q i - ((m i).val : ℚ)| ≤ tol i)
    (hflat : ∀ i : Fin k, ∀ δ : ℤ,
      |(δ : ℚ)| ≤ tol i + (2 * d : ℚ) / q * B_dig i + (1 + (W : ℚ)) / 2 →
      (idx i).val * (d / B) ≤ (m i + (δ : ZMod (2 * d))).val ∧
        (m i + (δ : ZMod (2 * d))).val < ((idx i).val + 1) * (d / B))
    (htable : table idx = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget :
      2 * p * treePBSNoiseBound n d B b_pf ℓ_pf B_pfks b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks k +
        2 * (p - 1) * (q % p) < q)
    (δ_sIn : ℝ≥0) (δ_dig : Fin k → ℝ≥0) (δ_bk δ_ks : ℝ≥0) (δ_pf : Fin B → ℝ≥0)
    (hsIn : k ≠ 0 → W < n → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hdig : ∀ i : Fin k, (digErrLaws i).toOuterMeasure {e | ¬ |e| ≤ (B_dig i : ℤ)} ≤ δ_dig i)
    (hbk : k ≠ 0 → n ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_rgsw ∧ |(err.2 i j).coeffs r| ≤ B_rgsw} ≤ δ_bk)
    (hks : k ≠ 0 → (n ≠ 0 ∨ 2 ≤ k) →
      kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ks)
    (hpf : 2 ≤ k → ∀ j : Fin B, (pfksErrLaws j).toOuterMeasure
      {err | ¬ ((∀ i r c, |(err.1 i r).coeffs c| ≤ B_pfks) ∧
        ∀ r c, |(err.2 r).coeffs c| ≤ B_pfks)} ≤ δ_pf j) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
    (treePBSFailureGame hBd q b_g b_ks b_pf sInLaw sRLWELaw digErrLaws bkErrLaw kskErrLaw
      pfksErrLaws μ_q table outMsg).succProbability ≤
      (if k ≠ 0 ∧ W < n then δ_sIn else 0) + (∑ i : Fin k, δ_dig i) +
        (if k ≠ 0 ∧ n ≠ 0 then δ_bk else 0) +
        (if k ≠ 0 ∧ (n ≠ 0 ∨ 2 ≤ k) then δ_ks else 0) +
        (if 2 ≤ k then ∑ j : Fin B, δ_pf j else 0) := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  unfold treePBSFailureGame
  exact toOuterMeasure_treePBS_bind_le hBd b_g b_ks b_pf B_rgsw B_lweks B_pfks W B_dig sInLaw
    sRLWELaw digErrLaws bkErrLaw kskErrLaw pfksErrLaws hq_g hq_ks hq_pf (fun _ => 0) μ_q table
    idx m tol (fun i => by simpa only [Int.cast_zero, add_zero] using htol i) hflat
    δ_sIn δ_dig δ_bk δ_ks δ_pf {true}
    (fun ph => decide (ZMod.modulusSwitch p ph ≠ outMsg)) hsIn
    (by simpa only [sub_zero] using hdig) hbk hks hpf fun ph e_out hph hbd => by
      have hdec : ZMod.modulusSwitch p ph = outMsg := by
        rw [hph, htable, ← Int.cast_add, mul_comm (outMsg.val : ℤ)]
        exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hbd hbudget
      simp [hdec]

/-- Independent sub-Gaussian key-tail specialization of `succProbability_treePBSFailureGame_le`,
reusing `bkErrLawOfCoeff_tail_subgaussian_le`, `kskErrLaw_tail_subgaussian_le`, and
`pfksErrLaw_tail_subgaussian_le` guarded on `k ≠ 0`, `W < n`, `n ≠ 0`, `n ≠ 0 ∨ 2 ≤ k`, and `2 ≤ k`
(and no positivity assumption on `σ_bk`, `σ_ks`, or `σ_pf`). -/
theorem succProbability_treePBSFailureGame_le_of_subgaussian
    {n d q ℓ_br ℓ_ks ℓ_pf B k p : ℕ} [NeZero d] [NeZero p] (hBd : B ∣ d)
    {Ω_bk Ω_ks Ω_pf : Type*}
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    [Finite Ω_pf] [MeasurableSpace Ω_pf] [MeasurableSingletonClass Ω_pf]
    (b_g b_ks b_pf B_rgsw B_lweks B_pfks W : ℕ) (B_dig : Fin k → ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (digErrLaws : Fin k → PMF ℤ)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (val_pf : Ω_pf → ℤ) (μ_pf : Fin B → Fin (n + 1) × Fin ℓ_pf × Fin d → PMF Ω_pf) (σ_pf : ℝ≥0)
    (hsub_bk : k ≠ 0 → n ≠ 0 → ∀ i idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
    (hsub_ks : k ≠ 0 → (n ≠ 0 ∨ 2 ≤ k) → ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (hsub_pf : 2 ≤ k → ∀ j idx,
      HasSubgaussianMGF (fun x => (val_pf x : ℝ)) (σ_pf ^ 2) (μ_pf j idx).toMeasure)
    (hq_g : k ≠ 0 → n ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g))
    (hq_ks : k ≠ 0 → (n ≠ 0 ∨ 2 ≤ k) → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : 2 ≤ k → q ≤ 2 ^ (ℓ_pf * b_pf))
    (μ_q : Fin k → ℤ) (table : (Fin k → Fin B) → ZMod q)
    (idx : Fin k → Fin B) (m : Fin k → ZMod (2 * d)) (tol : Fin k → ℚ) (outMsg : ZMod p)
    (htol : ∀ i : Fin k, |(2 * d : ℚ) / q * μ_q i - ((m i).val : ℚ)| ≤ tol i)
    (hflat : ∀ i : Fin k, ∀ δ : ℤ,
      |(δ : ℚ)| ≤ tol i + (2 * d : ℚ) / q * B_dig i + (1 + (W : ℚ)) / 2 →
      (idx i).val * (d / B) ≤ (m i + (δ : ZMod (2 * d))).val ∧
        (m i + (δ : ZMod (2 * d))).val < ((idx i).val + 1) * (d / B))
    (htable : table idx = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget :
      2 * p * treePBSNoiseBound n d B b_pf ℓ_pf B_pfks b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks k +
        2 * (p - 1) * (q % p) < q)
    (δ_sIn : ℝ≥0) (δ_dig : Fin k → ℝ≥0)
    (hsIn : k ≠ 0 → W < n → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hdig : ∀ i : Fin k, (digErrLaws i).toOuterMeasure {e | ¬ |e| ≤ (B_dig i : ℤ)} ≤ δ_dig i) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
    (treePBSFailureGame hBd q b_g b_ks b_pf sInLaw sRLWELaw digErrLaws
      (bkErrLawOfCoeff val_bk μ_bk)
      ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r)))
      (fun j => pfksErrLawOfCoeff val_pf (μ_pf j)) μ_q table outMsg).succProbability ≤
      (if k ≠ 0 ∧ W < n then δ_sIn else 0) + (∑ i : Fin k, δ_dig i) +
        (if k ≠ 0 ∧ n ≠ 0 then Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
          (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) else 0) +
        (if k ≠ 0 ∧ (n ≠ 0 ∨ 2 ≤ k) then Real.toNNReal ((d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_lweks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) else 0) +
        (if 2 ≤ k then Real.toNNReal ((B * ((n + 1) * ℓ_pf * d) : ℝ) *
          (2 * Real.exp (-((B_pfks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pf : ℝ) ^ 2)))) else 0) := by
  have h := succProbability_treePBSFailureGame_le hBd b_g b_ks b_pf B_rgsw B_lweks B_pfks W B_dig
    sInLaw sRLWELaw digErrLaws _ _ _ hq_g hq_ks hq_pf μ_q table idx m tol outMsg htol hflat
    htable hbudget δ_sIn δ_dig _ _
    (fun _ => Real.toNNReal (((n + 1) * ℓ_pf * d : ℝ) *
      (2 * Real.exp (-((B_pfks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pf : ℝ) ^ 2)))))
    hsIn hdig
    (fun hk hn => bkErrLawOfCoeff_tail_subgaussian_le val_bk μ_bk σ_bk B_rgsw (hsub_bk hk hn))
    (fun hk hact => kskErrLaw_tail_subgaussian_le val_ks μ_ks σ_ks B_lweks (hsub_ks hk hact))
    (fun hk2 j => pfksErrLaw_tail_subgaussian_le val_pf (μ_pf j) σ_pf B_pfks (hsub_pf hk2 j))
  exact h.trans_eq (by rw [sum_toNNReal_pfks_tail])

/-- Exact `= 1` failure of `treePBSFailureGame` under a shifted digit-error distribution: when
all laws are supported on their bounds and digit errors shifted by `shift : Fin k → ℤ` route
`treePBS` to an entry `idx'` encoding `outMsg' ≠ outMsg`, the decoding-failure probability is
exact `1`. -/
theorem succProbability_treePBSFailureGame_eq_one {n d q ℓ_br ℓ_ks ℓ_pf B k p : ℕ}
    [NeZero d] [NeZero p] (hBd : B ∣ d)
    (b_g b_ks b_pf B_rgsw B_lweks B_pfks W : ℕ) (B_dig' : Fin k → ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (digErrLaws : Fin k → PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (pfksErrLaws : Fin B →
      PMF ((Fin n → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (hq_g : k ≠ 0 → n ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g))
    (hq_ks : k ≠ 0 → (n ≠ 0 ∨ 2 ≤ k) → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : 2 ≤ k → q ≤ 2 ^ (ℓ_pf * b_pf))
    (shift μ_q : Fin k → ℤ) (table : (Fin k → Fin B) → ZMod q)
    (idx' : Fin k → Fin B) (m' : Fin k → ZMod (2 * d)) (tol' : Fin k → ℚ)
    (outMsg outMsg' : ZMod p) (hne : outMsg' ≠ outMsg)
    (htol' : ∀ i : Fin k, |(2 * d : ℚ) / q * (μ_q i + shift i) - ((m' i).val : ℚ)| ≤ tol' i)
    (hflat' : ∀ i : Fin k, ∀ δ : ℤ,
      |(δ : ℚ)| ≤ tol' i + (2 * d : ℚ) / q * B_dig' i + (1 + (W : ℚ)) / 2 →
      (idx' i).val * (d / B) ≤ (m' i + (δ : ZMod (2 * d))).val ∧
        (m' i + (δ : ZMod (2 * d))).val < ((idx' i).val + 1) * (d / B))
    (htable' : table idx' = (((outMsg'.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget :
      2 * p * treePBSNoiseBound n d B b_pf ℓ_pf B_pfks b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks k +
        2 * (p - 1) * (q % p) < q)
    (hsIn_supp : k ≠ 0 → W < n → ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hdig_supp : ∀ i : Fin k, ∀ e ∈ (digErrLaws i).support, |e - shift i| ≤ (B_dig' i : ℤ))
    (hbk_supp : k ≠ 0 → n ≠ 0 → ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_rgsw ∧ |(err.2 i j).coeffs r| ≤ B_rgsw)
    (hks_supp : k ≠ 0 → (n ≠ 0 ∨ 2 ≤ k) →
      ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
    (hpf_supp : 2 ≤ k → ∀ j : Fin B, ∀ err ∈ (pfksErrLaws j).support,
      (∀ i r c, |(err.1 i r).coeffs c| ≤ B_pfks) ∧ ∀ r c, |(err.2 r).coeffs c| ≤ B_pfks) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
    (treePBSFailureGame hBd q b_g b_ks b_pf sInLaw sRLWELaw digErrLaws bkErrLaw kskErrLaw
      pfksErrLaws μ_q table outMsg).succProbability = 1 := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold treePBSFailureGame
  refine (toOuterMeasure_treePBS_bind_le hBd b_g b_ks b_pf B_rgsw B_lweks B_pfks W B_dig' sInLaw
    sRLWELaw digErrLaws bkErrLaw kskErrLaw pfksErrLaws hq_g hq_ks hq_pf shift μ_q table idx' m'
    tol' htol' hflat' 0 (fun _ => 0) 0 0 (fun _ => 0) {false}
    (fun ph => decide (ZMod.modulusSwitch p ph ≠ outMsg))
    (fun hk hW => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hsIn_supp hk hW))
    (fun i => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hdig_supp i))
    (fun hk hn => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hbk_supp hk hn))
    (fun hk hact => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hks_supp hk hact))
    (fun hk2 j => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hpf_supp hk2 j))
    fun ph e_out hph hbd => by
      have hdec : ZMod.modulusSwitch p ph = outMsg' := by
        rw [hph, htable', ← Int.cast_add, mul_comm (outMsg'.val : ℤ)]
        exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hbd hbudget
      simp [hdec, hne]).trans_eq (by simp)

private theorem modulusSwitch_halfStep_add_eq_one {p E B_out : ℕ} {e : ℤ}
    (hp : 0 < p) (hB : B_out < E) (he : |e| ≤ (B_out : ℤ)) :
    ZMod.modulusSwitch p (((E + B_out : ℕ) + e : ℤ) : ZMod (2 * p * E)) = 1 := by
  have hE : 0 < E := Nat.zero_lt_of_lt hB
  have hq_pos : 0 < 2 * p * E := Nat.mul_pos (Nat.mul_pos two_pos hp) hE
  rw [ZMod.modulusSwitch_intCast hq_pos.ne', ZMod.round_scale_eq_div hq_pos]
  have hlo : -B_out ≤ e := (abs_le.mp he).1
  have hhi : e ≤ B_out := (abs_le.mp he).2
  have hdiv : (2 * (p : ℤ) * ((E + B_out : ℕ) + e) + (2 * p * E : ℕ)) /
      (2 * (2 * p * E : ℕ)) = 1 := by
    have hden : (0 : ℤ) < 2 * (2 * p * E : ℕ) := by positivity
    have hnum : 2 * (p : ℤ) * ((E + B_out : ℕ) + e) + (2 * p * E : ℕ) =
        2 * (p : ℤ) * ((B_out : ℤ) + e) + 1 * (2 * (2 * p * E : ℕ)) := by
      push_cast
      ring
    have hge : 0 ≤ 2 * (p : ℤ) * ((B_out : ℤ) + e) := by nlinarith
    have hlt : 2 * (p : ℤ) * ((B_out : ℤ) + e) < 2 * (2 * p * E : ℕ) := by
      push_cast
      nlinarith
    rw [hnum, Int.add_mul_ediv_right _ _ hden.ne', Int.ediv_eq_zero_of_lt hge hlt, zero_add]
  rw [hdiv, Int.cast_one]

/-- Exact `= 1` rounding-boundary failure of `treePBSFailureGame`: at `q = 2 * p * E` (`1 < p`),
when `B_out = treePBSNoiseBound ... k < E` and `table idx = ((E + B_out : ℕ) : ZMod q)`,
every execution outputs a residue rounding to `1 : ZMod p ≠ 0`, forcing failure probability `1`
against target `outMsg = 0` (using `ZMod.modulusSwitch_halfStep_ne_zero` when `B_out = 0`). -/
theorem succProbability_treePBSFailureGame_halfStep_eq_one
    {n d ℓ_br ℓ_ks ℓ_pf B k p E : ℕ} [NeZero d] (hBd : B ∣ d)
    (b_g b_ks b_pf B_rgsw B_lweks B_pfks W : ℕ) (B_dig : Fin k → ℕ)
    (hp : 1 < p)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod (2 * p * E)) d))
    (digErrLaws : Fin k → PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (pfksErrLaws : Fin B →
      PMF ((Fin n → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (hq_g : k ≠ 0 → n ≠ 0 → 2 * p * E ≤ 2 ^ (ℓ_br * b_g))
    (hq_ks : k ≠ 0 → (n ≠ 0 ∨ 2 ≤ k) → 2 * p * E ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : 2 ≤ k → 2 * p * E ≤ 2 ^ (ℓ_pf * b_pf))
    (μ_q : Fin k → ℤ) (table : (Fin k → Fin B) → ZMod (2 * p * E))
    (idx : Fin k → Fin B) (m : Fin k → ZMod (2 * d)) (tol : Fin k → ℚ)
    (htol : ∀ i : Fin k, |(2 * d : ℚ) / (2 * p * E : ℕ) * μ_q i - ((m i).val : ℚ)| ≤ tol i)
    (hflat : ∀ i : Fin k, ∀ δ : ℤ,
      |(δ : ℚ)| ≤ tol i + (2 * d : ℚ) / (2 * p * E : ℕ) * B_dig i + (1 + (W : ℚ)) / 2 →
      (idx i).val * (d / B) ≤ (m i + (δ : ZMod (2 * d))).val ∧
        (m i + (δ : ZMod (2 * d))).val < ((idx i).val + 1) * (d / B))
    (hB_lt : treePBSNoiseBound n d B b_pf ℓ_pf B_pfks b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks k < E)
    (htable : table idx =
      (((E + treePBSNoiseBound n d B b_pf ℓ_pf B_pfks b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks k : ℕ) :
        ℤ) : ZMod (2 * p * E)))
    (hsIn_supp : k ≠ 0 → W < n → ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hdig_supp : ∀ i : Fin k, ∀ e ∈ (digErrLaws i).support, |e| ≤ (B_dig i : ℤ))
    (hbk_supp : k ≠ 0 → n ≠ 0 → ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_rgsw ∧ |(err.2 i j).coeffs r| ≤ B_rgsw)
    (hks_supp : k ≠ 0 → (n ≠ 0 ∨ 2 ≤ k) →
      ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
    (hpf_supp : 2 ≤ k → ∀ j : Fin B, ∀ err ∈ (pfksErrLaws j).support,
      (∀ i r c, |(err.1 i r).coeffs c| ≤ B_pfks) ∧ ∀ r c, |(err.2 r).coeffs c| ≤ B_pfks) :
    let _ : NeZero (2 * p * E) :=
      ⟨(Nat.mul_pos (Nat.mul_pos two_pos (by omega)) (Nat.zero_lt_of_lt hB_lt)).ne'⟩
    (treePBSFailureGame hBd (2 * p * E) b_g b_ks b_pf sInLaw sRLWELaw digErrLaws bkErrLaw kskErrLaw
      pfksErrLaws μ_q table (0 : ZMod p)).succProbability = 1 := by
  have hE : 0 < E := Nat.zero_lt_of_lt hB_lt
  let _ : NeZero (2 * p * E) := ⟨(Nat.mul_pos (Nat.mul_pos two_pos (by omega)) hE).ne'⟩
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold treePBSFailureGame
  refine (toOuterMeasure_treePBS_bind_le hBd b_g b_ks b_pf B_rgsw B_lweks B_pfks W B_dig sInLaw
    sRLWELaw digErrLaws bkErrLaw kskErrLaw pfksErrLaws hq_g hq_ks hq_pf (fun _ => 0) μ_q table
    idx m tol (fun i => by simpa only [Int.cast_zero, add_zero] using htol i) hflat
    0 (fun _ => 0) 0 0 (fun _ => 0) {false}
    (fun ph => decide (ZMod.modulusSwitch p ph ≠ 0))
    (fun hk hW => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hsIn_supp hk hW))
    (fun i => by
      simpa only [sub_zero] using ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hdig_supp i))
    (fun hk hn => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hbk_supp hk hn))
    (fun hk hact => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hks_supp hk hact))
    (fun hk2 j => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hpf_supp hk2 j))
    fun ph e_out hph hbd => by
      have hne1 : (1 : ZMod p) ≠ 0 := by
        have hne0 := ZMod.modulusSwitch_halfStep_ne_zero hp hE
        rwa [ZMod.modulusSwitch_halfStep_eq_one (by omega) hE] at hne0
      have hsw : ZMod.modulusSwitch p ph = 1 := by
        rw [hph, htable, ← Int.cast_add]
        exact modulusSwitch_halfStep_add_eq_one (by omega) hB_lt hbd
      simp [hsw, hne1]).trans_eq (by simp)

/-! ### 4. Concrete Non-Vacuous and Boundary Witnesses -/

private abbrev tpbsQ : ℕ := 2 ^ 20

private def tpbsStep (b : Bool) : ℤ := if b then 1 else -1

private theorem tpbsStep_abs (b : Bool) : |tpbsStep b| ≤ (1 : ℤ) := by
  cases b <;> decide

private noncomputable def tpbsCoin : PMF ℤ :=
  (PMF.uniformOfFintype Bool).map tpbsStep

private noncomputable def tpbsSInLaw : PMF (Fin 2 → Bool) :=
  (PMF.uniformOfFintype Bool).map fun b => if b then ![true, true] else ![true, false]

private noncomputable def tpbsBkLaw (ℓ : ℕ) :=
  bkErrLawOfCoeff (n := 2) (d := 8) (ℓ := ℓ) tpbsStep fun _ _ => PMF.uniformOfFintype Bool

private noncomputable def tpbsKskLaw (ℓ : ℕ) : PMF (Fin 8 → Fin ℓ → ℤ) :=
  (PMF.pi fun _ : Fin 8 × Fin ℓ => PMF.uniformOfFintype Bool).map fun ω j r => tpbsStep (ω (j, r))

private noncomputable def tpbsPfksLaw (ℓ : ℕ) :=
  pfksErrLawOfCoeff (n := 2) (d := 8) (ℓ := ℓ) tpbsStep fun _ => PMF.uniformOfFintype Bool

private def tpbsTable : (Fin 2 → Fin 2) → ZMod tpbsQ := fun x =>
  if x 0 = 0 ∧ x 1 = 0 then ((1 * (tpbsQ / 4) : ℕ) : ZMod tpbsQ)
  else if x 0 = 0 ∧ x 1 = 1 then ((2 * (tpbsQ / 4) : ℕ) : ZMod tpbsQ)
  else if x 0 = 1 ∧ x 1 = 0 then ((1 * (tpbsQ / 4) : ℕ) : ZMod tpbsQ)
  else ((3 * (tpbsQ / 4) : ℕ) : ZMod tpbsQ)

private theorem tpbsCoin_supp {e : ℤ} (he : e ∈ tpbsCoin.support) : |e| ≤ (1 : ℤ) := by
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  exact tpbsStep_abs b

private theorem tpbsBk_supp {ℓ : ℕ} {err} (herr : err ∈ (tpbsBkLaw ℓ).support) :
    ∀ i j r, |(err.1 i j).coeffs r| ≤ (1 : ℕ) ∧ |(err.2 i j).coeffs r| ≤ (1 : ℕ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
  exact fun _ _ _ => ⟨tpbsStep_abs _, tpbsStep_abs _⟩

private theorem tpbsKsk_supp {ℓ : ℕ} {err} (herr : err ∈ (tpbsKskLaw ℓ).support) :
    ∀ j r, |err j r| ≤ (1 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
  exact fun _ _ => tpbsStep_abs _

private theorem tpbsPfks_supp {ℓ : ℕ} {err} (herr : err ∈ (tpbsPfksLaw ℓ).support) :
    (∀ i r c, |(err.1 i r).coeffs c| ≤ (1 : ℕ)) ∧ ∀ r c, |(err.2 r).coeffs c| ≤ (1 : ℕ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
  exact ⟨fun _ _ _ => tpbsStep_abs _, fun _ _ => tpbsStep_abs _⟩

private theorem tpbsFlat_block (b : Fin 2) (m0 : ZMod (2 * 8))
    (hcases : ∀ δ : ℤ, -1 ≤ δ → δ ≤ 1 →
      b.val * (8 / 2) ≤ (m0 + (δ : ZMod (2 * 8))).val ∧
        (m0 + (δ : ZMod (2 * 8))).val < (b.val + 1) * (8 / 2)) :
    ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 0 + (2 * 8 : ℚ) / tpbsQ * (1 : ℕ) + (1 + (2 : ℚ)) / 2 →
      b.val * (8 / 2) ≤ (m0 + (δ : ZMod (2 * 8))).val ∧
        (m0 + (δ : ZMod (2 * 8))).val < (b.val + 1) * (8 / 2) := by
  intro δ hδ
  have hlt2 : |(δ : ℚ)| < 2 := by
    norm_num [tpbsQ] at hδ ⊢
    linarith
  have hlo : -1 ≤ δ := by
    have hgt : (-2 : ℤ) < δ := by exact_mod_cast (abs_lt.mp hlt2).1
    omega
  have hhi : δ ≤ 1 := by
    have hlt : δ < (2 : ℤ) := by exact_mod_cast (abs_lt.mp hlt2).2
    omega
  exact hcases δ hlo hhi

private theorem tpbsFlat_one :
    ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 0 + (2 * 8 : ℚ) / tpbsQ * (1 : ℕ) + (1 + (2 : ℚ)) / 2 →
      (1 : Fin 2).val * (8 / 2) ≤ ((6 : ZMod (2 * 8)) + (δ : ZMod (2 * 8))).val ∧
        ((6 : ZMod (2 * 8)) + (δ : ZMod (2 * 8))).val < ((1 : Fin 2).val + 1) * (8 / 2) :=
  tpbsFlat_block 1 6 fun δ hlo hhi => by
    have : δ = -1 ∨ δ = 0 ∨ δ = 1 := by omega
    rcases this with rfl | rfl | rfl <;> decide

private theorem tpbsFlat_zero :
    ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 0 + (2 * 8 : ℚ) / tpbsQ * (1 : ℕ) + (1 + (2 : ℚ)) / 2 →
      (0 : Fin 2).val * (8 / 2) ≤ ((2 : ZMod (2 * 8)) + (δ : ZMod (2 * 8))).val ∧
        ((2 : ZMod (2 * 8)) + (δ : ZMod (2 * 8))).val < ((0 : Fin 2).val + 1) * (8 / 2) :=
  tpbsFlat_block 0 2 fun δ hlo hhi => by
    have : δ = -1 ∨ δ = 0 ∨ δ = 1 := by omega
    rcases this with rfl | rfl | rfl <;> decide

private theorem tpbsTail_lt_one :
    Real.toNNReal ((2 * 2 * 10 * 8 : ℝ) *
      (2 * Real.exp (-((15 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
    Real.toNNReal ((8 * 10 : ℝ) *
      (2 * Real.exp (-((15 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
    Real.toNNReal ((2 * ((2 + 1) * 10 * 8) : ℝ) *
      (2 * Real.exp (-((15 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < 1 := by
  have hexp : Real.exp (-((15 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ 128 :=
    Real.exp_le_half_pow 128 (by norm_num)
  rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity)]
  simp only [NNReal.coe_one, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hexp ⊢
  nlinarith [show (1760 : ℝ) * (1 / 2 : ℝ) ^ 128 < 1 by norm_num]

-- W1a: Closed non-degenerate sub-Gaussian `k = 2, B = 2, d = 8, n = 2` `Tree-PBS` witness at EVEN
-- power-of-two modulus `q = 2 ^ 20` (`¬ Odd q`), nonzero `S = negacyclicX`, random nonzero binary
-- `s_in`, uniform masks, fair `±1` coin digit errors, and independent sub-Gaussian key errors
-- (`σ = 1 > 0`, threshold `15`), proving strict non-vacuity `succProbability < 1` via
-- `Real.exp_le_half_pow`.
private example :
    ¬ Odd tpbsQ ∧
    (treePBSFailureGame (p := 4) (by decide) tpbsQ 2 2 2 tpbsSInLaw
      (PMF.pure Negacyclic.negacyclicX)
      (fun _ => tpbsCoin) (tpbsBkLaw 10) (tpbsKskLaw 10) (fun _ => tpbsPfksLaw 10)
      (fun _ => (6 * (tpbsQ / 16 : ℕ) : ℤ)) tpbsTable (3 : ZMod 4)).succProbability < 1 := by
  have hodd : ¬ Odd tpbsQ := fun ⟨t, ht⟩ => by
    dsimp only [tpbsQ] at ht
    omega
  have hle := succProbability_treePBSFailureGame_le_of_subgaussian
    (n := 2) (d := 8) (q := tpbsQ) (ℓ_br := 10) (ℓ_ks := 10) (ℓ_pf := 10) (B := 2) (k := 2) (p := 4)
    (by decide) 2 2 2 15 15 15 2 (fun _ => 1) tpbsSInLaw (PMF.pure Negacyclic.negacyclicX)
    (fun _ => tpbsCoin)
    tpbsStep (fun _ _ => PMF.uniformOfFintype Bool) 1
    tpbsStep (fun _ => PMF.uniformOfFintype Bool) 1
    tpbsStep (fun _ _ => PMF.uniformOfFintype Bool) 1
    (fun _ _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => by norm_num [tpbsQ]) (fun _ _ => by norm_num [tpbsQ]) (fun _ => by norm_num [tpbsQ])
    (fun _ => (6 * (tpbsQ / 16 : ℕ) : ℤ)) tpbsTable ![1, 1] (fun _ => (6 : ZMod (2 * 8)))
    (fun _ => 0) (3 : ZMod 4)
    (fun _ => by
      rw [show (6 : ZMod (2 * 8)).val = 6 by decide]
      norm_num [tpbsQ])
    (fun i => by
      have hi : (![1, 1] : Fin 2 → Fin 2) i = 1 := by fin_cases i <;> rfl
      rw [hi]
      exact fun δ hδ => tpbsFlat_one δ (by
        push_cast at hδ ⊢
        exact hδ))
    (by
      rw [show (3 : ZMod 4).val = 3 by decide]
      simp [tpbsTable, tpbsQ])
    (by
      simp only [treePBSNoiseBound, pbsNoiseBound, tpbsQ]
      norm_num)
    0 (fun _ => 0)
    (fun _ h => by omega)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ => tpbsCoin_supp)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_self, true_or, lt_self_iff_false,
    and_false, ↓reduceIte, Nat.le_refl, Finset.sum_const_zero, zero_add] at hle
  exact ⟨hodd, hle.trans_lt (by simpa only [Nat.cast_ofNat] using tpbsTail_lt_one)⟩

-- W1b: Closed exact `succProbability = 1` shifted-digit separation witness at the same EVEN
-- `q = 2 ^ 20, k = 2, B = 2, d = 8, n = 2, p = 4`: shifting digit `0` by `-(4 * (q / 16))` moves
-- `idx = ![1, 1]` (`outMsg = 3`) to `idx' = ![0, 1]` (`outMsg' = 2 ≠ 3`).
private example :
    (treePBSFailureGame (p := 4) (by decide) tpbsQ 2 2 2 tpbsSInLaw
      (PMF.pure Negacyclic.negacyclicX)
      ![tpbsCoin.map (· - (4 * (tpbsQ / 16 : ℕ) : ℤ)), tpbsCoin]
      (tpbsBkLaw 10) (tpbsKskLaw 10) (fun _ => tpbsPfksLaw 10)
      (fun _ => (6 * (tpbsQ / 16 : ℕ) : ℤ)) tpbsTable (3 : ZMod 4)).succProbability = 1 :=
  succProbability_treePBSFailureGame_eq_one
    (n := 2) (d := 8) (q := tpbsQ) (ℓ_br := 10) (ℓ_ks := 10) (ℓ_pf := 10) (B := 2) (k := 2) (p := 4)
    (by decide) 2 2 2 1 1 1 2 (fun _ => 1) tpbsSInLaw (PMF.pure Negacyclic.negacyclicX)
    ![tpbsCoin.map (· - (4 * (tpbsQ / 16 : ℕ) : ℤ)), tpbsCoin]
    (tpbsBkLaw 10) (tpbsKskLaw 10) (fun _ => tpbsPfksLaw 10)
    (fun _ _ => by norm_num [tpbsQ]) (fun _ _ => by norm_num [tpbsQ]) (fun _ => by norm_num [tpbsQ])
    ![-(4 * (tpbsQ / 16 : ℕ) : ℤ), 0] (fun _ => (6 * (tpbsQ / 16 : ℕ) : ℤ)) tpbsTable
    ![0, 1] ![(2 : ZMod (2 * 8)), 6] (fun _ => 0) (3 : ZMod 4) (2 : ZMod 4) (by decide)
    (fun i => by
      fin_cases i
      · change |(2 * 8 : ℚ) / tpbsQ * _ - ((2 : ZMod (2 * 8)).val : ℚ)| ≤ 0
        rw [show (2 : ZMod (2 * 8)).val = 2 by decide]
        norm_num [tpbsQ]
      · change |(2 * 8 : ℚ) / tpbsQ * _ - ((6 : ZMod (2 * 8)).val : ℚ)| ≤ 0
        rw [show (6 : ZMod (2 * 8)).val = 6 by decide]
        norm_num [tpbsQ])
    (fun i => by
      fin_cases i
      · exact tpbsFlat_zero
      · exact tpbsFlat_one)
    (by
      rw [show (2 : ZMod 4).val = 2 by decide]
      simp [tpbsTable, tpbsQ])
    (by
      simp only [treePBSNoiseBound, pbsNoiseBound, tpbsQ]
      norm_num)
    (fun _ h => by omega)
    (fun i e he => by
      fin_cases i
      · obtain ⟨e0, he0, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
        change |e0 - (4 * (tpbsQ / 16 : ℕ) : ℤ) - -(4 * (tpbsQ / 16 : ℕ) : ℤ)| ≤ (1 : ℤ)
        have heq : e0 - (4 * (tpbsQ / 16 : ℕ) : ℤ) - -(4 * (tpbsQ / 16 : ℕ) : ℤ) = e0 := by ring
        rw [heq]
        exact tpbsCoin_supp he0
      · change |e - 0| ≤ (1 : ℤ)
        rw [sub_zero]
        exact tpbsCoin_supp he)
    (fun _ _ _ => tpbsBk_supp) (fun _ _ _ => tpbsKsk_supp) (fun _ _ _ => tpbsPfks_supp)

-- W1c: Closed exact `succProbability = 1` rounding-boundary separation witness at
-- `q = 2 * 4 * 131072 = 2 ^ 20` with `B_out = 2580 < 131072`: `table ![1, 1] = 131072 + 2580`
-- always rounds to `1 : ZMod 4 ≠ 0`.
private example :
    let tbl : (Fin 2 → Fin 2) → ZMod (2 * 4 * 131072) := fun _ =>
      (((131072 + 2580 : ℕ) : ℤ) : ZMod (2 * 4 * 131072))
    (treePBSFailureGame (p := 4) (by decide) (2 * 4 * 131072) 2 2 2 tpbsSInLaw
      (PMF.pure Negacyclic.negacyclicX) (fun _ => tpbsCoin)
      (tpbsBkLaw 10) (tpbsKskLaw 10) (fun _ => tpbsPfksLaw 10)
      (fun _ => (6 * ((2 * 4 * 131072) / 16 : ℕ) : ℤ)) tbl (0 : ZMod 4)).succProbability = 1 :=
  succProbability_treePBSFailureGame_halfStep_eq_one
    (n := 2) (d := 8) (ℓ_br := 10) (ℓ_ks := 10) (ℓ_pf := 10) (B := 2) (k := 2) (p := 4)
    (E := 131072) (by decide) 2 2 2 1 1 1 2 (fun _ => 1) (by decide)
    tpbsSInLaw (PMF.pure Negacyclic.negacyclicX) (fun _ => tpbsCoin)
    (tpbsBkLaw 10) (tpbsKskLaw 10) (fun _ => tpbsPfksLaw 10)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun _ => by norm_num)
    (fun _ => (6 * ((2 * 4 * 131072) / 16 : ℕ) : ℤ)) _ ![1, 1] (fun _ => (6 : ZMod (2 * 8)))
    (fun _ => 0)
    (fun _ => by
      rw [show (6 : ZMod (2 * 8)).val = 6 by decide]
      norm_num)
    (fun i => by
      have hi : (![1, 1] : Fin 2 → Fin 2) i = 1 := by fin_cases i <;> rfl
      rw [hi]
      exact fun δ hδ => tpbsFlat_one δ (by
        rw [show (2 * 4 * 131072 : ℕ) = tpbsQ by decide] at hδ
        push_cast at hδ ⊢
        exact hδ))
    (by
      simp only [treePBSNoiseBound, pbsNoiseBound]
      norm_num)
    (by
      simp only [treePBSNoiseBound, pbsNoiseBound]
      norm_num)
    (fun _ h => by omega) (fun _ _ => tpbsCoin_supp)
    (fun _ _ _ => tpbsBk_supp) (fun _ _ _ => tpbsKsk_supp) (fun _ _ _ => tpbsPfks_supp)

-- W1d: Closed exact `succProbability = 1` shifted-selector negative witness for
-- `treeSelectFailureGame` at EVEN `q = 2 ^ 20, B = 2, d = 8, n = 2, p = 4`: shifting `ct_sel` by
-- `-(4 * (q / 16))` selects `vals 0 = 2 * (q / 4)` instead of `vals 1 = 3 * (q / 4)`.
private example :
    (treeSelectFailureGame (p := 4) (by decide) tpbsQ 2 2 2 tpbsSInLaw
      (PMF.pure Negacyclic.negacyclicX)
      (fun _ => tpbsCoin) (tpbsCoin.map (· - (4 * (tpbsQ / 16 : ℕ) : ℤ)))
      (tpbsBkLaw 10) (tpbsKskLaw 10) (fun _ => tpbsPfksLaw 10)
      ![((2 * (tpbsQ / 4) : ℕ) : ZMod tpbsQ), ((3 * (tpbsQ / 4) : ℕ) : ZMod tpbsQ)]
      (6 * (tpbsQ / 16 : ℕ) : ℤ) (3 : ZMod 4)).succProbability = 1 :=
  succProbability_treeSelectFailureGame_eq_one
    (n := 2) (d := 8) (q := tpbsQ) (ℓ_br := 10) (ℓ_ks := 10) (ℓ_pf := 10) (B := 2) (p := 4)
    (by decide) 2 2 2 1 1 1 1 1 2 tpbsSInLaw (PMF.pure Negacyclic.negacyclicX) (fun _ => tpbsCoin)
    (tpbsCoin.map (· - (4 * (tpbsQ / 16 : ℕ) : ℤ)))
    (tpbsBkLaw 10) (tpbsKskLaw 10) (fun _ => tpbsPfksLaw 10)
    (fun _ => by norm_num [tpbsQ]) (by norm_num [tpbsQ]) (by norm_num [tpbsQ])
    ![((2 * (tpbsQ / 4) : ℕ) : ZMod tpbsQ), ((3 * (tpbsQ / 4) : ℕ) : ZMod tpbsQ)]
    0 2 (-(4 * (tpbsQ / 16 : ℕ) : ℤ)) (6 * (tpbsQ / 16 : ℕ) : ℤ) 0
    (3 : ZMod 4) (2 : ZMod 4) (by decide)
    (by
      rw [show (2 : ZMod (2 * 8)).val = 2 by decide]
      norm_num [tpbsQ])
    tpbsFlat_zero
    (by
      rw [show (2 : ZMod 4).val = 2 by decide]
      simp [tpbsQ])
    (by
      simp only [treeSelectNoiseBound, pbsNoiseBound, tpbsQ]
      norm_num)
    (fun h => by omega) (fun _ => tpbsCoin_supp)
    (fun _ he => by
      obtain ⟨e0, he0, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      have heq : e0 - (4 * (tpbsQ / 16 : ℕ) : ℤ) - -(4 * (tpbsQ / 16 : ℕ) : ℤ) = e0 := by ring
      rw [heq]
      exact tpbsCoin_supp he0)
    (fun _ _ => tpbsBk_supp) (fun _ => tpbsKsk_supp) (fun _ _ => tpbsPfks_supp)

-- W1e: Closed non-degenerate sub-Gaussian `succProbability < 1` witness for
-- `treeSelectFailureGame` at EVEN `q = 2 ^ 20, B = 2, d = 8, n = 2, p = 4` (`idx = 1`), with
-- unselected input-error law `PMF.pure 1000000` (far above `B_in = 1`).
private example :
    (¬ |(1000000 : ℤ)| ≤ (1 : ℤ)) ∧
    (treeSelectFailureGame (p := 4) (by decide) tpbsQ 2 2 2 tpbsSInLaw
      (PMF.pure Negacyclic.negacyclicX)
      ![PMF.pure 1000000, tpbsCoin] tpbsCoin
      (tpbsBkLaw 10) (tpbsKskLaw 10) (fun _ => tpbsPfksLaw 10)
      ![((2 * (tpbsQ / 4) : ℕ) : ZMod tpbsQ), ((3 * (tpbsQ / 4) : ℕ) : ZMod tpbsQ)]
      (6 * (tpbsQ / 16 : ℕ) : ℤ) (3 : ZMod 4)).succProbability < 1 := by
  have hle := succProbability_treeSelectFailureGame_le_of_subgaussian
    (n := 2) (d := 8) (q := tpbsQ) (ℓ_br := 10) (ℓ_ks := 10) (ℓ_pf := 10) (B := 2) (p := 4)
    (by decide) 2 2 2 15 15 15 1 1 2 tpbsSInLaw (PMF.pure Negacyclic.negacyclicX)
    ![PMF.pure 1000000, tpbsCoin] tpbsCoin
    tpbsStep (fun _ _ => PMF.uniformOfFintype Bool) 1
    tpbsStep (fun _ => PMF.uniformOfFintype Bool) 1
    tpbsStep (fun _ _ => PMF.uniformOfFintype Bool) 1
    (fun _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => by norm_num [tpbsQ]) (by norm_num [tpbsQ]) (by norm_num [tpbsQ])
    ![((2 * (tpbsQ / 4) : ℕ) : ZMod tpbsQ), ((3 * (tpbsQ / 4) : ℕ) : ZMod tpbsQ)]
    1 6 (6 * (tpbsQ / 16 : ℕ) : ℤ) 0 (3 : ZMod 4)
    (by
      rw [show (6 : ZMod (2 * 8)).val = 6 by decide]
      norm_num [tpbsQ])
    (fun δ hδ => tpbsFlat_one δ (by
      push_cast at hδ ⊢
      exact hδ))
    (by
      rw [show (3 : ZMod 4).val = 3 by decide]
      simp [tpbsQ])
    (by
      simp only [treeSelectNoiseBound, pbsNoiseBound, tpbsQ]
      norm_num)
    0 0 0
    (fun h => by omega)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ => tpbsCoin_supp)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ => tpbsCoin_supp)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, lt_self_iff_false,
    ↓reduceIte, zero_add] at hle
  exact ⟨by norm_num, hle.trans_lt (by simpa only [Nat.cast_ofNat] using tpbsTail_lt_one)⟩

-- W2: Boundary witnesses for `k = 0` (`B = 1, n = 0, b = ℓ = 0, q = 16`) and `k = 1, n = 0`
-- (`b = ℓ = 0, q = 2 ^ 16`, `σ = 0`, `δ_sIn = 1` testing the `W < n` guard). The `σ = 0`
-- instantiation tests hypothesis dischargeability only (under the total-division convention
-- `-t ^ 2 / 0 = 0`), not tail-bound strength.
private example :
    (¬ (2 ^ 16 ≤ 2 ^ (0 * 0))) ∧
    (treePBSFailureGame (n := 0) (d := 8) (ℓ_br := 0) (ℓ_ks := 0) (ℓ_pf := 0) (B := 1) (k := 0)
      (p := 4) (by decide) 16 0 0 0 (PMF.pure Fin.elim0) (PMF.pure 0) Fin.elim0
      (PMF.pure (Fin.elim0, Fin.elim0)) (PMF.pure fun _ => Fin.elim0)
      (fun _ => PMF.pure (Fin.elim0, Fin.elim0)) Fin.elim0
      (fun _ => ((2 * (16 / 4) : ℕ) : ZMod 16)) (2 : ZMod 4)).succProbability ≤ 0 ∧
    (treePBSFailureGame (n := 0) (d := 8) (ℓ_br := 0) (ℓ_ks := 0) (ℓ_pf := 0) (B := 2) (k := 1)
      (p := 4) (by decide) (2 ^ 16) 0 0 0 (PMF.pure Fin.elim0) (PMF.pure 1) (fun _ => PMF.pure 0)
      (bkErrLawOfCoeff (fun _ : Bool => (0 : ℤ)) fun _ _ => PMF.pure false)
      ((PMF.pi fun _ : Fin 8 × Fin 0 => PMF.pure false).map fun _ _ _ => (0 : ℤ))
      (fun _ => pfksErrLawOfCoeff (fun _ : Bool => (0 : ℤ)) fun _ => PMF.pure false)
      (fun _ => (6 * (2 ^ 16 / 16 : ℕ) : ℤ))
      (fun x => if x 0 = 0 then ((1 * (2 ^ 16 / 4) : ℕ) : ZMod (2 ^ 16))
        else ((3 * (2 ^ 16 / 4) : ℕ) : ZMod (2 ^ 16)))
      (3 : ZMod 4)).succProbability ≤ 0 := by
  have h0 := succProbability_treePBSFailureGame_le
    (n := 0) (d := 8) (q := 16) (ℓ_br := 0) (ℓ_ks := 0) (ℓ_pf := 0) (B := 1) (k := 0) (p := 4)
    (by decide) 0 0 0 0 0 0 0 Fin.elim0 (PMF.pure Fin.elim0) (PMF.pure 0) Fin.elim0
    (PMF.pure (Fin.elim0, Fin.elim0)) (PMF.pure fun _ => Fin.elim0)
    (fun _ => PMF.pure (Fin.elim0, Fin.elim0))
    (fun h => (h rfl).elim) (fun h _ => (h rfl).elim) (by omega) Fin.elim0
    (fun _ => ((2 * (16 / 4) : ℕ) : ZMod 16)) Fin.elim0 Fin.elim0 Fin.elim0 (2 : ZMod 4)
    (fun i => i.elim0) (fun i => i.elim0) (by decide) (by simp [treePBSNoiseBound])
    0 Fin.elim0 0 0 (fun _ => 0) (fun h _ => (h rfl).elim) (fun i => i.elim0)
    (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim) (by omega)
  have h1 := succProbability_treePBSFailureGame_le_of_subgaussian
    (n := 0) (d := 8) (q := 2 ^ 16) (ℓ_br := 0) (ℓ_ks := 0) (ℓ_pf := 0) (B := 2) (k := 1) (p := 4)
    (by decide) 0 0 0 0 0 0 0 (fun _ => 0) (PMF.pure Fin.elim0) (PMF.pure 1) (fun _ => PMF.pure 0)
    (fun _ : Bool => (0 : ℤ)) (fun _ _ => PMF.pure false) 0
    (fun _ : Bool => (0 : ℤ)) (fun _ => PMF.pure false) 0
    (fun _ : Bool => (0 : ℤ)) (fun _ _ => PMF.pure false) 0
    (fun _ hn => (hn rfl).elim) (fun _ h => h.elim (fun hn => (hn rfl).elim) (by omega))
    (by omega) (fun _ hn => (hn rfl).elim)
    (fun _ h => h.elim (fun hn => (hn rfl).elim) (by omega)) (by omega)
    (fun _ => (6 * (2 ^ 16 / 16 : ℕ) : ℤ))
    (fun x => if x 0 = 0 then ((1 * (2 ^ 16 / 4) : ℕ) : ZMod (2 ^ 16))
      else ((3 * (2 ^ 16 / 4) : ℕ) : ZMod (2 ^ 16)))
    ![1] (fun _ => (6 : ZMod (2 * 8))) (fun _ => 0) (3 : ZMod 4)
    (fun _ => by
      rw [show (6 : ZMod (2 * 8)).val = 6 by decide]
      norm_num)
    (fun i δ hδ => by
      have hi : (![1] : Fin 1 → Fin 2) i = 1 := by
        fin_cases i
        rfl
      rw [hi]
      have hδ0 : δ = 0 := by
        have hhalf : |(δ : ℚ)| ≤ 1 / 2 := by simpa using hδ
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (δ : ℚ) ≤ -1 := by exact_mod_cast (by omega : δ ≤ -1)
          linarith [(abs_le.mp hhalf).1]
        · have : (1 : ℚ) ≤ δ := by exact_mod_cast (by omega : 1 ≤ δ)
          linarith [(abs_le.mp hhalf).2]
      subst hδ0
      decide)
    (by decide) (by simp [treePBSNoiseBound, pbsNoiseBound]) 1 (fun _ => 0)
    (fun _ h => by omega)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ he => by
      rw [PMF.support_pure] at he
      rw [Set.mem_singleton_iff.mp he]
      simp)
  refine ⟨by norm_num, ?_, ?_⟩
  · simpa only [ne_eq, not_true_eq_false, and_self, false_and, ↓reduceIte,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, show ¬ (2 : ℕ) ≤ 0 by omega] using h0
  · simpa only [ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, lt_self_iff_false,
      and_false, or_self, ↓reduceIte, Finset.sum_const_zero, add_zero,
      show ¬ (2 : ℕ) ≤ 1 by omega] using h1

end Cslib.Crypto.RLWE.TFHE
