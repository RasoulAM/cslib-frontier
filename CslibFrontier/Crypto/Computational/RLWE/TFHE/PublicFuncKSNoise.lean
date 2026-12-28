/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Encoding
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.PublicFuncKS
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Probability.IID
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Failure and Sub-Gaussian Tail Analysis for TFHE `PubFuncKS`

Companion to `CslibFrontier/Crypto/Computational/RLWE/TFHE/PublicFuncKS.lean`, defining the
key-sampling law and probabilistic decoding-failure games for function-independent public
functional key-switching (`lwePackPubFuncKS` horizontal coefficient packing and
`lwePackSlotsPubFuncKS` direct LWE-to-CRT-slot BFV packing). Background: TFHE packed
bootstrapping and functional key-switching [ChillottiGamaGeorgievaIzabachene2017],
[ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013], and sub-Gaussian concentration
[Hoeffding1963], [Vershynin2018].

1. **Key-sampling law and union bound** (`pubFuncKSKeyLaw`,
   `toOuterMeasure_pubFuncKSKeyLaw_bind_le`): samples `n` independent base-`2 ^ b` RLWE
   key-switching keys encrypting `s_in i • 1` under `S` via `kskLaw` and `Probability.PMF.pi`,
   reusing `toOuterMeasure_pi_kskLaw_bind_le` with `n ≠ 0`, `ℓ ≠ 0`, and `d ≠ 0` guards on `hks`
   and unconditional `hgood`.
2. **Horizontal coefficient packing** (`lwePackPubFuncKSFailureGame`,
   `succProbability_lwePackPubFuncKSFailureGame_le`,
   `succProbability_lwePackPubFuncKSFailureGame_le_of_subgaussian`,
   `succProbability_lwePackPubFuncKSFailureGame_shift_eq_one`): lifts
   `lwePackPubFuncKS_phase_and_noise_le` and `ZMod.modulusSwitch_scale_add_val_eq` to an upper
   bound guarded on `p ≠ 0`, `p_msg ≠ 1`, and `n ≠ 0`, specializes key errors to independent
   sub-Gaussian coefficients, and proves exact `= 1` failure under a shifted input error
   distribution.
3. **Direct LWE-to-CRT-slot BFV packing** (`lwePackSlotsPubFuncKSFailureGame`,
   `succProbability_lwePackSlotsPubFuncKSFailureGame_le`,
   `succProbability_lwePackSlotsPubFuncKSFailureGame_le_of_subgaussian`,
   `succProbability_lwePackSlotsPubFuncKSFailureGame_shift_eq_one`): lifts
   `bfv_batchEquiv_decrypt_lwePackSlotsPubFuncKS` (under `1 ≤ m`, `[Fact t.Prime]`, and `t ∣ q`)
   to an upper bound guarded on `n ≠ 0`, specializes key errors to independent sub-Gaussian
   coefficients, and proves exact `= 1` failure under a shifted input error distribution.

## Scope

* All upper bounds lift the deterministic worst-case `ℓ_∞` guarantees of
  `lwePackPubFuncKS_phase_and_noise_le` (with `ZMod.modulusSwitch_scale_add_val_eq`) and
  `bfv_batchEquiv_decrypt_lwePackSlotsPubFuncKS` under
  independent sampling of key-switching errors, uniform LWE masks, and scalar LWE input errors
  conditional on `(s_in, S)`. No variance-based cancellation across packed coefficients or slots
  is proved here.
* **No short-circuiting**: neither `lwePackPubFuncKSFailureGame` nor
  `lwePackSlotsPubFuncKSFailureGame` short-circuits to `PMF.pure false` on degenerate regimes
  (`p = 0`, `p_msg = 1`, `n = 0`, `ℓ = 0`, `d = 0`). The underlying `lwePackPubFuncKS` and
  `lwePackSlotsPubFuncKS` algorithms execute directly.
* **Guard structure**:
  - In `toOuterMeasure_pubFuncKSKeyLaw_bind_le`, `hks` is guarded on `n ≠ 0 → ℓ ≠ 0 → d ≠ 0 →`
    and the RHS charges `if d ≠ 0 then ((n * ℓ : ℕ) : ℝ≥0) * δ_ks else 0` (at `n = 0` or `ℓ = 0`,
    `n * ℓ = 0`; at `d = 0`, `Negacyclic ℤ 0` is a subsingleton). `hgood` is unguarded because
    `e := fun _ _ => 0` satisfies `IsPubFuncKSK` in all three degenerate regimes.
  - In `lwePackPubFuncKSFailureGame` bounds, `p = 0` or `p_msg = 1` forces `succProbability = 0`
    unconditionally; `hq_decomp`, `hks`, and `hsub_ks` are guarded on `p ≠ 0 → p_msg ≠ 1 → n ≠ 0 →`
    (with `((n * ℓ : ℕ) : ℝ≥0) * δ_ks = 0` automatically when `n = 0`). In the `_shift_eq_one`
    theorem, `hdec` derives `NeZero q` automatically.
  - In `lwePackSlotsPubFuncKSFailureGame` bounds, `hq_decomp`, `hks`, and `hsub_ks` are guarded on
    `n ≠ 0 →` (with `((n * ℓ : ℕ) : ℝ≥0) * δ_ks = 0` automatically when `n = 0`), and `NeZero q` is
    derived from `hdec`.
* **Total-division convention**: the sub-Gaussian specializations impose no positivity hypothesis
  on `σ_ks : ℝ≥0`. At `σ_ks = 0`, Lean's division gives `-t ^ 2 / 0 = 0`, yielding the trivial
  per-coordinate tail `2 * exp 0 = 2`.
* Contrast with `CslibFrontier/Crypto/Computational/RLWE/TFHE/PublicFuncKS.lean` (computable
  algorithms and deterministic algebraic correctness) and
  `CslibFrontier/Crypto/Computational/RLWE/TFHE/CircuitBootstrapNoise.lean` (circuit-bootstrapping
  and `cmuxTree` sampling games). Computational hardness, circular security, and runtime
  certificates are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.pubFuncKSKeyLaw`: independent product law of `n` RLWE key-switching
  keys forming a `PubFuncKSKey`.
* `Cslib.Crypto.RLWE.TFHE.lwePackPubFuncKSFailureGame`: probabilistic decoding-failure game for
  horizontal coefficient packing `lwePackPubFuncKS`.
* `Cslib.Crypto.RLWE.TFHE.lwePackSlotsPubFuncKSFailureGame`: probabilistic decoding-failure game
  for direct `LWE → CRT-slot` BFV packing `lwePackSlotsPubFuncKS`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.toOuterMeasure_pubFuncKSKeyLaw_bind_le`: guarded `n * ℓ`-tail union
  bound for continuations sampling `pksk` from `pubFuncKSKeyLaw`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_lwePackPubFuncKSFailureGame_le`: union bound for
  `lwePackPubFuncKSFailureGame` guarded on `p ≠ 0`, `p_msg ≠ 1`, and `n ≠ 0`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_lwePackPubFuncKSFailureGame_le_of_subgaussian`:
  independent sub-Gaussian key-tail specialization of
  `succProbability_lwePackPubFuncKSFailureGame_le`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_lwePackPubFuncKSFailureGame_shift_eq_one`: exact `= 1`
  failure of `lwePackPubFuncKSFailureGame` under a shifted input error distribution.
* `Cslib.Crypto.RLWE.TFHE.succProbability_lwePackSlotsPubFuncKSFailureGame_le`: union bound for
  `lwePackSlotsPubFuncKSFailureGame` guarded on `n ≠ 0` and deriving `NeZero q` from `hdec`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_lwePackSlotsPubFuncKSFailureGame_le_of_subgaussian`:
  independent sub-Gaussian key-tail specialization of
  `succProbability_lwePackSlotsPubFuncKSFailureGame_le`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_lwePackSlotsPubFuncKSFailureGame_shift_eq_one`: exact
  `= 1` failure of `lwePackSlotsPubFuncKSFailureGame` under a shifted input error distribution.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Packed Homomorphic Operations
  and Efficient Circuit Bootstrapping for TFHE*][ChillottiGamaGeorgievaIzabachene2017],
  ASIACRYPT 2017, LNCS 10624, pp. 377–408, Springer, 2017.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016],
  ASIACRYPT 2016, LNCS 10031, pp. 3–33, Springer, 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013, LNCS 8042, pp. 75–92, Springer, 2013.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13–30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics,
  vol. 47, Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.SlotBatching
open ProbabilityTheory
open scoped BigOperators NNReal

/-! ### 1. Public Functional Key-Switching Key Law -/

/-- Independent product sampling law of a `PubFuncKSKey`: samples `n` independent base-`2 ^ b`
RLWE key-switching keys encrypting `s_in i • 1` under `S` via `kskLaw` and `Probability.PMF.pi`. -/
@[expose] noncomputable def pubFuncKSKeyLaw {n d q ℓ : ℕ} [NeZero q] (b : ℕ)
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → ZMod q)
    (errIntLaw : PMF (Negacyclic ℤ d)) : PMF (PubFuncKSKey n d q ℓ) :=
  (Probability.PMF.pi fun i : Fin n =>
    kskLaw ℓ b (errIntLaw.map (castPoly (q := q))) S (s_in i • 1)).map PubFuncKSKey.mk

/-- Guarded `n * ℓ`-tail union bound for continuations sampling `pksk` from `pubFuncKSKeyLaw`,
reusing `RLWE.toOuterMeasure_pi_kskLaw_bind_le`, guarding `hks` on `n ≠ 0 → ℓ ≠ 0 → d ≠ 0 →`,
dropping the tail charge when `d = 0`, and keeping `hgood` unconditional (via `e := fun _ _ => 0`
on degenerate dimensions). -/
theorem toOuterMeasure_pubFuncKSKeyLaw_bind_le {β : Type*} {n d q ℓ : ℕ} [NeZero q]
    (b B_ks : ℕ) (S : Negacyclic (ZMod q) d) (s_in : Fin n → ZMod q)
    (errIntLaw : PMF (Negacyclic ℤ d)) (δ_ks : ℝ≥0)
    (hks : n ≠ 0 → ℓ ≠ 0 → d ≠ 0 →
      errIntLaw.toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ks : ℤ)} ≤ δ_ks)
    (ev : Set β) (cont : PubFuncKSKey n d q ℓ → PMF β) {errRest : ℝ≥0}
    (hgood : ∀ pksk, (∃ e : Fin n → Fin ℓ → Negacyclic ℤ d,
      IsPubFuncKSK b S s_in pksk e ∧ ∀ i j r, |(e i j).coeffs r| ≤ (B_ks : ℤ)) →
      (cont pksk).toOuterMeasure ev ≤ errRest) :
    ((pubFuncKSKeyLaw b S s_in errIntLaw).bind cont).toOuterMeasure ev ≤
      ((if d ≠ 0 then ((n * ℓ : ℕ) : ℝ≥0) * δ_ks else 0) + errRest : ℝ≥0) := by
  by_cases hact : n ≠ 0 ∧ ℓ ≠ 0 ∧ d ≠ 0
  · obtain ⟨hn, hℓ, hd⟩ := hact
    rw [ite_eq_left hd]
    unfold pubFuncKSKeyLaw
    rw [PMF.bind_map, Function.comp_def]
    refine (toOuterMeasure_pi_kskLaw_bind_le (ι := Fin n) (q := fun _ => q) (ℓ := fun _ => ℓ)
      b B_ks (fun _ => errIntLaw) (fun _ => S) (fun i => s_in i • 1) (fun _ => δ_ks)
      (fun _ => hks hn hℓ hd) ev (fun ks => cont ⟨ks⟩) (errRest := errRest)
      fun ks hks' => ?_).trans_eq ?_
    · choose e he hbd using hks'
      exact hgood ⟨ks⟩ ⟨e, he, hbd⟩
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul, mul_assoc]
  · have hzero : (if d ≠ 0 then ((n * ℓ : ℕ) : ℝ≥0) * δ_ks else 0) = 0 := by
      rcases not_and_or.mp hact with hn | hℓd
      · simp [not_ne_iff.mp hn]
      · rcases not_and_or.mp hℓd with hℓ | hd
        · simp [not_ne_iff.mp hℓ]
        · simp [hd]
    rw [hzero, zero_add]
    refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun pksk =>
      hgood pksk ⟨fun _ _ => 0, fun i j => ?_, fun _ _ _ => by simp⟩
    rcases not_and_or.mp hact with hn | hℓd
    · exact (not_ne_iff.mp hn ▸ i).elim0
    · rcases not_and_or.mp hℓd with hℓ | hd
      · exact (not_ne_iff.mp hℓ ▸ j).elim0
      · exact Negacyclic.ext (funext fun r => (not_ne_iff.mp hd ▸ r).elim0)

private theorem nat_mul_toNNReal_exp (c d : ℕ) (B : ℕ) (σ : ℝ≥0) :
    (c : ℝ≥0) * Real.toNNReal ((d : ℝ) *
      (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) =
    Real.toNNReal (((c * d : ℕ) : ℝ) *
      (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) := by
  rw [show (c : ℝ≥0) = Real.toNNReal (c : ℝ) by simp,
    ← Real.toNNReal_mul (Nat.cast_nonneg c), Nat.cast_mul, mul_assoc]

private theorem toOuterMeasure_piFin_abs_le {k : ℕ} (p : PMF ℤ) (B : ℕ) (shift : ℤ)
    (δ : ℝ≥0) (hp : p.toOuterMeasure {e | ¬ |e - shift| ≤ (B : ℤ)} ≤ δ) :
    (Probability.PMF.piFin fun _ : Fin k => p).toOuterMeasure
      {v | ¬ ∀ i : Fin k, |v i - shift| ≤ (B : ℤ)} ≤ ((k : ℝ≥0) * δ : ℝ≥0) := by
  have hsub : {v : Fin k → ℤ | ¬ ∀ i : Fin k, |v i - shift| ≤ (B : ℤ)} ⊆
      {v | ∃ i : Fin k, v i ∈ {e | ¬ |e - shift| ≤ (B : ℤ)}} := fun _ h => not_forall.mp h
  refine (MeasureTheory.OuterMeasure.mono _ hsub).trans
    ((Probability.PMF.toOuterMeasure_piFin_exists_le _ _).trans ?_)
  calc ∑ _i : Fin k, p.toOuterMeasure {e | ¬ |e - shift| ≤ (B : ℤ)}
      ≤ ∑ _i : Fin k, (δ : ENNReal) := Finset.sum_le_sum fun _ _ => hp
    _ = (((k : ℝ≥0) * δ : ℝ≥0) : ENNReal) := by simp

/-! ### 2. Horizontal LWE-to-RLWE Coefficient Packing Game -/

/-- Probabilistic decoding-failure game for horizontal coefficient packing `lwePackPubFuncKS`:
samples `s_in`, `S`, `pksk` from `pubFuncKSKeyLaw`, uniform LWE masks, and scalar errors from
`inErrLaw`, encrypts `msgs : Fin p → ZMod p_msg` at scale `q / p_msg`, runs `lwePackPubFuncKS`,
and checks whether any packed coefficient `k : Fin p` fails to recover `msgs k` under
`ZMod.modulusSwitch p_msg`. -/
@[expose] noncomputable def lwePackPubFuncKSFailureGame {n d q ℓ p p_msg : ℕ} [NeZero q]
    (hp : p ≤ d) (b : ℕ)
    (secretInLaw : PMF (Fin n → ZMod q)) (secretOutLaw : PMF (Negacyclic (ZMod q) d))
    (kskErrLaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF ℤ)
    (msgs : Fin p → ZMod p_msg) : Game := do
  let s_in ← secretInLaw
  let S ← secretOutLaw
  let pksk ← pubFuncKSKeyLaw (ℓ := ℓ) b S s_in kskErrLaw
  let a ← Probability.PMF.uniformOfFintype (Fin p → Fin n → ZMod q)
  let e_in ← Probability.PMF.piFin fun _ : Fin p => inErrLaw
  let cts (k : Fin p) :=
    lweEncrypt s_in (a k) ((((q / p_msg : ℕ) : ℤ) * ((msgs k).val : ℤ) + e_in k : ℤ) : ZMod q)
  let ct_out := lwePackPubFuncKS hp b pksk cts
  let ph := ct_out.phase S
  pure (decide (∃ k : Fin p,
    ZMod.modulusSwitch p_msg (ph.coeffs ⟨k.val, k.isLt.trans_le hp⟩) ≠ msgs k))

private theorem toOuterMeasure_lwePackPubFuncKS_bind_le {n d q ℓ p p_msg B_ks B_in : ℕ}
    [NeZero q] (b : ℕ) (hp : p ≤ d) (hp0 : p ≠ 0)
    (hq_decomp : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (secretInLaw : PMF (Fin n → ZMod q)) (secretOutLaw : PMF (Negacyclic (ZMod q) d))
    (kskErrLaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF ℤ)
    (shift : ℤ) (msgs : Fin p → ZMod p_msg)
    (δ_ks δ_in : ℝ≥0)
    (hks : n ≠ 0 → kskErrLaw.toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ks : ℤ)} ≤ δ_ks)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e - shift| ≤ (B_in : ℤ)} ≤ δ_in)
    (ev : Set Bool) (pred : Negacyclic (ZMod q) d → Bool)
    (hclean : ∀ (e_in : Fin p → ℤ) (e_out : Negacyclic ℤ d)
      (ph : Negacyclic (ZMod q) d),
      (∀ k : Fin p, |e_in k - shift| ≤ (B_in : ℤ)) →
      (∀ r : Fin d, |e_out.coeffs r| ≤ ((n * ℓ * d * (2 ^ b - 1) * B_ks : ℕ) : ℤ)) →
      (∀ k : Fin p,
        ph.coeffs ⟨k.val, k.isLt.trans_le hp⟩ =
          ((((q / p_msg : ℕ) : ℤ) * ((msgs k).val : ℤ) + e_in k : ℤ) : ZMod q) +
            (castPoly e_out).coeffs ⟨k.val, k.isLt.trans_le hp⟩) →
      pred ph ∉ ev) :
    ((do
      let s_in ← secretInLaw
      let S ← secretOutLaw
      let pksk ← pubFuncKSKeyLaw (ℓ := ℓ) b S s_in kskErrLaw
      let a ← Probability.PMF.uniformOfFintype (Fin p → Fin n → ZMod q)
      let e_in ← Probability.PMF.piFin fun _ : Fin p => inErrLaw
      let cts (k : Fin p) :=
        lweEncrypt s_in (a k) ((((q / p_msg : ℕ) : ℤ) * ((msgs k).val : ℤ) + e_in k : ℤ) : ZMod q)
      pure (pred ((lwePackPubFuncKS hp b pksk cts).phase S))).toOuterMeasure ev) ≤
      ↑((p : ℝ≥0) * δ_in + ((n * ℓ : ℕ) : ℝ≥0) * δ_ks) := by
  have hd0 : d ≠ 0 := by omega
  have hin_all := toOuterMeasure_piFin_abs_le (k := p) inErrLaw B_in shift δ_in hin
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le secretInLaw _ ev fun s_in =>
    Cslib.Probability.PMF.toOuterMeasure_bind_le secretOutLaw _ ev fun S =>
    (toOuterMeasure_pubFuncKSKeyLaw_bind_le (ℓ := ℓ) b B_ks S s_in kskErrLaw δ_ks
      (fun hn _ _ => hks hn) ev _ (errRest := (p : ℝ≥0) * δ_in) fun pksk ⟨e, he_pk, hbd_e⟩ =>
        Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ ev fun a =>
        (ThresholdFHE.toOuterMeasure_bind_tail_le _ _ _ ev hin_all (err := 0)
          fun e_in he_in => ?_).trans_eq (by simp)).trans_eq (by simp [hd0, add_comm])
  have hphase : ∀ k : Fin p,
      (lweEncrypt s_in (a k)
        ((((q / p_msg : ℕ) : ℤ) * ((msgs k).val : ℤ) + e_in k : ℤ) : ZMod q)).phase s_in =
        ((((q / p_msg : ℕ) : ℤ) * ((msgs k).val : ℤ) + e_in k : ℤ) : ZMod q) :=
    fun _ => by simp [LWECiphertext.phase, lweEncrypt]
  obtain ⟨e_out, hph, hbd⟩ := lwePackPubFuncKS_phase_and_noise_le (B_ks := B_ks) b hp
    (fun _ _ => NeZero.pos q) (fun hn _ => hq_decomp hn) S s_in pksk e
    (fun _ _ => he_pk) (fun _ _ => hbd_e)
    (fun k => lweEncrypt s_in (a k)
      ((((q / p_msg : ℕ) : ℤ) * ((msgs k).val : ℤ) + e_in k : ℤ) : ZMod q))
  have hnot : pred _ ∉ ev := hclean e_in e_out _ he_in hbd fun k => by
    simpa only [k.isLt, ↓reduceDIte, hphase] using hph ⟨k.val, k.isLt.trans_le hp⟩
  dsimp only
  rw [show (pure _ : PMF Bool) = PMF.pure _ from rfl,
    PMF.toOuterMeasure_pure_apply, ite_eq_right hnot, ENNReal.coe_zero]

/-- Union bound on `lwePackPubFuncKSFailureGame`: at `p = 0` or `p_msg = 1`, `succProbability = 0`
unconditionally; for `p ≠ 0` and `p_msg ≠ 1`, guards `hq_decomp` and `hks` on `n ≠ 0` (and
`((n * ℓ : ℕ) : ℝ≥0) * δ_ks = 0` automatically at `n = 0`). -/
theorem succProbability_lwePackPubFuncKSFailureGame_le {n d q ℓ p p_msg B_ks B_in : ℕ}
    [NeZero q] [NeZero p_msg] (b : ℕ) (hp : p ≤ d)
    (hq_decomp : p ≠ 0 → p_msg ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (secretInLaw : PMF (Fin n → ZMod q)) (secretOutLaw : PMF (Negacyclic (ZMod q) d))
    (kskErrLaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF ℤ)
    (msgs : Fin p → ZMod p_msg)
    (hdec : p ≠ 0 → p_msg ≠ 1 →
      2 * (p_msg * (B_in + n * ℓ * d * (2 ^ b - 1) * B_ks) + (q % p_msg) * (p_msg - 1)) < q)
    (δ_ks δ_in : ℝ≥0)
    (hks : p ≠ 0 → p_msg ≠ 1 → n ≠ 0 →
      kskErrLaw.toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ks : ℤ)} ≤ δ_ks)
    (hin : p ≠ 0 → p_msg ≠ 1 →
      inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in) :
    (lwePackPubFuncKSFailureGame (ℓ := ℓ) hp b secretInLaw secretOutLaw kskErrLaw inErrLaw
      msgs).succProbability ≤
      if p ≠ 0 ∧ p_msg ≠ 1 then
        (p : ℝ≥0) * δ_in + ((n * ℓ : ℕ) : ℝ≥0) * δ_ks
      else 0 := by
  by_cases hact : p ≠ 0 ∧ p_msg ≠ 1
  · obtain ⟨hp0, hpm1⟩ := hact
    simp only [hp0, hpm1, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    unfold lwePackPubFuncKSFailureGame
    refine toOuterMeasure_lwePackPubFuncKS_bind_le (B_ks := B_ks) (B_in := B_in) b hp hp0
      (hq_decomp hp0 hpm1) secretInLaw secretOutLaw kskErrLaw inErrLaw 0 msgs δ_ks δ_in
      (hks hp0 hpm1) (by simpa only [sub_zero] using hin hp0 hpm1) {true}
      (fun ph => decide (∃ k : Fin p,
        ZMod.modulusSwitch p_msg (ph.coeffs ⟨k.val, k.isLt.trans_le hp⟩) ≠ msgs k))
      fun e_in e_out ph he_in hbd hph => ?_
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_not]
    intro k
    have hE : |e_in k + e_out.coeffs ⟨k.val, k.isLt.trans_le hp⟩| ≤
        ((B_in + n * ℓ * d * (2 ^ b - 1) * B_ks : ℕ) : ℤ) := by
      push_cast
      have hek : |e_in k| ≤ (B_in : ℤ) := by simpa only [sub_zero] using he_in k
      exact (abs_add_le _ _).trans (add_le_add hek (hbd _))
    have hsum : ph.coeffs ⟨k.val, k.isLt.trans_le hp⟩ =
        ((((q / p_msg : ℕ) : ℤ) * ((msgs k).val : ℤ) +
          (e_in k + e_out.coeffs ⟨k.val, k.isLt.trans_le hp⟩) : ℤ) : ZMod q) := by
      rw [hph k, coeffs_mapPoly, Int.coe_castRingHom]
      push_cast
      ring
    rw [hsum]
    exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hE (by linarith [hdec hp0 hpm1])
  · simp only [hact, ↓reduceIte]
    have hzero : ∀ (g : Game), (∀ x ∈ g.support, x = false) → g.succProbability ≤ 0 := fun g hg =>
      Game.succProbability_le_of_toOuterMeasure_true_le <| by
        rw [PMF.toOuterMeasure_apply_singleton,
          (PMF.apply_eq_zero_iff g true).mpr fun ht => by cases hg true ht]
        simp
    refine hzero _ fun x hx => ?_
    dsimp only [lwePackPubFuncKSFailureGame] at hx
    rcases not_and_or.mp hact with hp0 | hpm1
    · push Not at hp0
      subst hp0
      supp_cases hx with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
      simp
    · push Not at hpm1
      subst hpm1
      supp_cases hx with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
      have : Subsingleton (ZMod 1) := inferInstance
      simp only [decide_eq_false_iff_not, not_exists, not_not]
      intro k
      exact Subsingleton.elim _ _

/-- Independent sub-Gaussian key-tail specialization of
`succProbability_lwePackPubFuncKSFailureGame_le`, reusing `RLWE.toOuterMeasure_polyOfCoeffLaw_le`
with no positivity assumption on `σ_ks : ℝ≥0`. -/
theorem succProbability_lwePackPubFuncKSFailureGame_le_of_subgaussian
    {n d q ℓ p p_msg B_ks B_in : ℕ} [NeZero q] [NeZero p_msg]
    {Ω_ks : Type*} [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (b : ℕ) (hp : p ≤ d)
    (hq_decomp : p ≠ 0 → p_msg ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (secretInLaw : PMF (Fin n → ZMod q)) (secretOutLaw : PMF (Negacyclic (ZMod q) d))
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d → PMF Ω_ks) (σ_ks : ℝ≥0)
    (hsub_ks : p ≠ 0 → p_msg ≠ 1 → n ≠ 0 → ∀ r : Fin d,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks r).toMeasure)
    (inErrLaw : PMF ℤ) (msgs : Fin p → ZMod p_msg)
    (hdec : p ≠ 0 → p_msg ≠ 1 →
      2 * (p_msg * (B_in + n * ℓ * d * (2 ^ b - 1) * B_ks) + (q % p_msg) * (p_msg - 1)) < q)
    (δ_in : ℝ≥0)
    (hin : p ≠ 0 → p_msg ≠ 1 →
      inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in) :
    (lwePackPubFuncKSFailureGame (ℓ := ℓ) hp b secretInLaw secretOutLaw
      ((Probability.PMF.pi μ_ks).map fun ω => Negacyclic.ofCoeffs fun r => val_ks (ω r))
      inErrLaw msgs).succProbability ≤
      if p ≠ 0 ∧ p_msg ≠ 1 then
        (p : ℝ≥0) * δ_in +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2))))
      else 0 := by
  have h := succProbability_lwePackPubFuncKSFailureGame_le (B_ks := B_ks) (B_in := B_in) b hp
    hq_decomp secretInLaw secretOutLaw _ inErrLaw msgs hdec
    (Real.toNNReal ((d : ℝ) *
      (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2))))) δ_in
    (fun hp0 hpm1 hn =>
      toOuterMeasure_polyOfCoeffLaw_le μ_ks val_ks σ_ks B_ks (hsub_ks hp0 hpm1 hn)) hin
  refine h.trans_eq ?_
  by_cases hact : p ≠ 0 ∧ p_msg ≠ 1
  · rw [ite_eq_left hact, ite_eq_left hact, nat_mul_toNNReal_exp]
  · rw [ite_eq_right hact, ite_eq_right hact]

/-- Exact `= 1` failure of `lwePackPubFuncKSFailureGame` under a shifted input error distribution:
when key-switching errors are bounded on support and input errors shifted by `shift : ℤ` steer some
coordinate `k₀ : Fin p` to `μ' ≠ msgs k₀`, the decoding-failure probability is `1` (deriving
`NeZero q` from `hdec`). -/
theorem succProbability_lwePackPubFuncKSFailureGame_shift_eq_one
    {n d q ℓ p p_msg B_ks B_in : ℕ} [NeZero p_msg] (b : ℕ) (hp : p ≤ d)
    (k₀ : Fin p) (μ' : ZMod p_msg) (msgs : Fin p → ZMod p_msg) (hne : μ' ≠ msgs k₀)
    (shift : ℤ)
    (hshift_eq : (((q / p_msg : ℕ) : ℤ) * ((msgs k₀).val : ℤ) + shift : ZMod q) =
      (((q / p_msg : ℕ) : ℤ) * (μ'.val : ℤ) : ZMod q))
    (hq_decomp : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (secretInLaw : PMF (Fin n → ZMod q)) (secretOutLaw : PMF (Negacyclic (ZMod q) d))
    (kskErrLaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF ℤ)
    (hdec : 2 * (p_msg * (B_in + n * ℓ * d * (2 ^ b - 1) * B_ks) + (q % p_msg) * (p_msg - 1)) < q)
    (hks_supp : n ≠ 0 → ∀ e ∈ kskErrLaw.support, ∀ r : Fin d, |e.coeffs r| ≤ (B_ks : ℤ))
    (hin_supp : ∀ e ∈ inErrLaw.support, |e - shift| ≤ (B_in : ℤ)) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (lwePackPubFuncKSFailureGame (ℓ := ℓ) hp b secretInLaw secretOutLaw kskErrLaw inErrLaw
      msgs).succProbability = 1 := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  have hp0 : p ≠ 0 := Nat.ne_zero_of_lt k₀.isLt
  have hpm1 : p_msg ≠ 1 := by
    intro h1
    subst h1
    have : Subsingleton (ZMod 1) := inferInstance
    exact hne (Subsingleton.elim _ _)
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold lwePackPubFuncKSFailureGame
  refine (toOuterMeasure_lwePackPubFuncKS_bind_le (B_ks := B_ks) (B_in := B_in) b hp hp0
    hq_decomp secretInLaw secretOutLaw kskErrLaw inErrLaw shift msgs 0 0
    (fun hn => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hks_supp hn))
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hin_supp) {false}
    (fun ph => decide (∃ k : Fin p,
      ZMod.modulusSwitch p_msg (ph.coeffs ⟨k.val, k.isLt.trans_le hp⟩) ≠ msgs k))
    fun e_in e_out ph he_in hbd hph => ?_).trans_eq (by simp)
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
  refine ⟨k₀, ?_⟩
  have hE : |(e_in k₀ - shift) + e_out.coeffs ⟨k₀.val, k₀.isLt.trans_le hp⟩| ≤
      ((B_in + n * ℓ * d * (2 ^ b - 1) * B_ks : ℕ) : ℤ) := by
    push_cast
    exact (abs_add_le _ _).trans (add_le_add (he_in k₀) (hbd _))
  have hsum : ph.coeffs ⟨k₀.val, k₀.isLt.trans_le hp⟩ =
      ((((q / p_msg : ℕ) : ℤ) * (μ'.val : ℤ) +
        ((e_in k₀ - shift) + e_out.coeffs ⟨k₀.val, k₀.isLt.trans_le hp⟩) : ℤ) : ZMod q) := by
    rw [hph k₀, coeffs_mapPoly, Int.coe_castRingHom]
    have hsplit : ((((q / p_msg : ℕ) : ℤ) * ((msgs k₀).val : ℤ) + e_in k₀ : ℤ) : ZMod q) =
        (((q / p_msg : ℕ) : ℤ) * ((msgs k₀).val : ℤ) + shift : ZMod q) +
          ((e_in k₀ - shift : ℤ) : ZMod q) := by
      push_cast
      ring
    rw [hsplit, hshift_eq]
    push_cast
    ring
  rw [hsum, Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hE (by linarith [hdec])]
  exact hne

/-! ### 3. Direct LWE-to-CRT-Slot BFV Packing Game -/

/-- Probabilistic decoding-failure game for direct `LWE → CRT-slot` BFV packing
`lwePackSlotsPubFuncKS`: samples `s_in`, `S`, `pksk` from `pubFuncKSKeyLaw`, uniform LWE masks, and
scalar errors from `inErrLaw` for all `2 ^ m` slots, encrypts `u row col` at scale `BFV.delta q t`,
runs `lwePackSlotsPubFuncKS`, decrypts with `BFV.decrypt t S` and `SlotBatching.batchEquiv`, and
checks whether any slot differs from `u`. -/
@[expose] noncomputable def lwePackSlotsPubFuncKSFailureGame {m n t q ℓ : ℕ} [Fact t.Prime]
    [NeZero q] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b : ℕ)
    (secretInLaw : PMF (Fin n → ZMod q)) (secretOutLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (kskErrLaw : PMF (Negacyclic ℤ (2 ^ m))) (inErrLaw : PMF ℤ)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) : Game := do
  let s_in ← secretInLaw
  let S ← secretOutLaw
  let pksk ← pubFuncKSKeyLaw (ℓ := ℓ) b S s_in kskErrLaw
  let a ← Probability.PMF.uniformOfFintype (Fin 2 → Fin (2 ^ m / 2) → Fin n → ZMod q)
  let e_in ← Probability.PMF.piFin fun _ : Fin (2 ^ m) => inErrLaw
  let cts (row : Fin 2) (col : Fin (2 ^ m / 2)) :=
    lweEncrypt s_in (a row col)
      ((((BFV.delta q t : ℤ) * ((u row col).val : ℤ) +
        e_in (slotIndexEquiv hm (row, col)) : ℤ) : ZMod q))
  let ct_out := lwePackSlotsPubFuncKS hm ζ hprim b pksk cts
  pure (decide (batchEquiv hm ζ hprim (BFV.decrypt t S ct_out) ≠ u))

private theorem toOuterMeasure_lwePackSlotsPubFuncKS_bind_le {m n t q ℓ B_ks B_in : ℕ}
    [Fact t.Prime] [NeZero q] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hdvd : t ∣ q) (b : ℕ) (hq_decomp : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (secretInLaw : PMF (Fin n → ZMod q)) (secretOutLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (kskErrLaw : PMF (Negacyclic ℤ (2 ^ m))) (inErrLaw : PMF ℤ)
    (shift : ℤ) (u u' : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hshift_eq : ∀ row col,
      (((BFV.delta q t : ℤ) * ((u row col).val : ℤ) + shift : ℤ) : ZMod q) =
        (((BFV.delta q t : ℤ) * ((u' row col).val : ℤ) : ℤ) : ZMod q))
    (hdec : 2 * (t * (2 ^ m * (t / 2) * B_in + n * ℓ * 2 ^ m * (2 ^ b - 1) * B_ks)) < q)
    (δ_ks δ_in : ℝ≥0)
    (hks : n ≠ 0 → kskErrLaw.toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ks : ℤ)} ≤ δ_ks)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e - shift| ≤ (B_in : ℤ)} ≤ δ_in)
    (ev : Set Bool) (pred : (Fin 2 → Fin (2 ^ m / 2) → ZMod t) → Bool)
    (hclean : pred u' ∉ ev) :
    ((do
      let s_in ← secretInLaw
      let S ← secretOutLaw
      let pksk ← pubFuncKSKeyLaw (ℓ := ℓ) b S s_in kskErrLaw
      let a ← Probability.PMF.uniformOfFintype (Fin 2 → Fin (2 ^ m / 2) → Fin n → ZMod q)
      let e_in ← Probability.PMF.piFin fun _ : Fin (2 ^ m) => inErrLaw
      let cts (row : Fin 2) (col : Fin (2 ^ m / 2)) :=
        lweEncrypt s_in (a row col)
          ((((BFV.delta q t : ℤ) * ((u row col).val : ℤ) +
            e_in (slotIndexEquiv hm (row, col)) : ℤ) : ZMod q))
      pure (pred (batchEquiv hm ζ hprim
        (BFV.decrypt t S (lwePackSlotsPubFuncKS hm ζ hprim b pksk cts))))).toOuterMeasure ev) ≤
      ↑((2 ^ m : ℝ≥0) * δ_in + ((n * ℓ : ℕ) : ℝ≥0) * δ_ks) := by
  have hin_all := toOuterMeasure_piFin_abs_le (k := 2 ^ m) inErrLaw B_in shift δ_in hin
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le secretInLaw _ ev fun s_in =>
    Cslib.Probability.PMF.toOuterMeasure_bind_le secretOutLaw _ ev fun S =>
    (toOuterMeasure_pubFuncKSKeyLaw_bind_le (ℓ := ℓ) b B_ks S s_in kskErrLaw δ_ks
      (fun hn _ _ => hks hn) ev _ (errRest := (2 ^ m : ℝ≥0) * δ_in) fun pksk ⟨e, he_pk, hbd_e⟩ =>
        Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ ev fun a =>
        (ThresholdFHE.toOuterMeasure_bind_tail_le _ _ _ ev hin_all (err := 0)
          fun e_in he_in => ?_).trans_eq (by simp)).trans_eq (by simp [add_comm])
  have hph_in : ∀ row col,
      (lweEncrypt s_in (a row col)
        ((((BFV.delta q t : ℤ) * ((u row col).val : ℤ) +
          e_in (slotIndexEquiv hm (row, col)) : ℤ) : ZMod q))).phase s_in =
        (((BFV.delta q t : ℤ) * ((u' row col).val : ℤ) +
          (e_in (slotIndexEquiv hm (row, col)) - shift) : ℤ) : ZMod q) := fun row col => by
    simp only [LWECiphertext.phase, lweEncrypt, add_sub_cancel_left]
    have hsplit : (((BFV.delta q t : ℤ) * ((u row col).val : ℤ) +
          e_in (slotIndexEquiv hm (row, col)) : ℤ) : ZMod q) =
        (((BFV.delta q t : ℤ) * ((u row col).val : ℤ) + shift : ℤ) : ZMod q) +
          ((e_in (slotIndexEquiv hm (row, col)) - shift : ℤ) : ZMod q) := by
      push_cast
      ring
    rw [hsplit, hshift_eq row col]
    push_cast
    ring
  have hres := bfv_batchEquiv_decrypt_lwePackSlotsPubFuncKS (B_ks := B_ks) (B_in := B_in) hm ζ hprim
    hdvd b hq_decomp S s_in pksk e (fun _ => he_pk) (fun _ => hbd_e) _ u' _ hph_in
    (fun _ _ => he_in _) hdec
  dsimp only
  rw [hres, show (pure _ : PMF Bool) = PMF.pure _ from rfl,
    PMF.toOuterMeasure_pure_apply, ite_eq_right hclean, ENNReal.coe_zero]

/-- Union bound on `lwePackSlotsPubFuncKSFailureGame`: under `1 ≤ m`, prime `t`, primitive
`2 * 2 ^ m`-th root `ζ : ZMod t`, and `t ∣ q`, guards `hq_decomp` and `hks` on `n ≠ 0` (with
`((n * ℓ : ℕ) : ℝ≥0) * δ_ks = 0` automatically at `n = 0`) and derives `NeZero q` from `hdec`. -/
theorem succProbability_lwePackSlotsPubFuncKSFailureGame_le {m n t q ℓ B_ks B_in : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hdvd : t ∣ q) (b : ℕ) (hq_decomp : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (secretInLaw : PMF (Fin n → ZMod q)) (secretOutLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (kskErrLaw : PMF (Negacyclic ℤ (2 ^ m))) (inErrLaw : PMF ℤ)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hdec : 2 * (t * (2 ^ m * (t / 2) * B_in + n * ℓ * 2 ^ m * (2 ^ b - 1) * B_ks)) < q)
    (δ_ks δ_in : ℝ≥0)
    (hks : n ≠ 0 → kskErrLaw.toOuterMeasure {e | ¬ ∀ r, |e.coeffs r| ≤ (B_ks : ℤ)} ≤ δ_ks)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (lwePackSlotsPubFuncKSFailureGame (ℓ := ℓ) hm ζ hprim b secretInLaw secretOutLaw kskErrLaw
      inErrLaw u).succProbability ≤
      (2 ^ m : ℝ≥0) * δ_in + ((n * ℓ : ℕ) : ℝ≥0) * δ_ks := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  unfold lwePackSlotsPubFuncKSFailureGame
  exact toOuterMeasure_lwePackSlotsPubFuncKS_bind_le (B_ks := B_ks) (B_in := B_in) hm ζ hprim hdvd b
    hq_decomp secretInLaw secretOutLaw kskErrLaw inErrLaw 0 u u (fun _ _ => by simp) hdec δ_ks δ_in
    hks (by simpa only [sub_zero] using hin) {true} (fun v => decide (v ≠ u)) (by simp)

/-- Independent sub-Gaussian key-tail specialization of
`succProbability_lwePackSlotsPubFuncKSFailureGame_le`, reusing
`RLWE.toOuterMeasure_polyOfCoeffLaw_le` with no positivity assumption on `σ_ks : ℝ≥0`. -/
theorem succProbability_lwePackSlotsPubFuncKSFailureGame_le_of_subgaussian
    {m n t q ℓ B_ks B_in : ℕ} [Fact t.Prime]
    {Ω_ks : Type*} [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hdvd : t ∣ q) (b : ℕ) (hq_decomp : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (secretInLaw : PMF (Fin n → ZMod q)) (secretOutLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin (2 ^ m) → PMF Ω_ks) (σ_ks : ℝ≥0)
    (hsub_ks : n ≠ 0 → ∀ r : Fin (2 ^ m),
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks r).toMeasure)
    (inErrLaw : PMF ℤ) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hdec : 2 * (t * (2 ^ m * (t / 2) * B_in + n * ℓ * 2 ^ m * (2 ^ b - 1) * B_ks)) < q)
    (δ_in : ℝ≥0)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (lwePackSlotsPubFuncKSFailureGame (ℓ := ℓ) hm ζ hprim b secretInLaw secretOutLaw
      ((Probability.PMF.pi μ_ks).map fun ω => Negacyclic.ofCoeffs fun r => val_ks (ω r))
      inErrLaw u).succProbability ≤
      (2 ^ m : ℝ≥0) * δ_in +
        Real.toNNReal (((n * ℓ * 2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) := by
  have h := succProbability_lwePackSlotsPubFuncKSFailureGame_le (B_ks := B_ks) (B_in := B_in) hm ζ
    hprim hdvd b hq_decomp secretInLaw secretOutLaw _ inErrLaw u hdec
    (Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
      (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2))))) δ_in
    (fun hn => toOuterMeasure_polyOfCoeffLaw_le μ_ks val_ks σ_ks B_ks (hsub_ks hn)) hin
  exact h.trans_eq (by rw [nat_mul_toNNReal_exp])

/-- Exact `= 1` failure of `lwePackSlotsPubFuncKSFailureGame` under a shifted input error
distribution: when key-switching errors are bounded on support and input errors shifted by
`shift : ℤ` steer all slots from `u` to `u' ≠ u`, the decoding-failure probability is `1`
(deriving `NeZero q` from `hdec`). -/
theorem succProbability_lwePackSlotsPubFuncKSFailureGame_shift_eq_one
    {m n t q ℓ B_ks B_in : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hdvd : t ∣ q) (b : ℕ) (u u' : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (hne : u' ≠ u)
    (shift : ℤ)
    (hshift_eq : ∀ row col,
      (((BFV.delta q t : ℤ) * ((u row col).val : ℤ) + shift : ℤ) : ZMod q) =
        (((BFV.delta q t : ℤ) * ((u' row col).val : ℤ) : ℤ) : ZMod q))
    (hq_decomp : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (secretInLaw : PMF (Fin n → ZMod q)) (secretOutLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (kskErrLaw : PMF (Negacyclic ℤ (2 ^ m))) (inErrLaw : PMF ℤ)
    (hdec : 2 * (t * (2 ^ m * (t / 2) * B_in + n * ℓ * 2 ^ m * (2 ^ b - 1) * B_ks)) < q)
    (hks_supp : n ≠ 0 → ∀ e ∈ kskErrLaw.support, ∀ r : Fin (2 ^ m), |e.coeffs r| ≤ (B_ks : ℤ))
    (hin_supp : ∀ e ∈ inErrLaw.support, |e - shift| ≤ (B_in : ℤ)) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (lwePackSlotsPubFuncKSFailureGame (ℓ := ℓ) hm ζ hprim b secretInLaw secretOutLaw kskErrLaw
      inErrLaw u).succProbability = 1 := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold lwePackSlotsPubFuncKSFailureGame
  exact (toOuterMeasure_lwePackSlotsPubFuncKS_bind_le (B_ks := B_ks) (B_in := B_in) hm ζ hprim hdvd
    b hq_decomp secretInLaw secretOutLaw kskErrLaw inErrLaw shift u u' hshift_eq hdec 0 0
    (fun hn => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hks_supp hn))
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hin_supp) {false} (fun v => decide (v ≠ u))
    (by simp [hne])).trans_eq (by simp)

/-! ### 4. Concrete Non-Vacuous and Boundary Witnesses -/

private def pfksCoinVal (b : Bool) : ℤ := if b then 1 else -1

private theorem pfksCoinVal_abs (b : Bool) : |pfksCoinVal b| ≤ (1 : ℤ) := by
  cases b <;> decide

private noncomputable def pfksCoin : PMF ℤ :=
  (Probability.PMF.uniformOfFintype Bool).map pfksCoinVal

private theorem pfksCoin_supp {e : ℤ} (he : e ∈ pfksCoin.support) : |e| ≤ (1 : ℤ) := by
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  exact pfksCoinVal_abs b

private noncomputable def pfksKeyCoin (d : ℕ) : PMF (Negacyclic ℤ d) :=
  (Probability.PMF.pi fun _ : Fin d => Probability.PMF.uniformOfFintype Bool).map
    fun ω => Negacyclic.ofCoeffs fun r => pfksCoinVal (ω r)

private theorem pfksKeyCoin_supp {d : ℕ} {e : Negacyclic ℤ d} (he : e ∈ (pfksKeyCoin d).support) :
    ∀ r : Fin d, |e.coeffs r| ≤ (1 : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  intro r
  simpa only [Negacyclic.coeffs_ofCoeffs] using pfksCoinVal_abs (ω r)

-- W1a: Closed non-degenerate sub-Gaussian witnesses (`σ = 1 > 0`, threshold `15`,
-- `Real.exp_le_half_pow 128`) proving `succProbability < 1` for both
-- `lwePackPubFuncKSFailureGame` (`p = 4, d = 8, n = 2, p_msg = 4, q = 2 ^ 20, b = 2, ℓ = 10`) and
-- `lwePackSlotsPubFuncKSFailureGame` (`m = 2, t = 17, ζ = 2, q = 17 * 2 ^ 20, b = 4, ℓ = 7`).
private example :
    let sH : Fin 2 → ZMod (2 ^ 20) := ![3, -2]
    let SH : Negacyclic (ZMod (2 ^ 20)) 8 := Negacyclic.negacyclicX
    let msgsH : Fin 4 → ZMod 4 := ![1, 2, 3, 0]
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
    let sS : Fin 2 → ZMod (17 * 2 ^ 20) := ![3, -2]
    let SS : Negacyclic (ZMod (17 * 2 ^ 20)) (2 ^ 2) := Negacyclic.negacyclicX
    let uS : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 :=
      fun row col => ((2 * row.val + col.val + 1 : ℕ) : ZMod 17)
    (lwePackPubFuncKSFailureGame (ℓ := 10) (by decide : 4 ≤ 8) 2
      (PMF.pure sH) (PMF.pure SH) (pfksKeyCoin 8) pfksCoin msgsH).succProbability < 1 ∧
    (lwePackSlotsPubFuncKSFailureGame (ℓ := 7) (by decide : 1 ≤ 2) (2 : ZMod 17) hprim 4
      (PMF.pure sS) (PMF.pure SS) (pfksKeyCoin (2 ^ 2)) pfksCoin uS).succProbability < 1 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
    negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
  have hexp : Real.exp (-((15 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ 128 :=
    Real.exp_le_half_pow 128 (by norm_num)
  have htail (c : ℕ) (hc : (c : ℝ) * 2 * (1 / 2 : ℝ) ^ 128 < 1) :
      Real.toNNReal ((c : ℝ) *
        (2 * Real.exp (-((15 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ (by positivity)]
    have hmul : (c : ℝ) * (2 * Real.exp (-((15 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))) ≤
        (c : ℝ) * (2 * (1 / 2 : ℝ) ^ 128) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by norm_num)) (Nat.cast_nonneg c)
    simp only [NNReal.coe_one, one_pow, mul_one] at hmul ⊢
    linarith
  have hH := succProbability_lwePackPubFuncKSFailureGame_le_of_subgaussian
    (n := 2) (d := 8) (q := 2 ^ 20) (ℓ := 10) (p := 4) (p_msg := 4) (B_ks := 15) (B_in := 1) 2
    (by decide) (fun _ _ _ => by norm_num) (PMF.pure ![3, -2]) (PMF.pure Negacyclic.negacyclicX)
    pfksCoinVal (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) pfksCoin ![1, 2, 3, 0]
    (fun _ _ => by norm_num) 0 (fun _ _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp
      fun _ => pfksCoin_supp)
  have hS := succProbability_lwePackSlotsPubFuncKSFailureGame_le_of_subgaussian
    (m := 2) (n := 2) (t := 17) (q := 17 * 2 ^ 20) (ℓ := 7) (B_ks := 15) (B_in := 1)
    (by decide) (2 : ZMod 17) hprim (dvd_mul_right 17 _) 4 (fun _ => by norm_num)
    (PMF.pure ![3, -2]) (PMF.pure Negacyclic.negacyclicX)
    pfksCoinVal (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) pfksCoin
    (fun row col => ((2 * row.val + col.val + 1 : ℕ) : ZMod 17)) (by norm_num) 0
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ => pfksCoin_supp)
  simp only [mul_zero, zero_add] at hH hS
  exact ⟨hH.trans_lt (htail 160 (by norm_num)), hS.trans_lt (htail 56 (by norm_num))⟩

-- W1b: Closed exact `succProbability = 1` shifted-error negative witnesses for both
-- `lwePackPubFuncKSFailureGame` (`p = 4, d = 8, n = 2, p_msg = 4, q = 2 ^ 20`, shifting by
-- `q / 4 = 2 ^ 18`) and `lwePackSlotsPubFuncKSFailureGame` (`m = 2, t = 17, q = 17 * 2 ^ 20`,
-- shifting by `BFV.delta q 17 = 2 ^ 20`).
private example :
    let sH : Fin 2 → ZMod (2 ^ 20) := ![3, -2]
    let SH : Negacyclic (ZMod (2 ^ 20)) 8 := Negacyclic.negacyclicX
    let msgsH : Fin 4 → ZMod 4 := ![0, 1, 2, 3]
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
    let sS : Fin 2 → ZMod (17 * 2 ^ 20) := ![3, -2]
    let SS : Negacyclic (ZMod (17 * 2 ^ 20)) (2 ^ 2) := Negacyclic.negacyclicX
    let uS : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 :=
      fun row col => ((2 * row.val + col.val : ℕ) : ZMod 17)
    (lwePackPubFuncKSFailureGame (ℓ := 10) (by decide : 4 ≤ 8) 2
      (PMF.pure sH) (PMF.pure SH) (pfksKeyCoin 8)
      (pfksCoin.map (· + ((2 ^ 20 / 4 : ℕ) : ℤ))) msgsH).succProbability = 1 ∧
    (lwePackSlotsPubFuncKSFailureGame (ℓ := 7) (by decide : 1 ≤ 2) (2 : ZMod 17) hprim 4
      (PMF.pure sS) (PMF.pure SS) (pfksKeyCoin (2 ^ 2))
      (pfksCoin.map (· + (BFV.delta (17 * 2 ^ 20) 17 : ℤ))) uS).succProbability = 1 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
    negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
  let uS : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 :=
    fun row col => ((2 * row.val + col.val : ℕ) : ZMod 17)
  let uS' : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 :=
    fun row col => ((2 * row.val + col.val + 1 : ℕ) : ZMod 17)
  refine ⟨?_, ?_⟩
  · exact succProbability_lwePackPubFuncKSFailureGame_shift_eq_one
      (n := 2) (d := 8) (q := 2 ^ 20) (ℓ := 10) (p := 4) (p_msg := 4) (B_ks := 1) (B_in := 1) 2
      (by decide) 0 (1 : ZMod 4) ![0, 1, 2, 3] (by decide) ((2 ^ 20 / 4 : ℕ) : ℤ) (by decide)
      (fun _ => by norm_num) (PMF.pure ![3, -2]) (PMF.pure Negacyclic.negacyclicX) (pfksKeyCoin 8)
      (pfksCoin.map (· + ((2 ^ 20 / 4 : ℕ) : ℤ))) (by norm_num)
      (fun _ _ he => pfksKeyCoin_supp he)
      fun _ he => by
        obtain ⟨e0, he0, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
        simpa only [add_sub_cancel_right, Nat.cast_one] using pfksCoin_supp he0
  · exact succProbability_lwePackSlotsPubFuncKSFailureGame_shift_eq_one
      (m := 2) (n := 2) (t := 17) (q := 17 * 2 ^ 20) (ℓ := 7) (B_ks := 1) (B_in := 1)
      (by decide) (2 : ZMod 17) hprim (dvd_mul_right 17 _) 4 uS uS'
      (fun h => by
        have := congrFun (congrFun h 0) ⟨0, by decide⟩
        norm_num [uS, uS'] at this)
      (BFV.delta (17 * 2 ^ 20) 17 : ℤ)
      (fun row col => by
        fin_cases row <;> fin_cases col <;> decide)
      (fun _ => by norm_num) (PMF.pure ![3, -2]) (PMF.pure Negacyclic.negacyclicX)
      (pfksKeyCoin (2 ^ 2)) (pfksCoin.map (· + (BFV.delta (17 * 2 ^ 20) 17 : ℤ))) (by norm_num)
      (fun _ _ he => pfksKeyCoin_supp he)
      fun _ he => by
        obtain ⟨e0, he0, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
        simpa only [add_sub_cancel_right, Nat.cast_one] using pfksCoin_supp he0

-- W2: Strictly closed boundary witnesses (`p = 0`, `p_msg = 1`, and `n = 0` with nonzero
-- `δ_ks = 1` confirming the `n ≠ 0 →` guard drops `δ_ks` cleanly). The `p = 0` and `p_msg = 1`
-- instantiations also pass nonzero `δ_ks = 1, δ_in = 1`.
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
    (lwePackPubFuncKSFailureGame (n := 1) (d := 4) (q := 16) (ℓ := 1) (p := 0) (p_msg := 4)
      (by decide) 1 (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) Fin.elim0).succProbability
      ≤ 0 ∧
    (lwePackPubFuncKSFailureGame (n := 1) (d := 4) (q := 16) (ℓ := 1) (p := 2) (p_msg := 1)
      (by decide) 1 (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0)
      (fun _ => 0)).succProbability ≤ 0 ∧
    (lwePackPubFuncKSFailureGame (n := 0) (d := 4) (q := 16) (ℓ := 0) (p := 2) (p_msg := 4)
      (by decide) 0 (PMF.pure Fin.elim0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0)
      (fun _ => 0)).succProbability ≤ 0 ∧
    (lwePackSlotsPubFuncKSFailureGame (m := 2) (n := 0) (t := 17) (q := 17 * 2 ^ 4) (ℓ := 0)
      (by decide) (2 : ZMod 17) hprim 0 (PMF.pure Fin.elim0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0)
      (fun _ _ => 0)).succProbability ≤ 0 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
    negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [ne_eq, not_true_eq_false, false_and, ↓reduceIte] using
      succProbability_lwePackPubFuncKSFailureGame_le (B_ks := 0) (B_in := 0) (n := 1) (d := 4)
        (q := 16) (ℓ := 1) (p := 0) (p_msg := 4) 1 (by decide) (fun h _ _ => (h rfl).elim)
        (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) Fin.elim0 (fun h _ => (h rfl).elim)
        1 1 (fun h _ _ => (h rfl).elim) (fun h _ => (h rfl).elim)
  · simpa only [ne_eq, not_true_eq_false, and_false, ↓reduceIte] using
      succProbability_lwePackPubFuncKSFailureGame_le (B_ks := 0) (B_in := 0) (n := 1) (d := 4)
        (q := 16) (ℓ := 1) (p := 2) (p_msg := 1) 1 (by decide) (fun _ h _ => (h rfl).elim)
        (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (fun _ => 0) (fun _ h => (h rfl).elim)
        1 1 (fun _ h _ => (h rfl).elim) (fun _ h => (h rfl).elim)
  · exact (succProbability_lwePackPubFuncKSFailureGame_le (B_ks := 0) (B_in := 0) (n := 0) (d := 4)
        (q := 16) (ℓ := 0) (p := 2) (p_msg := 4) 0 (by decide) (fun _ _ h => (h rfl).elim)
        (PMF.pure Fin.elim0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (fun _ => 0)
        (fun _ _ => by norm_num) 1 0 (fun _ _ h => (h rfl).elim)
        (fun _ _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ he => by
          rw [PMF.support_pure] at he
          rw [Set.mem_singleton_iff.mp he]
          simp)).trans_eq (by simp)
  · exact (succProbability_lwePackSlotsPubFuncKSFailureGame_le (B_ks := 0) (B_in := 0) (m := 2)
        (n := 0) (t := 17) (q := 17 * 2 ^ 4) (ℓ := 0) (by decide) (2 : ZMod 17) hprim
        (dvd_mul_right 17 _) 0 (fun h => (h rfl).elim) (PMF.pure Fin.elim0) (PMF.pure 0)
        (PMF.pure 0) (PMF.pure 0) (fun _ _ => 0) (by norm_num) 1 0 (fun h => (h rfl).elim)
        (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ he => by
          rw [PMF.support_pure] at he
          rw [Set.mem_singleton_iff.mp he]
          simp)).trans_eq (by simp)

end Cslib.Crypto.RLWE.TFHE
