/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.Bootstrap
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Game and Sub-Gaussian Bounds for BFV Bootstrapping

Extends `CslibFrontier/Crypto/Computational/RLWE/BFV/Bootstrap.lean` with a key-sampling law, a
probabilistic decoding-error game, generic tail union bounds, sub-Gaussian coefficient tail
specialization, and exact `= 1` MSB-shift sharpness for full-polynomial BFV bootstrapping
(background: [FanVercauteren2012], [Gentry2009], [GentryHaleviSmart2012b], [Hoeffding1963],
[Vershynin2018]):

1. **Key sampling and decoding-error game** (`bfvBootstrapKeyLaw`,
   `bfvBootstrapDecodeErrorGame`): samples the base-`2 ^ P.b` relinearization key via
   `RLWE.kskLaw` and the `d` per-coefficient bootstrapping ciphertexts via `Probability.PMF.pi`
   and `BFV.ciphertextLaw` (with uniform masks and independent integer error laws, conditional on
   the secrets `(s_in, s_out)`), pairs them with a sampled input ciphertext encrypting `m` modulo
   `p ^ e` via `BFV.ciphertextLaw`, runs `bfvBootstrap`, and checks whether
   `BFV.decrypt (p ^ e) (castPoly s_out)` disagrees with `m`.
2. **Generic five-tail union bound and sub-Gaussian specialization**
   (`succProbability_bfvBootstrapDecodeErrorGame_le`,
   `succProbability_bfvBootstrapDecodeErrorGame_le_of_subgaussian`): bounds the failure
   probability by `δ_s_in + δ_s_out + δ_in + P.ksLen * δ_rlk + d * δ_bk` via
   `bfvBootstrap_decrypt_eq` under `p ^ (e + r) ∣ Q`, the modulus-switching margin `hmargin`, and
   `2 * p ^ e * bfvBootstrapNoise d Q p e r B_bk P < Q`, and specializes to independent sub-Gaussian
   integer coefficient laws via `RLWE.toOuterMeasure_polyOfCoeffLaw_le`.
3. **Exact `= 1` MSB-shift sharpness**
   (`succProbability_bfvBootstrapDecodeErrorGame_shift_eq_one`): shifting any bounded input error
   law by `(delta q_in (p ^ e) : ℤ) • (1 : Negacyclic ℤ d)` when `0 < e` and `[NeZero d]` causes
   `bfvBootstrap` to recover `m + 1 ≠ m` on every supported draw (for all `q_in`, including
   `p ^ e ∣ q_in`), forcing failure probability exactly `1`.

## Scope

* Complements `CslibFrontier/Crypto/Computational/RLWE/BFV/Bootstrap.lean` (deterministic
  full-polynomial BFV bootstrapping and worst-case `ℓ_∞` noise bound `bfvBootstrapNoise`),
  `CslibFrontier/Crypto/Computational/RLWE/BFV/Leveled.lean` (leveled BFV circuit failure without
  bootstrapping), and `CslibFrontier/Crypto/Computational/RLWE/BFV/RNSNoise.lean` (pure-RNS BFV
  decoding-error games without bootstrapping).
* Both self-bootstrapping (`secretOutLaw = PMF.pure`, giving `δ_s_out = 0` whenever
  `B_s ≤ P.secretBd`) and key-switching bootstrapping (arbitrary
  `secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d)` with conditional tail `δ_s_out` on
  `P.secretBd`) are covered. Conditional on `(s_in, s_out)`, the masks and integer errors of
  `rlk`, `bk`, and `ct_in` are sampled independently.
* Noise propagation feeds entrywise `ℓ_∞` tails into the deterministic worst-case margin `hmargin`
  (unsatisfiable when `r = 0`, or when `p = 2` and `r = 1`) and `bfvBootstrapNoise` envelope.
* Sub-Gaussian theorems require no positivity side condition on `σ_s, σ_in, σ_rlk, σ_bk : ℝ≥0`:
  at `σ = 0`, Lean's division-by-zero convention yields `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`,
  giving a valid (trivial) upper bound matching `HasSubgaussianMGF`.
* Computational circular-security reductions, variance/central-limit noise propagation, RNS/NTT
  bootstrapping, and packed-slot `CoeffToSlot` / `SlotToCoeff` transforms are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.bfvBootstrapKeyLaw`: joint sampling law of the unscaled base-`2 ^ P.b`
  relinearization key and `d` per-coefficient bootstrapping ciphertexts via `RLWE.kskLaw` and
  `BFV.ciphertextLaw`.
* `Cslib.Crypto.RLWE.BFV.bfvBootstrapDecodeErrorGame`: probabilistic decoding-error game running
  `bfvBootstrap` and `BFV.decrypt` on sampled secrets, bootstrapping keys, and input ciphertext.

## Main results

* `Cslib.Crypto.RLWE.BFV.succProbability_bfvBootstrapDecodeErrorGame_le`: five-tail union bound
  `δ_s_in + δ_s_out + δ_in + P.ksLen * δ_rlk + d * δ_bk` on `bfvBootstrapDecodeErrorGame`.
* `Cslib.Crypto.RLWE.BFV.succProbability_bfvBootstrapDecodeErrorGame_le_of_subgaussian`:
  exponential sub-Gaussian tail specialization for independent coefficient error laws.
* `Cslib.Crypto.RLWE.BFV.succProbability_bfvBootstrapDecodeErrorGame_shift_eq_one`: exact `= 1`
  MSB-shift sharpness under input error shift `(delta q_in (p ^ e) : ℤ) • (1 : Negacyclic ℤ d)`.

## References

Background references only.

* [Junfeng Fan and Frederik Vercauteren, *Somewhat Practical Fully Homomorphic Encryption*,
  Cryptology ePrint Archive, Paper 2012/144, 2012][FanVercauteren2012].
* [Craig Gentry, *Fully Homomorphic Encryption Using Ideal Lattices*, Proceedings of the
  Forty-First Annual ACM Symposium on Theory of Computing, STOC '09, pp. 169--178, ACM,
  2009][Gentry2009].
* [Craig Gentry, Shai Halevi, and Nigel P. Smart, *Homomorphic Evaluation of the AES Circuit*,
  Advances in Cryptology -- CRYPTO 2012, Lecture Notes in Computer Science, vol. 7417,
  pp. 850--867, Springer, 2012 (full version: Cryptology ePrint Archive, Paper
  2012/099)][GentryHaleviSmart2012b].
* [Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of
  the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963][Hoeffding1963].
* [Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47, Cambridge
  University Press, 2018][Vershynin2018].
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Probability ProbabilityTheory
open scoped NNReal

/-! ### 1. Key-Sampling Law and Decoding-Error Game -/

/-- Joint sampling law of BFV bootstrapping keys `(rlk, bk)` under secrets `(s_in, s_out)` at
modulus `Q`, gadget parameters `P`, and extended plaintext modulus `p ^ (e + r)`: samples an
unscaled base-`2 ^ P.b` relinearization key `rlk` for `castPoly s_out ^ 2 → castPoly s_out` via
`RLWE.kskLaw` with integer errors from `rlkErrLaw`, and independently samples `d` per-coefficient
bootstrapping ciphertexts `bk j` encrypting `(s_in.coeffs j : ZMod (p ^ (e + r))) • 1` via
`BFV.ciphertextLaw` with integer errors from `bkErrLaw`. -/
@[expose] noncomputable def bfvBootstrapKeyLaw {d : ℕ} (Q : ℕ) [NeZero Q]
    (p e r : ℕ) (P : LeveledParams Q) (s_in s_out : Negacyclic ℤ d)
    (rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d)) :
    PMF (KeySwitchKey d Q P.ksLen × (Fin d → Ciphertext d Q)) := do
  let sOut : Negacyclic (ZMod Q) d := castPoly s_out
  let rlk ← kskLaw P.ksLen P.b (rlkErrLaw.map (castPoly (q := Q))) sOut (sOut ^ 2)
  let bk ← Probability.PMF.pi fun j : Fin d =>
    ciphertextLaw (PMF.pure sOut) (bkErrLaw.map (castPoly (q := Q)))
      ((s_in.coeffs j : ZMod (p ^ (e + r))) • (1 : Negacyclic (ZMod (p ^ (e + r))) d))
  return (rlk, bk)

/-- Probabilistic decoding-error game for full-polynomial BFV bootstrapping: samples `s_in` from
`secretInLaw`, `s_out` from `secretOutLaw s_in` (supporting both self-bootstrapping via `PMF.pure`
and key-switching bootstrapping via an independent law), keys `(rlk, bk)` from
`bfvBootstrapKeyLaw`, and a BFV ciphertext `ct_in` encrypting `m` modulo `p ^ e` under
`castPoly s_in` via `BFV.ciphertextLaw` with integer error from `inErrLaw`; runs `bfvBootstrap`
and returns `true` iff `BFV.decrypt (p ^ e) (castPoly s_out)` disagrees with `m`. -/
@[expose] noncomputable def bfvBootstrapDecodeErrorGame {d : ℕ} (q_in Q : ℕ)
    [NeZero q_in] [NeZero Q] (p e r : ℕ) (P : LeveledParams Q)
    (secretInLaw : PMF (Negacyclic ℤ d))
    (secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d))
    (inErrLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod (p ^ e)) d) : Game := do
  let s_in ← secretInLaw
  let s_out ← secretOutLaw s_in
  let (rlk, bk) ← bfvBootstrapKeyLaw Q p e r P s_in s_out rlkErrLaw bkErrLaw
  let ct_in ← ciphertextLaw (PMF.pure (castPoly s_in)) (inErrLaw.map (castPoly (q := q_in))) m
  let ct_out := bfvBootstrap p e r P rlk bk ct_in
  return decide (decrypt (p ^ e) (castPoly s_out) ct_out ≠ m)

/-! ### 2. Private Tail, Margin, and Shift Helpers -/

private theorem hmargin_of_linf {d q_in p e r B_s B_in : ℕ} {s_in : Negacyclic ℤ d}
    (hs : ∀ k, |s_in.coeffs k| ≤ (B_s : ℤ))
    (hmargin :
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + (d : ℚ) * B_s) / 2 ≤ ((p ^ r - 1) / 2 : ℕ)) :
    (p ^ (e + r) : ℚ) / q_in * B_in +
      ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
      (1 + ∑ l : Fin d, |(s_in.coeffs l : ℚ)|) / 2 ≤ ((p ^ r - 1) / 2 : ℕ) := by
  have hsum : ∑ l : Fin d, |(s_in.coeffs l : ℚ)| ≤ (d : ℚ) * B_s :=
    (Finset.sum_le_sum fun l _ => by
      have hl : |(s_in.coeffs l : ℚ)| ≤ (B_s : ℚ) := by exact_mod_cast hs l
      exact hl).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  linarith

private theorem toOuterMeasure_bfvBootstrapGame_bind_le
    {d q_in Q p e r B_s B_in B_bk : ℕ} [NeZero q_in] [NeZero Q] (P : LeveledParams Q)
    (secretInLaw : PMF (Negacyclic ℤ d))
    (secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d))
    (inErrLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d)) (ev : Set Bool)
    (δ_s_in δ_s_out δ_in δ_rlk δ_bk : ℝ≥0)
    (hs_in : secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ δ_s_in)
    (hs_out : ∀ s_in, (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (secretOutLaw s_in).toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (P.secretBd : ℤ)} ≤ δ_s_out)
    (hin : inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrlk : rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ P.kskBd} ≤ δ_rlk)
    (hbk : bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ δ_bk)
    (pred : Negacyclic ℤ d → Negacyclic ℤ d → KeySwitchKey d Q P.ksLen →
      (Fin d → Ciphertext d Q) → Negacyclic (ZMod q_in) d → Negacyclic ℤ d → Bool)
    (hgood : ∀ s_in s_out rlk bk a e_in,
      (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (∀ k, |s_out.coeffs k| ≤ (P.secretBd : ℤ)) →
      (∃ e_rlk : Fin P.ksLen → Negacyclic ℤ d,
        IsKSK P.b (castPoly s_out) (castPoly s_out ^ 2) rlk e_rlk ∧
        ∀ j k, |(e_rlk j).coeffs k| ≤ P.kskBd) →
      (∃ e_bk : Fin d → Negacyclic ℤ d,
        (∀ j, PhaseRel (p ^ (e + r)) (castPoly s_out) (bk j)
          (plainLift ((s_in.coeffs j : ZMod (p ^ (e + r))) •
            (1 : Negacyclic (ZMod (p ^ (e + r))) d))) (e_bk j)) ∧
        ∀ j k, |(e_bk j).coeffs k| ≤ (B_bk : ℤ)) →
      (∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)) →
      pred s_in s_out rlk bk a e_in ∉ ev) :
    (secretInLaw.bind fun s_in =>
      (secretOutLaw s_in).bind fun s_out =>
        (bfvBootstrapKeyLaw Q p e r P s_in s_out rlkErrLaw bkErrLaw).bind fun keys =>
          (PMF.uniformOfFintype (Negacyclic (ZMod q_in) d)).bind fun a =>
            inErrLaw.bind fun e_in =>
              PMF.pure (pred s_in s_out keys.1 keys.2 a e_in)).toOuterMeasure ev ≤
      ((δ_s_in + δ_s_out + δ_in + (P.ksLen : ℝ≥0) * δ_rlk + (d : ℝ≥0) * δ_bk : ℝ≥0) :
        ENNReal) := by
  have hsum :
      ((δ_s_in + δ_s_out + δ_in + (P.ksLen : ℝ≥0) * δ_rlk + (d : ℝ≥0) * δ_bk : ℝ≥0) :
        ENNReal) =
      (δ_s_in : ENNReal) + ((δ_s_out : ENNReal) +
        ((((P.ksLen : ℝ≥0) * δ_rlk : ℝ≥0) : ENNReal) +
          ((((d : ℝ≥0) * δ_bk : ℝ≥0) : ENNReal) + (δ_in : ENNReal)))) := by
    simp only [ENNReal.coe_add]
    ac_rfl
  rw [hsum]
  refine (PMF.toOuterMeasure_bind_le_add secretInLaw _ _ ev _ fun s_in _ hsi => ?_).trans
    (add_le_add hs_in le_rfl)
  refine (PMF.toOuterMeasure_bind_le_add (secretOutLaw s_in) _ _ ev _ fun s_out _ hso => ?_).trans
    (add_le_add (hs_out s_in (not_not.mp hsi)) le_rfl)
  simp only [bfvBootstrapKeyLaw, kskLaw, ciphertextLaw_eq_encrypt, pmf_norm]
  refine (PMF.toOuterMeasure_bind_le_add _ _ _ ev _ fun f_rlk _ hrlk_ok => ?_).trans
    (add_le_add (toOuterMeasure_pi_bind_err_bad_le
      (fun _ => PMF.uniformOfFintype _) rlkErrLaw P.kskBd hrlk
      (fun j a e_j => (a, a * castPoly s_out +
        (2 ^ (j.val * P.b) : ZMod Q) • (castPoly s_out) ^ 2 + castPoly e_j))
      (fun j c e_j => (⟨c.1, c.2⟩ : Ciphertext d Q).phase (castPoly s_out) =
        (2 ^ (j.val * P.b) : ZMod Q) • (castPoly s_out) ^ 2 + castPoly e_j)
      fun j a e_j => by
        simp only [Ciphertext.phase]
        ring) le_rfl)
  refine (PMF.toOuterMeasure_bind_le_add _ _ _ ev _ fun bk _ hbk_ok => ?_).trans
    (add_le_add (toOuterMeasure_pi_bind_err_bad_le
      (fun _ => PMF.uniformOfFintype _) bkErrLaw B_bk hbk
      (fun j a e_j => encrypt (p ^ (e + r)) (castPoly s_out) a e_j
        ((s_in.coeffs j : ZMod (p ^ (e + r))) • (1 : Negacyclic (ZMod (p ^ (e + r))) d)))
      (fun j ct e_j => PhaseRel (p ^ (e + r)) (castPoly s_out) ct
        (plainLift ((s_in.coeffs j : ZMod (p ^ (e + r))) •
          (1 : Negacyclic (ZMod (p ^ (e + r))) d))) e_j)
      fun j a e_j => phase_encrypt (p ^ (e + r)) (castPoly s_out) a e_j _) le_rfl)
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
    (PMF.toOuterMeasure_bind_le_add inErrLaw _ _ ev 0 fun e_in _ hin_ok => ?_).trans
      (by simpa only [add_zero] using hin)
  choose e_rlk hrlk_ph hrlk_bd using not_not.mp hrlk_ok
  choose e_bk hbk_ph hbk_bd using not_not.mp hbk_ok
  have hnot := hgood s_in s_out ⟨fun j => ⟨(f_rlk j).1, (f_rlk j).2⟩⟩ bk a e_in (not_not.mp hsi)
    (not_not.mp hso) ⟨e_rlk, hrlk_ph, hrlk_bd⟩ ⟨e_bk, hbk_ph, hbk_bd⟩ (not_not.mp hin_ok)
  simp only [PMF.toOuterMeasure_pure_apply, ite_eq_right hnot, le_rfl]

private theorem encrypt_shift_phase {d q_in t B_in : ℕ} (ht : 1 < t)
    (s a : Negacyclic (ZMod q_in) d) (e_in : Negacyclic ℤ d)
    (m : Negacyclic (ZMod t) d) (he_in : ∀ k : Fin d, |e_in.coeffs k| ≤ (B_in : ℤ)) :
    let e_shift : Negacyclic ℤ d := (delta q_in t : ℤ) • (1 : Negacyclic ℤ d)
    let v' : Negacyclic ℤ d := e_in - ((q_in % t : ℕ) : ℤ) • addWrap m 1
    PhaseRel t s (encrypt t s a (e_in + e_shift) m) (plainLift (m + 1)) v' ∧
      ∀ k : Fin d, |v'.coeffs k| ≤ ((B_in + q_in % t : ℕ) : ℤ) := by
  have : NeZero t := ⟨by omega⟩
  have : Fact (1 < t) := ⟨ht⟩
  have h1 : plainLift (1 : Negacyclic (ZMod t) d) = 1 := by
    ext k
    simp only [coeffs_plainLift, Negacyclic.coeffs_one]
    split_ifs
    · exact_mod_cast ZMod.val_one t
    · simp
  have hph : (encrypt t s a (e_in + (delta q_in t : ℤ) • 1) m).phase s =
      (encrypt t s a e_in m + trivialCt t (plainLift (1 : Negacyclic (ZMod t) d))).phase s := by
    rw [phase_encrypt, Ciphertext.phase_add, phase_encrypt, phase_trivialCt, ← map_add, h1]
    congr 1
    abel
  have hadd := phase_add_noise_le (B₁ := B_in) (B₂ := 0) s (encrypt t s a e_in m)
    (trivialCt t (plainLift 1)) m 1 e_in 0 (phase_encrypt t s a e_in m)
    (phaseRel_trivialCt (plainLift 1)) he_in (by simp)
  simpa only [PhaseRel, hph, add_zero] using hadd

/-! ### 3. Five-Tail Union Bound, Sub-Gaussian Specialization, and MSB-Shift Sharpness -/

/-- Five-tail union bound for `bfvBootstrapDecodeErrorGame`: under prime `p`, `p ^ (e + r) ∣ Q`,
the modulus-switching margin `hmargin`, and `2 * p ^ e * bfvBootstrapNoise d Q p e r B_bk P < Q`,
the decoding-failure probability is at most
`δ_s_in + δ_s_out + δ_in + P.ksLen * δ_rlk + d * δ_bk`. The bound `hs_out` is conditioned on
`‖s_in‖_∞ ≤ B_s`, so self-bootstrapping (`secretOutLaw = PMF.pure`) gives `δ_s_out = 0` whenever
`B_s ≤ P.secretBd`. -/
theorem succProbability_bfvBootstrapDecodeErrorGame_le
    {d q_in Q p e r B_s B_in B_bk : ℕ} [NeZero q_in] [NeZero Q] (P : LeveledParams Q)
    (hp : p.Prime) (hdvd : p ^ (e + r) ∣ Q)
    (secretInLaw : PMF (Negacyclic ℤ d))
    (secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d))
    (inErrLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod (p ^ e)) d)
    (hmargin :
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + (d : ℚ) * B_s) / 2 ≤ ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * p ^ e * bfvBootstrapNoise d Q p e r B_bk P < Q)
    (δ_s_in δ_s_out δ_in δ_rlk δ_bk : ℝ≥0)
    (hs_in : secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ δ_s_in)
    (hs_out : ∀ s_in, (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (secretOutLaw s_in).toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (P.secretBd : ℤ)} ≤ δ_s_out)
    (hin : inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrlk : rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ P.kskBd} ≤ δ_rlk)
    (hbk : bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ δ_bk) :
    (bfvBootstrapDecodeErrorGame q_in Q p e r P secretInLaw secretOutLaw
      inErrLaw rlkErrLaw bkErrLaw m).succProbability ≤
      δ_s_in + δ_s_out + δ_in + (P.ksLen : ℝ≥0) * δ_rlk + (d : ℝ≥0) * δ_bk := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  simp only [bfvBootstrapDecodeErrorGame, ciphertextLaw_eq_encrypt, pmf_norm]
  refine toOuterMeasure_bfvBootstrapGame_bind_le (p := p) (e := e) (r := r) P
    secretInLaw secretOutLaw inErrLaw rlkErrLaw bkErrLaw {true}
    δ_s_in δ_s_out δ_in δ_rlk δ_bk hs_in hs_out hin hrlk hbk
    (fun s_in s_out rlk bk a e_in =>
      decide (decrypt (p ^ e) (castPoly s_out)
        (bfvBootstrap p e r P rlk bk (encrypt (p ^ e) (castPoly s_in) a e_in m)) ≠ m))
    fun s_in s_out rlk bk a e_in hsi hso ⟨e_rlk, hrlk_ok, he_rlk⟩ ⟨e_bk, hbk_ok, he_bk⟩ he_in => by
      have hdec := bfvBootstrap_decrypt_eq (NeZero.pos q_in) hp hdvd P s_in s_out rlk e_rlk hso
        hrlk_ok he_rlk bk e_bk hbk_ok he_bk (encrypt (p ^ e) (castPoly s_in) a e_in m) m e_in
        (phase_encrypt (p ^ e) (castPoly s_in) a e_in m) he_in (hmargin_of_linf hsi hmargin) hQ
      simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not, hdec]

/-- Sub-Gaussian tail specialization for `bfvBootstrapDecodeErrorGame`: when `s_in`, `e_in`, and
each entry of `rlk` and `bk` draw `d` independent sub-Gaussian integer coefficients with variance
proxies `σ_s ^ 2, σ_in ^ 2, σ_rlk ^ 2, σ_bk ^ 2`, failure probability is at most `δ_s_out` plus the
weighted sum of the four exponential coefficient tails. -/
theorem succProbability_bfvBootstrapDecodeErrorGame_le_of_subgaussian
    {d q_in Q p e r B_s B_in B_bk : ℕ} [NeZero q_in] [NeZero Q] (P : LeveledParams Q)
    {Ω_s Ω_in Ω_rlk Ω_bk : Type*}
    [Finite Ω_s] [Finite Ω_in] [Finite Ω_rlk] [Finite Ω_bk]
    [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    (hp : p.Prime) (hdvd : p ^ (e + r) ∣ Q)
    (μ_s : Fin d → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d)) (δ_s_out : ℝ≥0)
    (hs_out : ∀ s_in, (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (secretOutLaw s_in).toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (P.secretBd : ℤ)} ≤ δ_s_out)
    (μ_in : Fin d → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (μ_rlk : Fin d → PMF Ω_rlk) (val_rlk : Ω_rlk → ℤ) (σ_rlk : ℝ≥0)
    (μ_bk : Fin d → PMF Ω_bk) (val_bk : Ω_bk → ℤ) (σ_bk : ℝ≥0)
    (hsub_s : ∀ k : Fin d, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s k).toMeasure)
    (hsub_in : ∀ k : Fin d,
      HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in k).toMeasure)
    (hsub_rlk : ∀ k : Fin d,
      HasSubgaussianMGF (fun x => (val_rlk x : ℝ)) (σ_rlk ^ 2) (μ_rlk k).toMeasure)
    (hsub_bk : ∀ k : Fin d,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk k).toMeasure)
    (m : Negacyclic (ZMod (p ^ e)) d)
    (hmargin :
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + (d : ℚ) * B_s) / 2 ≤ ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * p ^ e * bfvBootstrapNoise d Q p e r B_bk P < Q) :
    (bfvBootstrapDecodeErrorGame q_in Q p e r P
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun k => val_s (ω k))
      secretOutLaw
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun k => val_in (ω k))
      ((Probability.PMF.pi μ_rlk).map fun ω => Negacyclic.ofCoeffs fun k => val_rlk (ω k))
      ((Probability.PMF.pi μ_bk).map fun ω => Negacyclic.ofCoeffs fun k => val_bk (ω k))
      m).succProbability ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
      δ_s_out +
      Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
      (P.ksLen : ℝ≥0) * Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((P.kskBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2)))) +
      (d : ℝ≥0) * Real.toNNReal ((d : ℝ) *
        (2 * Real.exp (-((B_bk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) :=
  succProbability_bfvBootstrapDecodeErrorGame_le P hp hdvd _ secretOutLaw _ _ _ m hmargin hQ
    _ δ_s_out _ _ _
    (toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s hsub_s)
    hs_out
    (toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_in hsub_in)
    (toOuterMeasure_polyOfCoeffLaw_le μ_rlk val_rlk σ_rlk P.kskBd hsub_rlk)
    (toOuterMeasure_polyOfCoeffLaw_le μ_bk val_bk σ_bk B_bk hsub_bk)

/-- Exact `= 1` MSB-shift sharpness for `bfvBootstrapDecodeErrorGame`: for every `0 < e` and
`[NeZero d]` (with no divisibility constraint between `p ^ e` and `q_in`), shifting any bounded
input error law by `(delta q_in (p ^ e) : ℤ) • (1 : Negacyclic ℤ d)` causes `bfvBootstrap` to
recover `m + 1 ≠ m` on every supported draw, forcing failure probability `1`. -/
theorem succProbability_bfvBootstrapDecodeErrorGame_shift_eq_one
    {d q_in Q p e r B_s B_in B_bk : ℕ} [NeZero d] [NeZero q_in] [NeZero Q] (P : LeveledParams Q)
    (hp : p.Prime) (he : 0 < e) (hdvd : p ^ (e + r) ∣ Q)
    (secretInLaw : PMF (Negacyclic ℤ d))
    (secretOutLaw : Negacyclic ℤ d → PMF (Negacyclic ℤ d))
    (inErrLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod (p ^ e)) d)
    (hmargin :
      (p ^ (e + r) : ℚ) / q_in * ((B_in + q_in % p ^ e : ℕ) : ℚ) +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + (d : ℚ) * B_s) / 2 ≤ ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * p ^ e * bfvBootstrapNoise d Q p e r B_bk P < Q)
    (hs_in : secretInLaw.toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (B_s : ℤ)} ≤ 0)
    (hs_out : ∀ s_in, (∀ k, |s_in.coeffs k| ≤ (B_s : ℤ)) →
      (secretOutLaw s_in).toOuterMeasure {s | ¬ ∀ k, |s.coeffs k| ≤ (P.secretBd : ℤ)} ≤ 0)
    (hin : inErrLaw.toOuterMeasure {e_in | ¬ ∀ k, |e_in.coeffs k| ≤ (B_in : ℤ)} ≤ 0)
    (hrlk : rlkErrLaw.toOuterMeasure {e_k | ¬ ∀ k, |e_k.coeffs k| ≤ P.kskBd} ≤ 0)
    (hbk : bkErrLaw.toOuterMeasure {e_b | ¬ ∀ k, |e_b.coeffs k| ≤ (B_bk : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ d := (delta q_in (p ^ e) : ℤ) • (1 : Negacyclic ℤ d)
    (bfvBootstrapDecodeErrorGame q_in Q p e r P secretInLaw secretOutLaw
      (inErrLaw.map (· + e_shift)) rlkErrLaw bkErrLaw m).succProbability = 1 := by
  intro e_shift
  have ht : 1 < p ^ e := one_lt_pow₀ hp.one_lt he.ne'
  have : Fact (1 < p ^ e) := ⟨ht⟩
  have hle : (bfvBootstrapDecodeErrorGame q_in Q p e r P secretInLaw secretOutLaw
      (inErrLaw.map (· + e_shift)) rlkErrLaw bkErrLaw m).toOuterMeasure {false} ≤ 0 := by
    simp only [bfvBootstrapDecodeErrorGame, ciphertextLaw_eq_encrypt]
    simp only [pmf_norm]
    refine (toOuterMeasure_bfvBootstrapGame_bind_le (p := p) (e := e) (r := r) P
      secretInLaw secretOutLaw inErrLaw rlkErrLaw bkErrLaw {false}
      0 0 0 0 0 hs_in hs_out hin hrlk hbk
      (fun s_in s_out rlk bk a e_in =>
        decide (decrypt (p ^ e) (castPoly s_out)
          (bfvBootstrap p e r P rlk bk (encrypt (p ^ e) (castPoly s_in) a (e_in + e_shift) m)) ≠
          m))
      fun s_in s_out rlk bk a e_in hsi hso ⟨e_rlk, hrlk_ok, he_rlk⟩ ⟨e_bk, hbk_ok, he_bk⟩
          he_in => by
        obtain ⟨hph, hbd⟩ := encrypt_shift_phase ht (castPoly s_in) a e_in m he_in
        have hdec := bfvBootstrap_decrypt_eq (NeZero.pos q_in) hp hdvd P s_in s_out rlk e_rlk hso
          hrlk_ok he_rlk bk e_bk hbk_ok he_bk _ (m + 1) _ hph hbd (hmargin_of_linf hsi hmargin) hQ
        have hne : m + 1 ≠ m := fun heq => by
          have h0 := congrArg (fun x : Negacyclic (ZMod (p ^ e)) d => x.coeffs ⟨0, NeZero.pos d⟩)
            (add_eq_left.mp heq)
          simp only [Negacyclic.coeffs_one, ↓reduceIte, Negacyclic.coeffs_zero,
            Pi.zero_apply] at h0
          exact one_ne_zero h0
        simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
        dsimp only [e_shift]
        rw [hdec]
        exact hne).trans (by simp)
  exact Game.succProbability_eq_one_of_toOuterMeasure_false_zero hle

/-! ### 4. Concrete Non-Degenerate `< 1` and `= 1` Witnesses -/

private noncomputable def witCoinPolyLaw : PMF (Negacyclic ℤ 2) :=
  (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun k => if ω k then 1 else -1

private theorem witCoinPolyLaw_tail_zero {B : ℕ} (hB : 1 ≤ B) :
    witCoinPolyLaw.toOuterMeasure {p | ¬ ∀ k : Fin 2, |p.coeffs k| ≤ (B : ℤ)} ≤ 0 := by
  refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun p hp => ?_).le
  rw [witCoinPolyLaw, PMF.mem_support_map_iff] at hp
  obtain ⟨ω, -, rfl⟩ := hp
  exact not_not.mpr fun k => by
    cases h : ω k <;> simp [h] <;> omega

private theorem hornerNoise_le_pow {d t q : ℕ} (P : LeveledParams q) (B m a : ℕ)
    (hdiv : t ∣ q) (hq : 0 < q) (hB : B ≤ 2 ^ m)
    (hA : d * (t * ((d * P.secretBd + 3) / 2) + (t - 1)) ≤ 2 ^ a)
    (hC : 1 + d * P.secretBd + d ^ 2 * P.secretBd ^ 2 +
      P.ksLen * d * (2 ^ P.b - 1) * P.kskBd + 1 ≤ 2 ^ m) :
    ∀ n : ℕ, t * d * 2 ^ m * 2 ^ (m + n * (a + 2)) ≤ q →
      hornerNoise d t q P B n ≤ 2 ^ (m + n * (a + 2))
  | 0, _ => by simp [hornerNoise, noiseInterpretation]
  | n + 1, hquad => by
      have hquad' : t * d * 2 ^ m * 2 ^ (m + n * (a + 2)) ≤ q :=
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ n)) _))).trans hquad
      have ih := hornerNoise_le_pow P B m a hdiv hq hB hA hC n hquad'
      set H := hornerNoise d t q P B n
      set M := 2 ^ (m + n * (a + 2))
      have hmM : 2 ^ m ≤ M := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
      have hlin : (d : ℚ) * ((t : ℚ) * (((d * P.secretBd + 3) / 2 : ℕ) : ℚ) +
          ((t - 1 : ℕ) : ℚ)) * ((B : ℚ) + (H : ℚ)) ≤ ((2 ^ a * (2 * M) : ℕ) : ℚ) := by
        have hA' : ((d * (t * ((d * P.secretBd + 3) / 2) + (t - 1)) : ℕ) : ℚ) ≤ (2 ^ a : ℕ) := by
          exact_mod_cast hA
        have hBH : (B : ℚ) + (H : ℚ) ≤ ((2 * M : ℕ) : ℚ) := by
          exact_mod_cast (show B + H ≤ 2 * M by omega)
        push_cast at hA' hBH ⊢
        exact mul_le_mul hA' hBH (by positivity) (by positivity)
      have hqterm : ((t : ℚ) / (q : ℚ)) * ((d : ℚ) * (B : ℚ) * (H : ℚ)) ≤ 1 := by
        have hqpos : (0 : ℚ) < q := Nat.cast_pos.mpr hq
        rw [div_mul_eq_mul_div, div_le_one hqpos]
        exact_mod_cast (show t * (d * B * H) ≤ q by
          have := Nat.mul_le_mul (Nat.mul_le_mul_left (t * d) hB) ih
          linarith [hquad'])
      have htb : tensorNoiseBound d t q P.secretBd B H ≤
          ((2 ^ a * (2 * M) + (1 + d * P.secretBd + d ^ 2 * P.secretBd ^ 2) + 1 : ℕ) : ℚ) := by
        simp only [tensorNoiseBound, scaledProdNoiseBound, Nat.mod_eq_zero_of_dvd hdiv,
          Nat.cast_zero, mul_zero, zero_mul, add_zero]
        have hrnd : (1 / 2 : ℚ) * ((1 + d * P.secretBd + d ^ 2 * P.secretBd ^ 2 : ℕ) : ℚ) ≤
            ((1 + d * P.secretBd + d ^ 2 * P.secretBd ^ 2 : ℕ) : ℚ) := by
          linarith [Nat.cast_nonneg (α := ℚ) (1 + d * P.secretBd + d ^ 2 * P.secretBd ^ 2)]
        have hsum : ((2 ^ a * (2 * M) : ℕ) : ℚ) + 1 +
              ((1 + d * P.secretBd + d ^ 2 * P.secretBd ^ 2 : ℕ) : ℚ) =
            ((2 ^ a * (2 * M) + (1 + d * P.secretBd + d ^ 2 * P.secretBd ^ 2) + 1 : ℕ) : ℚ) := by
          push_cast
          ring
        rw [← hsum]
        exact add_le_add (add_le_add hlin hqterm) hrnd
      have hfloor := Nat.floor_le_of_le htb
      simp only [hornerNoise, noiseInterpretation, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_add, Nat.mod_eq_zero_of_dvd hdiv, add_zero]
      have hstep : 2 ^ a * (2 * M) + 2 ^ m ≤ 2 ^ (a + 2) * M := by
        calc 2 ^ a * (2 * M) + 2 ^ m ≤ 2 ^ a * (2 * M) + M := Nat.add_le_add_left hmM _
          _ ≤ 2 ^ a * (2 * M) + 2 ^ a * (2 * M) :=
            Nat.add_le_add_left (by nlinarith [Nat.one_le_pow a 2 (by decide)]) _
          _ = 2 ^ (a + 2) * M := by
            rw [pow_add]
            ring
      calc ⌊tensorNoiseBound d t q P.secretBd B H⌋₊ + P.ksLen * d * (2 ^ P.b - 1) * P.kskBd
          ≤ (2 ^ a * (2 * M) + (1 + d * P.secretBd + d ^ 2 * P.secretBd ^ 2) + 1) +
              P.ksLen * d * (2 ^ P.b - 1) * P.kskBd := Nat.add_le_add_right hfloor _
        _ = 2 ^ a * (2 * M) + (1 + d * P.secretBd + d ^ 2 * P.secretBd ^ 2 +
              P.ksLen * d * (2 ^ P.b - 1) * P.kskBd + 1) := by ring
        _ ≤ 2 ^ a * (2 * M) + 2 ^ m := Nat.add_le_add_left hC _
        _ ≤ 2 ^ (a + 2) * M := hstep
        _ = 2 ^ (m + (n + 1) * (a + 2)) := by
            dsimp only [M]
            rw [← pow_add, ← add_assoc]
            exact congrArg (2 ^ ·) (by ring)

private theorem hornerNoise_mono_arg {d t q : ℕ} (P : LeveledParams q) {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    ∀ n : ℕ, hornerNoise d t q P B₁ n ≤ hornerNoise d t q P B₂ n
  | 0 => le_rfl
  | n + 1 => by
      have ih := hornerNoise_mono_arg (d := d) (t := t) P hB n
      simp only [hornerNoise, noiseInterpretation, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_add]
      refine Nat.add_le_add_right (Nat.add_le_add_right (Nat.floor_mono ?_) _) _
      simp only [tensorNoiseBound, scaledProdNoiseBound]
      gcongr

private theorem two_pow_mul_le_pow {a b c d : ℕ} (h : a + 1 + b + c ≤ d) :
    2 ^ a * 2 * 2 ^ b * 2 ^ c ≤ 2 ^ d := by
  calc 2 ^ a * 2 * 2 ^ b * 2 ^ c
      = 2 ^ (a + 1 + b + c) := by simp only [← pow_succ, ← pow_add]
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) h

private theorem le_pow_of_le_pow {x a b : ℕ} (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b :=
  Nat.le_trans h (Nat.pow_le_pow_right (by decide) hab)

private theorem two_pow_prod_lt_pow {a b c : ℕ} (h : a + 1 + (b + 1) < c) :
    2 * 2 ^ a * (2 * 2 ^ b) < 2 ^ c := by
  calc 2 * 2 ^ a * (2 * 2 ^ b)
      = 2 ^ (a + 1 + (b + 1)) := by rw [← pow_succ', ← pow_succ', ← pow_add]
    _ < 2 ^ c := Nat.pow_lt_pow_right (by decide) h

private theorem witParams_hQ_ok :
    let P : LeveledParams (2 ^ 1024) := ⟨16, 64, 6, 2, by rw [show 64 * 16 = 1024 from rfl]⟩
    2 * 2 ^ 4 * bfvBootstrapNoise 2 (2 ^ 1024) 2 4 3 3 P < 2 ^ 1024 := by
  intro P
  have hC : 1 + 2 * P.secretBd + 2 ^ 2 * P.secretBd ^ 2 +
      P.ksLen * 2 * (2 ^ P.b - 1) * P.kskBd + 1 ≤ 2 ^ 26 := by
    change 1 + 2 * 2 + 2 ^ 2 * 2 ^ 2 + 64 * 2 * (2 ^ 16 - 1) * 6 + 1 ≤ 2 ^ 26
    norm_num
  have hstep2 : hornerNoise 2 128 (2 ^ 1024) P 384 13 ≤ 2 ^ 182 :=
    (hornerNoise_le_pow (d := 2) (t := 128) (q := 2 ^ 1024) P 384 26 10
      ⟨2 ^ 1017, by rw [show (128 : ℕ) = 2 ^ 7 by decide, ← pow_add]⟩
      (pow_pos (by decide) 1024) (by norm_num)
      (by
        change 2 * (128 * ((2 * 2 + 3) / 2) + (128 - 1)) ≤ 2 ^ 10
        decide)
      hC 13
      (by
        rw [show (128 : ℕ) = 2 ^ 7 by decide]
        exact two_pow_mul_le_pow (by decide))).trans_eq (congrArg (2 ^ ·) (by decide))
  have hstep1 : hornerNoise 2 64 (2 ^ 1024) P (2 ^ 182) 11 ≤ 2 ^ 303 :=
    (hornerNoise_le_pow (d := 2) (t := 64) (q := 2 ^ 1024) P (2 ^ 182) 182 9
      ⟨2 ^ 1018, by rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_add]⟩
      (pow_pos (by decide) 1024) le_rfl
      (by
        change 2 * (64 * ((2 * 2 + 3) / 2) + (64 - 1)) ≤ 2 ^ 9
        decide)
      (le_pow_of_le_pow hC (by decide)) 11
      (by
        rw [show (64 : ℕ) = 2 ^ 6 by decide]
        exact two_pow_mul_le_pow (by decide))).trans_eq (congrArg (2 ^ ·) (by decide))
  have hstep0 : hornerNoise 2 32 (2 ^ 1024) P (2 ^ 303) 9 ≤ 2 ^ 393 :=
    (hornerNoise_le_pow (d := 2) (t := 32) (q := 2 ^ 1024) P (2 ^ 303) 303 8
      ⟨2 ^ 1019, by rw [show (32 : ℕ) = 2 ^ 5 by decide, ← pow_add]⟩
      (pow_pos (by decide) 1024) le_rfl
      (by
        change 2 * (32 * ((2 * 2 + 3) / 2) + (32 - 1)) ≤ 2 ^ 8
        decide)
      (le_pow_of_le_pow hC (by decide)) 9
      (by
        rw [show (32 : ℕ) = 2 ^ 5 by decide]
        exact two_pow_mul_le_pow (by decide))).trans_eq (congrArg (2 ^ ·) (by decide))
  have hb0 : bfvHomCoeffPhaseNoise 2 2 4 3 3 = 384 := by norm_num [bfvHomCoeffPhaseNoise]
  have hd0 : bfvDigitExtractNoise 2 (2 ^ 1024) 2 4 3 P 384 ≤ 2 ^ 393 := by
    simp only [bfvDigitExtractNoise,
      show 2 ^ (4 + 2 + 1) = 128 by norm_num, show 2 ^ (4 + 1 + 1) = 64 by norm_num,
      show 2 ^ (4 + 0 + 1) = 32 by norm_num,
      show max 1 ((2 * (4 + 2 + 1) - 1) * (2 - 1)) = 13 by decide,
      show max 1 ((2 * (4 + 1 + 1) - 1) * (2 - 1)) = 11 by decide,
      show max 1 ((2 * (4 + 0 + 1) - 1) * (2 - 1)) = 9 by decide]
    have h1 := (hornerNoise_mono_arg (d := 2) (t := 64) P hstep2 11).trans hstep1
    exact (hornerNoise_mono_arg (d := 2) (t := 32) P h1 9).trans hstep0
  calc 2 * 2 ^ 4 * bfvBootstrapNoise 2 (2 ^ 1024) 2 4 3 3 P
      = 2 * 2 ^ 4 * (2 * bfvDigitExtractNoise 2 (2 ^ 1024) 2 4 3 P 384) := by
          rw [bfvBootstrapNoise, hb0]
    _ ≤ 2 * 2 ^ 4 * (2 * 2 ^ 393) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd0)
    _ < 2 ^ 1024 := two_pow_prod_lt_pow (by decide)

-- Witness 1 (`< 1` sub-Gaussian self-bootstrapping bound): `d = 2`, `p = 2, e = 4, r = 3`
-- (`p ^ e = 16`, `p ^ r = 8`, `e > r ≥ 1`, `128 ∣ 2 ^ 1024`), `q_in = 10001` (`q_in % 16 = 1`),
-- `Q = 2 ^ 1024` (`b = 16, ksLen = 64, kskBd = 6, secretBd = 2`), distinct nonzero plaintext
-- `m = ![3, 7]`, uniform masks, and fair `±1` coin secret/errors (`σ = 1`).
private example :
    let P : LeveledParams (2 ^ 1024) := ⟨16, 64, 6, 2, by rw [show 64 * 16 = 1024 from rfl]⟩
    let m : Negacyclic (ZMod (2 ^ 4)) 2 := Negacyclic.ofCoeffs ![3, 7]
    m.coeffs 0 ≠ m.coeffs 1 ∧ m.coeffs 0 ≠ 0 ∧ m.coeffs 1 ≠ 0 ∧
      (bfvBootstrapDecodeErrorGame 10001 (2 ^ 1024) 2 4 3 P
        witCoinPolyLaw PMF.pure witCoinPolyLaw witCoinPolyLaw witCoinPolyLaw m).succProbability <
        1 := by
  intro P m
  have hQ_ok : 2 * 2 ^ 4 * bfvBootstrapNoise 2 (2 ^ 1024) 2 4 3 3 P < 2 ^ 1024 := witParams_hQ_ok
  have hdvd : 2 ^ (4 + 3) ∣ 2 ^ 1024 := ⟨2 ^ 1017, by rw [← pow_add]⟩
  have hle := succProbability_bfvBootstrapDecodeErrorGame_le_of_subgaussian
    (q_in := 10001) (Q := 2 ^ 1024) (p := 2) (e := 4) (r := 3) (B_s := 2) (B_in := 2) (B_bk := 3)
    P Nat.prime_two hdvd
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1 PMF.pure 0
    (fun s_in hs => by
      have hnot : s_in ∉ {s : Negacyclic ℤ 2 | ¬ ∀ k, |s.coeffs k| ≤ (P.secretBd : ℤ)} :=
        not_not.mpr fun k => hs k
      rw [PMF.toOuterMeasure_pure_apply, ite_eq_right hnot]
      exact le_rfl)
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => PMF.uniformOfFintype Bool) (fun x => if x then 1 else -1) 1
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    m (by norm_num) hQ_ok
  refine ⟨by decide, by decide, by decide, hle.trans_lt (NNReal.coe_lt_coe.mp ?_)⟩
  have hexp92 : Real.exp (-(9 / 2 : ℝ)) ≤ 8 / 125 := by
    have h1 : (5 / 2 : ℝ) ^ 3 ≤ (Real.exp (3 / 2 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (3 / 2 : ℝ)]) 3
    rw [← Real.exp_natCast_mul] at h1
    rw [Real.exp_neg]
    have h2 : (125 / 8 : ℝ) ≤ Real.exp (9 / 2 : ℝ) := by
      norm_num at h1 ⊢
      linarith
    exact (inv_anti₀ (by norm_num) h2).trans_eq (by norm_num)
  have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hexp8 : Real.exp (-(8 : ℝ)) ≤ 1 / 81 := by
    have h1 : (3 : ℝ) ^ 4 ≤ (Real.exp 2) ^ 4 := pow_le_pow_left₀ (by norm_num) hexp2 4
    rw [← Real.exp_natCast_mul] at h1
    rw [Real.exp_neg, one_div]
    have h2 : (81 : ℝ) ≤ Real.exp (8 : ℝ) := by
      norm_num at h1 ⊢
      linarith
    exact inv_anti₀ (by norm_num) h2
  have hexp492 : Real.exp (-(49 / 2 : ℝ)) ≤ 1 / 531441 := by
    have h1 : (3 : ℝ) ^ 12 ≤ (Real.exp 2) ^ 12 := pow_le_pow_left₀ (by norm_num) hexp2 12
    rw [← Real.exp_natCast_mul] at h1
    rw [Real.exp_neg, one_div]
    have h2 : (531441 : ℝ) ≤ Real.exp (49 / 2 : ℝ) := by
      have hle24 : Real.exp 24 ≤ Real.exp (49 / 2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      norm_num at h1
      exact h1.trans hle24
    exact inv_anti₀ (by norm_num) h2
  rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_add, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_mul, NNReal.coe_zero, Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  change (2 : ℝ) * (2 * Real.exp (-((2 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) + 0 +
      (2 : ℝ) * (2 * Real.exp (-((2 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) +
      (64 : ℝ) * ((2 : ℝ) * (2 * Real.exp (-((6 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) +
      (2 : ℝ) * ((2 : ℝ) * (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) < 1
  norm_num at hexp92 hexp8 hexp492 ⊢
  linarith

-- Witness 2 (`= 1` MSB-shift sharpness with independent key-switching `s_out ← witCoinPolyLaw`):
-- exact probability `1` under input error shift `(delta 10001 16 : ℤ) • 1` at the same parameters
-- with distinct nonzero `m = ![5, 9]`, uniform masks, and random `±1` coin secrets and errors.
private example :
    let P : LeveledParams (2 ^ 1024) := ⟨16, 64, 6, 2, by rw [show 64 * 16 = 1024 from rfl]⟩
    let m : Negacyclic (ZMod (2 ^ 4)) 2 := Negacyclic.ofCoeffs ![5, 9]
    let e_shift : Negacyclic ℤ 2 := (delta 10001 (2 ^ 4) : ℤ) • (1 : Negacyclic ℤ 2)
    m.coeffs 0 ≠ m.coeffs 1 ∧ m.coeffs 0 ≠ 0 ∧ m.coeffs 1 ≠ 0 ∧
      (bfvBootstrapDecodeErrorGame 10001 (2 ^ 1024) 2 4 3 P
        witCoinPolyLaw (fun _ => witCoinPolyLaw) (witCoinPolyLaw.map (· + e_shift))
        witCoinPolyLaw witCoinPolyLaw m).succProbability = 1 := by
  intro P m e_shift
  exact ⟨by decide, by decide, by decide,
    succProbability_bfvBootstrapDecodeErrorGame_shift_eq_one
      (q_in := 10001) (Q := 2 ^ 1024) (p := 2) (e := 4) (r := 3) (B_s := 1) (B_in := 1) (B_bk := 3)
      P Nat.prime_two (by decide) ⟨2 ^ 1017, by rw [← pow_add]⟩
      witCoinPolyLaw (fun _ => witCoinPolyLaw) witCoinPolyLaw witCoinPolyLaw witCoinPolyLaw m
      (by norm_num) witParams_hQ_ok
      (witCoinPolyLaw_tail_zero (by decide))
      (fun _ _ => witCoinPolyLaw_tail_zero (by decide))
      (witCoinPolyLaw_tail_zero (by decide))
      (witCoinPolyLaw_tail_zero (by decide))
      (witCoinPolyLaw_tail_zero (by decide))⟩

end Cslib.Crypto.RLWE.BFV
