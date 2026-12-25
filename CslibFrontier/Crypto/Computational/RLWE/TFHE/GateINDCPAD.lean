/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Gates
public import CslibFrontier.Init

import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Unbounded-Depth Bootstrapped TFHE Gate IND-CPA^D Simulation Step

Instantiates the `IND-CPA^D` framework
(`CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD`) with bootstrapped TFHE Boolean
gates (`CslibFrontier.Crypto.Computational.RLWE.TFHE.Gates`) over `R_q = Negacyclic (ZMod q) d`
(background: [ChillottiGamaGeorgievaIzabachene2016], [LiMicciancio2021]) and proves exact
(`δ = 0`) simulation equivalence between real decryption and plaintext-only ideal decryption for
arbitrary adaptive adversaries of unbounded gate depth and unbounded query count:

1. **Gate operations and depth-independent invariant** (`GateOp`, `evalGatePlain`, `evalGateCt`,
   `encryptsBool_evalGateCt`): supports `.const b` (noiseless trivial ciphertext), `.not` (mask
   and body negation without `pbs`), and `.bin g` (`BootBinGate.and`, `.or`, `.xor` via a single
   `pbs` call resetting noise to `pbsNoiseBound`). Under `8 ∣ q`, a valid evaluation key, and
   `bootGateMarginOK d q B s` with `pbsNoiseBound ... ≤ B`, every gate preserves
   `EncryptsBool q s B`.
2. **TFHE Boolean-gate scheme and unbounded-depth `IND-CPA^D` simulation step** (`tfheGateScheme`,
   `tfheGateIdealDec`, `tfheGateScheme_dec_enc_eq`, `indCPADRealGame_tfheGateScheme_eq_sim`,
   `indCPADAdvantage_tfheGateScheme_eq_sim`, `indCPADAdvantage_tfheGateScheme_eq_passive`,
   `indCPADGuessAdvantage_tfheGateScheme_eq_sim`): because exact sign-bit decoding `decodeBool`
   recovers the encrypted bit deterministically without noise flooding whenever bounded-support
   fresh and key errors satisfy `bootGateMarginOK` at `max B_in (pbsNoiseBound ...)` across
   `sInLaw.support`, the real `IND-CPA^D` game law coincides identically with the plaintext-only
   simulated game law (and with the passive `IND-CPA` game of `toPassiveAdversary`) for every
   adaptive adversary `A`, with no gate-depth bound and no `DecQueryBounded` limit.
3. **Overflow boundary** (`tfheGate_decode_fails_of_overflow`): at the exact margin boundary
   `e = q / 8` (violating `B < q / 8`), `decodeBool` outputs `true ≠ false`, separating real and
   simulated `IND-CPA^D` games with advantage `1`.

## Scope

This module proves the concrete `IND-CPA^D` to `IND-CPA` simulation step (reducing real-decryption
advantage to `indCPADSimAdvantage` and passive `indCPAAdvantage` with `0` statistical loss under
bounded-support fresh and evaluation-key errors), not an end-to-end computational `IND-CPA^D`
security theorem. Wrong-arity `Eval` input lists default to `false` in `evalGatePlain` and to the
noiseless trivial encryption `⟨0, (boolPhase q false : ZMod q)⟩` in `evalGateCt`, keeping
`M = Bool` and `Ct = LWECiphertext n q` without auxiliary metadata tags. Unbounded or sub-Gaussian
error tails, `IsOraclePPT` efficiency for `toPassiveAdversary`, and reducing `indCPADSimAdvantage`
or `indCPAAdvantage` to `LweCircularSecure` and multi-query `DecisionModuleLWEWith` are outside
scope. No new hardness assumption is introduced.

This module complements:
* `CslibFrontier/Crypto/Computational/RLWE/CKKSAndTFHE/INDCPAD.lean` (general `IND-CPA^D` game,
  finite-`q_D` smudging simulation bounds, and fresh-encryption CKKS noise flooding);
* `CslibFrontier/Crypto/Computational/RLWE/CKKSAndTFHE/LiMicciancio.lean` (approximate CKKS
  key-recovery attacks contrasting with exact TFHE gate bootstrapping);
* `CslibFrontier/Crypto/Computational/RLWE/TFHE/Gates.lean` (deterministic De Morgan circuit
  evaluation and `BootBinGate.apply` without an adaptive `IND-CPA^D` game);
* `CslibFrontier/Crypto/Computational/RLWE/TFHE/CircuitFailure.lean` (probabilistic single-circuit
  and single-gate decoding failure games under sub-Gaussian tails).
No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.GateOp`, `Cslib.Crypto.RLWE.TFHE.evalGatePlain`,
  `Cslib.Crypto.RLWE.TFHE.evalGateCt`: Boolean-gate operation selector, plaintext semantics, and
  homomorphic TFHE evaluator covering constants, negation, and bootstrapped `and`/`or`/`xor`.
* `Cslib.Crypto.RLWE.TFHE.tfheGateScheme`, `Cslib.Crypto.RLWE.TFHE.tfheGateIdealDec`:
  bootstrapped TFHE Boolean-gate `ApproxHEScheme` and its deterministic plaintext-only ideal
  decryption simulator.

## Main results

* `Cslib.Crypto.RLWE.TFHE.encryptsBool_evalGateCt`: depth-independent `EncryptsBool` preservation
  for every `GateOp` under `8 ∣ q`, `ValidEvalKey`, and `bootGateMarginOK`.
* `Cslib.Crypto.RLWE.TFHE.tfheGateScheme_dec_enc_eq`: paired fresh-encryption exact decryption
  correctness for `tfheGateScheme`.
* `Cslib.Crypto.RLWE.TFHE.indCPADRealGame_tfheGateScheme_eq_sim`,
  `Cslib.Crypto.RLWE.TFHE.indCPADAdvantage_tfheGateScheme_eq_sim`,
  `Cslib.Crypto.RLWE.TFHE.indCPADAdvantage_tfheGateScheme_eq_passive`,
  `Cslib.Crypto.RLWE.TFHE.indCPADGuessAdvantage_tfheGateScheme_eq_sim`: exact (`δ = 0`)
  unbounded-depth, unbounded-query `IND-CPA^D` simulation-step equalities matching real decryption
  to plaintext-only ideal decryption and passive `IND-CPA`.
* `Cslib.Crypto.RLWE.TFHE.tfheGate_decode_fails_of_overflow`: exact `e = q / 8` margin-violation
  decoding failure lemma.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology -- ASIACRYPT 2016, LNCS 10031, pp. 3–33, Springer, 2016.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], Advances in Cryptology -- EUROCRYPT 2021, LNCS, Springer, 2021.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE
open Cslib.Probability
open scoped NNReal

/-! ### 1. Gate Operations and Depth-Independent Invariant -/

/-- Supported homomorphic gate operations for `tfheGateScheme`: constants, negation (no `pbs`),
and bootstrapped binary gates (`and`, `or`, `xor`). -/
inductive GateOp where
  /-- Constant Boolean gate (noiseless trivial ciphertext). -/
  | const (b : Bool)
  /-- Homomorphic logical negation (mask and body negation, no `pbs`). -/
  | not
  /-- Bootstrapped binary gate (`BootBinGate.and`, `.or`, or `.xor`). -/
  | bin (g : BootBinGate)
  deriving DecidableEq

/-- Plaintext Boolean semantics of `GateOp` on a list of input bits. Wrong-arity input lists
default to `false`, matching the noiseless trivial fallback of `evalGateCt`. -/
@[expose] def evalGatePlain : GateOp → List Bool → Bool
  | .const b, [] => b
  | .not, [b] => !b
  | .bin g, [b₁, b₂] => g.eval b₁ b₂
  | _, _ => false

/-- Homomorphic TFHE gate evaluation on a list of LWE ciphertexts under evaluation key `ek`:
`.const b` produces a noiseless trivial ciphertext, `.not` negates mask and body without calling
`pbs`, `.bin g` applies `g.apply` (single `pbs` call resetting noise to `pbsNoiseBound`), and
wrong-arity input lists return the noiseless trivial encryption of `false`. -/
@[expose] def evalGateCt {d n q ℓ ℓ_ks : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (ek : TFHEEvalKey d n q ℓ ℓ_ks) : GateOp → List (LWECiphertext n q) → LWECiphertext n q
  | .const b, [] => ⟨0, (boolPhase q b : ZMod q)⟩
  | .not, [ct] => ⟨-ct.mask, -ct.body⟩
  | .bin g, [ct₁, ct₂] => g.apply b_g b_ks ek ct₁ ct₂
  | _, _ => ⟨0, (boolPhase q false : ZMod q)⟩

/-- Depth-independent gate invariant: under `8 ∣ q`, a valid evaluation key `ek`,
`pbsNoiseBound ... ≤ B`, and `bootGateMarginOK d q B s`, `evalGateCt` maps any list of ciphertexts
satisfying `EncryptsBool q s B` for `ms` to a ciphertext satisfying `EncryptsBool q s B` for
`evalGatePlain op ms`. -/
theorem encryptsBool_evalGateCt {d n q ℓ ℓ_ks B : ℕ} [NeZero d]
    {b_g b_ks B_rgsw B_lweks : ℕ} {S : Negacyclic (ZMod q) d} {s : Fin n → Bool}
    {ek : TFHEEvalKey d n q ℓ ℓ_ks}
    (hq8 : 8 ∣ q) (hek : ValidEvalKey b_g b_ks B_rgsw B_lweks S s ek)
    (hB : pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks ≤ B)
    (hmargin : bootGateMarginOK d q B s)
    (op : GateOp) {cts : List (LWECiphertext n q)} {ms : List Bool}
    (hargs : List.Forall₂ (EncryptsBool q s B) cts ms) :
    EncryptsBool q s B (evalGateCt b_g b_ks ek op cts) (evalGatePlain op ms) := by
  have htriv (b : Bool) : EncryptsBool q s B ⟨0, (boolPhase q b : ZMod q)⟩ b :=
    ⟨0, by simp [LWECiphertext.phase], by simp⟩
  cases op with
  | const b =>
    cases hargs with
    | nil => exact htriv b
    | cons _ _ => exact htriv false
  | not =>
    cases hargs with
    | nil => exact htriv false
    | cons h₁ htail =>
      cases htail with
      | nil =>
        simpa only [evalGateCt, evalGatePlain, bootInterpretation, Boolean.interpretation,
          gateOutputNoise, Matrix.cons_val_zero] using
          encryptsBool_bootInterpretation hq8 hek hmargin .not ![_] ![_]
            (fun i => by
              fin_cases i
              exact h₁)
      | cons _ _ => exact htriv false
  | bin g =>
    cases hargs with
    | nil => exact htriv false
    | cons h₁ htail =>
      cases htail with
      | nil => exact htriv false
      | cons h₂ htail₂ =>
        cases htail₂ with
        | nil =>
          have hmg : g.marginOK d q B (BitString.weight s) := by
            unfold bootGateMarginOK at hmargin
            cases g with
            | and | or => exact hmargin
            | xor =>
              unfold BootBinGate.marginOK at hmargin ⊢
              exact (Nat.add_le_add_left
                (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left q two_pos)) _).trans_lt hmargin
          obtain ⟨e, hph, he⟩ := g.encryptsBool_apply hq8 hek hmg h₁ h₂
          exact ⟨e, hph, he.trans (Nat.cast_le.mpr hB)⟩
        | cons _ _ => exact htriv false

/-! ### 2. Bootstrapped TFHE Boolean-Gate Scheme and IND-CPA^D Simulation Step -/

/-- Bootstrapped TFHE Boolean-gate `ApproxHEScheme` supporting unbounded-depth `const`, `not`,
`and`, `or`, and `xor` evaluation (`evalGateCt`) and exact deterministic sign-bit decryption
`decodeBool` without noise flooding. Public keys are `TFHEEvalKey d n q ℓ ℓ_ks` sampled from
`tfheEvalKeyLaw`, secret keys are binary vectors `Fin n → Bool`, and fresh encryptions use
`lweCtLaw` centered at `±(q / 8)`. -/
@[expose] noncomputable def tfheGateScheme {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks : ℕ) (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (eInLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) :
    ApproxHEScheme Bool (LWECiphertext n q) (TFHEEvalKey d n q ℓ ℓ_ks) (Fin n → Bool)
      GateOp Bool where
  keyGen := do
    let s_in ← sInLaw
    let S ← sRLWELaw
    let ek ← tfheEvalKeyLaw b_g b_ks S s_in bkErrLaw kskErrLaw
    pure ⟨ek, s_in⟩
  enc _ s_in b :=
    lweCtLaw (PMF.pure (binarySecret q s_in)) (eInLaw.map Int.cast) (boolPhase q b : ZMod q)
  evalPlain := evalGatePlain
  evalCt ek := evalGateCt b_g b_ks ek
  dec s_in ct := PMF.pure (decodeBool q s_in ct)

/-- Plaintext-only ideal decryption simulator for `tfheGateScheme`: returns the exact plaintext
bit `b` deterministically, independent of `ek` and any secret key or ciphertext. -/
@[expose] noncomputable def tfheGateIdealDec {d n q ℓ ℓ_ks : ℕ} :
    TFHEEvalKey d n q ℓ ℓ_ks → Bool → PMF Bool :=
  fun _ b => PMF.pure b

private theorem encryptsBool_of_mem_support_enc {d q ℓ ℓ_ks n B_in : ℕ} [NeZero d] [NeZero q]
    {b_g b_ks : ℕ} {sInLaw : PMF (Fin n → Bool)} {sRLWELaw : PMF (Negacyclic (ZMod q) d)}
    {eInLaw : PMF ℤ}
    {bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d))}
    {kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)}
    (hin : ∀ e ∈ eInLaw.support, |e| ≤ (B_in : ℤ))
    {ek : TFHEEvalKey d n q ℓ ℓ_ks} {s_in : Fin n → Bool} {b : Bool} {ct : LWECiphertext n q}
    (hct : ct ∈ ((tfheGateScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw).enc
      ek s_in b).support) :
    EncryptsBool q s_in B_in ct b := by
  dsimp only [tfheGateScheme, lweCtLaw] at hct
  supp_cases hct with ⟨a, _, ⟨e, he, rfl⟩, rfl⟩
  exact ⟨e, by rw [phase_shiftLWECt, phase_lweEncrypt, Int.cast_add, add_comm], hin e he⟩

/-- Fresh-encryption decryption correctness for `tfheGateScheme`: when `eInLaw` has support
bounded by `B_in < q / 8`, every supported fresh encryption of `b` decrypts deterministically to
`tfheGateIdealDec ek b` (`PMF.pure b`). -/
theorem tfheGateScheme_dec_enc_eq {d q ℓ ℓ_ks n B_in : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks : ℕ) (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (eInLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hin : ∀ e ∈ eInLaw.support, |e| ≤ (B_in : ℤ)) (hB : B_in < q / 8)
    (ek : TFHEEvalKey d n q ℓ ℓ_ks) (s_in : Fin n → Bool) (b : Bool)
    {ct : LWECiphertext n q}
    (hct : ct ∈ ((tfheGateScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw).enc
      ek s_in b).support) :
    (tfheGateScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw).dec s_in ct =
      tfheGateIdealDec ek b :=
  congrArg PMF.pure (decodeBool_of_encryptsBool hB (encryptsBool_of_mem_support_enc hin hct))

private theorem validEvalKey_of_mem_support_tfheEvalKeyLaw {d q ℓ ℓ_ks n : ℕ} [NeZero q]
    {b_g b_ks B_rgsw B_lweks : ℕ} {S : Negacyclic (ZMod q) d} {s_in : Fin n → Bool}
    {bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d))}
    {kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)}
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hbk : ∀ err ∈ bkErrLaw.support, ∀ k j i,
      |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw)
    (hksk : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
    {ek : TFHEEvalKey d n q ℓ ℓ_ks}
    (hek : ek ∈ (tfheEvalKeyLaw b_g b_ks S s_in bkErrLaw kskErrLaw).support) :
    ValidEvalKey b_g b_ks B_rgsw B_lweks S s_in ek := by
  dsimp only [tfheEvalKeyLaw, bkLaw, rgswVecLaw, lweKskLaw] at hek
  supp_cases hek with ⟨_, ⟨a₀, a₁, err_bk, herr_bk, rfl⟩, _, ⟨a_ks, err_ks, herr_ks, rfl⟩, rfl⟩
  exact
    { hq_g := hq_g
      hq_ks := hq_ks
      hbk := ⟨err_bk.1, err_bk.2,
        fun i => isRGSW_rgswEncrypt b_g S (if s_in i then 1 else 0) (a₀ i) (a₁ i) _ _,
        fun k j i => (hbk err_bk herr_bk k j i).1,
        fun k j i => (hbk err_bk herr_bk k j i).2⟩
      hksk := ⟨err_ks, fun j r => phase_lweEncrypt _ _ _, hksk err_ks herr_ks⟩ }

/-- Unbounded-depth, unbounded-query `IND-CPA^D` simulation step for `tfheGateScheme`: under
`8 ∣ q`, gadget coverage, bounded-support fresh and evaluation-key errors, and `bootGateMarginOK`
at `max B_in (pbsNoiseBound ...)` across `sInLaw.support`, the real `IND-CPA^D` game law equals
the plaintext-only simulated game law `indCPADSimGame ... tfheGateIdealDec` for every adaptive
adversary `A` (with no gate-depth bound and no `DecQueryBounded` limit). -/
theorem indCPADRealGame_tfheGateScheme_eq_sim {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (eInLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq8 : 8 ∣ q) (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hin : ∀ e ∈ eInLaw.support, |e| ≤ (B_in : ℤ))
    (hbk : ∀ err ∈ bkErrLaw.support, ∀ k j i,
      |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw)
    (hksk : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
    (hmargin : ∀ s ∈ sInLaw.support,
      bootGateMarginOK d q (max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)) s)
    (b : Bool)
    (A : INDCPADAdversary Bool (LWECiphertext n q) (TFHEEvalKey d n q ℓ ℓ_ks) GateOp Bool) :
    indCPADRealGame (tfheGateScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw) b A =
      indCPADSimGame (tfheGateScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw)
        tfheGateIdealDec b A := by
  set scheme := tfheGateScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw
  set B_eff := max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)
  refine PMF.bind_congr_on_support scheme.keyGen _ _ fun kp hkp => ?_
  supp_cases hkp [scheme, tfheGateScheme] with ⟨s_in, hs_in, S, _, ek, hek_supp, rfl⟩
  have hek := validEvalKey_of_mem_support_tfheEvalKeyLaw hq_g hq_ks hbk hksk hek_supp
  have hm := hmargin s_in hs_in
  have h16 : 16 * B_eff < q := Nat.lt_of_mul_lt_mul_left (a := d) (by
    unfold bootGateMarginOK BootBinGate.marginOK at hm
    rw [← mul_assoc, mul_comm d 16]
    omega)
  refine ProbOracleComp.runWith_map_fst_of_invariant
    (indCPADOracle scheme ek s_in b) (indCPADSimOracle scheme tfheGateIdealDec ek s_in b) id
    (fun st => ∀ e ∈ st.entries, EncryptsBool q s_in B_eff e.ct (if b then e.msg1 else e.msg0))
    ?_ ?_ (A ek) ⟨[]⟩ (fun _ hmem => by simp at hmem)
  · intro qry st hst a st' hmem
    cases qry with
    | enc m₀ m₁ =>
      supp_cases hmem [indCPADOracle] with ⟨ct, hct, rfl, rfl⟩
      exact fun e he => (List.mem_append.mp he).elim (hst e) fun he' =>
        let ⟨err, hph, herr⟩ := encryptsBool_of_mem_support_enc hin hct
        List.mem_singleton.mp he' ▸ ⟨err, hph, herr.trans (Nat.cast_le.mpr (le_max_left _ _))⟩
    | eval op idxs =>
      dsimp only [indCPADOracle] at hmem
      rcases hmap : idxs.mapM (fun i => st.entries[i]?) with _ | es <;> rw [hmap] at hmem
      · exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)).2 ▸ hst
      · supp_cases hmem with ⟨rfl, rfl⟩
        refine fun e he => (List.mem_append.mp he).elim (hst e) fun he' => ?_
        rcases List.mem_singleton.mp he' with rfl
        rw [show (if b then scheme.evalPlain op (es.map INDCPADEntry.msg1)
            else scheme.evalPlain op (es.map INDCPADEntry.msg0)) =
            evalGatePlain op (es.map fun x => if b then x.msg1 else x.msg0) by cases b <;> rfl]
        refine encryptsBool_evalGateCt hq8 hek (le_max_right _ _) hm op ?_
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        exact fun x hx =>
          let ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp hx
          let ⟨hlen, hrel⟩ := List.forall₂_iff_get.mp (List.mapM_eq_some_iff_forall₂.mp hmap)
          hxk ▸ hst _ (List.mem_of_getElem? (hrel k (hlen ▸ hk) hk))
    | dec idx =>
      dsimp only [indCPADOracle] at hmem
      rcases hget : st.entries[idx]? with _ | e <;> rw [hget] at hmem
      · exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)).2 ▸ hst
      · dsimp only at hmem
        split_ifs at hmem
        · supp_cases hmem with ⟨_, _, _, rfl⟩
          exact hst
        · exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)).2 ▸ hst
  · intro qry st hst
    rw [show (fun x : _ × _ => (x.1, id x.2)) = id from rfl, PMF.map_id]
    cases qry with
    | enc _ _ | eval _ _ => rfl
    | dec idx =>
      simp only [indCPADOracle, indCPADSimOracle, id_eq]
      rcases hget : st.entries[idx]? with _ | e
      · rfl
      · dsimp only
        split_ifs with heq
        · exact congrArg (·.map fun y => (some y, st)) (congrArg PMF.pure
            (decodeBool_of_encryptsBool (q := q) (B := B_eff) (by omega)
              (by simpa only [← heq, ite_self] using hst e (List.mem_of_getElem? hget))))
        · rfl

/-- Two-world `IND-CPA^D` advantage equality step for `tfheGateScheme`: under the hypotheses of
`indCPADRealGame_tfheGateScheme_eq_sim`, every adaptive adversary `A` (unbounded gate depth and
unbounded queries) has `indCPADAdvantage` identically equal to `indCPADSimAdvantage`. -/
theorem indCPADAdvantage_tfheGateScheme_eq_sim {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (eInLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq8 : 8 ∣ q) (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hin : ∀ e ∈ eInLaw.support, |e| ≤ (B_in : ℤ))
    (hbk : ∀ err ∈ bkErrLaw.support, ∀ k j i,
      |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw)
    (hksk : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
    (hmargin : ∀ s ∈ sInLaw.support,
      bootGateMarginOK d q (max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)) s)
    (A : INDCPADAdversary Bool (LWECiphertext n q) (TFHEEvalKey d n q ℓ ℓ_ks) GateOp Bool) :
    indCPADAdvantage (tfheGateScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw) A =
      indCPADSimAdvantage (tfheGateScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw)
        tfheGateIdealDec A := by
  unfold indCPADAdvantage indCPADSimAdvantage
  rw [indCPADRealGame_tfheGateScheme_eq_sim b_g b_ks B_in B_rgsw B_lweks sInLaw sRLWELaw eInLaw
      bkErrLaw kskErrLaw hq8 hq_g hq_ks hin hbk hksk hmargin false A,
    indCPADRealGame_tfheGateScheme_eq_sim b_g b_ks B_in B_rgsw B_lweks sInLaw sRLWELaw eInLaw
      bkErrLaw kskErrLaw hq8 hq_g hq_ks hin hbk hksk hmargin true A]

/-- Two-world `IND-CPA^D`-to-passive-`IND-CPA` advantage equality step for `tfheGateScheme`: under
the hypotheses of `indCPADRealGame_tfheGateScheme_eq_sim`, every adaptive adversary `A` has
`indCPADAdvantage` identically equal to the passive `indCPAAdvantage` of
`toPassiveAdversary evalGatePlain (fun _ b => pure b) A` (no `IsOraclePPT` witness is claimed). -/
theorem indCPADAdvantage_tfheGateScheme_eq_passive {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (eInLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq8 : 8 ∣ q) (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hin : ∀ e ∈ eInLaw.support, |e| ≤ (B_in : ℤ))
    (hbk : ∀ err ∈ bkErrLaw.support, ∀ k j i,
      |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw)
    (hksk : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
    (hmargin : ∀ s ∈ sInLaw.support,
      bootGateMarginOK d q (max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)) s)
    (A : INDCPADAdversary Bool (LWECiphertext n q) (TFHEEvalKey d n q ℓ ℓ_ks) GateOp Bool) :
    indCPADAdvantage (tfheGateScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw) A =
      indCPAAdvantage (tfheGateScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw)
        (toPassiveAdversary evalGatePlain (fun _ b => pure b) A) := by
  rw [indCPADAdvantage_tfheGateScheme_eq_sim b_g b_ks B_in B_rgsw B_lweks sInLaw sRLWELaw eInLaw
      bkErrLaw kskErrLaw hq8 hq_g hq_ks hin hbk hksk hmargin A]
  have hsim : (tfheGateIdealDec (d := d) (n := n) (q := q) (ℓ := ℓ) (ℓ_ks := ℓ_ks)) =
      fun _ b => ProbComp.eval (pure b) := by
    funext _ b
    simp [tfheGateIdealDec, ProbComp.eval_pure]
  unfold indCPADSimAdvantage indCPAAdvantage
  rw [hsim, indCPADSimGame_eq_indCPAGame_toPassiveAdversary,
    indCPADSimGame_eq_indCPAGame_toPassiveAdversary]
  rfl

/-- Single-world guessing-advantage equality step for `tfheGateScheme`: under the hypotheses of
`indCPADRealGame_tfheGateScheme_eq_sim`, every adaptive adversary `A` has random-bit `IND-CPA^D`
guessing advantage identically equal to its simulated-decryption guessing advantage. -/
theorem indCPADGuessAdvantage_tfheGateScheme_eq_sim {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (eInLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq8 : 8 ∣ q) (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hin : ∀ e ∈ eInLaw.support, |e| ≤ (B_in : ℤ))
    (hbk : ∀ err ∈ bkErrLaw.support, ∀ k j i,
      |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw)
    (hksk : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
    (hmargin : ∀ s ∈ sInLaw.support,
      bootGateMarginOK d q (max B_in (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)) s)
    (A : INDCPADAdversary Bool (LWECiphertext n q) (TFHEEvalKey d n q ℓ ℓ_ks) GateOp Bool) :
    Game.guessingAdvantage
        (indCPADGuessGame (tfheGateScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw) A) =
      Game.guessingAdvantage
        (indCPADSimGuessGame (tfheGateScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw)
          tfheGateIdealDec A) := by
  have hgame :
      indCPADGuessGame (tfheGateScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw) A =
        indCPADSimGuessGame (tfheGateScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw)
          tfheGateIdealDec A := by
    unfold indCPADGuessGame indCPADSimGuessGame
    refine congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun b => ?_)
    rw [indCPADRealGame_tfheGateScheme_eq_sim b_g b_ks B_in B_rgsw B_lweks sInLaw sRLWELaw eInLaw
      bkErrLaw kskErrLaw hq8 hq_g hq_ks hin hbk hksk hmargin b A]
  rw [hgame]

/-- Exact margin-violation decoding failure: for any modulus `2 ≤ q`, a ciphertext encoding
`false` with boundary noise `e = q / 8` decodes via `decodeBool` to `true ≠ false`, showing the
`B < q / 8` noise-margin premise cannot be dropped. -/
theorem tfheGate_decode_fails_of_overflow {q n : ℕ} (hq : 2 ≤ q) (s : Fin n → Bool)
    (ct : LWECiphertext n q)
    (hph : ct.phase (binarySecret q s) = ((boolPhase q false + (q / 8 : ℕ) : ℤ) : ZMod q)) :
    decodeBool q s ct = true := by
  have hzero : boolPhase q false + (q / 8 : ℕ) = 0 := by
    simp [boolPhase]
  rw [hzero, Int.cast_zero] at hph
  have hq0 : NeZero q := ⟨by omega⟩
  simp only [decodeBool, hph, ZMod.val_zero, decide_eq_true_eq]
  omega

/-! ### 3. Inline Witnesses -/

private noncomputable def witGateScheme (eInLaw : PMF ℤ) :
    ApproxHEScheme Bool (LWECiphertext 2 65536) (TFHEEvalKey 8 2 65536 16 16) (Fin 2 → Bool)
      GateOp Bool :=
  tfheGateScheme 1 1 (PMF.uniformOfFintype (Fin 2 → Bool))
    (PMF.pure (Negacyclic.ofCoeffs fun _ => (1 : ZMod 65536))) eInLaw
    (PMF.pure (fun _ _ => Negacyclic.ofCoeffs fun _ => (1 : ℤ),
      fun _ _ => Negacyclic.ofCoeffs fun _ => (1 : ℤ)))
    (PMF.pure (fun _ _ => (1 : ℤ)))

private def witXorDecAdv {d n q ℓ ℓ_ks : ℕ} :
    INDCPADAdversary Bool (LWECiphertext n q) (TFHEEvalKey d n q ℓ ℓ_ks) GateOp Bool :=
  fun _ => do
    let _ ← ProbOracleComp.query (INDCPADQuery.enc true true)
    let _ ← ProbOracleComp.query (INDCPADQuery.enc false false)
    let _ ← ProbOracleComp.query (INDCPADQuery.eval (.bin .xor) [0, 1])
    let out ← ProbOracleComp.query (INDCPADQuery.dec 2)
    pure (out.getD false)

private def witOverflowDecAdv {d n q ℓ ℓ_ks : ℕ} :
    INDCPADAdversary Bool (LWECiphertext n q) (TFHEEvalKey d n q ℓ ℓ_ks) GateOp Bool :=
  fun _ => do
    let _ ← ProbOracleComp.query (INDCPADQuery.enc false false)
    let out ← ProbOracleComp.query (INDCPADQuery.dec 0)
    pure (out.getD false)

-- Witness 1 & 2 (non-vacuous concrete parameters `d = 8, n = 2, q = 2 ^ 16, b_g = b_ks = 1`,
-- `ℓ = ℓ_ks = 16`, uniform `Fin 2 → Bool` secret, nonzero `±1` fresh noise, nonzero key errors):
-- instantiates `indCPADRealGame_tfheGateScheme_eq_sim`, `indCPADAdvantage_tfheGateScheme_eq_sim`,
-- `indCPADAdvantage_tfheGateScheme_eq_passive`, and `indCPADGuessAdvantage_tfheGateScheme_eq_sim`
-- on `witXorDecAdv` (querying `Enc(true, true)`, `Enc(false, false)`, `Eval(.bin .xor, [0, 1])`,
-- `Dec(2)`), confirming real game output `PMF.pure true` (`xor true false = true`).
private example :
    let eLaw : PMF ℤ := (PMF.uniformOfFintype Bool).map fun x => if x then 1 else -1
    let S := witGateScheme eLaw
    indCPADRealGame S false witXorDecAdv = PMF.pure true ∧
    indCPADAdvantage S witXorDecAdv = indCPADSimAdvantage S tfheGateIdealDec witXorDecAdv ∧
    indCPADAdvantage S witXorDecAdv =
      indCPAAdvantage S (toPassiveAdversary evalGatePlain (fun _ b => pure b) witXorDecAdv) ∧
    Game.guessingAdvantage (indCPADGuessGame S witXorDecAdv) =
      Game.guessingAdvantage (indCPADSimGuessGame S tfheGateIdealDec witXorDecAdv) := by
  intro eLaw S
  have hin : ∀ e ∈ eLaw.support, |e| ≤ ((1 : ℕ) : ℤ) := fun e he => by
    supp_cases he [eLaw] with ⟨x, rfl⟩
    cases x <;> decide
  have hbk : ∀ err ∈ (PMF.pure (fun (_ : Fin 2) (_ : Fin 16) =>
      Negacyclic.ofCoeffs fun _ : Fin 8 => (1 : ℤ),
      fun (_ : Fin 2) (_ : Fin 16) => Negacyclic.ofCoeffs fun _ : Fin 8 => (1 : ℤ))).support,
      ∀ k j i, |(err.1 k j).coeffs i| ≤ 1 ∧ |(err.2 k j).coeffs i| ≤ 1 := by
    intro err herr k j i
    supp_cases herr with rfl
    simp
  have hksk : ∀ err ∈ (PMF.pure (fun (_ : Fin 8) (_ : Fin 16) => (1 : ℤ))).support,
      ∀ j r, |err j r| ≤ ((1 : ℕ) : ℤ) := by
    intro err herr j r
    supp_cases herr with rfl
    simp
  have hmargin : ∀ s ∈ (PMF.uniformOfFintype (Fin 2 → Bool)).support,
      bootGateMarginOK 8 65536 (max 1 (pbsNoiseBound 2 8 1 16 1 1 16 1)) s := by
    intro s _
    have hwt : BitString.weight s ≤ 2 := BitString.weight_le_length s
    have hnum : BootBinGate.and.marginOK 8 65536 (max 1 (pbsNoiseBound 2 8 1 16 1 1 16 1)) 2 := by
      unfold BootBinGate.marginOK pbsNoiseBound
      decide
    unfold BootBinGate.marginOK at hnum
    unfold bootGateMarginOK BootBinGate.marginOK
    omega
  have hreal : indCPADRealGame S false witXorDecAdv =
      indCPADSimGame S tfheGateIdealDec false witXorDecAdv :=
    indCPADRealGame_tfheGateScheme_eq_sim 1 1 1 1 1 _ _ eLaw _ _
      (by decide) (by decide) (by decide) hin hbk hksk hmargin false witXorDecAdv
  have hsim : indCPADSimGame S tfheGateIdealDec false witXorDecAdv = PMF.pure true := by
    simp [indCPADSimGame, witXorDecAdv, runWith_norm, indCPADSimOracle, tfheGateIdealDec,
      pmf_norm, S, witGateScheme, tfheGateScheme, evalGatePlain, BootBinGate.eval, PMF.bind_const]
  exact ⟨hreal.trans hsim,
    indCPADAdvantage_tfheGateScheme_eq_sim 1 1 1 1 1 _ _ eLaw _ _
      (by decide) (by decide) (by decide) hin hbk hksk hmargin witXorDecAdv,
    indCPADAdvantage_tfheGateScheme_eq_passive 1 1 1 1 1 _ _ eLaw _ _
      (by decide) (by decide) (by decide) hin hbk hksk hmargin witXorDecAdv,
    indCPADGuessAdvantage_tfheGateScheme_eq_sim 1 1 1 1 1 _ _ eLaw _ _
      (by decide) (by decide) (by decide) hin hbk hksk hmargin witXorDecAdv⟩

-- Witness 3 (boundary separation witness): at noise `e = q / 8 = 8192`, `witOverflowDecAdv`
-- (querying `Enc(false, false)` then `Dec(0)`) separates `indCPADRealGame` (`PMF.pure true`)
-- from `indCPADSimGame` (`PMF.pure false`) with exact advantage `1`.
private example :
    let S := witGateScheme (PMF.pure ((65536 / 8 : ℕ) : ℤ))
    indCPADRealGame S false witOverflowDecAdv = PMF.pure true ∧
    indCPADSimGame S tfheGateIdealDec false witOverflowDecAdv = PMF.pure false ∧
    Game.advantage (indCPADRealGame S false witOverflowDecAdv)
      (indCPADSimGame S tfheGateIdealDec false witOverflowDecAdv) = 1 := by
  intro S
  have hreal : indCPADRealGame S false witOverflowDecAdv = PMF.pure true := by
    unfold indCPADRealGame
    refine (PMF.bind_congr_on_support S.keyGen _ (fun _ => PMF.pure true) fun kp _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [witOverflowDecAdv, runWith_norm, indCPADOracle, pmf_norm, S, witGateScheme,
      tfheGateScheme, lweCtLaw]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a _ => ?_).trans
      (PMF.bind_const _ _)
    have hfail := tfheGate_decode_fails_of_overflow (q := 65536) (by decide) kp.sk
      (shiftLWECt (boolPhase 65536 false : ZMod 65536)
        (lweEncrypt (binarySecret 65536 kp.sk) a (((65536 / 8 : ℕ) : ℤ) : ZMod 65536)))
      (by rw [phase_shiftLWECt, phase_lweEncrypt, Int.cast_add, add_comm])
    simpa only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.getElem?_cons_zero, pmf_norm,
      Option.getD_some] using congrArg PMF.pure hfail
  have hsim : indCPADSimGame S tfheGateIdealDec false witOverflowDecAdv = PMF.pure false := by
    simp [indCPADSimGame, witOverflowDecAdv, runWith_norm, indCPADSimOracle, tfheGateIdealDec,
      pmf_norm, PMF.bind_const]
  refine ⟨hreal, hsim, ?_⟩
  rw [hreal, hsim]
  simp [Game.advantage, Game.succProbability]

end Cslib.Crypto.RLWE.TFHE
