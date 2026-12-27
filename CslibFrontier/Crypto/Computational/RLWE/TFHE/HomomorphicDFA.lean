/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CMuxTree
public import CslibFrontier.Crypto.Computational.RLWE.TFHE
public import CslibFrontier.Init

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homomorphic Deterministic Finite Automaton Evaluation for TFHE

Formalizes deterministic algebraic correctness and worst-case `ℓ_∞` noise bounds for two homomorphic
deterministic finite automaton (DFA) evaluators over encrypted input streams (background:
[ChillottiGamaGeorgievaIzabachene2017], [ChillottiGamaGeorgievaIzabachene2016],
[GentrySahaiWaters2013]):

1. **Reverse-order bootstrapping-free RGSW `CMuxTree` DFA (`rgswDFAEval`, `rgswDFANoiseBound`,
   `rgswDFAEval_phase_and_noise_le`, `rgswDFAEval_decode_correct`):** processes `L` encrypted
   `k`-bit symbols backwards from layer `L` down to layer `0`, tabulating every layer via
   `Vector.ofFn` and `materializeCiphertext` and applying `RLWE.cmuxTree` at each state. Phase
   noise grows strictly additively as `L * k * (2 * ℓ * d * (2 ^ b - 1) * B_rgsw)` with no `Odd q`
   requirement, and `L ≠ 0 → k ≠ 0 →` guards allow `q = 0` and empty key inputs when `L = 0` or
   `k = 0`.
2. **Forward bootstrapped unbounded-length LWE DFA (`lweDFATransitionLUT`, `lweDFAEval`,
   `lweDFAEval_phase_and_noise_le`, `lweDFAEval_decode_correct`):** encodes state–symbol pairs
   `(st, a)` into the half-torus `[0, d)` of `ZMod (2 * d)` (message space `P_tot = 2 * numStates *
   A`) with half-bucket centering to avoid negacyclicity wraparound, advancing one `TFHE.pbs` call
   per input symbol. After any `L ≥ 1` symbols, output noise is bounded by `pbsNoiseBound`
   independent of stream length `L`, with `L ≠ 0 →` guards permitting `q = 0` at `L = 0`.

## Scope

* All definitions are computable (`0` `noncomputable` definitions) and all theorems are
  deterministic algebraic phase identities and worst-case `ℓ_∞` noise bounds over
  `Negacyclic (ZMod q) d` and `LWECiphertext n q`. No probabilistic noise distribution, security
  reduction, or asymptotic runtime claim is proved.
* `rgswDFAEval` materializes every time-layer with `Vector.ofFn` and `materializeCiphertext`
  (hoisting `stream revT` outside the state loop); `RLWE.cmuxTree` compiles via
  `@[csimp] cmuxTree_eq_cmuxTreeImpl` to `Vector`-buffered `cmuxTreeImpl` (`rgswCMuxBatch`) between
  its internal `k` bit levels (only the logical specification uses
  `Fin (2 ^ k) → Ciphertext d q`). `rgswDFAEval` supports arbitrary even or odd `q` (deriving
  `0 < q` from `hdec` in `rgswDFAEval_decode_correct`) and guards all key and modulus hypotheses on
  `L ≠ 0 → k ≠ 0 →`.
* `lweDFATransitionLUT` partitions `[0, d)` into `numStates * A` equal half-open buckets without
  requiring `numStates * A ∣ d`; `lweDFAEval` uses a rational half-bucket margin `hmargin`
  (incorporating both input rounding and `q % P_tot` truncation error) and omits `Odd q`.
  `lweDFAEval_phase_and_noise_le` guards all key, stream, modulus, and margin hypotheses on
  `L ≠ 0 →`; `lweDFAEval_decode_correct` derives `0 < q` from `hdec` and requires `[NeZero A]` for
  `NeZero (2 * (numStates * A))` in `ZMod.modulusSwitch` and non-collapse of `q / P_tot`.
* Witness `W1` verifies the 3-state binary divisibility-by-3 DFA over even `q = 2 ^ 20` (`d = 32`,
  `n = 2`, `s_in = ![true, true]`, `S = negacyclicX`, nonzero masks `1`, nonzero errors) for
  `rgswDFAEval_decode_correct` on `110₂` (accept) and `101₂` (reject), and for
  `lweDFAEval_decode_correct` on `110₂` and a `100`-bit stream under the same `q = 2 ^ 20`. Witness
  `W2` checks `L = 0` and `k = 0` boundaries at `q = 0, b = ℓ = 0`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.dfaRun`: plaintext DFA state transition fold over an `L`-symbol word.
* `Cslib.Crypto.RLWE.TFHE.rgswDFANoiseBound`: additive worst-case noise bound
  `L * k * (2 * ℓ * d * (2 ^ b - 1) * B_rgsw)` for `rgswDFAEval` (distinct from
  `TFHE.pbsNoiseBound`, which covers `n` bootstrapping steps plus a key-switching term).
* `Cslib.Crypto.RLWE.TFHE.rgswDFAEval`: reverse-order `Vector`-tabulated RGSW `CMuxTree` DFA
  evaluator.
* `Cslib.Crypto.RLWE.TFHE.lweDFATransitionLUT`: negacyclic half-torus transition lookup table for
  `lweDFAEval`.
* `Cslib.Crypto.RLWE.TFHE.lweDFAEval`: forward bootstrapped LWE DFA evaluator with
  stream-length-independent refresh.

## Main results

* `Cslib.Crypto.RLWE.TFHE.rgswDFAEval_phase_and_noise_le`: exact phase identity and additive
  `L * k`-linear noise bound for `rgswDFAEval`, guarded on `L ≠ 0 → k ≠ 0 →`.
* `Cslib.Crypto.RLWE.TFHE.rgswDFAEval_decode_correct`: `ZMod.modulusSwitch p` decoding of the
  final DFA output from `rgswDFAEval`.
* `Cslib.Crypto.RLWE.TFHE.isNegacyclicLUT_lweDFATransitionLUT`: `lweDFATransitionLUT` satisfies
  `IsNegacyclicLUT d q` for all `d` and `q` (including `d = 0`).
* `Cslib.Crypto.RLWE.TFHE.lweDFATransitionLUT_eq_step`: half-bucket decoding lemma evaluating
  `lweDFATransitionLUT` at any integer within `d / (2 * numStates * A)` of the bucket midpoint.
* `Cslib.Crypto.RLWE.TFHE.lweDFAEval_phase_and_noise_le`: stream-length-independent
  `if L = 0 then 0 else pbsNoiseBound ...` phase and noise bound for `lweDFAEval`.
* `Cslib.Crypto.RLWE.TFHE.lweDFAEval_decode_correct`: `ZMod.modulusSwitch` recovery of the final
  DFA state `dfaRun step q₀ w` for arbitrary stream lengths `L`.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Packed Homomorphic Operations
  and Efficient Circuit Bootstrapping for TFHE*][ChillottiGamaGeorgievaIzabachene2017],
  ASIACRYPT 2017, LNCS 10624, pp. 377–408.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE

/-! ### 1. Plaintext DFA Execution -/

/-- Run a deterministic finite automaton with transition function `step` from initial state `q₀`
over the `L`-symbol input word `w`. -/
@[expose] def dfaRun {numStates A L : ℕ} (step : Fin numStates → Fin A → Fin numStates)
    (q₀ : Fin numStates) (w : Fin L → Fin A) : Fin numStates :=
  Fin.foldl L (fun st t => step st (w t)) q₀

private def dfaRunFrom {numStates A L : ℕ} (step : Fin numStates → Fin A → Fin numStates)
    (w : Fin L → Fin A) (off t : ℕ) (ht : off + t ≤ L) (st : Fin numStates) : Fin numStates :=
  Fin.foldl t (fun s j => step s (w ⟨off + j.val, by omega⟩)) st

private theorem dfaRunFrom_succ {numStates A L : ℕ} (step : Fin numStates → Fin A → Fin numStates)
    (w : Fin L → Fin A) (off t : ℕ) (ht : off + (t + 1) ≤ L) (st : Fin numStates) :
    dfaRunFrom step w off (t + 1) ht st =
      dfaRunFrom step w (off + 1) t (by omega) (step st (w ⟨off, by omega⟩)) := by
  unfold dfaRunFrom
  rw [Fin.foldl_succ]
  simp only [Fin.val_zero, add_zero, Fin.val_succ]
  congr 1
  funext s j
  congr 2
  exact Fin.ext (by dsimp only; omega)

/-! ### 2. Reverse-Order RGSW `CMuxTree` DFA Evaluation -/

/-- Purely additive worst-case `ℓ_∞` noise bound for `rgswDFAEval`:
`L * k * (2 * ℓ * d * (2 ^ b - 1) * B_rgsw)`. -/
@[expose] def rgswDFANoiseBound (L k d b ℓ B_rgsw : ℕ) : ℕ :=
  L * k * (2 * ℓ * d * (2 ^ b - 1) * B_rgsw)

/-- Reverse-order bootstrapping-free RGSW `CMuxTree` DFA evaluation: initializes layer `L` with
trivial RLWE encryptions of `out st`, folds backwards over `t = L - 1, ..., 0`, tabulates each
layer with `Vector.ofFn` and `materializeCiphertext`, and returns the ciphertext at `q₀`. -/
@[expose] def rgswDFAEval {numStates d q ℓ k L : ℕ} (b : ℕ)
    (step : Fin numStates → Fin (2 ^ k) → Fin numStates) (q₀ : Fin numStates)
    (out : Fin numStates → ZMod q) (stream : Fin L → Fin k → RGSWCiphertext d q ℓ) :
    Ciphertext d q :=
  let initLayer : Vector (Ciphertext d q) numStates :=
    Vector.ofFn fun st => ⟨0, algebraMap (ZMod q) (Negacyclic (ZMod q) d) (out st)⟩
  let finalLayer := Fin.foldl L
    (fun cur idx =>
      let sel := stream ⟨L - 1 - idx.val, by omega⟩
      Vector.ofFn fun st =>
        materializeCiphertext (cmuxTree b ℓ k sel fun sym => cur.get (step st sym)))
    initLayer
  finalLayer.get q₀

private theorem phase_rgswDFA_foldl {numStates d q ℓ k L : ℕ} (b B_rgsw : ℕ)
    (hq_pos : L ≠ 0 → k ≠ 0 → 0 < q) (hq_decomp : L ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (S : Negacyclic (ZMod q) d) (step : Fin numStates → Fin (2 ^ k) → Fin numStates)
    (out : Fin numStates → ZMod q) (w : Fin L → Fin (2 ^ k))
    (stream : Fin L → Fin k → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin L → Fin k → Fin ℓ → Negacyclic ℤ d)
    (hstream : L ≠ 0 → k ≠ 0 → ∀ t lvl,
      IsRGSW b S (if (w t).val.testBit lvl.val then 1 else 0) (stream t lvl) (e₀ t lvl) (e₁ t lvl))
    (he₀ : L ≠ 0 → k ≠ 0 → ∀ t lvl j i, |(e₀ t lvl j).coeffs i| ≤ B_rgsw)
    (he₁ : L ≠ 0 → k ≠ 0 → ∀ t lvl j i, |(e₁ t lvl j).coeffs i| ≤ B_rgsw)
    (t : ℕ) (ht : t ≤ L) (st : Fin numStates) :
    ∃ e_st : Negacyclic ℤ d,
      ((Fin.foldl t
        (fun (cur : Vector (Ciphertext d q) numStates) (idx : Fin t) =>
          let sel := stream ⟨L - 1 - idx.val, by omega⟩
          Vector.ofFn fun s =>
            materializeCiphertext (cmuxTree b ℓ k sel fun sym => cur.get (step s sym)))
        (Vector.ofFn fun s =>
          ⟨0, algebraMap (ZMod q) (Negacyclic (ZMod q) d) (out s)⟩)).get st).phase S =
        algebraMap (ZMod q) (Negacyclic (ZMod q) d)
          (out (dfaRunFrom step w (L - t) t (by omega) st)) + castPoly e_st ∧
      ∀ i : Fin d, |e_st.coeffs i| ≤ rgswDFANoiseBound t k d b ℓ B_rgsw := by
  induction t generalizing st with
  | zero =>
    refine ⟨0, ?_, fun _ => by simp [rgswDFANoiseBound]⟩
    have hg : ∀ {α : Type} (f : Fin numStates → α), (Vector.ofFn f).get st = f st :=
      fun _ => Vector.getElem_ofFn st.isLt
    simp [Fin.foldl_zero, hg, dfaRunFrom, Ciphertext.phase]
  | succ t ih =>
    have hLne : L ≠ 0 := by omega
    rw [Fin.foldl_succ_last]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hg : ∀ {α : Type} (f : Fin numStates → α), (Vector.ofFn f).get st = f st :=
      fun _ => Vector.getElem_ofFn st.isLt
    rw [hg, materializeCiphertext_eq]
    let revT : Fin L := ⟨L - 1 - t, by omega⟩
    let nextSt := step st (w revT)
    obtain ⟨e_prev, hph_prev, hbd_prev⟩ := ih (Nat.le_of_succ_le ht) nextSt
    have hstep : ∃ e_tree : Negacyclic ℤ d,
        (cmuxTree b ℓ k (stream revT) fun sym =>
          (Fin.foldl t
            (fun (cur : Vector (Ciphertext d q) numStates) (idx : Fin t) =>
              let sel := stream ⟨L - 1 - idx.val, by omega⟩
              Vector.ofFn fun s =>
                materializeCiphertext (cmuxTree b ℓ k sel fun sym' => cur.get (step s sym')))
            (Vector.ofFn fun s =>
              ⟨0, algebraMap (ZMod q) (Negacyclic (ZMod q) d) (out s)⟩)).get
            (step st sym)).phase S =
          algebraMap (ZMod q) (Negacyclic (ZMod q) d)
            (out (dfaRunFrom step w (L - (t + 1)) (t + 1) (by omega) st)) +
            castPoly (e_prev + e_tree) ∧
        ∀ i : Fin d, |e_tree.coeffs i| ≤ k * (2 * ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw) := by
      have hrun_eq : dfaRunFrom step w (L - (t + 1)) (t + 1) (by omega) st =
          dfaRunFrom step w (L - t) t (by omega) nextSt := by
        have h := dfaRunFrom_succ step w (L - (t + 1)) t (by omega) st
        have h1 : (⟨L - (t + 1), by omega⟩ : Fin L) = revT := Fin.ext (by dsimp only [revT]; omega)
        simpa only [show L - (t + 1) + 1 = L - t by omega, h1, nextSt] using h
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hsym : w revT = ⟨0, Nat.zero_lt_one⟩ :=
          Fin.ext (Nat.lt_one_iff.mp (w revT).isLt)
        refine ⟨0, ?_, fun _ => by simp⟩
        rw [hrun_eq, add_zero]
        simpa only [cmuxTree, ← hsym, nextSt] using hph_prev
      · have : NeZero q := ⟨(hq_pos hLne hkpos.ne').ne'⟩
        obtain ⟨e_tree, ht_ph, ht_bd⟩ := cmuxTree_correct_and_noise_le b ℓ B_rgsw k
          (hq_decomp hLne hkpos.ne') S (w revT) (stream revT) (e₀ revT) (e₁ revT)
          (hstream hLne hkpos.ne' revT) (he₀ hLne hkpos.ne' revT) (he₁ hLne hkpos.ne' revT) _
        refine ⟨e_tree, ?_, ht_bd⟩
        rw [ht_ph, hph_prev, map_add, add_assoc, hrun_eq]
    obtain ⟨e_tree, hph, hbd_tree⟩ := hstep
    refine ⟨e_prev + e_tree, hph, fun i => ?_⟩
    rw [Negacyclic.coeffs_add, Pi.add_apply]
    calc |e_prev.coeffs i + e_tree.coeffs i|
        ≤ |e_prev.coeffs i| + |e_tree.coeffs i| := abs_add_le _ _
      _ ≤ (rgswDFANoiseBound t k d b ℓ B_rgsw : ℤ) +
            (k * (2 * ℓ * d * (2 ^ b - 1) * B_rgsw) : ℕ) :=
          add_le_add (hbd_prev i) (hbd_tree i)
      _ = (rgswDFANoiseBound (t + 1) k d b ℓ B_rgsw : ℤ) := by
          simp only [rgswDFANoiseBound]
          push_cast
          ring

/-- **Reverse-order RGSW DFA phase and additive noise theorem**: evaluating `rgswDFAEval` on an
encrypted `L`-symbol stream of `k`-bit symbols preserves `out (dfaRun step q₀ w)` in the constant
coefficient with purely additive noise `≤ rgswDFANoiseBound L k d b ℓ B_rgsw` (independent of
`Odd q` and guarded on `L ≠ 0 → k ≠ 0 →`). -/
theorem rgswDFAEval_phase_and_noise_le {numStates d q ℓ k L : ℕ} (b B_rgsw : ℕ)
    (hq_pos : L ≠ 0 → k ≠ 0 → 0 < q) (hq_decomp : L ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (S : Negacyclic (ZMod q) d) (step : Fin numStates → Fin (2 ^ k) → Fin numStates)
    (q₀ : Fin numStates) (out : Fin numStates → ZMod q) (w : Fin L → Fin (2 ^ k))
    (stream : Fin L → Fin k → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin L → Fin k → Fin ℓ → Negacyclic ℤ d)
    (hstream : L ≠ 0 → k ≠ 0 → ∀ t lvl,
      IsRGSW b S (if (w t).val.testBit lvl.val then 1 else 0) (stream t lvl) (e₀ t lvl) (e₁ t lvl))
    (he₀ : L ≠ 0 → k ≠ 0 → ∀ t lvl j i, |(e₀ t lvl j).coeffs i| ≤ B_rgsw)
    (he₁ : L ≠ 0 → k ≠ 0 → ∀ t lvl j i, |(e₁ t lvl j).coeffs i| ≤ B_rgsw) :
    ∃ e_out : Negacyclic ℤ d,
      (rgswDFAEval b step q₀ out stream).phase S =
        algebraMap (ZMod q) (Negacyclic (ZMod q) d) (out (dfaRun step q₀ w)) + castPoly e_out ∧
      ∀ i : Fin d, |e_out.coeffs i| ≤ rgswDFANoiseBound L k d b ℓ B_rgsw := by
  have hrun : dfaRunFrom step w (L - L) L (by omega) q₀ = dfaRun step q₀ w := by
    simp only [dfaRunFrom, dfaRun, Nat.sub_self, zero_add]
  simpa only [rgswDFAEval, hrun] using
    phase_rgswDFA_foldl b B_rgsw hq_pos hq_decomp S step out w stream e₀ e₁ hstream he₀ he₁
      L le_rfl q₀

/-- **Reverse-order RGSW DFA decoding correctness**: when `out st` encodes `g st : ZMod p` at scale
`⌊q / p⌋` and the additive noise budget holds, `ZMod.modulusSwitch p` on coefficient `0` of the
phase recovers `g (dfaRun step q₀ w)` (deriving `0 < q` from `hdec` and guarding keys on
`L ≠ 0 → k ≠ 0 →`). -/
theorem rgswDFAEval_decode_correct {numStates d q ℓ k L p : ℕ} [NeZero d] [NeZero p] (b B_rgsw : ℕ)
    (hq_decomp : L ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (S : Negacyclic (ZMod q) d) (step : Fin numStates → Fin (2 ^ k) → Fin numStates)
    (q₀ : Fin numStates) (g : Fin numStates → ZMod p) (w : Fin L → Fin (2 ^ k))
    (stream : Fin L → Fin k → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin L → Fin k → Fin ℓ → Negacyclic ℤ d)
    (hstream : L ≠ 0 → k ≠ 0 → ∀ t lvl,
      IsRGSW b S (if (w t).val.testBit lvl.val then 1 else 0) (stream t lvl) (e₀ t lvl) (e₁ t lvl))
    (he₀ : L ≠ 0 → k ≠ 0 → ∀ t lvl j i, |(e₀ t lvl j).coeffs i| ≤ B_rgsw)
    (he₁ : L ≠ 0 → k ≠ 0 → ∀ t lvl j i, |(e₁ t lvl j).coeffs i| ≤ B_rgsw)
    (hdec : 2 * p * rgswDFANoiseBound L k d b ℓ B_rgsw + 2 * (p - 1) * (q % p) < q) :
    let out : Fin numStates → ZMod q := fun st => (((g st).val * (q / p) : ℕ) : ZMod q)
    ZMod.modulusSwitch p (((rgswDFAEval b step q₀ out stream).phase S).coeffs 0) =
      g (dfaRun step q₀ w) := by
  intro out
  have hq_pos : 0 < q := Nat.zero_lt_of_lt hdec
  obtain ⟨e_out, hph, hbd⟩ := rgswDFAEval_phase_and_noise_le b B_rgsw (fun _ _ => hq_pos) hq_decomp
    S step q₀ out w stream e₀ e₁ hstream he₀ he₁
  have hc0 := congrArg (fun x => x.coeffs 0) hph
  simp only [Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_algebraMap, Fin.val_zero,
    ↓reduceIte, coeffs_mapPoly, Int.coe_castRingHom] at hc0
  rw [hc0]
  dsimp only [out]
  rw [Nat.cast_mul, show (((g (dfaRun step q₀ w)).val : ZMod q) * ((q / p : ℕ) : ZMod q) +
      (e_out.coeffs 0 : ZMod q)) =
      ((((g (dfaRun step q₀ w)).val : ℤ) * (q / p : ℕ) + e_out.coeffs 0 : ℤ) : ZMod q) by
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast],
    mul_comm ((g (dfaRun step q₀ w)).val : ℤ)]
  exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq (hbd 0) hdec

/-! ### 3. Forward Bootstrapped Unbounded-Length LWE DFA Evaluation -/

/-- Negacyclic half-torus transition lookup table on `ZMod (2 * d)` for a DFA with `numStates`
states and alphabet size `A`: partitions `[0, d)` into `numStates * A` buckets mapping bucket
`st * A + a` to `((step st a).val * (q / (2 * (numStates * A))))`, and negates on `[d, 2 * d)`. -/
@[expose] def lweDFATransitionLUT {numStates A : ℕ} (d q : ℕ)
    (step : Fin numStates → Fin A → Fin numStates) (x : ZMod (2 * d)) : ZMod q :=
  if d = 0 then 0
  else
    let total := numStates * A
    let P_tot := 2 * total
    let raw := if x.val < d then x.val else x.val - d
    let idx := raw * total / d
    let val : ZMod q :=
      if h : idx < total ∧ A ≠ 0 then
        let hA : 0 < A := Nat.pos_of_ne_zero h.2
        let st : Fin numStates := ⟨idx / A, (Nat.div_lt_iff_lt_mul hA).mpr
          (by simpa only [total, mul_comm] using h.1)⟩
        let a : Fin A := ⟨idx % A, Nat.mod_lt _ hA⟩
        (((step st a).val * (q / P_tot) : ℕ) : ZMod q)
      else 0
    if x.val < d then val else -val

/-- `lweDFATransitionLUT d q step` is negacyclic on `ZMod (2 * d)` for all `d` and `q`
(including `d = 0`). -/
theorem isNegacyclicLUT_lweDFATransitionLUT {numStates A : ℕ} (d q : ℕ)
    (step : Fin numStates → Fin A → Fin numStates) :
    IsNegacyclicLUT d q (lweDFATransitionLUT d q step) := by
  intro x
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [lweDFATransitionLUT]
  · have : NeZero (2 * d) := ⟨by omega⟩
    have hx : x.val < 2 * d := ZMod.val_lt x
    by_cases hlt : x.val < d
    · have hv : (x + (d : ZMod (2 * d))).val = x.val + d := by
        rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : d < 2 * d),
          Nat.mod_eq_of_lt (by omega : x.val + d < 2 * d)]
      simp [lweDFATransitionLUT, hd.ne', hv, hlt, show ¬ x.val + d < d by omega]
    · have hv : (x + (d : ZMod (2 * d))).val = x.val - d := by
        rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : d < 2 * d),
          show x.val + d = (x.val - d) + 2 * d by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : x.val - d < 2 * d)]
      simp [lweDFATransitionLUT, hd.ne', hv, hlt, show x.val - d < d by omega]

/-- Evaluating `lweDFATransitionLUT d q step` at any integer `μ_ms` strictly within
`d / (2 * numStates * A)` of the midpoint of bucket `(st, a)` returns `step st a` scaled by
`⌊q / (2 * numStates * A)⌋`. -/
theorem lweDFATransitionLUT_eq_step {numStates A d q : ℕ}
    (step : Fin numStates → Fin A → Fin numStates) (st : Fin numStates) (a : Fin A) (μ_ms : ℤ)
    (hwin : |(μ_ms : ℚ) - ((st.val * A + a.val : ℕ) : ℚ) * (d : ℚ) / (numStates * A : ℕ) -
        (d : ℚ) / (2 * (numStates * A : ℕ))| < (d : ℚ) / (2 * (numStates * A : ℕ))) :
    lweDFATransitionLUT d q step (μ_ms : ZMod (2 * d)) =
      (((step st a).val * (q / (2 * (numStates * A))) : ℕ) : ZMod q) := by
  have hA : 0 < A := a.pos
  have hN : 0 < numStates := st.pos
  have htot : 0 < numStates * A := Nat.mul_pos hN hA
  set total := numStates * A
  set idx := st.val * A + a.val
  have hidx_lt : idx < total := by
    calc st.val * A + a.val < st.val * A + A := Nat.add_lt_add_left a.isLt _
      _ = (st.val + 1) * A := by rw [Nat.succ_mul]
      _ ≤ numStates * A := Nat.mul_le_mul_right A st.isLt
  have hrat := abs_lt.mp hwin
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_z : d = 0 := Nat.eq_zero_of_not_pos hd0
    simp only [hd_z, Nat.cast_zero, zero_div, mul_zero, sub_zero] at hrat
    exact absurd (hrat.1.trans hrat.2) (lt_irrefl _)
  have htot_q : (0 : ℚ) < (total : ℚ) := Nat.cast_pos.mpr htot
  have hd_q : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
  have hlo_q : (idx : ℚ) * (d : ℚ) < (μ_ms : ℚ) * (total : ℚ) := by
    have h1 := mul_lt_mul_of_pos_right hrat.1 htot_q
    field_simp at h1
    linarith
  have hhi_q : (μ_ms : ℚ) * (total : ℚ) < ((idx + 1 : ℕ) : ℚ) * (d : ℚ) := by
    have h2 := mul_lt_mul_of_pos_right hrat.2 htot_q
    field_simp at h2
    cast_linarith [h2]
  have hlo : idx * d < μ_ms * total := by exact_mod_cast hlo_q
  have hhi : μ_ms * total < (idx + 1) * d := by exact_mod_cast hhi_q
  have hμ_pos : 0 < μ_ms := by nlinarith
  have hμ_lt : μ_ms < d := by nlinarith
  have hval_eq : (μ_ms : ZMod (2 * d)).val = μ_ms.toNat := by
    have hnat : (μ_ms.toNat : ZMod (2 * d)) = (μ_ms : ZMod (2 * d)) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hμ_pos.le]
    rw [← hnat, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : μ_ms.toNat < 2 * d)]
  have hμ_lt_d : μ_ms.toNat < d := by omega
  have hdiv_eq : μ_ms.toNat * total / d = idx := by
    have hcast : (μ_ms.toNat : ℤ) = μ_ms := Int.toNat_of_nonneg hμ_pos.le
    exact Nat.div_eq_of_lt_le
      (by zify; rw [hcast]; linarith)
      (by zify; rw [hcast]; linarith)
  have hidx_eq : idx = a.val + A * st.val := by
    dsimp only [idx]
    ring
  have hst_div : idx / A = st.val := by
    rw [hidx_eq, Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt a.isLt, zero_add]
  have ha_mod : idx % A = a.val := by
    rw [hidx_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
  have hdiv_eq' : μ_ms.toNat * (numStates * A) / d = idx := hdiv_eq
  have hcond : idx < numStates * A ∧ A ≠ 0 := ⟨hidx_lt, hA.ne'⟩
  unfold lweDFATransitionLUT
  simp only [hd_pos.ne', ↓reduceIte, hval_eq, hμ_lt_d, hdiv_eq', dite_eq_left hcond]
  congr 2
  have h1 : (⟨idx / A, (Nat.div_lt_iff_lt_mul hA).mpr (by simpa [mul_comm] using hidx_lt)⟩ :
      Fin numStates) = st := Fin.ext hst_div
  have h2 : (⟨idx % A, Nat.mod_lt _ hA⟩ : Fin A) = a := Fin.ext ha_mod
  exact congrArg₂ step h1 h2 ▸ rfl

/-- Forward bootstrapped unbounded-length LWE DFA evaluation: starts at a trivial encryption of
`q₀`, and at each symbol `t : Fin L` forms `A • ct_st + stream t + q / (2 * P_tot)` and applies
one `TFHE.pbs` with `lweDFATransitionLUT` (materializing every LWE ciphertext via
`materializeLWECt`). -/
@[expose] def lweDFAEval {numStates A d q ℓ_br ℓ_ks n L : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (step : Fin numStates → Fin A → Fin numStates) (q₀ : Fin numStates)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (stream : Fin L → LWECiphertext n q) : LWECiphertext n q :=
  let P_tot := 2 * (numStates * A)
  let lut := lweDFATransitionLUT d q step
  let ct₀ : LWECiphertext n q := ⟨0, ((q₀.val * (q / P_tot) : ℕ) : ZMod q)⟩
  Fin.foldl L
    (fun ct_st t =>
      let sym := stream t
      let ct_pair := materializeLWECt
        ⟨fun i => (A : ZMod q) * ct_st.mask i + sym.mask i,
          (A : ZMod q) * ct_st.body + sym.body + ((q / (2 * P_tot) : ℕ) : ZMod q)⟩
      materializeLWECt (pbs b_g b_ks bk ksk lut ct_pair))
    ct₀

private theorem lweDFA_pair_dist_le {total d q : ℕ} (hq_pos : 0 < q) (htot : 0 < total)
    (idx : ℕ) (hidx : idx < total) (e_pair : ℤ) (B_pair : ℕ) (he : |e_pair| ≤ B_pair) :
    let P_tot := 2 * total
    let μ_q : ℤ := (idx : ℤ) * (q / P_tot : ℕ) + (q / (2 * P_tot) : ℕ) + e_pair
    |(2 * d : ℚ) / q * (μ_q : ℚ) - (idx : ℚ) * (d : ℚ) / total - (d : ℚ) / (2 * total)| ≤
      (2 * d : ℚ) / q * ((B_pair + total : ℕ) : ℚ) := by
  intro P_tot μ_q
  have hP_pos : (0 : ℚ) < P_tot := Nat.cast_pos.mpr (by omega)
  have h2P_pos : (0 : ℚ) < 2 * P_tot := by positivity
  have hq_q : (0 : ℚ) < q := Nat.cast_pos.mpr hq_pos
  have hdiv (m : ℕ) (hm : (0 : ℚ) < m) :
      ((q / m : ℕ) : ℚ) = (q : ℚ) / m - ((q % m : ℕ) : ℚ) / m := by
    field_simp
    cast_linarith [Nat.div_add_mod q m]
  set err_div : ℚ :=
    (idx : ℚ) * ((q % P_tot : ℕ) : ℚ) / P_tot + ((q % (2 * P_tot) : ℕ) : ℚ) / (2 * P_tot)
  have hdiff : (2 * d : ℚ) / q * (μ_q : ℚ) - (idx : ℚ) * (d : ℚ) / total -
      (d : ℚ) / (2 * total) = (2 * d : ℚ) / q * ((e_pair : ℚ) - err_div) := by
    have hP_val : (P_tot : ℚ) = 2 * (total : ℚ) := by simp [P_tot]
    simp only [μ_q, err_div, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      hdiv P_tot hP_pos, hdiv (2 * P_tot) (by positivity), Nat.cast_mul, Nat.cast_ofNat, hP_val]
    field_simp
    ring
  have herr_le : err_div ≤ (total : ℚ) := by
    have ht1 : (idx : ℚ) * ((q % P_tot : ℕ) : ℚ) / P_tot ≤ (idx : ℚ) := (div_le_iff₀ hP_pos).mpr <|
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mod_lt q (by omega)).le)
        (Nat.cast_nonneg idx)
    have ht2 : ((q % (2 * P_tot) : ℕ) : ℚ) / (2 * P_tot) ≤ 1 := (div_le_one h2P_pos).mpr
      (by exact_mod_cast (Nat.mod_lt q (by omega : 0 < 2 * P_tot)).le)
    cast_linarith [ht1, ht2, hidx]
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he_q : |(e_pair : ℚ)| ≤ (B_pair : ℚ) := by exact_mod_cast he
  rw [Nat.cast_add]
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity : 0 ≤ err_div)]; linarith)

private theorem lweDFA_step_phase_and_noise_le {numStates A d q ℓ_br ℓ_ks n : ℕ} [NeZero d]
    (b_g b_ks B_rgsw B_lweks B_sym : ℕ) (hq_pos : 0 < q)
    (hq_g : q ≤ 2 ^ (ℓ_br * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (step : Fin numStates → Fin A → Fin numStates)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (e₀ e₁ : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (ct_st sym : LWECiphertext n q) (st : Fin numStates) (a : Fin A) (e_st e_sym : ℤ)
    (hph_st : ct_st.phase (binarySecret q s_in) =
      (((st.val : ℤ) * (q / (2 * (numStates * A)) : ℕ) + e_st : ℤ) : ZMod q))
    (hbd_st : |e_st| ≤ pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks)
    (hph_sym : sym.phase (binarySecret q s_in) =
      (((a.val : ℤ) * (q / (2 * (numStates * A)) : ℕ) + e_sym : ℤ) : ZMod q))
    (hbd_sym : |e_sym| ≤ B_sym)
    (hmargin : (2 * d : ℚ) / q *
        ((A * pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks + B_sym +
          numStates * A : ℕ) : ℚ) +
      (1 + (BitString.weight s_in : ℚ)) / 2 < (d : ℚ) / (2 * (numStates * A : ℕ))) :
    let P_tot := 2 * (numStates * A)
    let ct_pair := materializeLWECt
      ⟨fun i => (A : ZMod q) * ct_st.mask i + sym.mask i,
        (A : ZMod q) * ct_st.body + sym.body + ((q / (2 * P_tot) : ℕ) : ZMod q)⟩
    ∃ e_next : ℤ,
      (materializeLWECt (pbs b_g b_ks bk ksk (lweDFATransitionLUT d q step) ct_pair)).phase
          (binarySecret q s_in) =
        ((((step st a).val : ℤ) * (q / P_tot : ℕ) + e_next : ℤ) : ZMod q) ∧
      |e_next| ≤ pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks := by
  intro P_tot ct_pair
  have : NeZero q := ⟨hq_pos.ne'⟩
  let B_pbs := pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks
  let idx := st.val * A + a.val
  let e_pair : ℤ := (A : ℤ) * e_st + e_sym
  have hpair_ph : ct_pair.phase (binarySecret q s_in) =
      (((idx : ℤ) * (q / P_tot : ℕ) + (q / (2 * P_tot) : ℕ) + e_pair : ℤ) : ZMod q) := by
    simp only [ct_pair, materializeLWECt_eq, LWECiphertext.phase, dotProduct, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    simp only [LWECiphertext.phase, dotProduct] at hph_st hph_sym
    rw [eq_add_of_sub_eq hph_st, eq_add_of_sub_eq hph_sym]
    simp only [idx, e_pair, P_tot, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add,
      Nat.cast_mul]
    ring
  obtain ⟨μ_ms, e_next, _, hms_bd, hpbs_ph, hpbs_bd⟩ := phase_pbs b_g b_ks B_rgsw B_lweks
    hq_g hq_ks S s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk (lweDFATransitionLUT d q step)
    (isNegacyclicLUT_lweDFATransitionLUT d q step) ct_pair _ hpair_ph
  have he_pair_bd : |e_pair| ≤ (A * B_pbs + B_sym : ℕ) := by
    rw [Nat.cast_add, Nat.cast_mul]
    exact (abs_add_le _ _).trans <| add_le_add
      (by simpa only [abs_mul, abs_of_nonneg (Int.natCast_nonneg A)] using
        mul_le_mul_of_nonneg_left hbd_st (Int.natCast_nonneg A)) hbd_sym
  have hdist := lweDFA_pair_dist_le (d := d) hq_pos (Nat.mul_pos st.pos a.pos)
    idx (by dsimp only [idx]; nlinarith [st.isLt, a.isLt]) e_pair (A * B_pbs + B_sym) he_pair_bd
  have hwin : |(μ_ms : ℚ) - (idx : ℚ) * (d : ℚ) / (numStates * A : ℕ) -
      (d : ℚ) / (2 * (numStates * A : ℕ))| < (d : ℚ) / (2 * (numStates * A : ℕ)) := by
    have h := abs_sub_le (μ_ms : ℚ) ((2 * d : ℚ) / q *
        (((idx : ℤ) * (q / P_tot : ℕ) + (q / (2 * P_tot) : ℕ) + e_pair : ℤ) : ℚ))
      ((idx : ℚ) * (d : ℚ) / (numStates * A : ℕ) + (d : ℚ) / (2 * (numStates * A : ℕ)))
    rw [sub_add_eq_sub_sub, sub_add_eq_sub_sub] at h
    linarith [h, hms_bd, hdist, hmargin]
  refine ⟨e_next, ?_, hpbs_bd⟩
  rw [materializeLWECt_eq, hpbs_ph, lweDFATransitionLUT_eq_step step st a μ_ms hwin]
  simp only [P_tot, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]

/-- **Stream-length-independent phase and noise theorem for `lweDFAEval`**: after ANY number of
input symbols `L`, the output LWE ciphertext encrypts `(dfaRun step q₀ w).val * (q / (2 * numStates
* A))` with noise `≤ if L = 0 then 0 else pbsNoiseBound ...` independent of `L` (guarding all key,
stream, modulus, and margin hypotheses on `L ≠ 0 →`). -/
theorem lweDFAEval_phase_and_noise_le {numStates A d q ℓ_br ℓ_ks n L : ℕ} [NeZero d]
    (b_g b_ks B_rgsw B_lweks B_sym : ℕ)
    (hq_pos : L ≠ 0 → 0 < q) (hq_g : L ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g))
    (hq_ks : L ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (step : Fin numStates → Fin A → Fin numStates) (q₀ : Fin numStates)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (e₀ e₁ : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (hbk : L ≠ 0 → IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : L ≠ 0 → ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : L ≠ 0 → ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : L ≠ 0 → IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : L ≠ 0 → ∀ j r, |e_ksk j r| ≤ B_lweks)
    (w : Fin L → Fin A) (stream : Fin L → LWECiphertext n q) (e_sym : Fin L → ℤ)
    (hstream : L ≠ 0 → ∀ t : Fin L, (stream t).phase (binarySecret q s_in) =
      ((((w t).val : ℤ) * (q / (2 * (numStates * A)) : ℕ) + e_sym t : ℤ) : ZMod q))
    (he_sym : L ≠ 0 → ∀ t : Fin L, |e_sym t| ≤ B_sym)
    (hmargin : L ≠ 0 →
      (2 * d : ℚ) / q *
          ((A * pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks + B_sym +
            numStates * A : ℕ) : ℚ) +
        (1 + (BitString.weight s_in : ℚ)) / 2 < (d : ℚ) / (2 * (numStates * A : ℕ))) :
    ∃ e_out : ℤ,
      (lweDFAEval b_g b_ks step q₀ bk ksk stream).phase (binarySecret q s_in) =
        ((((dfaRun step q₀ w).val : ℤ) * (q / (2 * (numStates * A)) : ℕ) + e_out : ℤ) : ZMod q) ∧
      |e_out| ≤ if L = 0 then 0 else pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks := by
  let P_tot := 2 * (numStates * A)
  let B_pbs := pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks
  let ct₀ : LWECiphertext n q := ⟨0, ((q₀.val * (q / P_tot) : ℕ) : ZMod q)⟩
  let stepFn := fun (ct_st : LWECiphertext n q) (t : Fin L) =>
    materializeLWECt (pbs b_g b_ks bk ksk (lweDFATransitionLUT d q step) (materializeLWECt
      ⟨fun i => (A : ZMod q) * ct_st.mask i + (stream t).mask i,
        (A : ZMod q) * ct_st.body + (stream t).body + ((q / (2 * P_tot) : ℕ) : ZMod q)⟩))
  have hinv (r : ℕ) (hr : r ≤ L) :
      ∃ e_r : ℤ,
        (Fin.foldl r (fun ct (j : Fin r) => stepFn ct ⟨j.val, j.isLt.trans_le hr⟩) ct₀).phase
            (binarySecret q s_in) =
          ((((Fin.foldl r (fun st (j : Fin r) => step st (w ⟨j.val, j.isLt.trans_le hr⟩))
              q₀).val : ℤ) * (q / P_tot : ℕ) + e_r : ℤ) : ZMod q) ∧
        |e_r| ≤ if r = 0 then 0 else B_pbs := by
    induction r with
    | zero =>
      exact ⟨0, by simp only [Fin.foldl_zero, ct₀, LWECiphertext.phase, zero_dotProduct, sub_zero,
        Int.cast_mul, Int.cast_natCast, add_zero, P_tot, Nat.cast_mul], by simp⟩
    | succ r ih =>
      have hLne : L ≠ 0 := by omega
      obtain ⟨e_r, hph_r, hbd_r⟩ := ih (Nat.le_of_succ_le hr)
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      obtain ⟨e_next, hph_next, hbd_next⟩ := lweDFA_step_phase_and_noise_le b_g b_ks B_rgsw
        B_lweks B_sym (hq_pos hLne) (hq_g hLne) (hq_ks hLne) S s_in step bk e₀ e₁ (hbk hLne)
        (he₀ hLne) (he₁ hLne) ksk e_ksk (hksk hLne) (he_ksk hLne) _ (stream ⟨r, hr⟩) _ (w ⟨r, hr⟩)
        e_r (e_sym ⟨r, hr⟩) hph_r (hbd_r.trans (by split_ifs <;> simp [B_pbs]))
        (hstream hLne ⟨r, hr⟩) (he_sym hLne ⟨r, hr⟩) (hmargin hLne)
      exact ⟨e_next, hph_next, by simpa using hbd_next⟩
  obtain ⟨e_out, hph, hbd⟩ := hinv L le_rfl
  exact ⟨e_out, by simpa only [lweDFAEval, dfaRun, stepFn, ct₀, P_tot] using hph, hbd⟩

/-- **Unbounded-length bootstrapped LWE DFA decoding correctness**: recovers the exact final state
`dfaRun step q₀ w` via `ZMod.modulusSwitch (2 * (numStates * A))` with a noise budget completely
independent of stream length `L` (deriving `0 < q` from `hdec`). -/
theorem lweDFAEval_decode_correct {numStates A d q ℓ_br ℓ_ks n L : ℕ} [NeZero d] [NeZero A]
    (b_g b_ks B_rgsw B_lweks B_sym : ℕ)
    (hq_g : L ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g)) (hq_ks : L ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (step : Fin numStates → Fin A → Fin numStates) (q₀ : Fin numStates)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (e₀ e₁ : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (hbk : L ≠ 0 → IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : L ≠ 0 → ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : L ≠ 0 → ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : L ≠ 0 → IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : L ≠ 0 → ∀ j r, |e_ksk j r| ≤ B_lweks)
    (w : Fin L → Fin A) (stream : Fin L → LWECiphertext n q) (e_sym : Fin L → ℤ)
    (hstream : L ≠ 0 → ∀ t : Fin L, (stream t).phase (binarySecret q s_in) =
      ((((w t).val : ℤ) * (q / (2 * (numStates * A)) : ℕ) + e_sym t : ℤ) : ZMod q))
    (he_sym : L ≠ 0 → ∀ t : Fin L, |e_sym t| ≤ B_sym)
    (hmargin : L ≠ 0 →
      (2 * d : ℚ) / q *
          ((A * pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks + B_sym +
            numStates * A : ℕ) : ℚ) +
        (1 + (BitString.weight s_in : ℚ)) / 2 < (d : ℚ) / (2 * (numStates * A : ℕ)))
    (hdec :
      let P_tot := 2 * (numStates * A)
      let B := if L = 0 then 0 else pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks
      2 * P_tot * B + 2 * (P_tot - 1) * (q % P_tot) < q) :
    ZMod.modulusSwitch (2 * (numStates * A))
        ((lweDFAEval b_g b_ks step q₀ bk ksk stream).phase (binarySecret q s_in)) =
      ((dfaRun step q₀ w).val : ZMod (2 * (numStates * A))) := by
  have hq_pos : 0 < q := Nat.zero_lt_of_lt hdec
  have : NeZero (2 * (numStates * A)) :=
    ⟨Nat.mul_ne_zero two_ne_zero (Nat.mul_ne_zero q₀.pos.ne' (NeZero.ne A))⟩
  obtain ⟨e_out, hph, hbd⟩ := lweDFAEval_phase_and_noise_le b_g b_ks B_rgsw B_lweks B_sym
    (fun _ => hq_pos) hq_g hq_ks S s_in step q₀ bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk
    w stream e_sym hstream he_sym hmargin
  have hlt : (dfaRun step q₀ w).val < 2 * (numStates * A) := by
    have h1 := (dfaRun step q₀ w).isLt
    have h2 := NeZero.pos A
    have h3 := Nat.le_mul_of_pos_right numStates h2
    omega
  have hval : (((dfaRun step q₀ w).val : ZMod (2 * (numStates * A))).val : ℤ) =
      ((dfaRun step q₀ w).val : ℤ) := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [hph, ← hval, mul_comm ((((dfaRun step q₀ w).val : ZMod (2 * (numStates * A))).val : ℤ))]
  exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hbd hdec

/-! ### 4. Non-Vacuous Active and Boundary Witnesses -/

-- Witness W1: 3-state binary mod-3 divisibility DFA over even `q = 2 ^ 20`, `d = 32`, `n = 2`,
-- `s_in = ![true, true]`, non-constant `S = negacyclicX`, nonzero masks `1`, and nonzero errors:
-- verifies `rgswDFAEval_decode_correct` on `110₂ = 6` (accept) and `101₂ = 5` (reject), and
-- `lweDFAEval_decode_correct` on `110₂` (state `0`) and a `100`-bit stream under the same `q`.
private example :
    let q := 2 ^ 20
    let step : Fin 3 → Fin (2 ^ 1) → Fin 3 :=
      fun st a => ⟨(2 * st.val + a.val) % 3, by omega⟩
    let q₀ : Fin 3 := ⟨0, by decide⟩
    let accept : Fin 3 → ZMod 2 := fun st => if st.val = 0 then 1 else 0
    let out : Fin 3 → ZMod q := fun st => (((accept st).val * (q / 2) : ℕ) : ZMod q)
    let s_in : Fin 2 → Bool := ![true, true]
    let S : Negacyclic (ZMod q) 32 := negacyclicX
    let e1 : Fin 20 → Negacyclic ℤ 32 := fun _ => Negacyclic.ofCoeffs fun _ => 1
    let a1 : Fin 20 → Negacyclic (ZMod q) 32 := fun _ => 1
    let bk : Fin 2 → RGSWCiphertext 32 q 20 := fun i =>
      rgswEncrypt 1 S (if s_in i then 1 else 0) a1 a1 e1 e1
    let ksk : LWEKeySwitchKey 32 2 q 20 := ⟨fun j r =>
      ⟨fun _ => 1, (fun _ => (1 : ZMod q)) ⬝ᵥ binarySecret q s_in +
        (2 ^ (r.val * 1) : ZMod q) * S.coeffs j + (1 : ZMod q)⟩⟩
    let w6 : Fin 3 → Fin 2 := ![1, 1, 0]
    let w5 : Fin 3 → Fin 2 := ![1, 0, 1]
    let w100 : Fin 100 → Fin 2 := fun t => ⟨t.val % 2, by omega⟩
    let encBit (a : Fin 2) (lvl : Fin 1) : RGSWCiphertext 32 q 20 :=
      rgswEncrypt 1 S (if a.val.testBit lvl.val then 1 else 0) a1 a1 e1 e1
    let encSym (a : Fin 2) : LWECiphertext 2 q :=
      ⟨fun _ => 1, (fun _ => (1 : ZMod q)) ⬝ᵥ binarySecret q s_in +
        (((a.val : ℤ) * (q / 12 : ℕ) + 1 : ℤ) : ZMod q)⟩
    ZMod.modulusSwitch 2
        (((rgswDFAEval 1 step q₀ out (fun t lvl => encBit (w6 t) lvl)).phase S).coeffs 0) = 1 ∧
      ZMod.modulusSwitch 2
        (((rgswDFAEval 1 step q₀ out (fun t lvl => encBit (w5 t) lvl)).phase S).coeffs 0) = 0 ∧
      ZMod.modulusSwitch 12
        ((lweDFAEval 1 1 step q₀ bk ksk (fun t => encSym (w6 t))).phase (binarySecret q s_in)) =
          0 ∧
      ZMod.modulusSwitch 12
        ((lweDFAEval 1 1 step q₀ bk ksk (fun t => encSym (w100 t))).phase (binarySecret q s_in)) =
          2 := by
  intro q step q₀ accept out s_in S e1 a1 bk ksk w6 w5 w100 encBit encSym
  have he1 : ∀ (j : Fin 20) (i : Fin 32), |(e1 j).coeffs i| ≤ (1 : ℕ) := by simp [e1]
  have hbk : IsBootstrappingKey 1 S s_in bk (fun _ => e1) (fun _ => e1) :=
    fun _ => isRGSW_rgswEncrypt 1 S _ a1 a1 e1 e1
  have hksk : IsLWEKeySwitchKey 1 (binarySecret q s_in) S.coeffs ksk (fun _ _ => 1) :=
    fun _ _ => by
      simp [ksk, LWECiphertext.phase]
      ring
  have hsym (w : Fin 2) : (encSym w).phase (binarySecret q s_in) =
      (((w.val : ℤ) * (q / 12 : ℕ) + 1 : ℤ) : ZMod q) := by
    simp [encSym, LWECiphertext.phase]
  have hrgsw (w : Fin 3 → Fin 2) :
      ZMod.modulusSwitch 2
          (((rgswDFAEval 1 step q₀ out (fun t lvl => encBit (w t) lvl)).phase S).coeffs 0) =
        accept (dfaRun step q₀ w) :=
    rgswDFAEval_decode_correct (numStates := 3) (d := 32) (q := q) (ℓ := 20) (k := 1) (L := 3)
      (p := 2) 1 1 (fun _ _ => by decide) S step q₀ accept w (fun t lvl => encBit (w t) lvl)
      (fun _ _ => e1) (fun _ _ => e1)
      (fun _ _ _ _ => isRGSW_rgswEncrypt 1 S _ a1 a1 e1 e1)
      (fun _ _ _ _ => he1) (fun _ _ _ _ => he1) (by decide)
  have hlwe {L : ℕ} (w : Fin L → Fin 2)
      (hdecL : let P_tot := 12
        let B := if L = 0 then 0 else pbsNoiseBound 2 32 1 20 1 1 20 1
        2 * P_tot * B + 2 * (P_tot - 1) * (q % P_tot) < q) :
      ZMod.modulusSwitch 12
          ((lweDFAEval 1 1 step q₀ bk ksk (fun t => encSym (w t))).phase (binarySecret q s_in)) =
        ((dfaRun step q₀ w).val : ZMod 12) :=
    lweDFAEval_decode_correct (numStates := 3) (A := 2) (d := 32) (q := q) (ℓ_br := 20)
      (ℓ_ks := 20) (n := 2) (L := L) 1 1 1 1 1 (fun _ => by decide) (fun _ => by decide) S s_in
      step q₀ bk (fun _ => e1) (fun _ => e1) (fun _ => hbk) (fun _ _ => he1) (fun _ _ => he1)
      ksk (fun _ _ => 1) (fun _ => hksk) (fun _ _ _ => by norm_num) w (fun t => encSym (w t))
      (fun _ => 1) (fun _ _ => hsym _) (fun _ _ => by norm_num)
      (fun _ => by norm_num [pbsNoiseBound, BitString.weight_eq_sum_toNat, q, s_in]) hdecL
  have hw100 : (dfaRun step q₀ w100).val = 2 := by
    have hfold (m : ℕ) : (Fin.foldl m
        (fun st (j : Fin m) => step st ⟨j.val % 2, by omega⟩) q₀).val =
        (![0, 0, 1, 2, 2, 1] : Fin 6 → ℕ) ⟨m % 6, Nat.mod_lt _ (by decide)⟩ := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Fin.foldl_succ_last]
        simp only [Fin.val_castSucc, Fin.val_last, step, ih]
        have hm : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by
          omega
        rcases hm with h | h | h | h | h | h <;> simp [Nat.add_mod, h] <;> omega
    exact hfold 100
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hrgsw w6).trans (by decide)
  · exact (hrgsw w5).trans (by decide)
  · exact (hlwe w6 (by decide)).trans (by decide)
  · exact (hlwe w100 (by decide)).trans (by simp [hw100])

-- Witness W2: degenerate boundaries at `q = 0, b = ℓ = 0` (`L = 0, k = 1` and `L = 2, k = 0` on
-- `rgswDFAEval`, and `L = 0` on `lweDFAEval`), proving all key and modulus guards are inactive.
private example (step₁ : Fin 2 → Fin (2 ^ 1) → Fin 2) (step₀ : Fin 2 → Fin (2 ^ 0) → Fin 2)
    (out : Fin 2 → ZMod 0) (s₀ : Fin 0 → Fin 1 → RGSWCiphertext 1 0 0)
    (s₂ : Fin 2 → Fin 0 → RGSWCiphertext 1 0 0)
    (bk : Fin 1 → RGSWCiphertext 1 0 0) (ksk : LWEKeySwitchKey 1 1 0 0)
    (str : Fin 0 → LWECiphertext 1 0) :
    (∃ e, (rgswDFAEval 0 step₁ ⟨0, by decide⟩ out s₀).phase 0 =
        algebraMap (ZMod 0) (Negacyclic (ZMod 0) 1) (out ⟨0, by decide⟩) + castPoly e ∧
      ∀ i, |e.coeffs i| ≤ 0) ∧
    (∃ e, (rgswDFAEval 0 step₀ ⟨0, by decide⟩ out s₂).phase 0 =
        algebraMap (ZMod 0) (Negacyclic (ZMod 0) 1)
          (out (dfaRun (L := 2) step₀ ⟨0, by decide⟩ (fun _ => ⟨0, by decide⟩))) + castPoly e ∧
      ∀ i, |e.coeffs i| ≤ 0) ∧
    (∃ e : ℤ, (lweDFAEval 0 0 step₁ ⟨0, by decide⟩ bk ksk str).phase (binarySecret 0 ![false]) =
        (e : ZMod 0) ∧ |e| ≤ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [rgswDFANoiseBound, dfaRun] using
      rgswDFAEval_phase_and_noise_le (numStates := 2) (d := 1) (q := 0) (ℓ := 0) (k := 1) (L := 0)
        0 0 (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim) 0 step₁
        ⟨0, by decide⟩ out Fin.elim0 s₀ (fun _ _ => Fin.elim0) (fun _ _ => Fin.elim0)
        (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim) (fun h _ => (h rfl).elim)
  · simpa [rgswDFANoiseBound] using
      rgswDFAEval_phase_and_noise_le (numStates := 2) (d := 1) (q := 0) (ℓ := 0) (k := 0) (L := 2)
        0 0 (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) 0 step₀
        ⟨0, by decide⟩ out (fun _ => ⟨0, by decide⟩) s₂
        (fun _ lvl => Fin.elim0 lvl) (fun _ lvl => Fin.elim0 lvl)
        (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
  · obtain ⟨e, hph, hbd⟩ := lweDFAEval_phase_and_noise_le (numStates := 2) (A := 2) (d := 1)
      (q := 0) (ℓ_br := 0) (ℓ_ks := 0) (n := 1) (L := 0) (B_rgsw := 0) (B_lweks := 0) (B_sym := 0)
      0 0 (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim) 0
      ![false] step₁ ⟨0, by decide⟩ bk (fun _ => Fin.elim0) (fun _ => Fin.elim0)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim) ksk
      (fun _ => Fin.elim0) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      Fin.elim0 str Fin.elim0 (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      (fun h => (h rfl).elim)
    dsimp only [dfaRun] at hph
    simp only [Fin.foldl_zero, Nat.zero_div, Nat.cast_zero, mul_zero, zero_add] at hph
    exact ⟨e, hph, by simpa only [↓reduceIte, Nat.cast_zero] using hbd⟩

end Cslib.Crypto.RLWE.TFHE
