/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Computational.HintlessPIR.Security
public import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.Core
public import CslibFrontier.Probability.Uniform.Nonzero

import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.NonzeroLWE
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.SuppCases

/-!
# Zero-Hint HintlessPIR `OfflineOnlineCPIR`: Protocol, Wire Bounds, and Correctness

Defines the scaled-parameter zero-hint HintlessPIR `OfflineOnlineCPIR` instantiation
(`hintlessPIROfflineOnline`, motivated by [LiMicciancioRaykovaSchultzWu2024], tracked under
`#12909`) with nonzero public-matrix/secret/RLWE-mask sampling and canonical fixed-width wire
validation, proves its exact unframed concrete wire bounds (`0` setup upload, `0` offline hint,
`hintlessUploadBits` upload, `hintlessDownloadBits` download) and unbounded-query zero-error
correctness (`isCorrect_hintlessPIROfflineOnline`), and defines the per-query wire and RLWE noise
distributions shared by concrete and asymptotic privacy reductions.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.hintlessParams`: per-`κ` `HintlessPIRParams` record for
  fixed `(r, c, B)` and parameter schedules `(n, w, m, Q)`.
* `Cslib.Crypto.Protocols.PIR.Computational.validRLWECtVecWord`,
  `validHintlessQueryWord`, `validHintlessAnswerWord`: canonical fixed-width wire validators
  checking exact bit lengths and `< Q` RLWE coefficients.
* `Cslib.Crypto.Protocols.PIR.Computational.hintlessPIROfflineOnline`: scaled-parameter zero-hint
  HintlessPIR `OfflineOnlineCPIR (Fin r × Fin c) (Fin (2 ^ B))` protocol with nonzero sampling,
  canonical wire validation, and centered LWE secret lift `s_int k = (s k).valMinAbs`.
* `Cslib.Crypto.Protocols.PIR.Computational.hintlessRLWEPolyNoise`,
  `hintlessRLWEErrorLaw`, `hintlessQueryWordLaw`, `hintlessSimOf`, `hintlessSimQueryWord`:
  per-query wire, RLWE noise, and index-independent simulator laws.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.validRLWECtVecWord_serialize`,
  `validRLWECtVecWord_eq_true_iff`, `validHintlessQueryWord_serialize`,
  `validHintlessQueryWord_eq_true_iff`, `validHintlessAnswerWord_serialize`,
  `validHintlessAnswerWord_eq_true_iff`: canonical wire validation round-trips and exact image
  characterizations.
* `Cslib.Crypto.Protocols.PIR.Computational.ne_zero_of_mem_support_hintless_sampleCRS`,
  `ne_zero_of_mem_support_hintless_query_rlweSecret`,
  `ne_zero_of_mem_support_hintless_query_ctMask`: honest CRS, RLWE secret, and RLWE ciphertext
  masks are nonzero on support in positive dimensions.
* `Cslib.Crypto.Protocols.PIR.Computational.hasSetupUploadBound_hintlessPIROfflineOnline`,
  `hasHintBound_hintlessPIROfflineOnline`, `hasUploadBound_hintlessPIROfflineOnline`,
  `hasDownloadBound_hintlessPIROfflineOnline`: exact unframed concrete wire bounds.
* `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_hintlessPIROfflineOnline`: unbounded-query
  zero-error correctness (`IsCorrect`).

## References

* [B. Li, D. Micciancio, M. Raykova, and M. Schultz-Wu, *Hintless Single-Server Private Information
  Retrieval*][LiMicciancioRaykovaSchultzWu2024], CRYPTO 2024.
* [A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan, *One Server
  for the Price of Two: Simple and Fast Single-Server Private Information
  Retrieval*][HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], USENIX Security 2023.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR
open Cslib.Probability

/-! ### 1. Parameters and Canonical Wire Validation -/

/-- Parameter record `HintlessPIRParams` at security parameter `κ` for fixed `(r, c, B)` and
parameter schedules `(n, w, m, Q)`. -/
abbrev hintlessParams (n w m Q : ℕ → ℕ) (r c B : ℕ) (κ : ℕ) : HintlessPIRParams :=
  { r := r, c := c, n := n κ, B := B, w := w κ, m := m κ, Q := Q κ }

/-- Canonical fixed-width wire validator for `k` RLWE ciphertexts over `Negacyclic (ZMod Q) d`:
checks exact bit length `2 * k * d * Q.size` and that every `Q.size`-bit coefficient is `< Q`. -/
@[expose] def validRLWECtVecWord (k d Q : ℕ) (word : List Bool) : Bool :=
  decide (word.length = 2 * k * d * Q.size) &&
    (List.finRange k).all fun r =>
      (List.finRange (d + d)).all fun col =>
        decide (Cslib.Matrix.binaryEntry (d + d) Q.size word r.val col.val < Q)

/-- Canonical fixed-width wire validator for a serialized `HintlessQuery P`: checks exact length
`hintlessUploadBits P` and canonical `< P.Q` coefficients on the RLWE ciphertext suffix. -/
@[expose] def validHintlessQueryWord (P : HintlessPIRParams) (word : List Bool) : Bool :=
  decide (word.length = hintlessUploadBits P) &&
    validRLWECtVecWord P.n P.d P.Q (word.drop (P.c * P.w))

/-- Canonical fixed-width wire validator for a serialized `HintlessAnswer P`: checks exact length
`hintlessDownloadBits P` and canonical `< P.Q` coefficients on the RLWE ciphertext suffix. -/
@[expose] def validHintlessAnswerWord (P : HintlessPIRParams) (word : List Bool) : Bool :=
  decide (word.length = hintlessDownloadBits P) &&
    validRLWECtVecWord P.numBlocks P.d P.Q (word.drop (P.r * P.w))

private theorem serializeRLWECtVecFixed_eq_buildBinary {k d Q : ℕ}
    (cts : Fin k → Ciphertext d Q) :
    serializeRLWECtVecFixed cts =
      Cslib.Matrix.buildBinary k (d + d) Q.size fun r col =>
        if hr : r < k then
          if hc : col < d then ((cts ⟨r, hr⟩).mask.coeffs ⟨col, hc⟩).val
          else if hc' : col - d < d then ((cts ⟨r, hr⟩).body.coeffs ⟨col - d, hc'⟩).val
          else 0
        else 0 := by
  simp only [serializeRLWECtVecFixed, Cslib.Matrix.buildBinary, List.flatMap_def,
    List.map_range_eq_ofFn, ← List.ofFn_eq_map]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun r => ?_))
  rw [List.ofFn_add, List.flatten_append]
  refine congrArg₂ (· ++ ·)
    (congrArg List.flatten (congrArg List.ofFn (funext fun t => by simp [r.isLt, t.isLt])))
    (congrArg List.flatten (congrArg List.ofFn (funext fun t => by
      simp [r.isLt, t.isLt])))

/-- Every fixed-width RLWE ciphertext-vector serialization passes `validRLWECtVecWord`. -/
@[simp] theorem validRLWECtVecWord_serialize {k d Q : ℕ} [NeZero Q]
    (cts : Fin k → Ciphertext d Q) :
    validRLWECtVecWord k d Q (serializeRLWECtVecFixed cts) = true := by
  have hQ : Q < 2 ^ Q.size := Nat.size_le.mp le_rfl
  simp only [validRLWECtVecWord, length_serializeRLWECtVecFixed, decide_true, Bool.true_and,
    List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies]
  intro r col
  rw [serializeRLWECtVecFixed_eq_buildBinary, Cslib.Matrix.binaryEntry_buildBinary]
  · by_cases hc : col.val < d
    · simp only [r.isLt, ↓reduceDIte, hc]
      exact ZMod.val_lt _
    · have hc' : col.val - d < d := by omega
      simp only [r.isLt, ↓reduceDIte, hc, hc']
      exact ZMod.val_lt _
  · by_cases hc : col.val < d
    · simp only [r.isLt, ↓reduceDIte, hc]
      exact (ZMod.val_lt _).trans hQ
    · have hc' : col.val - d < d := by omega
      simp only [r.isLt, ↓reduceDIte, hc, hc']
      exact (ZMod.val_lt _).trans hQ

/-- A wire passes `validRLWECtVecWord` if and only if it is a canonical `serializeRLWECtVecFixed`
output. -/
theorem validRLWECtVecWord_eq_true_iff {k d Q : ℕ} [NeZero Q] (word : List Bool) :
    validRLWECtVecWord k d Q word = true ↔
      ∃ cts : Fin k → Ciphertext d Q, serializeRLWECtVecFixed cts = word := by
  refine ⟨fun h => ⟨deserializeRLWECtVecFixed k d Q word, ?_⟩, fun ⟨cts, hcts⟩ =>
    hcts ▸ validRLWECtVecWord_serialize cts⟩
  simp only [validRLWECtVecWord, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at h
  rcases h with ⟨hlen, hlt⟩
  have hlen' : word.length = k * (d + d) * Q.size := by
    rw [hlen]
    ring
  have hQ : Q < 2 ^ Q.size := Nat.size_le.mp le_rfl
  rw [serializeRLWECtVecFixed_eq_buildBinary]
  have hto : Cslib.Matrix.buildBinary k (d + d) Q.size (fun r col =>
      if hr : r < k then
        if hc : col < d then
          ((deserializeRLWECtVecFixed k d Q word ⟨r, hr⟩).mask.coeffs ⟨col, hc⟩).val
        else if hc' : col - d < d then
          ((deserializeRLWECtVecFixed k d Q word ⟨r, hr⟩).body.coeffs ⟨col - d, hc'⟩).val
        else 0
      else 0) = Cslib.Matrix.toBinary (Cslib.Matrix.ofBinary k (d + d) Q.size word) := by
    rw [Cslib.Matrix.toBinary_eq]
    simp only [Cslib.Matrix.buildBinary, List.flatMap_def, List.map_range_eq_ofFn]
    refine congrArg List.flatten (congrArg List.ofFn (funext fun r =>
      congrArg List.flatten (congrArg List.ofFn (funext fun col => ?_))))
    rw [Cslib.BitString.lowBits_eq_ofFn_val, Cslib.Matrix.ofBinary_apply]
    by_cases hc : col.val < d
    · simp only [r.isLt, ↓reduceDIte, hc, deserializeRLWECtVecFixed, Negacyclic.coeffs_ofCoeffs,
        ZMod.val_natCast_of_lt (hlt r col)]
    · have hc' : col.val - d < d := by omega
      have hadd : d + (col.val - d) = col.val := by omega
      simp only [r.isLt, ↓reduceDIte, hc, hc', deserializeRLWECtVecFixed,
        Negacyclic.coeffs_ofCoeffs, hadd, ZMod.val_natCast_of_lt (hlt r col)]
  rw [hto, Cslib.Matrix.toBinary_ofBinary hlen']

/-- Every serialized `HintlessQuery P` passes `validHintlessQueryWord`. -/
@[simp] theorem validHintlessQueryWord_serialize {P : HintlessPIRParams} [NeZero P.Q]
    (q : HintlessQuery P) :
    validHintlessQueryWord P (serializeHintlessQueryFixed q) = true := by
  have hlen : (Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => q.qVec)).length =
      P.c * P.w := by
    simpa only [Nat.one_mul] using
      Cslib.Matrix.length_toBinary (_root_.Matrix.of fun _ : Fin 1 => q.qVec)
  simp only [validHintlessQueryWord, serializeHintlessQueryFixed, List.length_append, hlen,
    length_serializeRLWECtVecFixed, hintlessUploadBits, decide_true, Bool.true_and,
    List.drop_left' hlen, validRLWECtVecWord_serialize]

private theorem serialize_deserialize_concat_rlweWord {cols w k d Q : ℕ} [NeZero Q]
    {word : List Bool} (hlen : cols * w ≤ word.length)
    (hct : validRLWECtVecWord k d Q (word.drop (cols * w)) = true) :
    Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 =>
        Cslib.Matrix.ofBinary 1 cols w (word.take (cols * w)) 0) ++
      serializeRLWECtVecFixed (deserializeRLWECtVecFixed k d Q (word.drop (cols * w))) =
      word := by
  have htake : (word.take (cols * w)).length = 1 * cols * w := by
    rw [Nat.one_mul, List.length_take, Nat.min_eq_left hlen]
  obtain ⟨cts, hcts⟩ := (validRLWECtVecWord_eq_true_iff _).mp hct
  have hserCt : serializeRLWECtVecFixed (deserializeRLWECtVecFixed k d Q (word.drop (cols * w))) =
      word.drop (cols * w) := by
    rw [← hcts, deserializeRLWECtVecFixed_serialize]
  have hmatEq : (_root_.Matrix.of fun _ : Fin 1 =>
      Cslib.Matrix.ofBinary 1 cols w (word.take (cols * w)) 0) =
      Cslib.Matrix.ofBinary 1 cols w (word.take (cols * w)) := by
    ext i j
    rw [Fin.eq_zero i]
    rfl
  rw [hmatEq, Cslib.Matrix.toBinary_ofBinary htake, hserCt, List.take_append_drop]

/-- A wire passes `validHintlessQueryWord` if and only if it is a canonical
`serializeHintlessQueryFixed` output. -/
theorem validHintlessQueryWord_eq_true_iff {P : HintlessPIRParams} [NeZero P.Q]
    (word : List Bool) :
    validHintlessQueryWord P word = true ↔
      ∃ q : HintlessQuery P, serializeHintlessQueryFixed q = word := by
  refine ⟨fun h => ⟨deserializeHintlessQueryFixed P word, ?_⟩, fun ⟨q, hq⟩ =>
    hq ▸ validHintlessQueryWord_serialize q⟩
  simp only [validHintlessQueryWord, Bool.and_eq_true, decide_eq_true_eq] at h
  exact serialize_deserialize_concat_rlweWord (h.1 ▸ Nat.le_add_right _ _) h.2

/-- Every serialized `HintlessAnswer P` passes `validHintlessAnswerWord`. -/
@[simp] theorem validHintlessAnswerWord_serialize {P : HintlessPIRParams} [NeZero P.Q]
    (a : HintlessAnswer P) :
    validHintlessAnswerWord P (serializeHintlessAnswerFixed a) = true := by
  have hlen : (Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => a.ans)).length =
      P.r * P.w := by
    simpa only [Nat.one_mul] using
      Cslib.Matrix.length_toBinary (_root_.Matrix.of fun _ : Fin 1 => a.ans)
  simp only [validHintlessAnswerWord, serializeHintlessAnswerFixed, List.length_append, hlen,
    length_serializeRLWECtVecFixed, hintlessDownloadBits, decide_true, Bool.true_and,
    List.drop_left' hlen, validRLWECtVecWord_serialize]

/-- A wire passes `validHintlessAnswerWord` if and only if it is a canonical
`serializeHintlessAnswerFixed` output. -/
theorem validHintlessAnswerWord_eq_true_iff {P : HintlessPIRParams} [NeZero P.Q]
    (word : List Bool) :
    validHintlessAnswerWord P word = true ↔
      ∃ a : HintlessAnswer P, serializeHintlessAnswerFixed a = word := by
  refine ⟨fun h => ⟨deserializeHintlessAnswerFixed P word, ?_⟩, fun ⟨a, ha⟩ =>
    ha ▸ validHintlessAnswerWord_serialize a⟩
  simp only [validHintlessAnswerWord, Bool.and_eq_true, decide_eq_true_eq] at h
  exact serialize_deserialize_concat_rlweWord (h.1 ▸ Nat.le_add_right _ _) h.2

/-! ### 2. Zero-Hint HintlessPIR `OfflineOnlineCPIR` Definition -/

/-- Scaled-parameter zero-hint HintlessPIR instantiated as an `OfflineOnlineCPIR` protocol on a
single shared sampler:
* `CRS`: uniform nonzero public `c × n κ` matrix `A` over `ZMod (2 ^ w κ)` (`sampleNonzero`),
  excluding `A = 0` whenever `0 < c`, `0 < n κ`, and `0 < w κ`.
* `clientSetup`: empty (`0` setup upload bits).
* `serverPreprocess`: validates `setupUploadWire = []`, caches `some (simplePIRHint D A)` in
  `ServerState` (failing closed to `none` on nonempty `setupUploadWire`), and sends `hintWire = []`.
* `clientInit`: validates `hintWire = []` and stores `(A, hintWire.isEmpty)`.
* `query`: draws nonzero `s ← sampleNonzero (Fin (n κ) → ZMod (2 ^ w κ))` (lifted via centered
  `valMinAbs`, giving `|s_int k| ≤ 2 ^ w κ / 2`), `e ← replicateFin c (sampleCenteredBinomial
  (η κ))`, nonzero RLWE secret `s_r`, nonzero RLWE mask `A_r`, and centered-binomial RLWE noise
  `e_r` with parameter `η_rlwe κ`, then serializes `hintlessQuery` via
  `serializeHintlessQueryFixed`.
* `answer` / `reconstruct`: validate canonical wire lengths and `< Q` RLWE coefficients via
  `validHintlessQueryWord` / `validHintlessAnswerWord`, failing closed to `[]` / `0` on invalid
  wires or uninitialized states. -/
@[expose] noncomputable def hintlessPIROfflineOnline (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B : ℕ) : OfflineOnlineCPIR (Fin r × Fin c) (Fin (2 ^ B)) where
  CRS κ := _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ))
  ClientSetupState _ := Unit
  ServerState κ := Option (_root_.Matrix (Fin r) (Fin (n κ)) (ZMod (2 ^ w κ)))
  ClientState κ := _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)) × Bool
  QueryState κ := Negacyclic (ZMod (Q κ)) (2 ^ m κ)
  sampleCRS κ := sampleNonzero (_root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)))
  clientSetup _ _ := pure ((), [])
  serverPreprocess _ D A setupWire :=
    if setupWire.isEmpty then (some (simplePIRHint D A), []) else (none, [])
  clientInit _ _ A hintWire := (A, hintWire.isEmpty)
  query κ cst idx := do
    let P := hintlessParams n w m Q r c B κ
    let s ← sampleNonzero (Fin (n κ) → ZMod (2 ^ w κ))
    let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial (η κ))
    let s_r ← sampleNonzero (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ))
    let A_r ← sampleNonzero (_root_.Matrix (Fin (n κ)) (Fin 1) (Fin (2 ^ m κ) → ZMod (Q κ)))
    let e_r ← OracleComp.replicateFin (n κ)
      (OracleComp.replicateFin (2 ^ m κ) (ProbComp.sampleCenteredBinomial (η_rlwe κ)))
    let q := hintlessQuery P cst.1 s (fun k => (s k).valMinAbs) e idx.2
      (Negacyclic.ofCoeffs (s_r 0)) (fun k => Negacyclic.ofCoeffs (A_r k 0))
      (fun k => Negacyclic.ofCoeffs (e_r k))
    return (cst, Negacyclic.ofCoeffs (s_r 0), serializeHintlessQueryFixed q)
  answer κ D sst qWord :=
    let P := hintlessParams n w m Q r c B κ
    match sst with
    | some H =>
      if validHintlessQueryWord P qWord then
        (some H, serializeHintlessAnswerFixed
          (hintlessAnswerOfHint P D H (deserializeHintlessQueryFixed P qWord)))
      else (some H, [])
    | none => (none, [])
  reconstruct κ idx cst s_rlwe aWord :=
    let P := hintlessParams n w m Q r c B κ
    if cst.2 && validHintlessAnswerWord P aWord then
      hintlessDecode P s_rlwe (deserializeHintlessAnswerFixed P aWord) idx.1
    else ⟨0, Nat.two_pow_pos B⟩

private theorem exists_ne_zero_rlweSecret {m Q : ℕ} (hQ : 1 < Q) :
    ∃ s_r : Fin 1 → Fin (2 ^ m) → ZMod Q, s_r ≠ 0 := by
  have : Fact (1 < Q) := ⟨hQ⟩
  refine ⟨fun _ _ => 1, fun h => one_ne_zero (α := ZMod Q) ?_⟩
  simpa using congrFun (congrFun h 0) ⟨0, Nat.two_pow_pos m⟩

/-- Positive-dimension RLWE mask matrix space contains a nonzero element. -/
theorem exists_ne_zero_rlweMask {n m Q : ℕ} (hn : 0 < n) (hQ : 1 < Q) :
    ∃ A_r : _root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q), A_r ≠ 0 := by
  have : Fact (1 < Q) := ⟨hQ⟩
  refine ⟨_root_.Matrix.of fun _ _ _ => 1, fun h => one_ne_zero (α := ZMod Q) ?_⟩
  simpa using congrFun (congrFun (congrFun h ⟨0, hn⟩) 0) ⟨0, Nat.two_pow_pos m⟩

/-- Every supported CRS matrix of `hintlessPIROfflineOnline` is nonzero when `0 < c`, `0 < n κ`,
and `0 < w κ`. -/
theorem ne_zero_of_mem_support_hintless_sampleCRS {n w η m Q η_rlwe : ℕ → ℕ} [∀ κ, NeZero (Q κ)]
    {r c B κ : ℕ} (hc : 0 < c) (hn : 0 < n κ) (hw : 0 < w κ)
    {A : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ))}
    (hA : A ∈ (ProbComp.eval
      ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).sampleCRS κ)).support) :
    A ≠ 0 :=
  (mem_support_sampleNonzero_iff (exists_ne_zero_mat hc hn hw) A).mp hA

private theorem mem_support_hintless_query_iff {n w η m Q η_rlwe : ℕ → ℕ} [∀ κ, NeZero (Q κ)]
    {r c B κ : ℕ}
    {cst cst' : (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).ClientState κ}
    {s_rlwe : Negacyclic (ZMod (Q κ)) (2 ^ m κ)} {qWord : List Bool} {idx : Fin r × Fin c} :
    (cst', s_rlwe, qWord) ∈ (ProbComp.eval
        ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).query κ cst idx)).support ↔
      cst' = cst ∧
        ∃ s ∈ (ProbComp.eval (sampleNonzero (Fin (n κ) → ZMod (2 ^ w κ)))).support,
        ∃ e ∈ (ProbComp.eval (OracleComp.replicateFin c
          (ProbComp.sampleCenteredBinomial (η κ)))).support,
        ∃ s_r ∈ (ProbComp.eval (sampleNonzero (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))).support,
        ∃ A_r ∈ (ProbComp.eval (sampleNonzero
          (_root_.Matrix (Fin (n κ)) (Fin 1) (Fin (2 ^ m κ) → ZMod (Q κ))))).support,
        ∃ e_r ∈ (ProbComp.eval (OracleComp.replicateFin (n κ)
          (OracleComp.replicateFin (2 ^ m κ)
            (ProbComp.sampleCenteredBinomial (η_rlwe κ))))).support,
          s_rlwe = Negacyclic.ofCoeffs (s_r 0) ∧
            qWord = serializeHintlessQueryFixed (hintlessQuery (hintlessParams n w m Q r c B κ)
              cst.1 s (fun k => (s k).valMinAbs) e idx.2 (Negacyclic.ofCoeffs (s_r 0))
              (fun k => Negacyclic.ofCoeffs (A_r k 0)) (fun k => Negacyclic.ofCoeffs (e_r k))) := by
  change (cst', s_rlwe, qWord) ∈ (ProbComp.eval (do
      let P := hintlessParams n w m Q r c B κ
      let s ← sampleNonzero (Fin (n κ) → ZMod (2 ^ w κ))
      let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial (η κ))
      let s_r ← sampleNonzero (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ))
      let A_r ← sampleNonzero (_root_.Matrix (Fin (n κ)) (Fin 1) (Fin (2 ^ m κ) → ZMod (Q κ)))
      let e_r ← OracleComp.replicateFin (n κ)
        (OracleComp.replicateFin (2 ^ m κ) (ProbComp.sampleCenteredBinomial (η_rlwe κ)))
      let q := hintlessQuery P cst.1 s (fun k => (s k).valMinAbs) e idx.2
        (Negacyclic.ofCoeffs (s_r 0)) (fun k => Negacyclic.ofCoeffs (A_r k 0))
        (fun k => Negacyclic.ofCoeffs (e_r k))
      return (cst, Negacyclic.ofCoeffs (s_r 0), serializeHintlessQueryFixed q))).support ↔ _
  simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff, ProbComp.eval_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨s, hs, e, he, s_r, hs_r, A_r, hA_r, e_r, he_r, rfl, rfl, rfl⟩
    exact ⟨rfl, s, hs, e, he, s_r, hs_r, A_r, hA_r, e_r, he_r, rfl, rfl⟩
  · rintro ⟨rfl, s, hs, e, he, s_r, hs_r, A_r, hA_r, e_r, he_r, rfl, rfl⟩
    exact ⟨s, hs, e, he, s_r, hs_r, A_r, hA_r, e_r, he_r, rfl, rfl, rfl⟩

/-- Every supported RLWE query secret of `hintlessPIROfflineOnline` is nonzero when `1 < Q κ`. -/
theorem ne_zero_of_mem_support_hintless_query_rlweSecret {n w η m Q η_rlwe : ℕ → ℕ}
    [∀ κ, NeZero (Q κ)] {r c B κ : ℕ} (hQ : 1 < Q κ)
    {cst cst' : (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).ClientState κ}
    {s_rlwe : Negacyclic (ZMod (Q κ)) (2 ^ m κ)} {qWord : List Bool} {idx : Fin r × Fin c}
    (hq : (cst', s_rlwe, qWord) ∈ (ProbComp.eval
      ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).query κ cst idx)).support) :
    s_rlwe ≠ 0 := by
  rcases mem_support_hintless_query_iff.mp hq with
    ⟨_, _, _, _, _, s_r, hs_r, _, _, _, _, rfl, _⟩
  intro h0
  refine (mem_support_sampleNonzero_iff (exists_ne_zero_rlweSecret hQ) s_r).mp hs_r ?_
  funext i t
  rw [Fin.eq_zero i]
  simpa using congrFun (congrArg Negacyclic.coeffs h0) t

/-- Every supported query wire of `hintlessPIROfflineOnline` carries a nonzero RLWE ciphertext mask
vector when `0 < n κ` and `1 < Q κ`. -/
theorem ne_zero_of_mem_support_hintless_query_ctMask {n w η m Q η_rlwe : ℕ → ℕ}
    [∀ κ, NeZero (Q κ)] {r c B κ : ℕ} (hn : 0 < n κ) (hQ : 1 < Q κ)
    {cst cst' : (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).ClientState κ}
    {s_rlwe : Negacyclic (ZMod (Q κ)) (2 ^ m κ)} {qWord : List Bool} {idx : Fin r × Fin c}
    (hq : (cst', s_rlwe, qWord) ∈ (ProbComp.eval
      ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).query κ cst idx)).support) :
    (fun k => ((deserializeHintlessQueryFixed (hintlessParams n w m Q r c B κ) qWord).ctS k).mask)
      ≠ 0 := by
  rcases mem_support_hintless_query_iff.mp hq with
    ⟨_, _, _, _, _, _, _, A_r, hA_r, _, _, _, rfl⟩
  rw [deserializeHintlessQueryFixed_serialize]
  intro h0
  refine (mem_support_sampleNonzero_iff (exists_ne_zero_rlweMask hn hQ) A_r).mp hA_r ?_
  ext k j t
  rw [Fin.eq_zero j]
  simpa [hintlessQuery] using congrFun (congrArg Negacyclic.coeffs (congrFun h0 k)) t

/-! ### 3. Concrete Wire Communication Bounds -/

/-- `hintlessPIROfflineOnline` sends `0` client-to-server setup upload bits. -/
theorem hasSetupUploadBound_hintlessPIROfflineOnline (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B : ℕ) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).HasSetupUploadBound 0 := by
  intro κ crs cst0 setupWire _ hsetup
  simp only [hintlessPIROfflineOnline, ProbComp.eval_pure, PMF.support_pure] at hsetup
  simp [(Prod.mk.inj (Set.mem_singleton_iff.mp hsetup)).2]

/-- `hintlessPIROfflineOnline` sends `0` offline database-hint bits (the server caches
`simplePIRHint D A` locally and transmits `[]`, so `clientInit_db_indep_of_hintBound_zero`
applies). -/
theorem hasHintBound_hintlessPIROfflineOnline (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B : ℕ) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).HasHintBound 0 := by
  intro κ D crs cst0 setupWire _ _
  dsimp only [hintlessPIROfflineOnline]
  split_ifs <;> simp

private theorem hintlessPIROfflineOnline_wireBounds (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B numQueries : ℕ) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).HasUploadBound numQueries
        (fun κ => hintlessUploadBits (hintlessParams n w m Q r c B κ)) ∧
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).HasDownloadBound numQueries
        (fun κ => hintlessDownloadBits (hintlessParams n w m Q r c B κ)) := by
  have htrace : ∀ κ D (is : Fin numQueries → Fin r × Fin c)
      (tr : ExecutionTrace (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries),
      tr ∈ (ProbComp.eval
        ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).runTrace κ D numQueries is)).support →
      (∀ k, (tr.queryWires k).length ≤ hintlessUploadBits (hintlessParams n w m Q r c B κ)) ∧
        ∀ k, (tr.answerWires k).length ≤ hintlessDownloadBits (hintlessParams n w m Q r c B κ) := by
    intro κ D is tr htr
    simp only [OfflineOnlineCPIR.runTrace, OfflineOnlineCPIR.runAdaptiveTrace] at htr
    supp_cases htr with ⟨A, _, r1, _, st, hst, rfl⟩
    exact OfflineOnlineCPIR.mem_support_runAdaptiveLoop_wireBounds
      (fun _ _ _ sst _ _ _ qW hq => by
        rcases mem_support_hintless_query_iff.mp hq with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
        cases sst with
        | none =>
          simp [hintlessPIROfflineOnline, serializeHintlessQueryFixed, Cslib.Matrix.length_toBinary,
            length_serializeRLWECtVecFixed, hintlessUploadBits]
        | some H =>
          dsimp only [hintlessPIROfflineOnline]
          rw [validHintlessQueryWord_serialize]
          simp [hintlessAnswerOfHint, serializeHintlessQueryFixed, serializeHintlessAnswerFixed,
            Cslib.Matrix.length_toBinary, length_serializeRLWECtVecFixed, hintlessUploadBits,
            hintlessDownloadBits])
      numQueries le_rfl st hst
  exact ⟨fun κ D is tr htr => (htrace κ D is tr htr).1,
    fun κ D is tr htr => (htrace κ D is tr htr).2⟩

/-- `hintlessPIROfflineOnline` uploads `hintlessUploadBits` bits per online query. -/
theorem hasUploadBound_hintlessPIROfflineOnline (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B numQueries : ℕ) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).HasUploadBound numQueries
      (fun κ => hintlessUploadBits (hintlessParams n w m Q r c B κ)) :=
  (hintlessPIROfflineOnline_wireBounds n w η m Q η_rlwe r c B numQueries).1

/-- `hintlessPIROfflineOnline` downloads `hintlessDownloadBits` bits per online query. -/
theorem hasDownloadBound_hintlessPIROfflineOnline (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B numQueries : ℕ) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).HasDownloadBound numQueries
      (fun κ => hintlessDownloadBits (hintlessParams n w m Q r c B κ)) :=
  (hintlessPIROfflineOnline_wireBounds n w η m Q η_rlwe r c B numQueries).2

/-! ### 4. Unbounded-Query Exact Correctness -/

/-- **Unbounded-query zero-error correctness of `hintlessPIROfflineOnline`**: under pointwise outer
SimplePIR noise bound `2 * 2^B * (c * (2^B - 1) * η κ) < 2 ^ w κ` and inner RLWE noise bound
`2 * (2 ^ w κ * (n κ * 2 ^ m κ * (2 ^ w κ / 2) * η_rlwe κ) + (Q κ % 2 ^ w κ) * (n κ * (2 ^ w κ /
2) * (2 ^ w κ / 2))) < Q κ`, every supported `Q`-query execution reconstructs `D (is k)`. -/
theorem isCorrect_hintlessPIROfflineOnline {n w η m Q η_rlwe : ℕ → ℕ} [∀ κ, NeZero (Q κ)]
    {r c B : ℕ}
    (hBw : ∀ κ, B < w κ)
    (hLWE_noise : ∀ κ, 2 * 2 ^ B * (c * (2 ^ B - 1) * η κ) < 2 ^ w κ)
    (hQ_noise : ∀ κ,
      2 * (2 ^ w κ * (n κ * 2 ^ m κ * (2 ^ w κ / 2) * η_rlwe κ) +
        (Q κ % 2 ^ w κ) * (n κ * (2 ^ w κ / 2) * (2 ^ w κ / 2))) < Q κ) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).IsCorrect := by
  intro numQueries
  rw [OfflineOnlineCPIR.isCorrectFor_iff_forall_mem_support]
  intro κ D is tr htr
  simp only [OfflineOnlineCPIR.runTrace, OfflineOnlineCPIR.runAdaptiveTrace] at htr
  supp_cases htr with ⟨A, _, r1, hr1, st, hst, rfl⟩
  simp only [hintlessPIROfflineOnline, ProbComp.eval_pure, PMF.support_pure] at hr1
  rcases Set.mem_singleton_iff.mp hr1 with rfl
  have hinv := OfflineOnlineCPIR.mem_support_runAdaptiveLoop_invariant
    (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B)
    (Inv := fun _ cst sst => cst = (A, true) ∧ sst = some (simplePIRHint D A))
    ⟨by simp [hintlessPIROfflineOnline], by simp [hintlessPIROfflineOnline]⟩
    (fun k hk cst sst qs ⟨hcst, hsst⟩ cst' qst qW hq => by
      rcases hcst with rfl
      rcases hsst with rfl
      rcases mem_support_hintless_query_iff.mp hq with
        ⟨rfl, s, _, e, he, s_r, _, A_r, _, e_r, he_r, rfl, rfl⟩
      dsimp only [hintlessPIROfflineOnline]
      simp only [validHintlessQueryWord_serialize, ↓reduceIte,
        deserializeHintlessQueryFixed_serialize, validHintlessAnswerWord_serialize, Bool.and_self,
        deserializeHintlessAnswerFixed_serialize]
      refine ⟨⟨trivial, trivial⟩, hintlessPIR_correct (hintlessParams n w m Q r c B κ) D A s
        (fun u => (s u).valMinAbs) e (Negacyclic.ofCoeffs (s_r 0))
        (fun u => Negacyclic.ofCoeffs (A_r u 0)) (fun u => Negacyclic.ofCoeffs (e_r u))
        _ _ (η κ) (2 ^ w κ / 2) (η_rlwe κ) (hBw κ)
        (fun u => (ProbComp.mem_support_sampleCenteredBinomial_iff _ _).mp
          ((ProbComp.mem_support_replicateFin_iff _ _ _).mp he u))
        (fun u => ZMod.coe_valMinAbs (s u))
        (fun u => Int.natCast_natAbs (s u).valMinAbs ▸
          Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le (s u)))
        (fun u t => by
          rw [Negacyclic.coeffs_ofCoeffs, ← Int.natCast_natAbs]
          exact Int.ofNat_le.mpr ((ProbComp.mem_support_sampleCenteredBinomial_iff _ _).mp
            ((ProbComp.mem_support_replicateFin_iff _ _ _).mp
              ((ProbComp.mem_support_replicateFin_iff _ _ _).mp he_r u) t)))
        (hLWE_noise κ) (hQ_noise κ)⟩)
    numQueries le_rfl st hst
  funext k
  simpa [AdaptiveQueryStrategy.ofStatic] using hinv.2 k

/-! ### 5. Per-Query Wire, RLWE Noise, and Simulator Laws -/

/-- Centered-binomial single-polynomial RLWE error law over `Fin d → ZMod Q`. -/
@[expose] noncomputable def hintlessRLWEPolyNoise (d Q η_rlwe : ℕ) : PMF (Fin d → ZMod Q) :=
  (ProbComp.eval (OracleComp.replicateFin d (ProbComp.sampleCenteredBinomial η_rlwe))).map
    fun e t => (e t : ZMod Q)

/-- Product centered-binomial Module-LWE error law over `Fin n → Fin d → ZMod Q`. -/
@[expose] noncomputable def hintlessRLWEErrorLaw (n d Q η_rlwe : ℕ) [NeZero Q] :
    PMF (Fin n → Fin d → ZMod Q) :=
  PMF.pi fun _ : Fin n => hintlessRLWEPolyNoise d Q η_rlwe

/-- Stateless per-query wire sampler for `hintlessPIROfflineOnline` on public matrix `A`. -/
@[expose] noncomputable def hintlessQueryWordLaw {r : ℕ} (n w η m Q η_rlwe c B : ℕ) [NeZero Q]
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (idx : Fin r × Fin c) :
    ProbComp (List Bool) := do
  let s ← sampleNonzero (Fin n → ZMod (2 ^ w))
  let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial η)
  let s_r ← sampleNonzero (Fin 1 → Fin (2 ^ m) → ZMod Q)
  let A_r ← sampleNonzero (_root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q))
  let e_r ← OracleComp.replicateFin n
    (OracleComp.replicateFin (2 ^ m) (ProbComp.sampleCenteredBinomial η_rlwe))
  let P : HintlessPIRParams := { r := r, c := c, n := n, B := B, w := w, m := m, Q := Q }
  let q := hintlessQuery P A s (fun k => (s k).valMinAbs) e idx.2
    (Negacyclic.ofCoeffs (s_r 0)) (fun k => Negacyclic.ofCoeffs (A_r k 0))
    (fun k => Negacyclic.ofCoeffs (e_r k))
  return serializeHintlessQueryFixed q

/-- Generic index-independent query-wire simulator combining a uniform `c × w` LWE vector word
with an RLWE ciphertext-vector word sampled from `ctSamp`. -/
@[expose] noncomputable def hintlessSimOf (c w : ℕ) (ctSamp : ProbComp (List Bool)) :
    ProbComp (List Bool) := do
  let u ← LWE.sampleVector c w
  let ctW ← ctSamp
  return LWE.serializeSecret u ++ ctW

/-- Exact RLWE ciphertext-vector word sampler with a uniform nonzero mask and a uniform body. -/
@[expose] noncomputable def hintlessExactCtSamp (n m Q : ℕ) [NeZero Q] : ProbComp (List Bool) := do
  let mask ← sampleNonzero (Fin n → Fin (2 ^ m) → ZMod Q)
  let body ← ProbComp.uniform (Fin n → Fin (2 ^ m) → ZMod Q)
  return serializeRLWECtVecFixed (rlweCtVecOfCoeffs (mask, body))

/-- Exact index-independent query wire simulator for `hintlessPIROfflineOnline`, pairing a uniform
LWE query vector with an RLWE ciphertext vector whose mask is uniform nonzero and whose body is
uniform. -/
@[expose] noncomputable def hintlessSimQueryWord (n w m Q c : ℕ) [NeZero Q] :
    ProbComp (List Bool) :=
  hintlessSimOf c w (hintlessExactCtSamp n m Q)

end Cslib.Crypto.Protocols.PIR.Computational
