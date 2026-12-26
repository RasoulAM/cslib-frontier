/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.HardTable
import CslibFrontier.Computability.Complexity.Classes.HardTable.Sigma3
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Hard-Table and Sigma-3 First-Hard-Table Witnesses

Consolidated concrete first-hard-table and Σ₃ verifier witnesses.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Complexity.Classes.HardTable

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

/-- Fixed-length tables with positive binary value; for `N = 2`, the least witness is
`[false, true]`. -/
def sampleHard (_ N : ℕ) (T : List Bool) : Prop :=
  T.length = N ∧ 0 < BitString.binaryValue T

/-- Concrete refuter: accepts when `binaryValue T < s` and the certificate starts with `true`. -/
def sampleVer (z : (List Bool × ℕ) × List Bool) : Bool :=
  decide (BitString.binaryValue z.1.1 < z.1.2) && MCSP.tableValue z.2 []

/-- Language evaluating the first length-2 hard table on the first bit of the input. -/
def sampleLang : Language Bool :=
  {w | ∃ T, BitString.IsLeastBinary (sampleHard w.length 2) T ∧ MCSP.tableValue T (w.take 1) = true}

private theorem isFirst_sampleHard : BitString.IsLeastBinary (sampleHard 2 2) [false, true] :=
  ⟨⟨rfl, by decide⟩, fun _ h => by have := h.2; simpa [BitString.binaryValue]⟩

/-- Concrete uniqueness, existence, slice evaluation, and prefix circuit-complexity transfer. -/
theorem firstHardTable_concrete :
    (∀ T, BitString.IsLeastBinary (sampleHard 2 2) T → T = [false, true]) ∧
    (∃ T, BitString.IsLeastBinary (sampleHard 2 2) T) ∧
    sampleLang.slice 2 ![true, false] = true ∧
    sampleLang.slice 2 ![false, true] = false ∧
    complexity interpretation (single (MCSP.tableFunction 1 [false, true])) ≤
      complexity interpretation (single (sampleLang.slice 2)) + 2 := by
  refine ⟨fun T hT => hT.unique (fun _ h => h.1) isFirst_sampleHard,
    BitString.exists_isLeastBinary ⟨[false, true], rfl, by decide⟩, ?_, ?_,
    complexity_tableFunction_le_slice_firstHardTable (m := fun _ => 1)
      (Hard := fun n => sampleHard n 2) (fun _ => Iff.rfl) (fun _ h => h.1) isFirst_sampleHard
      (by decide)⟩
  · rw [slice_firstHardTableLanguage (proj := fun w => w.take 1) (Hard := fun n => sampleHard n 2)
      (fun _ => Iff.rfl) (fun _ h => h.1) isFirst_sampleHard]; decide
  · rw [slice_firstHardTableLanguage (proj := fun w => w.take 1) (Hard := fun n => sampleHard n 2)
      (fun _ => Iff.rfl) (fun _ h => h.1) isFirst_sampleHard]; decide

/-- Concrete encoding length, certificate-budget bound, and Shannon witness instantiation. -/
theorem qPadInEnc_and_shannon_concrete :
    (qPadInEnc ([true], 2)).length = 5 ∧
    certLength 1 (MCSP.budget 1 (2 ^ 1 / (1 + 1))) ≤
      certLength (qPadInEnc ([true], 2 ^ 1)).length (qPadInEnc ([true], 2 ^ 1)).length ∧
    ∃ m T, T.length = 2 ^ m ∧
      2 ^ m / (2 * (m + 1)) < complexity interpretation (single (MCSP.tableFunction m T)) := by
  refine ⟨by decide, certLength_budget_le_qPadLen (fun _ => 1) [true], ?_⟩
  obtain ⟨M₀, hM₀⟩ := exists_shannonHard_div_of_ge (c := 2) (by decide)
  obtain ⟨T, hlen, hlt⟩ := hM₀ M₀ le_rfl
  exact ⟨M₀, T, hlen, hlt⟩

/-- `paddedFirstHardLanguage_mem_PSPACE` and `exists_decidableInTimeAndSpace_of_mem_PSPACE_pad`
on the concrete length-2 hard-table instance. -/
theorem paddedFirstHard_concrete_space :
    ∃ (K E : ℕ) (t : List Bool → ℕ),
      DecidableInTimeAndSpace
        {x : List Bool | ∃ T, BitString.IsLeastBinary (sampleHard x.length (2 ^ 1)) T ∧
          MCSP.tableValue T (x.take 1) = true}
        encBits t (fun x => K * ((x.length + 1) ^ E * 2 ^ (E * 1))) := by
  have hver_pt : ComputableInPolyTime sampleVer (encProd (encProd encBits encNat) encBits)
      encBool := by
    open ComputableInPolyTime in
    have h1 := fst (encProd encBits encNat) encBits
    have hT := (fst encBits encNat).comp h1
    have hs := (snd encBits encNat).comp h1
    have hc := snd (encProd encBits encNat) encBits
    exact bool_and' (binary_lt' (bitsBinaryValue.comp' hT) hs)
      (MCSP.computableInPolyTime_tableValue.comp (hc.prod (const [])))
  have hPS := paddedFirstHardLanguage_mem_PSPACE
    (arity := fun _ => 1) (thresh := fun _ _ => 1) (Hard := sampleHard) (ver := sampleVer)
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1) hver_pt
    (fun _ _ _ h => h.1)
    (fun _ T w _ hr hH => by
      simp only [sampleVer, Bool.and_eq_true, decide_eq_true_eq] at hr
      exact Nat.not_lt.mpr (Nat.le_of_lt_succ hr.1) hH.2)
    (fun x T hlen hnot => ⟨[true], by
      simp only [List.length_singleton, certLength, qPadInEnc, length_encProd, encBits_apply,
        encUnary_apply, List.length_replicate]
      omega, fun _ => by
      have h0 : BitString.binaryValue T = 0 := by
        have := mt (And.intro hlen) hnot; omega
      simp [sampleVer, h0, MCSP.tableValue, BitString.boundedBinaryValue]⟩)
  simpa using exists_decidableInTimeAndSpace_of_mem_PSPACE_pad (ComputableInPolyTime.const 1) hPS

end CslibFrontierTests.Computability.Complexity.Classes.HardTable

namespace CslibFrontierTests.Computability.Complexity.Classes.HardTable.Sigma3

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-- Non-empty input guard. -/
def chk (x : List Bool) : Bool := decide (0 < x.length)

/-- Refuter accepting tables with binary value `0` when the certificate starts with `true`. -/
def refuter (_ T c : List Bool) : Bool :=
  decide (BitString.binaryValue T < 1) && MCSP.tableValue c []

/-- Length-2 tables with positive binary value; lexicographically first is `[false, true]`. -/
def Hard (_ T : List Bool) : Prop := T.length = 2 ∧ 0 < BitString.binaryValue T

/-- Non-empty bitstrings starting with `true`. -/
def sampleLang : Set (List Bool) := {x | x.head? = some true}

/-- Concrete instantiation of `firstHardSigma3Verifier`. -/
noncomputable def sampleVerifier : List Bool × List Bool → Bool :=
  firstHardSigma3Verifier encBits chk (fun _ => 2) (Polynomial.C 2) (Polynomial.C 1)
    (fun x => x.take 1) refuter

private theorem sample_hL (x : List Bool) :
    x ∈ sampleLang ↔ chk x = true ∧
      ∃ T, BitString.IsLeastBinary (Hard x) T ∧
        MCSP.tableValue T (x.take 1) = true := by
  cases x with
  | nil => simp [sampleLang, chk]
  | cons b xs =>
    simp only [sampleLang, List.head?_cons, Option.some.injEq, Set.mem_ofPred_eq, chk,
      List.length_cons, Nat.zero_lt_succ, decide_true, true_and]
    refine ⟨fun hb => ⟨[false, true], ⟨⟨rfl, by decide⟩, fun T' hT' => by
      have := hT'.2; simpa [BitString.binaryValue]⟩, by subst hb; rfl⟩, ?_⟩
    rintro ⟨T, ⟨⟨hTlen, hTpos⟩, hmin⟩, hval⟩
    have hTle : BitString.binaryValue T ≤ 1 := hmin [false, true] ⟨rfl, by decide⟩
    have hTval : BitString.binaryValue T = 1 := by omega
    match T, hTlen, hTval with
    | [false, true], _, _ =>
      cases b
      · simp [MCSP.tableValue, BitString.boundedBinaryValue] at hval
      · rfl
    | [false, false], _, h | [true, false], _, h | [true, true], _, h =>
      simp [BitString.binaryValue] at h

private theorem sample_hsound (x T w : List Bool) (_ : chk x = true) (_ : T.length = 2)
    (hr : refuter x T w = true) : ¬ Hard x T := by
  simp only [refuter, Bool.and_eq_true, decide_eq_true_eq] at hr
  exact fun hH => Nat.not_lt.mpr (Nat.le_of_lt_succ hr.1) hH.2

private theorem sample_hcomplete (x T : List Bool) (_ : chk x = true) (hlen : T.length = 2)
    (hnot : ¬ Hard x T) :
    ∃ u : List Bool, u.length ≤ (Polynomial.C 1).eval (encBits x).length ∧
      ∀ extra, refuter x T (u ++ extra) = true :=
  ⟨[true], by simp, fun extra => by
    have h0 : BitString.binaryValue T = 0 := by
      have := mt (And.intro hlen) hnot; omega
    simp [refuter, h0, MCSP.tableValue, BitString.boundedBinaryValue]⟩

private theorem sample_hchk_pt : ComputableInPolyTime chk encBits encBool :=
  ComputableInPolyTime.binary_pos.comp
    (ComputableInPolyTime.unary_to_binary.comp ComputableInPolyTime.length_bits)

private theorem sample_hrefuter_pt {T c : List Bool × List Bool → List Bool}
    (hT : ComputableInPolyTime T (encProd encBits encBits) encBits)
    (hc : ComputableInPolyTime c (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun z : List Bool × List Bool => refuter z.1 (T z) (c z))
      (encProd encBits encBits) encBool :=
  open ComputableInPolyTime in
  bool_and' (binary_lt' (bitsBinaryValue.comp' hT) (const 1))
    (MCSP.computableInPolyTime_tableValue.comp (hc.prod (const [])))

/-- Concrete evaluation of `firstHardSigma3Verifier`: accepts the lexicographically first hard
table `[false, true]` with a refutation certificate for `[false, false]`, and rejects a missing
certificate, a non-minimal table `[true, false]`, and a failed guard `[]`. -/
theorem sampleVerifier_concrete :
    sampleVerifier ([true], [false, true, false, false, false, true]) = true ∧
    sampleVerifier ([true], [false, true, false, false, false, false]) = false ∧
    sampleVerifier ([true], [true, false, false, true, false, true]) = false ∧
    sampleVerifier ([], [false, true, false, false, false, true]) = false := by
  simp only [sampleVerifier, firstHardSigma3Verifier, Polynomial.eval_C]
  decide

/-- `isAlternatingVerifier_firstHardSigma3` on `sampleLang`. -/
theorem sampleLang_isAlternatingVerifier :
    IsAlternatingVerifier encBits true [Polynomial.C 2, Polynomial.C 2 + Polynomial.C 1,
      Polynomial.C 1] sampleVerifier sampleLang :=
  isAlternatingVerifier_firstHardSigma3 sample_hL (fun _ _ => by simp) (fun _ _ _ h => h.1)
    sample_hsound sample_hcomplete

/-- `computableInPolyTime_firstHardSigma3` on `sampleVerifier`. -/
theorem sampleVerifier_polyTime :
    ComputableInPolyTime sampleVerifier (encProd encBits encBits) encBool :=
  computableInPolyTime_firstHardSigma3 (Polynomial.C 2) (Polynomial.C 1)
    sample_hchk_pt (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.bitsTakeWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.const 1))
    sample_hrefuter_pt

/-- `firstHardSigma3_mem_SigmaP_three` places `sampleLang` in `SigmaP 3 encBits`. -/
theorem sampleLang_mem_SigmaP_three : sampleLang ∈ SigmaP 3 encBits :=
  firstHardSigma3_mem_SigmaP_three (tablePoly := Polynomial.C 2) (certPoly := Polynomial.C 1)
    sample_hL sample_hchk_pt (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.bitsTakeWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.const 1))
    sample_hrefuter_pt (fun _ _ => by simp) (fun _ _ _ h => h.1) sample_hsound sample_hcomplete

end CslibFrontierTests.Computability.Complexity.Classes.HardTable.Sigma3
