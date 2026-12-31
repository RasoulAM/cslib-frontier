/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.BulletproofIPA.Concrete
import CslibFrontier.Crypto.Computational.BulletproofIPA.MultiRoundSound
import CslibFrontier.Crypto.Computational.ChaumPedersenProtocol.Verifier
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.BulletproofIPA.Concrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.PrimeFieldGroups
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime

/-!
# Bulletproofs IPA and Chaum–Pedersen concrete protocol tests

Consolidated concrete `decide` checks, security witnesses, and `d23` Chaum–Pedersen
word-verifier and simulator evaluations.
-/

set_option linter.privateModule false

/-! ## BulletproofIPA -/

section BulletproofIPASection

namespace CslibFrontierTests.Crypto.BulletproofIPA

open Cslib.Crypto.Protocols.BulletproofIPA

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Helper constructing a nonzero `ZMod 11` unit from a literal and its inverse. -/
def u11 (n invN : ℕ) (h : (n : ZMod 11) * (invN : ZMod 11) = 1 := by decide) : (ZMod 11)ˣ :=
  ⟨n, invN, h, by rw [mul_comm, h]⟩

/-- Concrete length-4 `ZMod 11` generator vector. -/
def gens4 : IPAGens (ZMod 11) (ZMod 11) 4 where
  g := ![2, 3, 5, 7]
  h := ![1, 4, 6, 8]
  u := 9

/-- Concrete length-4 `ZMod 11` IPA witness vector pair. -/
def w4 : IPAWitness (ZMod 11) 4 where
  a := ![2, 5, 1, 4]
  b := ![3, 1, 6, 2]

/-- Two concrete nonzero challenges for 2-round `ipaProve` / `ipaVerify` checks. -/
def xs2 : Fin 2 → (ZMod 11)ˣ := ![u11 2 6, u11 3 4]

/-- Concrete 2-round IPA completeness check in `ZMod 11`. -/
theorem ipaProve_zmod11_decide :
    ipaVerify gens4 (ipaCommit gens4 w4) xs2 (ipaProve gens4 w4 xs2) = true := by
  decide

/-- Four nonzero `ZMod 11` challenges with pairwise distinct squares. -/
def xsExtract4 : Fin 4 → (ZMod 11)ˣ := ![u11 1 1, u11 2 6, u11 3 4, u11 4 3]

theorem xsExtract4_sq_pairwise :
    Pairwise (fun i j : Fin 4 => (xsExtract4 i).val ^ 2 ≠ (xsExtract4 j).val ^ 2) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

theorem ipaExtractStep_zmod11_witness :
    let P := ipaCommit gens4 w4
    let round := ipaCrossTerms (k := 1) gens4 w4
    let w' := fun j : Fin 4 => ipaFoldWitness (k := 1) w4 (xsExtract4 j)
    have hw : ∀ j : Fin 4, ipaCommit (ipaFoldGenerators (k := 1) gens4 (xsExtract4 j)) (w' j) =
        ipaFoldTarget P round (xsExtract4 j) :=
      fun j => ipaCommit_fold (k := 1) gens4 w4 (xsExtract4 j)
    match ipaExtractStep (k := 1) gens4 P round xsExtract4 xsExtract4_sq_pairwise w' hw with
    | .witness w _ => w = w4 ∧ ipaCommit gens4 w = P
    | .relation _ => False := by
  dsimp only
  obtain ⟨hP, heq⟩ := ipaExtractStep_of_foldWitness (k := 1) gens4 (ipaCommit gens4 w4)
    (ipaCrossTerms (k := 1) gens4 w4) xsExtract4 xsExtract4_sq_pairwise w4
    (fun j => ipaFoldWitness (k := 1) w4 (xsExtract4 j)) (fun _ => rfl)
    (fun j => ipaCommit_fold (k := 1) gens4 w4 (xsExtract4 j))
  rw [heq]
  exact ⟨rfl, hP⟩

/-- Linearly dependent length-2 `ZMod 11` generators for relation-extraction tests. -/
def gensColl : IPAGens (ZMod 11) (ZMod 11) 2 where
  g := ![1, 1]
  h := ![1, 1]
  u := 1

/-- Honest witness committed under `gensColl`. -/
def wColl : IPAWitness (ZMod 11) 2 where
  a := ![1, 0]
  b := ![0, 0]

/-- Colliding folded transcripts for `xsExtract4` that violate consistency at index `3`. -/
def cheatW4 : Fin 4 → IPAWitness (ZMod 11) 1
  | 0 => ipaFoldWitness (k := 0) wColl (xsExtract4 0)
  | 1 => ipaFoldWitness (k := 0) wColl (xsExtract4 1)
  | 2 => ipaFoldWitness (k := 0) wColl (xsExtract4 2)
  | 3 => ⟨![0], ![4]⟩

theorem cheatW4_valid :
    ∀ j : Fin 4,
      ipaCommit (ipaFoldGenerators (k := 0) gensColl (xsExtract4 j)) (cheatW4 j) =
        ipaFoldTarget (ipaCommit gensColl wColl)
          (ipaCrossTerms (k := 0) gensColl wColl) (xsExtract4 j) := by
  intro j
  fin_cases j <;> decide

theorem ipaExtractStep_zmod11_relation :
    match ipaExtractStep (k := 0) gensColl (ipaCommit gensColl wColl)
        (ipaCrossTerms (k := 0) gensColl wColl)
        xsExtract4 xsExtract4_sq_pairwise cheatW4 cheatW4_valid with
    | .witness _ _ => False
    | .relation rel => ipaBasisCommit gensColl rel.coeffs = 0 ∧
        ((∃ i, rel.coeffs.a i ≠ 0) ∨ (∃ i, rel.coeffs.b i ≠ 0) ∨ rel.coeffs.z ≠ 0) := by
  split
  · rename_i w _ heq
    have hw := foldWitness_of_ipaExtractStep_eq_witness heq
    have h0 : (0 : ZMod 11) = 1 * w.b 0 + 1 * w.b 1 := by
      simpa [ipaFoldWitness, leftHalf, rightHalf, leftIdx, rightIdx,
        show (cheatW4 0).b 0 = 0 by decide,
        show ((xsExtract4 0)⁻¹ : (ZMod 11)ˣ).val = 1 by decide,
        show (xsExtract4 0).val = 1 by decide] using congrArg (fun x => x.b 0) (hw 0)
    have h1 : (0 : ZMod 11) = 6 * w.b 0 + 2 * w.b 1 := by
      simpa [ipaFoldWitness, leftHalf, rightHalf, leftIdx, rightIdx,
        show (cheatW4 1).b 0 = 0 by decide,
        show ((xsExtract4 1)⁻¹ : (ZMod 11)ˣ).val = 6 by decide,
        show (xsExtract4 1).val = 2 by decide] using congrArg (fun x => x.b 0) (hw 1)
    have h3 : (4 : ZMod 11) = 3 * w.b 0 + 4 * w.b 1 := by
      simpa [ipaFoldWitness, leftHalf, rightHalf, leftIdx, rightIdx,
        show (cheatW4 3).b 0 = 4 by decide,
        show ((xsExtract4 3)⁻¹ : (ZMod 11)ˣ).val = 3 by decide,
        show (xsExtract4 3).val = 4 by decide] using congrArg (fun x => x.b 0) (hw 3)
    have hcomb : (4 : ZMod 11) = 10 * 0 + 8 * 0 := by
      have h58 : (3 : ZMod 11) = 10 * 1 + 8 * 6 := by decide
      have h26 : (4 : ZMod 11) = 10 * 1 + 8 * 2 := by decide
      calc (4 : ZMod 11) = 3 * w.b 0 + 4 * w.b 1 := h3
        _ = 10 * (1 * w.b 0 + 1 * w.b 1) + 8 * (6 * w.b 0 + 2 * w.b 1) := by
          rw [h58, h26]; ring
        _ = 10 * 0 + 8 * 0 := by rw [← h0, ← h1]
    exact absurd hcomb (by decide)
  · rename_i rel _
    exact ⟨rel.sum_eq_zero, rel.nontrivial⟩

theorem tamper_L_breaks_verify :
    let pf := ipaProve gens4 w4 xs2
    let badRounds : Fin 2 → IPARound (ZMod 11) := fun i =>
      if i = 0 then ⟨(pf.rounds 0).L + 1, (pf.rounds 0).R⟩ else pf.rounds i
    ipaVerify gens4 (ipaCommit gens4 w4) xs2 ⟨badRounds, pf.finalA, pf.finalB⟩ = false := by
  decide

theorem tamper_finalA_breaks_verify :
    let pf := ipaProve gens4 w4 xs2
    ipaVerify gens4 (ipaCommit gens4 w4) xs2 ⟨pf.rounds, pf.finalA + 1, pf.finalB⟩ = false := by
  decide

theorem three_challenges_insufficient_zmod11 :
    let x3 : Fin 3 → (ZMod 11)ˣ := ![u11 1 1, u11 2 6, u11 3 4]
    let decL : IPABasisDecomp (ZMod 11) 2 := ⟨![1, 4], ![0, 4], 3⟩
    let decP : IPABasisDecomp (ZMod 11) 2 := ⟨![1, 1], ![1, 10], 7⟩
    let decR : IPABasisDecomp (ZMod 11) 2 := ⟨![6, 3], ![1, 10], 6⟩
    let w' : Fin 3 → IPAWitness (ZMod 11) 1 :=
      ![⟨![8], ![2]⟩, ⟨![2], ![2]⟩, ⟨![10], ![2]⟩]
    (∀ {G : Type*} [AddCommGroup G] [Module (ZMod 11) G] (gens : IPAGens (ZMod 11) G 2)
        (j : Fin 3),
      ipaCommit (ipaFoldGenerators (k := 0) gens (x3 j)) (w' j) =
        ipaFoldTarget (ipaBasisCommit gens decP)
          ⟨ipaBasisCommit gens decL, ipaBasisCommit gens decR⟩ (x3 j)) ∧
      decP.z ≠ dotProduct decP.a decP.b := by
  refine ⟨fun {G} _ _ gens j => ?_, by decide⟩
  let x3 : Fin 3 → (ZMod 11)ˣ := ![u11 1 1, u11 2 6, u11 3 4]
  let decL : IPABasisDecomp (ZMod 11) 2 := ⟨![1, 4], ![0, 4], 3⟩
  let decP : IPABasisDecomp (ZMod 11) 2 := ⟨![1, 1], ![1, 10], 7⟩
  let decR : IPABasisDecomp (ZMod 11) 2 := ⟨![6, 3], ![1, 10], 6⟩
  let w' : Fin 3 → IPAWitness (ZMod 11) 1 :=
    ![⟨![8], ![2]⟩, ⟨![2], ![2]⟩, ⟨![10], ![2]⟩]
  have hlhs (j : Fin 3) :
      ipaCommit (ipaFoldGenerators (k := 0) gens (x3 j)) (w' j) =
        (((x3 j)⁻¹ : (ZMod 11)ˣ).val * (w' j).a 0) • gens.g 0 +
          ((x3 j).val * (w' j).a 0) • gens.g 1 +
          ((x3 j).val * (w' j).b 0) • gens.h 0 +
          (((x3 j)⁻¹ : (ZMod 11)ˣ).val * (w' j).b 0) • gens.h 1 +
          ((w' j).a 0 * (w' j).b 0) • gens.u := by
    simp only [ipaCommit, ipaFoldGenerators, dotProduct, leftHalf, rightHalf, Nat.pow_zero,
      Fin.sum_univ_one, show leftIdx (k := 0) 0 = 0 from rfl,
      show rightIdx (k := 0) 0 = 1 from rfl, smul_add, smul_smul]
    module
  have hrhs (j : Fin 3) :
      ipaFoldTarget (ipaBasisCommit gens decP)
          ⟨ipaBasisCommit gens decL, ipaBasisCommit gens decR⟩ (x3 j) =
        ((x3 j).val ^ 2 * decL.a 0 + decP.a 0 +
            ((x3 j)⁻¹ : (ZMod 11)ˣ).val ^ 2 * decR.a 0) • gens.g 0 +
          ((x3 j).val ^ 2 * decL.a 1 + decP.a 1 +
            ((x3 j)⁻¹ : (ZMod 11)ˣ).val ^ 2 * decR.a 1) • gens.g 1 +
          ((x3 j).val ^ 2 * decL.b 0 + decP.b 0 +
            ((x3 j)⁻¹ : (ZMod 11)ˣ).val ^ 2 * decR.b 0) • gens.h 0 +
          ((x3 j).val ^ 2 * decL.b 1 + decP.b 1 +
            ((x3 j)⁻¹ : (ZMod 11)ˣ).val ^ 2 * decR.b 1) • gens.h 1 +
          ((x3 j).val ^ 2 * decL.z + decP.z +
            ((x3 j)⁻¹ : (ZMod 11)ˣ).val ^ 2 * decR.z) • gens.u := by
    simp only [ipaFoldTarget, ipaBasisCommit, Fin.sum_univ_two, Fin.isValue]
    module
  rw [hlhs j, hrhs j]
  congr <;> fin_cases j <;> decide

end CslibFrontierTests.Crypto.BulletproofIPA

end BulletproofIPASection

/-! ## BulletproofIPASecurity -/

section BulletproofIPASecuritySection

namespace CslibFrontierTests.Crypto.BulletproofIPASecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.Protocols.BulletproofIPA CslibFrontierTests.Crypto.PrimeFieldGroups
open Turing.MultiTapeTM
open scoped NNReal

/-- The Schnorr group of order `11` in `(ZMod 23)ˣ`, generated by `2`. -/
private def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem smul_gen_inj {a b : ZMod (schnorrGroups.order d23)} :
    a • schnorrGroups.generator d23 = b • schnorrGroups.generator d23 ↔ a = b :=
  (schnorrGroups.smul_generator_injective d23).eq_iff

private theorem order_d23_eq : schnorrGroups.order d23 = 11 := rfl

private theorem mod_d23_eq (n : ℕ) : (n : ZMod (schnorrGroups.order d23)).val = n % 11 := by
  rw [ZMod.val_natCast, order_d23_eq]

private def u23 (n invN : ℕ)
    (h : (n : ZMod 11) * (invN : ZMod 11) = 1 := by decide) :
    (ZMod (schnorrGroups.order d23))ˣ :=
  ⟨n, invN, h, by rw [mul_comm]; exact h⟩

private theorem u23_val (n invN : ℕ)
    (h : (n : ZMod 11) * (invN : ZMod 11) = 1) :
    ((u23 n invN h : (ZMod (schnorrGroups.order d23))ˣ) : ZMod (schnorrGroups.order d23)) = n :=
  rfl

private theorem u23_inv_val (n invN : ℕ)
    (h : (n : ZMod 11) * (invN : ZMod 11) = 1) :
    (((u23 n invN h)⁻¹ : (ZMod (schnorrGroups.order d23))ˣ) :
      ZMod (schnorrGroups.order d23)) = invN :=
  rfl

private theorem sq_ne_d23 (a b : ℕ) (h : a ^ 2 % 11 ≠ b ^ 2 % 11) :
    (a : ZMod (schnorrGroups.order d23)) ^ 2 ≠ (b : ZMod (schnorrGroups.order d23)) ^ 2 := by
  intro heq
  have hval := congrArg ZMod.val heq
  rw [← Nat.cast_pow, ← Nat.cast_pow, mod_d23_eq, mod_d23_eq] at hval
  exact h hval

private theorem sum_pow_zero {M : Type*} [AddCommMonoid M] (f : Fin (2 ^ 0) → M) :
    (∑ i, f i) = f 0 :=
  Fin.sum_univ_one f

private theorem sum_pow_one {M : Type*} [AddCommMonoid M] (f : Fin (2 ^ 1) → M) :
    (∑ i, f i) = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- Length-`2` generators in `d23`: `g = [2, 4]`, `h = [8, 16]`, `u = 3 = 2^8 mod 23`. -/
private def d23GensWord : IPAGensWord :=
  ⟨[Nat.bits 2, Nat.bits 4], [Nat.bits 8, Nat.bits 16], Nat.bits 3⟩

private def testWitnessWord : IPAWitnessWord :=
  ⟨[1, 1], [1, 1]⟩

private def d23GensTyped :
    IPAGens (ZMod (schnorrGroups.order d23)) (schnorrGroups.Carrier d23) (2 ^ 1) :=
  schnorrGroups.ipaGensOfExps d23 (2 ^ 1) ![1, 2, 3, 4, 8]

private def testWitnessTyped : IPAWitness (ZMod (schnorrGroups.order d23)) (2 ^ 1) :=
  ⟨![1, 1], ![1, 1]⟩

private theorem d23GensTyped_toWord :
    d23GensTyped.toWord schnorrGroups d23 = d23GensWord := by
  have henc (a : ZMod (schnorrGroups.order d23)) :
      schnorrGroups.encode d23 (a • schnorrGroups.generator d23) =
        schnorrGroups.smul
          (d23, a.val, schnorrGroups.encode d23 (schnorrGroups.generator d23)) := by
    rw [schnorrGroups.smul_encode, ZMod.natCast_zmod_val]
  apply IPAGensWord.ext
  · simp only [d23GensTyped, ipaGensOfExps, IPAGens.toWord, d23GensWord, List.ofFn_succ,
      List.ofFn_zero, Fin.isValue, henc]
    decide
  · simp only [d23GensTyped, ipaGensOfExps, IPAGens.toWord, d23GensWord, List.ofFn_succ,
      List.ofFn_zero, Fin.isValue, henc]
    decide
  · simp only [d23GensTyped, ipaGensOfExps, IPAGens.toWord, d23GensWord, henc]
    decide

private theorem testWitnessTyped_toWord : testWitnessTyped.toWord = testWitnessWord := by
  have h1 : (1 : ZMod (schnorrGroups.order d23)).val = 1 := by
    rw [← Nat.cast_one (R := ZMod (schnorrGroups.order d23)), mod_d23_eq]
  apply IPAWitnessWord.ext <;>
    refine List.ext_getElem
      (by simp [testWitnessWord, testWitnessTyped, IPAWitness.toWord]) fun i hi _ => ?_
  · have hi2 : i < 2 := by
      simpa only [testWitnessTyped, IPAWitness.toWord, List.length_ofFn, pow_one] using hi
    interval_cases i <;> simp [testWitnessTyped, testWitnessWord, IPAWitness.toWord, h1]
  · have hi2 : i < 2 := by
      simpa only [testWitnessTyped, IPAWitness.toWord, List.length_ofFn, pow_one] using hi
    interval_cases i <;> simp [testWitnessTyped, testWitnessWord, IPAWitness.toWord, h1]

/-! ### Concrete `d23` / `ZMod 11` API checks -/

/-- Canonical membership witness for `schnorrGroups` induced by `schnorrDecodableGroups`. -/
private abbrev d23CM : CanonicalElemMembership schnorrGroups :=
  schnorrDecodableGroups.toCanonicalElemMembership

/-- Honest 1-round word-level IPA proving/verification roundtrip on `d23` (`k = 1`, `len = 2`),
matching `ipaCommitWord`, `ipaProveWord_toWord`, and `ipaVerifyWord_ipaProveWord_eq_true`. -/
example :
    let P := schnorrGroups.ipaCommitWord d23 d23GensWord testWitnessWord
    let pf := schnorrGroups.ipaProveWord d23 d23GensWord testWitnessWord [2]
    pf.rounds.length = 1 ∧ schnorrGroups.ipaVerifyWord d23CM d23 d23GensWord P [2] pf = true := by
  let x2 := u23 2 6
  have hxs : (List.ofFn fun i : Fin 1 => ((![x2] i).val.val)) = [2] := by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero, x2, u23,
      mod_d23_eq]
  have hpf : schnorrGroups.ipaProveWord d23 d23GensWord testWitnessWord [2] =
      (ipaProve d23GensTyped testWitnessTyped ![x2]).toWord schnorrGroups d23 := by
    rw [← d23GensTyped_toWord, ← testWitnessTyped_toWord, ← hxs,
      schnorrGroups.ipaProveWord_toWord d23 d23GensTyped testWitnessTyped ![x2]]
  have hP : schnorrGroups.ipaCommitWord d23 d23GensWord testWitnessWord =
      schnorrGroups.encode d23 (ipaCommit d23GensTyped testWitnessTyped) := by
    rw [← d23GensTyped_toWord, ← testWitnessTyped_toWord,
      schnorrGroups.ipaCommitWord_toWord d23 d23GensTyped testWitnessTyped]
  dsimp only
  refine ⟨?_, ?_⟩
  · simp [hpf, IPARound.toWord, IPAProof.toWord]
  · rw [hP, ← d23GensTyped_toWord, ← testWitnessTyped_toWord, ← hxs]
    exact schnorrGroups.ipaVerifyWord_ipaProveWord_eq_true d23CM d23 d23GensTyped testWitnessTyped
      ![x2]

/-- Negative boundary checks: tampering `finalA` modulo `11` or substituting a different verifier
challenge causes `ipaVerifyWord` on `d23` to reject. -/
example :
    let P := schnorrGroups.ipaCommitWord d23 d23GensWord testWitnessWord
    let pf := schnorrGroups.ipaProveWord d23 d23GensWord testWitnessWord [2]
    schnorrGroups.ipaVerifyWord d23CM d23 d23GensWord P [2]
        { pf with finalA := (pf.finalA + 1) % 11 } = false ∧
      schnorrGroups.ipaVerifyWord d23CM d23 d23GensWord P [3] pf = false := by
  let x2 := u23 2 6
  let x3 := u23 3 4
  let pfT := ipaProve d23GensTyped testWitnessTyped ![x2]
  have hxs2 : (List.ofFn fun i : Fin 1 => ((![x2] i).val.val)) = [2] := by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero, x2, u23,
      mod_d23_eq]
  have hxs3 : (List.ofFn fun i : Fin 1 => ((![x3] i).val.val)) = [3] := by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero, x3, u23,
      mod_d23_eq]
  have hP : schnorrGroups.ipaCommitWord d23 d23GensWord testWitnessWord =
      schnorrGroups.encode d23 (ipaCommit d23GensTyped testWitnessTyped) := by
    rw [← d23GensTyped_toWord, ← testWitnessTyped_toWord,
      schnorrGroups.ipaCommitWord_toWord d23 d23GensTyped testWitnessTyped]
  have hpf : schnorrGroups.ipaProveWord d23 d23GensWord testWitnessWord [2] =
      pfT.toWord schnorrGroups d23 := by
    rw [← d23GensTyped_toWord, ← testWitnessTyped_toWord, ← hxs2,
      schnorrGroups.ipaProveWord_toWord d23 d23GensTyped testWitnessTyped ![x2]]
  have htamper : { pfT.toWord schnorrGroups d23 with
        finalA := ((pfT.toWord schnorrGroups d23).finalA + 1) % 11 } =
      ({ pfT with finalA := pfT.finalA + 1 }).toWord schnorrGroups d23 := by
    have h1 : (1 : ZMod (schnorrGroups.order d23)).val = 1 := by
      rw [← Nat.cast_one (R := ZMod (schnorrGroups.order d23)), mod_d23_eq]
    simp only [IPAProof.toWord, ZMod.val_add, h1]
    rfl
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [hP, hpf, htamper, ← d23GensTyped_toWord, ← hxs2, schnorrGroups.ipaVerifyWord_toWord]
    simp only [ipaVerify, decide_eq_false_iff_not, ipaCommit, ipaFinalGens, ipaFinalTarget,
      ipaFoldGenerators, ipaFoldWitness, ipaFoldTarget, ipaCrossTerms, ipaProve, pfT,
      d23GensTyped, testWitnessTyped, ipaGensOfExps, leftHalf, rightHalf, leftIdx, rightIdx,
      dotProduct, sum_pow_zero, sum_pow_one, Fin.sum_univ_one, Fin.cons_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_smul, x2, u23_val, u23_inv_val]
    simp only [← add_smul, smul_gen_inj]
    intro heq
    have hval : ZMod.val _ = ZMod.val _ := congrArg ZMod.val heq
    exact absurd hval (by decide)
  · rw [hP, hpf, ← d23GensTyped_toWord, ← hxs3, schnorrGroups.ipaVerifyWord_toWord]
    simp only [ipaVerify, decide_eq_false_iff_not, ipaCommit, ipaFinalGens, ipaFinalTarget,
      ipaFoldGenerators, ipaFoldWitness, ipaFoldTarget, ipaCrossTerms, ipaProve, pfT,
      d23GensTyped, testWitnessTyped, ipaGensOfExps, leftHalf, rightHalf, leftIdx, rightIdx,
      dotProduct, sum_pow_zero, sum_pow_one, Fin.sum_univ_one, Fin.cons_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_smul, x2, x3, u23_val, u23_inv_val]
    simp only [← add_smul, smul_gen_inj]
    intro heq
    have hval : ZMod.val _ = ZMod.val _ := congrArg ZMod.val heq
    exact absurd hval (by decide)

/-- Malformed-word rejection witness on `d23`: `ipaVerifyWord` rejects non-subgroup target `5`,
non-canonical binary target `[false]`, non-subgroup round commitments, non-canonical scalars
`finalA ≥ 11`, and malformed generator words. -/
example :
    let P := schnorrGroups.ipaCommitWord d23 d23GensWord testWitnessWord
    let pf := schnorrGroups.ipaProveWord d23 d23GensWord testWitnessWord [2]
    schnorrGroups.ipaVerifyWord d23CM d23 d23GensWord (Nat.bits 5) [2] pf = false ∧
      schnorrGroups.ipaVerifyWord d23CM d23 d23GensWord [false] [2] pf = false ∧
      schnorrGroups.ipaVerifyWord d23CM d23 d23GensWord P [2]
        { pf with rounds := [⟨Nat.bits 5, Nat.bits 1⟩] } = false ∧
      schnorrGroups.ipaVerifyWord d23CM d23 d23GensWord P [2]
        { pf with finalA := pf.finalA + 11 } = false ∧
      schnorrGroups.ipaVerifyWord d23CM d23 { d23GensWord with u := [false] } P [2] pf = false := by
  have h5 : d23CM.isElem d23 (Nat.bits 5) = false := by
    simp only [d23CM, DecodablePrimeOrderGroupFamily.toCanonicalElemMembership,
      schnorrDecodableGroups_isElem]
    decide
  have h0 : d23CM.isElem d23 [false] = false := by
    simp only [d23CM, DecodablePrimeOrderGroupFamily.toCanonicalElemMembership,
      schnorrDecodableGroups_isElem]
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [ipaVerifyWord, h5]
  · simp [ipaVerifyWord, h0]
  · simp [ipaVerifyWord, h5]
  · simp [ipaVerifyWord, show schnorrGroups.order d23 = 11 from rfl]
  · simp [ipaVerifyWord, h0]

/-- Tagged variant of a `PrimeOrderGroupFamily`: canonical encodings start with `false`, while a
`true`-prefixed word scales by `-1` under `smul`, preserving all `PrimeOrderGroupFamily` laws. -/
private def forgedGroupFamily (F : PrimeOrderGroupFamily) : PrimeOrderGroupFamily where
  Desc := F.Desc
  encDesc := F.encDesc
  order := F.order
  prime_order := F.prime_order
  Carrier := F.Carrier
  generator := F.generator
  card_carrier := F.card_carrier
  generator_ne_zero := F.generator_ne_zero
  encode d x := false :: F.encode d x
  encode_injective d _ _ h := F.encode_injective d (List.cons.inj h).2
  add p :=
    if !p.2.1.isEmpty && !p.2.1.headD true && !p.2.2.isEmpty && !p.2.2.headD true then
      false :: F.add (p.1, p.2.1.tail, p.2.2.tail)
    else
      false :: F.encode p.1 0
  add_encode d x y := by simp [F.add_encode]
  smul p :=
    if p.2.2.isEmpty then []
    else if p.2.2.headD false then false :: F.smul (p.1, F.order p.1 - 1, p.2.2.tail)
    else false :: F.smul (p.1, p.2.1, p.2.2.tail)
  smul_encode d a x := by simp [F.smul_encode]
  computableInPolyTime_order := F.computableInPolyTime_order
  computableInPolyTime_generator := by realize_ppt
  computableInPolyTime_add := by realize_ppt
  computableInPolyTime_smul := by realize_ppt

/-- Canonical membership witness for `forgedGroupFamily F` lifted from `cm`. -/
private def forgedCanonicalElemMembership {F : PrimeOrderGroupFamily}
    (cm : CanonicalElemMembership F) : CanonicalElemMembership (forgedGroupFamily F) where
  isElem d w := !w.isEmpty && !w.headD true && cm.isElem d w.tail
  isElem_iff d w := by
    cases w with
    | nil => simp [forgedGroupFamily]
    | cons b u =>
      cases b
      · simpa [forgedGroupFamily] using cm.isElem_iff d u
      · simp [forgedGroupFamily]
  computableInPolyTime_isElem := by realize_ppt

/-- Witness-free forgery against `ipaVerifyWordUnchecked` versus rejection by `ipaVerifyWord`:
on `forgedGroupFamily F`, committing to the non-canonical word `true :: F.encode d target` makes
`ipaVerifyWordUnchecked` accept every nonzero challenge for every target `target` with zero
witness, whereas `ipaVerifyWord` with `forgedCanonicalElemMembership cm` rejects unconditionally. -/
example (F : PrimeOrderGroupFamily) (cm : CanonicalElemMembership F) (d : F.Desc)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2) (target : F.Carrier d)
    (x : (ZMod (F.order d))ˣ) :
    let F' := forgedGroupFamily F
    let P := F'.encode d target
    let pf : IPAProofWord := ⟨[⟨true :: F.encode d target, F'.encode d (0 : F.Carrier d)⟩], 0, 0⟩
    F'.ipaVerifyWordUnchecked d (gens.toWord F' d) P [x.val.val] pf = true ∧
      F'.ipaVerifyWord (forgedCanonicalElemMembership cm) d (gens.toWord F' d) P [x.val.val] pf =
        false := by
  let F' := forgedGroupFamily F
  let pf : IPAProofWord := ⟨[⟨true :: F.encode d target, F'.encode d (0 : F.Carrier d)⟩], 0, 0⟩
  have hneg : (((F.order d - 1 : ℕ) : ZMod (F.order d)) • target) = -target := by
    have hq : 1 ≤ F.order d := (F.prime_order d).one_le
    rw [Nat.cast_sub hq, ZMod.natCast_self, zero_sub, Nat.cast_one, neg_one_smul]
  refine ⟨?_, ?_⟩
  · have hstep := F'.ipaVerifyWordUnchecked_of_canonical_gens (d := d) (k := 1)
      (gens := gens) (P := F'.encode d target) (xs := ![x]) (pf := pf) rfl
    refine hstep.trans ?_
    dsimp only [F', forgedGroupFamily, pf]
    simp only [decide_eq_true_eq, groupMsmWord, ipaCommit, dotProduct, List.map_cons, List.map_nil,
      List.ofFn_succ, List.ofFn_zero, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons,
      List.foldl_nil, List.isEmpty_cons, List.headD_cons, List.tail_cons, Bool.not_false,
      Bool.and_self, ↓reduceIte, Bool.false_eq_true, List.cons.injEq, true_and, F.smul_encode,
      hneg, smul_zero, F.add_encode, zero_add, add_zero, neg_add_cancel, Finset.univ_unique,
      Finset.sum_singleton, Fin.default_eq_zero]
    congr 1
    change ((0 : ℕ) : ZMod (F.order d)) • (_ : F.Carrier d) +
      ((0 : ℕ) : ZMod (F.order d)) • (_ : F.Carrier d) +
      (((0 : ℕ) : ZMod (F.order d)) * ((0 : ℕ) : ZMod (F.order d))) • (_ : F.Carrier d) = 0
    simp
  · simp [ipaVerifyWord, forgedCanonicalElemMembership]

private def d23Challenges : Fin 4 → (ZMod (schnorrGroups.order d23))ˣ :=
  ![u23 1 1, u23 2 6, u23 3 4, u23 4 3]

private theorem d23Challenges_pairwise :
    Pairwise (fun i j => (d23Challenges i).val ^ 2 ≠ (d23Challenges j).val ^ 2) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | (apply sq_ne_d23; decide)

private theorem d23Fold_toWord (j : Fin 4) {c : ℕ} (hc : (d23Challenges j).val.val = c) :
    ipaFoldWitnessWord 11 testWitnessWord c =
      (ipaFoldWitness testWitnessTyped (d23Challenges j)).toWord := by
  have : Fact (Nat.Prime (schnorrGroups.order d23)) := ⟨by decide⟩
  rw [← order_d23_eq, ← hc, ← testWitnessTyped_toWord]
  exact ipaFoldWitnessWord_toWord testWitnessTyped (d23Challenges j)

private theorem d23_alt3_no_common_witness {w : IPAWitness (ZMod (schnorrGroups.order d23)) (2 ^ 1)}
    (h0 : ipaFoldWitness testWitnessTyped (d23Challenges 0) = ipaFoldWitness w (d23Challenges 0))
    (h1 : ipaFoldWitness testWitnessTyped (d23Challenges 1) = ipaFoldWitness w (d23Challenges 1))
    (h3 : (⟨![0], ![5]⟩ : IPAWitness (ZMod (schnorrGroups.order d23)) 1) =
      ipaFoldWitness w (d23Challenges 3)) :
    False := by
  have ha0 := congrArg (fun z => z.a 0) h0
  have ha1 := congrArg (fun z => z.a 0) h1
  have ha3 := congrArg (fun z => z.a 0) h3
  have hL1 :
      (![1, 1] : Fin (2 ^ 1) → ZMod (schnorrGroups.order d23)) (leftIdx (k := 0) 0) = 1 := by
    change (![1, 1] : Fin 2 → ZMod (schnorrGroups.order d23)) 0 = 1
    rfl
  have hR1 :
      (![1, 1] : Fin (2 ^ 1) → ZMod (schnorrGroups.order d23)) (rightIdx (k := 0) 0) = 1 := by
    change (![1, 1] : Fin 2 → ZMod (schnorrGroups.order d23)) 1 = 1
    rfl
  simp only [ipaFoldWitness, testWitnessTyped, leftHalf, rightHalf, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, d23Challenges, u23_val, u23_inv_val,
    hL1, hR1, Nat.cast_ofNat, Nat.cast_one] at ha0 ha1 ha3
  have h11 : (11 : ZMod (schnorrGroups.order d23)) = 0 := by
    change ((schnorrGroups.order d23 : ℕ) : ZMod (schnorrGroups.order d23)) = 0
    exact ZMod.natCast_self _
  have h7 : (7 : ZMod (schnorrGroups.order d23)) = 0 := by
    have h7eq : (7 : ZMod (schnorrGroups.order d23)) =
        -(12 * (1 * 1 + 1 * 1) - 8 * (2 * 1 + 6 * 1) + 0) - 3 * 11 := by ring
    rw [h7eq, ha0, ha1]
    nth_rw 1 [ha3]
    calc -(12 * (1 * w.a (leftIdx 0) + 1 * w.a (rightIdx 0)) -
            8 * (2 * w.a (leftIdx 0) + 6 * w.a (rightIdx 0)) +
            (4 * w.a (leftIdx 0) + 3 * w.a (rightIdx 0))) - 3 * 11
        = 11 * (3 * w.a (rightIdx 0) - 3) := by ring
      _ = 0 := by rw [h11, zero_mul]
  have hval : (7 : ZMod 11).val = (0 : ZMod 11).val := congrArg ZMod.val h7
  exact absurd hval (by decide)

/-- `ipaExtractStepWord` `.witness` branch on `ZMod 11` with challenges `1, 2, 3, 4` (squares
`1, 4, 9, 5` pairwise distinct mod `11`) recovers `testWitnessWord` from folded witnesses. -/
example :
    let w0 := ipaFoldWitnessWord 11 testWitnessWord 1
    let w1 := ipaFoldWitnessWord 11 testWitnessWord 2
    let w2 := ipaFoldWitnessWord 11 testWitnessWord 3
    let w3 := ipaFoldWitnessWord 11 testWitnessWord 4
    (schnorrGroups.ipaExtractStepWord d23 1 2 3 4 w0 w1 w2 w3).witness? =
      some testWitnessWord := by
  let w' : Fin 4 → IPAWitness (ZMod (schnorrGroups.order d23)) 1 :=
    fun j => ipaFoldWitness testWitnessTyped (d23Challenges j)
  have h0 : ipaFoldWitnessWord 11 testWitnessWord 1 = (w' 0).toWord :=
    d23Fold_toWord 0 (by simp only [d23Challenges, u23, Matrix.cons_val_zero, mod_d23_eq])
  have h1 : ipaFoldWitnessWord 11 testWitnessWord 2 = (w' 1).toWord :=
    d23Fold_toWord 1
      (by simp only [d23Challenges, u23, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        mod_d23_eq])
  have h2 : ipaFoldWitnessWord 11 testWitnessWord 3 = (w' 2).toWord :=
    d23Fold_toWord 2 (by simp only [d23Challenges, u23, Fin.isValue, Matrix.cons_val, mod_d23_eq])
  have h3 : ipaFoldWitnessWord 11 testWitnessWord 4 = (w' 3).toWord :=
    d23Fold_toWord 3 (by simp only [d23Challenges, u23, Fin.isValue, Matrix.cons_val, mod_d23_eq])
  dsimp only
  rw [h0, h1, h2, h3]
  change (schnorrGroups.ipaExtractStepWord d23 (d23Challenges 0).val.val
      (d23Challenges 1).val.val (d23Challenges 2).val.val (d23Challenges 3).val.val
      (w' 0).toWord (w' 1).toWord (w' 2).toWord (w' 3).toWord).witness? = some testWitnessWord
  rw [schnorrGroups.ipaExtractStepWord_of_foldWitness d23 d23Challenges d23Challenges_pairwise
      testWitnessTyped w' (fun _ => rfl), testWitnessTyped_toWord]
  rfl

/-- `ipaExtractStepWord` `.relation` branch: replacing the 4th folded opening on `x 3 = 4` by an
inequal valid opening `⟨![0], ![5]⟩` emits a nontrivial `DLRelation` instead of a witness. -/
example :
    let w0 := ipaFoldWitnessWord 11 testWitnessWord 1
    let w1 := ipaFoldWitnessWord 11 testWitnessWord 2
    let w2 := ipaFoldWitnessWord 11 testWitnessWord 3
    let res := schnorrGroups.ipaExtractStepWord d23 1 2 3 4 w0 w1 w2 ⟨[0], [5]⟩
    res.witness? = none ∧ res.relation?.isSome = true := by
  let alt3 : IPAWitness (ZMod (schnorrGroups.order d23)) 1 := ⟨![0], ![5]⟩
  let w' : Fin 4 → IPAWitness (ZMod (schnorrGroups.order d23)) 1 :=
    ![ipaFoldWitness testWitnessTyped (d23Challenges 0),
      ipaFoldWitness testWitnessTyped (d23Challenges 1),
      ipaFoldWitness testWitnessTyped (d23Challenges 2), alt3]
  have hw (j : Fin 4) :
      ipaCommit (ipaFoldGenerators d23GensTyped (d23Challenges j)) (w' j) =
        ipaFoldTarget (ipaCommit d23GensTyped testWitnessTyped)
          (ipaCrossTerms d23GensTyped testWitnessTyped) (d23Challenges j) := by
    fin_cases j
    · exact ipaCommit_fold d23GensTyped testWitnessTyped (d23Challenges 0)
    · exact ipaCommit_fold d23GensTyped testWitnessTyped (d23Challenges 1)
    · exact ipaCommit_fold d23GensTyped testWitnessTyped (d23Challenges 2)
    · simp only [w', Matrix.cons_val, Fin.isValue, alt3, ipaCommit, ipaFoldGenerators,
        ipaFoldTarget, ipaCrossTerms, d23GensTyped, testWitnessTyped, ipaGensOfExps, leftHalf,
        rightHalf, leftIdx, rightIdx, dotProduct, sum_pow_zero, sum_pow_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_smul, d23Challenges]
      simp only [← add_smul, smul_gen_inj]
      apply ZMod.val_injective
      decide
  have h0 : ipaFoldWitnessWord 11 testWitnessWord 1 = (w' 0).toWord :=
    d23Fold_toWord 0 (by simp only [d23Challenges, u23, Matrix.cons_val_zero, mod_d23_eq])
  have h1 : ipaFoldWitnessWord 11 testWitnessWord 2 = (w' 1).toWord :=
    d23Fold_toWord 1
      (by simp only [d23Challenges, u23, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        mod_d23_eq])
  have h2 : ipaFoldWitnessWord 11 testWitnessWord 3 = (w' 2).toWord :=
    d23Fold_toWord 2 (by simp only [d23Challenges, u23, Fin.isValue, Matrix.cons_val, mod_d23_eq])
  have halt : (⟨[0], [5]⟩ : IPAWitnessWord) = (w' 3).toWord := by
    have h0v : (0 : ZMod (schnorrGroups.order d23)).val = 0 := ZMod.val_zero
    have h5v : (5 : ZMod (schnorrGroups.order d23)).val = 5 := by
      rw [← Nat.cast_ofNat (n := 5) (R := ZMod (schnorrGroups.order d23)), mod_d23_eq]
    simp only [w', alt3, IPAWitness.toWord, Fin.isValue, Matrix.cons_val, List.ofFn_succ,
      List.ofFn_zero, Matrix.cons_val_zero, h0v, h5v]
  dsimp only
  rw [h0, h1, h2, halt]
  change (schnorrGroups.ipaExtractStepWord d23 (d23Challenges 0).val.val
      (d23Challenges 1).val.val (d23Challenges 2).val.val (d23Challenges 3).val.val
      (w' 0).toWord (w' 1).toWord (w' 2).toWord (w' 3).toWord).witness? = none ∧
    (schnorrGroups.ipaExtractStepWord d23 (d23Challenges 0).val.val (d23Challenges 1).val.val
      (d23Challenges 2).val.val (d23Challenges 3).val.val
      (w' 0).toWord (w' 1).toWord (w' 2).toWord (w' 3).toWord).relation?.isSome = true
  cases hres : schnorrGroups.ipaExtractStepWord d23 (d23Challenges 0).val.val
      (d23Challenges 1).val.val (d23Challenges 2).val.val (d23Challenges 3).val.val
      (w' 0).toWord (w' 1).toWord (w' 2).toWord (w' 3).toWord with
  | relation rel => simp [IPAExtractResultWord.witness?, IPAExtractResultWord.relation?]
  | witness wWord =>
    exfalso
    obtain ⟨w, _, _, hfold⟩ := schnorrGroups.ipaExtractStepWord_witness_spec d23 d23GensTyped
      (ipaCommit d23GensTyped testWitnessTyped) (ipaCrossTerms d23GensTyped testWitnessTyped)
      d23Challenges d23Challenges_pairwise w' hw hres
    exact d23_alt3_no_common_witness (hfold 0) (hfold 1) (hfold 3)

/-! ### Uniform strict PPT certificates and asymptotic `DiscreteLog` soundness -/

private def constStepAdv (F : PrimeOrderGroupFamily) : F.IPAStepAdversary :=
  fun _ _ => pure ⟨[], ⟨[], []⟩, [], []⟩

private theorem isPPT_constStepAdv (F : PrimeOrderGroupFamily) : (constStepAdv F).IsPPT :=
  ComputableInPolyTime.isPPTOn (ComputableInPolyTime.const _)

private noncomputable def honestP (F : PrimeOrderGroupFamily) : F.IPARound1Prover :=
  F.honestRound1Prover (fun _ _ => testWitnessWord)

private theorem isPPT_honestP (F : PrimeOrderGroupFamily) : (honestP F).IsPPT :=
  F.isPPT_honestRound1Prover (ComputableInPolyTime.const _)

/-- PPT certificate propagation and asymptotic soundness over `schnorrGroups` for `constStepAdv`
and `honestP schnorrGroups`, including `encSilentOption`-typed `ipaTreeExtract` PPT check. -/
example (setup : ℕ → PMF schnorrGroups.Desc) (hDL : schnorrGroups.DiscreteLog setup) :
    IsPPTOn (encProd encUnary (encProd schnorrGroups.encDesc encBits)) encBits
        (fun input =>
          schnorrGroups.ipaStepToDLAdversary (fun _ => 1) (constStepAdv schnorrGroups)
            input.1 input.2) ∧
      IsPPTOn (encProd encUnary (encProd schnorrGroups.encDesc encIPAGensWord))
        (encSilentOption (encProd encBits encIPAWitnessWord))
        (fun input => schnorrGroups.ipaTreeExtract (honestP schnorrGroups) input.1 input.2) ∧
      (schnorrGroups.proverToStepAdversary (honestP schnorrGroups)).IsPPT ∧
      Negligible (fun n =>
        Game.succProbability
          (schnorrGroups.ipaStepSoundGame setup (fun _ => 1) (constStepAdv schnorrGroups) n)) ∧
      Negligible (fun n => Game.succProbability
        (schnorrGroups.ipaTreeExtractFailGame setup (honestP schnorrGroups) n)) ∧
      ∃ ν : ℕ → ℝ≥0, Negligible ν ∧ ∀ n,
        (Game.succProbability
          (schnorrGroups.ipaRound1AcceptGame setup (honestP schnorrGroups) n) : ℝ) ^ 4 ≤
          Game.succProbability
            (schnorrGroups.ipaTreeExtractSuccGame setup (honestP schnorrGroups) n) + ν n :=
  ⟨schnorrGroups.isPPTOn_ipaStepToDLAdversary (.const 2) (isPPT_constStepAdv schnorrGroups),
    schnorrGroups.isPPTOn_ipaTreeExtract (isPPT_honestP schnorrGroups),
    schnorrGroups.isPPTOn_proverToStepAdversary (isPPT_honestP schnorrGroups),
    hDL.negligible_ipaStepSoundGame (.const 2) (isPPT_constStepAdv schnorrGroups),
    hDL.negligible_ipaTreeExtractFailGame (isPPT_honestP schnorrGroups),
    hDL.succProbability_ipaRound1AcceptGame_pow_four_le (isPPT_honestP schnorrGroups)⟩

private theorem exists_bertrandPrime (n : ℕ) : ∃ p, p.Prime ∧ 2 ^ n < p ∧ p ≤ 2 * 2 ^ n :=
  Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)

private noncomputable def bertrandPrime (n : ℕ) : primeFields.Desc :=
  ⟨(exists_bertrandPrime n).choose, (exists_bertrandPrime n).choose_spec.1⟩

private theorem bertrandPrime_bound (n : ℕ) :
    ∀ d ∈ (PMF.pure (bertrandPrime n)).support, 2 ^ n + 1 ≤ primeFields.order d := by
  intro d hd
  rw [PMF.support_pure, Set.mem_singleton_iff] at hd
  subst hd
  exact (exists_bertrandPrime n).choose_spec.2.1

/-! ### Unconditional completeness and positive-probability extraction witness -/

private theorem testWitnessWord_valid (q : ℕ) [Fact q.Prime] :
    ∃ w : IPAWitness (ZMod q) 2, testWitnessWord = w.toWord := by
  refine ⟨⟨![1, 1], ![1, 1]⟩, ?_⟩
  have h1 : (1 : ZMod q).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (Fact.out : q.Prime).one_lt]
  apply IPAWitnessWord.ext <;>
    refine List.ext_getElem (by simp [testWitnessWord, IPAWitness.toWord]) fun i hi _ => ?_
  · have hi2 : i < 2 := by simpa [testWitnessWord] using hi
    interval_cases i <;> simp [testWitnessWord, IPAWitness.toWord, h1]
  · have hi2 : i < 2 := by simpa [testWitnessWord] using hi
    interval_cases i <;> simp [testWitnessWord, IPAWitness.toWord, h1]

/-- Unconditional fixed-group completeness on `d23`: `honestP schnorrGroups` accepts with
probability `1` and never causes extraction failure (`0`). -/
example (n : ℕ) :
    Game.succProbability
        (schnorrGroups.ipaRound1AcceptGame (fun _ => PMF.pure d23) (honestP schnorrGroups) n) =
        1 ∧
      Game.succProbability
        (schnorrGroups.ipaTreeExtractFailGame (fun _ => PMF.pure d23) (honestP schnorrGroups) n) =
        0 := by
  have hw : ∀ d ∈ (PMF.pure d23).support,
      ∀ gw ∈ (ProbComp.eval (schnorrGroups.ipaSampleGensWord n d 2)).support,
      ∃ w : IPAWitness (ZMod (schnorrGroups.order d)) 2, testWitnessWord = w.toWord := by
    intro d hd _ _
    rw [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    exact @testWitnessWord_valid (schnorrGroups.order d23) ⟨schnorrGroups.prime_order d23⟩
  have hcomp := schnorrGroups.honestRound1Prover_completeness (fun _ => PMF.pure d23)
    (fun _ _ => testWitnessWord) n 11 hw (by norm_num) fun d hd => by
      rw [PMF.support_pure, Set.mem_singleton_iff] at hd; subst hd; decide
  exact ⟨hcomp.1, hcomp.2.1⟩

/-- Unconditional positive extraction probability witness: on `bertrandPrime 6` (`q ≥ 65`),
`honestP primeFields` causes `ipaTreeExtractSuccGame` to succeed with probability `≥ 2 / 3`. -/
example :
    (2 / 3 : ℝ) ≤ Game.succProbability
      (primeFields.ipaTreeExtractSuccGame (fun n => PMF.pure (bertrandPrime n))
        (honestP primeFields) 6) := by
  have hw : ∀ d ∈ (PMF.pure (bertrandPrime 6)).support,
      ∀ gw ∈ (ProbComp.eval (primeFields.ipaSampleGensWord 6 d 2)).support,
      ∃ w : IPAWitness (ZMod (primeFields.order d)) 2, testWitnessWord = w.toWord := by
    intro d hd _ _
    rw [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    exact @testWitnessWord_valid (primeFields.order (bertrandPrime 6))
      ⟨primeFields.prime_order (bertrandPrime 6)⟩
  have hcomp := primeFields.honestRound1Prover_completeness
    (fun n => PMF.pure (bertrandPrime n)) (fun _ _ => testWitnessWord) 6 65 hw (by norm_num)
    (bertrandPrime_bound 6)
  have hnum : (2 / 3 : ℝ) ≤ 1 - (12 / ((65 : ℝ) - 1) + 4 / 2 ^ 6) := by norm_num
  exact hnum.trans hcomp.2.2

/-! ### Concrete finite-control bounds, sharpness, and small-order impossibility -/

/-- Explicit `< 1` slack witnesses for `ipaStepSlack` and `ipaRound1Slack`. -/
example : ipaStepSlack 10 257 (fun _ => 2) < 1 ∧ ipaRound1Slack 4 25 < 1 := by
  rw [← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
  simp only [ipaStepSlack, ipaRound1Slack]
  push_cast
  norm_num

/-- Finite-control single-step soundness, 1-round (`2 → 1`) knowledge-extraction, and asymptotic
recovery transfers over `schnorrGroups` from `WithinDiscreteLogControl`. -/
example (setup : ℕ → PMF schnorrGroups.Desc) {m : ℕ → ℕ}
    (hm1 : ∀ n, 1 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ schnorrGroups.order d)
    {εDL : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (schnorrGroups.discreteLogGame setup)
      (WithinDiscreteLogControl schnorrGroups) εDL)
    (hneg : ∀ B : ControlTime.ControlProfile,
      PolynomiallyBounded B.profile → Negligible fun n => εDL n B)
    (Bvec : ControlTime.ControlProfile) (Avec : schnorrGroups.VectorRelAdversary)
    (hAvec : ∀ n, schnorrGroups.WithinVectorRelControl n Bvec Avec) :
    (∃ B : ControlTime.ControlProfile,
        PolynomiallyBounded B.profile ∧
        ∀ n, schnorrGroups.WithinIPAStepControl n B (constStepAdv schnorrGroups)) ∧
      (∃ B : IPARound1ControlProfile,
        PolynomiallyBounded B.commit.profile ∧
        PolynomiallyBounded B.respond.profile ∧
        ∀ n, schnorrGroups.WithinIPARound1Control n B (honestP schnorrGroups)) ∧
      (∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
        ∀ n, schnorrGroups.WithinDiscreteLogControl n
          (vectorRelControlProfile kGlue sGlue c d Bvec)
          (schnorrGroups.vectorRelationToDLAdversary (fun _ => 1) Avec)) ∧
      (∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
        Game.SuccWithin (schnorrGroups.ipaStepSoundGame setup fun _ => 0)
          (WithinIPAStepControl schnorrGroups)
          fun n B => εDL n (ipaStepToDLControlProfile kGlue sGlue c d B) +
            ipaStepSlack n (m n) fun _ => 0) ∧
      (∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
        Game.SuccWithin (schnorrGroups.ipaTreeExtractFailGame setup)
          (WithinIPARound1Control schnorrGroups)
          fun n B => εDL n (ipaTreeExtractControlProfile kGlue sGlue c d B) +
            ipaStepSlack n (m n) fun _ => 0) ∧
      Negligible (fun n =>
        Game.succProbability
          (schnorrGroups.ipaStepSoundGame setup (fun _ => 0) (constStepAdv schnorrGroups) n)) ∧
      (∃ ν : ℕ → ℝ≥0, Negligible ν ∧ ∀ n,
        (Game.succProbability
          (schnorrGroups.ipaRound1AcceptGame setup (honestP schnorrGroups) n) : ℝ) ^ 4 ≤
          Game.succProbability
            (schnorrGroups.ipaTreeExtractSuccGame setup (honestP schnorrGroups) n) + ν n) := by
  have hvec := schnorrGroups.exists_withinControlProfile_vectorRelationToDLAdversary
    (len := fun _ => 1) (.const 1)
  have hm0 : ∀ n, 0 < m n := fun n => lt_trans Nat.zero_lt_one (hm1 n)
  refine ⟨(isPPT_constStepAdv schnorrGroups).exists_withinIPAStepControl,
    (isPPT_honestP schnorrGroups).exists_withinIPARound1Control, ?_,
    schnorrGroups.ipaStepSound_succWithin_of_control (.const 1) hm0 hm hdlog,
    schnorrGroups.ipaTreeExtractFail_succWithin_of_control hm0 hm hdlog,
    schnorrGroups.negligible_ipaStepSound_of_controlWithin (.const 1) hdlog hneg
      (isPPT_constStepAdv schnorrGroups),
    schnorrGroups.succProbability_ipaRound1Accept_pow_four_of_controlWithin hdlog hneg
      (isPPT_honestP schnorrGroups)⟩
  rcases hvec with ⟨k, s, c, d, hc, hd, h⟩
  exact ⟨k, s, c, d, hc, hd, fun n => h n Bvec Avec (hAvec n)⟩

/-- Zero-generator attack rejection, bounded-order nonzero distinct-generator attack, and
constant-budget refutation on `d23` (`order = 11`, `n = 10`). -/
example :
    Game.succProbability
        (schnorrGroups.ipaStepSoundGame (fun _ => PMF.pure d23) (fun _ => 0)
          schnorrGroups.zeroGensStepAdversary 10) = 0 ∧
      Game.succProbability
        (schnorrGroups.ipaStepSoundGame (fun _ => PMF.pure d23) (fun _ => 0)
          (schnorrGroups.smallOrderStepAdversary 11) 10) = 1 ∧
      ¬ Game.SuccWithin (schnorrGroups.ipaStepSoundGame (fun _ => PMF.pure d23) (fun _ => 0))
        (WithinIPAStepControl schnorrGroups) (fun _ _ => ((1 : ℝ≥0) / 300)) := by
  have hq11 : ∀ d ∈ (PMF.pure d23).support, 11 ≤ schnorrGroups.order d := fun d hd => by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    decide
  have hM : ∀ d ∈ (PMF.pure d23).support, schnorrGroups.order d ≤ 11 := fun d hd => by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    decide
  have hlt : ((1 : ℝ≥0) / 300 : ℝ≥0) < 1 := by norm_num
  exact ⟨schnorrGroups.succProbability_ipaStepSoundGame_zeroGensStepAdversary_eq_zero _ 10,
    schnorrGroups.succProbability_ipaStepSoundGame_smallOrderStepAdversary _ 11 hq11 hM,
    schnorrGroups.not_ipaStepSound_succWithin_const (fun _ => PMF.pure d23) (n := 10) hq11 hM hlt⟩

/-- Fail-closed small-order generator sampling, nonzero/distinct/non-base generator support, and
canonical-scalar rejection in `IsVectorRelation`. -/
example :
    primeFields.vectorSampleGensWord 4 ⟨5, by decide⟩ 4 = pure [] ∧
      (∀ gw ∈ (ProbComp.eval (primeFields.vectorSampleGensWord 4 ⟨7, by decide⟩ 4)).support,
        ∃ gens : Fin 4 → primeFields.Carrier ⟨7, by decide⟩,
          gw = (List.ofFn fun j => primeFields.encode ⟨7, by decide⟩ (gens j)) ∧
            (∀ j, gens j ≠ 0) ∧
            (∀ j, gens j ≠ primeFields.generator ⟨7, by decide⟩) ∧
            Function.Injective gens) ∧
      ¬ primeFields.IsVectorRelation ⟨7, by decide⟩ (fun _ : Fin 1 => (2 : ZMod 7)) ⟨7, [0]⟩ ∧
      ¬ primeFields.IsVectorRelation ⟨7, by decide⟩ (fun _ : Fin 1 => (2 : ZMod 7)) ⟨0, [7]⟩ := by
  refine ⟨primeFields.vectorSampleGensWord_of_lt 4 ⟨5, by decide⟩ (by decide),
    fun gw hgw => primeFields.mem_support_vectorSampleGensWord 4 ⟨7, by decide⟩ 4 (by decide) hgw,
    fun h => ?_, fun h => ?_⟩
  · have hlt : 7 < 7 := h.2.1
    omega
  · have hlt : 7 < 7 := h.2.2.1 7 (List.mem_singleton_self 7)
    omega

/-- Unconditional `q = 7` impossibility witness: `ipaTreeExtractSuccGame` succeeds with
probability `0`. -/
example (P : primeFields.IPARound1Prover) (n : ℕ) :
    Game.succProbability
      (primeFields.ipaTreeExtractSuccGame (fun _ => PMF.pure ⟨7, by decide⟩) P n) = 0 :=
  primeFields.ipaTreeExtractSuccGame_eq_zero_of_order_le_seven _ P n fun d hd => by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    decide

/-! ### Coupled extraction transparency, positive nonzero-target, and `fakeExtract` witnesses -/

private def d257 : primeFields.Desc := ⟨257, by norm_num⟩

private noncomputable def fixedTargetWord (d : primeFields.Desc) : List Bool :=
  primeFields.encode d (1 : ZMod (primeFields.order d))

private theorem fixedTargetWord_ne_zero (d : primeFields.Desc) :
    fixedTargetWord d ≠ primeFields.encode d 0 := by
  have : Fact (primeFields.order d).Prime := ⟨d.property⟩
  intro h
  exact one_ne_zero (primeFields.encode_injective d h)

private noncomputable def invG0 (d : primeFields.Desc) (gw : IPAGensWord) :
    ZMod (primeFields.order d) :=
  letI : Fact (primeFields.order d).Prime := ⟨d.property⟩
  (ofBits (gw.g.getD 0 []) : ZMod (primeFields.order d))⁻¹

private noncomputable def fixedTargetWitness (d : primeFields.Desc) (gw : IPAGensWord) :
    IPAWitness (ZMod (primeFields.order d)) 2 :=
  ⟨![invG0 d gw, 0], ![0, 0]⟩

private noncomputable def fixedTargetP : primeFields.IPARound1Prover where
  commit _ input :=
    let a0 := (invG0 input.1 input.2).val
    return (fixedTargetWord input.1,
      ⟨primeFields.smul (input.1, a0, input.2.g.getD 1 []), primeFields.encode input.1 0⟩, [])
  respond _ input _ x :=
    return ipaFoldWitnessWord (primeFields.order input.1)
      (fixedTargetWitness input.1 input.2).toWord x

private noncomputable def mixedTargetP : primeFields.IPARound1Prover where
  commit n input := do
    let b ← ProbComp.unifFin 1
    if b = 0 then fixedTargetP.commit n input
    else return (primeFields.encode input.1 0,
      ⟨primeFields.encode input.1 0, primeFields.encode input.1 0⟩, [])
  respond := fixedTargetP.respond

private def fakeExtract :
    ℕ → primeFields.Desc × IPAGensWord → ProbComp (Option (List Bool × IPAWitnessWord)) :=
  fun _ input =>
    return if 11 ≤ primeFields.order input.1 then
      some (primeFields.encode input.1 0, ⟨[0, 0], [0, 0]⟩)
    else none

private lemma fixedTargetP_acceptProp (d : primeFields.Desc)
    (gens : IPAGens (ZMod (primeFields.order d)) (primeFields.Carrier d) 2)
    (hg0 : gens.g 0 ≠ 0) (x : (ZMod (primeFields.order d))ˣ) :
    let gw := gens.toWord primeFields d
    primeFields.ipaRound1AcceptProp d gens (fixedTargetWord d)
      ⟨primeFields.smul (d, (invG0 d gw).val, gw.g.getD 1 []), primeFields.encode d 0⟩ x
      (ipaFoldWitnessWord (primeFields.order d) (fixedTargetWitness d gw).toWord x.val.val) := by
  have : Fact (primeFields.order d).Prime := ⟨d.property⟩
  intro gw
  let w := fixedTargetWitness d gw
  have hinv : invG0 d gw = (gens.g 0)⁻¹ := by
    simp [invG0, gw, IPAGens.toWord, primeFields, ofBits_bits]
  have hcom : ipaCommit gens w = 1 := by
    simp only [ipaCommit, dotProduct, Fin.sum_univ_two, w, fixedTargetWitness,
      Matrix.cons_val_zero, Matrix.cons_val_one, hinv, smul_eq_mul, zero_mul, mul_zero, add_zero]
    exact inv_mul_cancel₀ hg0
  have hrnd : (ipaCrossTerms (k := 0) gens w).toWord primeFields d =
      ⟨primeFields.smul (d, (invG0 d gw).val, gw.g.getD 1 []), primeFields.encode d 0⟩ := by
    have hL : (ipaCrossTerms (k := 0) gens w).L = (invG0 d gw) • gens.g 1 := by
      simp [ipaCrossTerms, dotProduct, leftHalf, rightHalf, leftIdx, rightIdx, w,
        fixedTargetWitness]
    have hR : (ipaCrossTerms (k := 0) gens w).R = 0 := by
      simp [ipaCrossTerms, dotProduct, leftHalf, rightHalf, leftIdx, rightIdx, w,
        fixedTargetWitness]
    have hg1 : gw.g.getD 1 [] = primeFields.encode d (gens.g 1) := by
      simp [gw, IPAGens.toWord]
    have hsm : primeFields.smul (d, (invG0 d gw).val, gw.g.getD 1 []) =
        primeFields.encode d ((invG0 d gw) • gens.g 1) := by
      rw [hg1, primeFields.smul_encode, ZMod.natCast_zmod_val]
    exact IPARoundWord.ext (by rw [IPARound.toWord, hL, hsm]) (by simp [IPARound.toWord, hR])
  have hfw : ipaFoldWitnessWord (primeFields.order d) w.toWord x.val.val =
      (ipaFoldWitness (k := 0) w x).toWord := ipaFoldWitnessWord_toWord (k := 0) w x
  have hw1 : wordToWitness (primeFields.order d) 1
      (ipaFoldWitnessWord (primeFields.order d) w.toWord x.val.val) =
      ipaFoldWitness (k := 0) w x := by
    rw [hfw]; ext i <;> fin_cases i <;> simp [wordToWitness, IPAWitness.toWord]
  have hlen :
      (ipaFoldWitnessWord (primeFields.order d) w.toWord x.val.val).a.length = 1 ∧
      (ipaFoldWitnessWord (primeFields.order d) w.toWord x.val.val).b.length = 1 := by
    rw [hfw]; simp [IPAWitness.toWord]
  refine ⟨1, ipaCrossTerms (k := 0) gens w, rfl, hrnd.symm, hlen.1, hlen.2, ?_⟩
  rw [hw1, ← hcom]
  exact ipaCommit_fold (k := 0) gens w x

private lemma prob_sampleGens_g0_ne_zero_ge :
    (1 - 1 / (257 : ℝ) - 5 / (2 : ℝ) ^ 10) ≤
      Game.succProbability ((ProbComp.eval (primeFields.ipaSampleGensWord 10 d257 2)).bind
        fun gw => PMF.pure (open Classical in decide
          (∃ gens : IPAGens (ZMod (primeFields.order d257)) (primeFields.Carrier d257) 2,
            gens.toWord primeFields d257 = gw ∧ gens.g 0 ≠ 0))) := by
  have h1 : Game.succProbability ((ProbComp.eval (primeFields.ipaSampleGensWord 10 d257 2)).bind
      fun gw => PMF.pure (open Classical in decide
        (∃ gens : IPAGens (ZMod (primeFields.order d257)) (primeFields.Carrier d257) 2,
          gens.toWord primeFields d257 = gw ∧ gens.g 0 ≠ 0))) = 1 := by
    apply ENNReal.coe_injective
    rw [Game.coe_succProbability_ennreal, ENNReal.coe_one, PMF.bind_apply]
    have hcongr : ∀ gw,
        (ProbComp.eval (primeFields.ipaSampleGensWord 10 d257 2)) gw *
          (PMF.pure (open Classical in decide
            (∃ gens : IPAGens (ZMod (primeFields.order d257)) (primeFields.Carrier d257) 2,
              gens.toWord primeFields d257 = gw ∧ gens.g 0 ≠ 0))) true =
          (ProbComp.eval (primeFields.ipaSampleGensWord 10 d257 2)) gw := fun gw => by
      by_cases hgw : gw ∈ (ProbComp.eval (primeFields.ipaSampleGensWord 10 d257 2)).support
      · obtain ⟨gens, rfl, hg, _⟩ :=
          primeFields.mem_support_ipaSampleGensWord 10 d257 2 (by decide) hgw
        have ht : (open Classical in decide
            (∃ gens_1 : IPAGens (ZMod (primeFields.order d257)) (primeFields.Carrier d257) 2,
              gens_1.toWord primeFields d257 = gens.toWord primeFields d257 ∧ gens_1.g 0 ≠ 0)) =
            true := by
          classical
          exact decide_eq_true ⟨gens, rfl, (hg 0).1⟩
        rw [ht, PMF.pure_apply_self, mul_one]
      · rw [PMF.mem_support_iff, not_not] at hgw
        rw [hgw, zero_mul]
    simp_rw [hcongr]
    exact PMF.tsum_coe _
  rw [h1, NNReal.coe_one]
  norm_num

private lemma fixedTargetP_accept_ge (Q : primeFields.Desc → IPAGensWord → List Bool → Prop)
    (hQ : ∀ gw, Q d257 gw (fixedTargetWord d257)) :
    (1 - 1 / (257 : ℝ) - 5 / (2 : ℝ) ^ 10) ≤
      Game.succProbability
        (primeFields.ipaRound1AcceptGameOn (fun _ => PMF.pure d257) Q fixedTargetP 10) := by
  classical
  have : Fact (primeFields.order d257).Prime := ⟨d257.property⟩
  refine prob_sampleGens_g0_ne_zero_ge.trans (NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp ?_))
  simp only [Game.coe_succProbability_ennreal, PrimeOrderGroupFamily.ipaRound1AcceptGameOn,
    fixedTargetP, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_pure,
    PMF.pure_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun gw _ => ?_
  by_cases hgw : ∃ gens : IPAGens (ZMod (primeFields.order d257)) (primeFields.Carrier d257) 2,
      gens.toWord primeFields d257 = gw ∧ gens.g 0 ≠ 0
  · obtain ⟨gens, rfl, hg0⟩ := hgw
    let p (x : (ZMod (primeFields.order d257))ˣ) : Bool :=
      decide (Q d257 (gens.toWord primeFields d257) (fixedTargetWord d257) ∧
        ∃ gens_1 : IPAGens (ZMod (primeFields.order d257)) (primeFields.Carrier d257) 2,
          gens_1.toWord primeFields d257 = gens.toWord primeFields d257 ∧
          primeFields.ipaRound1AcceptProp d257 gens_1 (fixedTargetWord d257)
            ⟨primeFields.smul (d257, (invG0 d257 (gens.toWord primeFields d257)).val,
                (gens.toWord primeFields d257).g.getD 1 []),
              primeFields.encode d257 0⟩ x
            (ipaFoldWitnessWord (primeFields.order d257)
              (fixedTargetWitness d257 (gens.toWord primeFields d257)).toWord x.val.val))
    have hp : ∀ x, p x = true := fun x =>
      decide_eq_true ⟨hQ _, gens, rfl, fixedTargetP_acceptProp d257 gens hg0 x⟩
    change _ ≤ ((PMF.uniformOfFintype (ZMod (primeFields.order d257))ˣ).bind
      fun x => PMF.pure (p x)) true
    simp only [hp, PMF.bind_const, PMF.pure_apply_self]
    exact PMF.coe_le_one _ true
  · rw [decide_eq_false hgw, PMF.pure_apply]
    simp

/-- Downstream transparency and commitment-support coupling witness: in a non-`import all` module,
`primeFields.ipaTreeExtract` unfolds directly to reveal `proverToStepAdversary`,
`allFourSquaresDistinct`, and `ipaExtractStepWord`, and every non-`none` output `some (tw, ww)` of
`primeFields.ipaTreeExtract fixedTargetP` carries the fixed nonzero target
`tw = fixedTargetWord d ≠ primeFields.encode d 0`. -/
example (n : ℕ) (d : primeFields.Desc) (gw : IPAGensWord)
    {tw : List Bool} {ww : IPAWitnessWord}
    (hmem : some (tw, ww) ∈
      (ProbComp.eval (primeFields.ipaTreeExtract fixedTargetP n (d, gw))).support) :
    tw = fixedTargetWord d ∧ tw ≠ primeFields.encode d 0 := by
  have h1 : some (tw, ww) ∈ (ProbComp.eval (do
      let tr ← primeFields.proverToStepAdversary fixedTargetP n (d, gw)
      return if allFourSquaresDistinct (primeFields.order d) tr.challenges then
        (primeFields.ipaExtractStepWord d
          (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
          (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
          (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
          (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).witness?.map
          (fun wWord => (tr.target, wWord))
      else none)).support := by
    simpa only [PrimeOrderGroupFamily.ipaTreeExtract] using hmem
  obtain ⟨rw, st, hcom⟩ := primeFields.exists_commit_of_mem_support_ipaTreeExtract fixedTargetP n
    (d, gw) h1
  simp only [fixedTargetP, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hcom
  exact ⟨hcom.1, hcom.1 ▸ fixedTargetWord_ne_zero d⟩

/-- Positive coupled-extraction witness for `fixedTargetP` on `d257` (`n = 10`):
`fixedTargetWord d257 ≠ encode 0`, and `ipaTreeExtract fixedTargetP` extracts a valid opening of
`fixedTargetWord d257` with probability `≥ 4 / 5` in both `ipaExtractSuccGame` (for
`Q := (· = fixedTargetWord d)`) and `ipaTreeExtractSuccGame`. -/
example :
    fixedTargetWord d257 ≠ primeFields.encode d257 0 ∧
      (4 / 5 : ℝ) ≤ Game.succProbability
        (primeFields.ipaExtractSuccGame (fun _ => PMF.pure d257)
          (fun d _ tw => tw = fixedTargetWord d) fixedTargetP
          (primeFields.ipaTreeExtract fixedTargetP) 10) ∧
      (4 / 5 : ℝ) ≤ Game.succProbability
        (primeFields.ipaTreeExtractSuccGame (fun _ => PMF.pure d257) fixedTargetP 10) := by
  have hm : ∀ d ∈ (PMF.pure d257).support, 257 ≤ primeFields.order d := fun d hd => by
    rw [PMF.mem_support_pure_iff] at hd; subst hd; decide
  have hQ : (4 / 5 : ℝ) ≤ Game.succProbability
      (primeFields.ipaExtractSuccGame (fun _ => PMF.pure d257)
        (fun d _ tw => tw = fixedTargetWord d) fixedTargetP
        (primeFields.ipaTreeExtract fixedTargetP) 10) := by
    have hbd := primeFields.pow_four_succProbability_ipaRound1AcceptGameOn_le
      (fun _ => PMF.pure d257) (fun d _ tw => tw = fixedTargetWord d) fixedTargetP 10 257
      (by norm_num) hm
    rw [primeFields.ipaTreeExtractFailGame_eq_zero_of_respond_foldWitness _ fixedTargetP 10
      fun d _ gw _ => ⟨fixedTargetWitness d gw, fun _ _ => rfl⟩] at hbd
    have hpow := pow_le_pow_left₀ (by norm_num)
      (fixedTargetP_accept_ge (fun d _ tw => tw = fixedTargetWord d) fun _ => rfl) 4
    simp only [NNReal.coe_zero, add_zero] at hbd
    norm_num at hpow hbd ⊢
    linarith
  have hT : (4 / 5 : ℝ) ≤ Game.succProbability
      (primeFields.ipaTreeExtractSuccGame (fun _ => PMF.pure d257) fixedTargetP 10) := by
    have hbd := primeFields.pow_four_succProbability_ipaRound1AcceptGame_le
      (fun _ => PMF.pure d257) fixedTargetP 10 257 (by norm_num) hm
    rw [primeFields.ipaTreeExtractFailGame_eq_zero_of_respond_foldWitness _ fixedTargetP 10
        fun d _ gw _ => ⟨fixedTargetWitness d gw, fun _ _ => rfl⟩,
      PrimeOrderGroupFamily.ipaRound1AcceptGame] at hbd
    have hpow := pow_le_pow_left₀ (by norm_num)
      (fixedTargetP_accept_ge (fun _ _ _ => True) fun _ => trivial) 4
    simp only [NNReal.coe_zero, add_zero] at hbd
    norm_num at hpow hbd ⊢
    linarith
  exact ⟨fixedTargetWord_ne_zero d257, hQ, hT⟩

/-- Positive target-predicated extraction witness for `mixedTargetP` on `d257` (`n = 10`): even
when `mixedTargetP.commit` places half its mass on `encode 0`, `ipaTreeExtract mixedTargetP`
extracts a valid opening of `fixedTargetWord d257` with probability `≥ 1 / 200` under
`Q := (· = fixedTargetWord d)`. -/
example :
    (1 / 200 : ℝ) ≤ Game.succProbability
      (primeFields.ipaExtractSuccGame (fun _ => PMF.pure d257)
        (fun d _ tw => tw = fixedTargetWord d) mixedTargetP
        (primeFields.ipaTreeExtract mixedTargetP) 10) := by
  let Q : primeFields.Desc → IPAGensWord → List Bool → Prop := fun d _ tw => tw = fixedTargetWord d
  have haccFixed := fixedTargetP_accept_ge Q fun _ => rfl
  have hhalf : (2 : ENNReal)⁻¹ *
      primeFields.ipaRound1AcceptGameOn (fun _ => PMF.pure d257) Q fixedTargetP 10 true ≤
      primeFields.ipaRound1AcceptGameOn (fun _ => PMF.pure d257) Q mixedTargetP 10 true := by
    simp only [PrimeOrderGroupFamily.ipaRound1AcceptGameOn, mixedTargetP,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_bind, PMF.pure_bind,
      PMF.bind_bind]
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun gw => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hcoin : ProbComp.eval (ProbComp.unifFin 1) = PMF.uniformOfFintype (Fin 2) := by
      simp [ProbComp.eval, ProbComp.unifFin, ProbComp.unifOracle]
    rw [hcoin, PMF.bind_apply (PMF.uniformOfFintype (Fin 2)), tsum_fintype, Fin.sum_univ_two]
    simp only [Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat,
      ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    exact le_self_add
  have haccMixed : (1 / 2 : ℝ) * (1 - 1 / (257 : ℝ) - 5 / (2 : ℝ) ^ 10) ≤
      Game.succProbability
        (primeFields.ipaRound1AcceptGameOn (fun _ => PMF.pure d257) Q mixedTargetP 10) := by
    have htr := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hhalf
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ← Game.coe_succProbability, ← Game.coe_succProbability] at htr
    nlinarith
  have hm : ∀ d ∈ (PMF.pure d257).support, 257 ≤ primeFields.order d := fun d hd => by
    rw [PMF.mem_support_pure_iff] at hd; subst hd; decide
  have hbdM := primeFields.pow_four_succProbability_ipaRound1AcceptGameOn_le
    (fun _ => PMF.pure d257) Q mixedTargetP 10 257 (by norm_num) hm
  rw [primeFields.ipaTreeExtractFailGame_eq_zero_of_respond_foldWitness _ mixedTargetP 10
    fun d _ gw _ => ⟨fixedTargetWitness d gw, fun _ _ => rfl⟩] at hbdM
  have hpowM := pow_le_pow_left₀ (by norm_num) haccMixed 4
  simp only [NNReal.coe_zero, add_zero] at hbdM
  norm_num at hpowM hbdM ⊢
  linarith

/-- Negative `fakeExtract` witnesses on `d257` (`n = 10`): the `P`-ignoring dummy extractor
outputting `(encode 0, ⟨[0, 0], [0, 0]⟩)` succeeds with probability `0` in `ipaExtractSuccGame`
both (1) under `Q := True` against `fixedTargetP` (via the `P.commit`-support coupling check) and
(2) under `Q := (· = fixedTargetWord d)` against `mixedTargetP` even though `encode 0` lies in
`mixedTargetP.commit`'s support. -/
example (gw : IPAGensWord) :
    (primeFields.encode d257 0, ⟨primeFields.encode d257 0, primeFields.encode d257 0⟩, []) ∈
        (ProbComp.eval (mixedTargetP.commit 10 (d257, gw))).support ∧
      Game.succProbability
        (primeFields.ipaExtractSuccGame (fun _ => PMF.pure d257) (fun _ _ _ => True)
          fixedTargetP fakeExtract 10) = 0 ∧
      Game.succProbability
        (primeFields.ipaExtractSuccGame (fun _ => PMF.pure d257)
          (fun d _ tw => tw = fixedTargetWord d) mixedTargetP fakeExtract 10) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [mixedTargetP, ProbComp.eval_bind, PMF.mem_support_bind_iff]
    refine ⟨1, ?_, by simp⟩
    simp [ProbComp.eval, ProbComp.unifFin, ProbComp.unifOracle]
  · refine Game.succProbability_eq_zero_of_support fun b hb => ?_
    simp only [PrimeOrderGroupFamily.ipaExtractSuccGame, fakeExtract,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hb
    rcases hb with ⟨d, rfl, gw', _, res, rfl, rfl⟩
    have h11 : 11 ≤ primeFields.order d257 := by decide
    simp only [h11, ↓reduceIte, decide_eq_false_iff_not]
    rintro ⟨_, _, tw, ww, hres, _, ⟨rw, st, hcom⟩, _⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hres
    simp only [fixedTargetP, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hcom
    exact fixedTargetWord_ne_zero d257 (hcom.1.symm.trans hres.1.symm)
  · refine Game.succProbability_eq_zero_of_support fun b hb => ?_
    simp only [PrimeOrderGroupFamily.ipaExtractSuccGame, fakeExtract,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hb
    rcases hb with ⟨d, rfl, gw', _, res, rfl, rfl⟩
    have h11 : 11 ≤ primeFields.order d257 := by decide
    simp only [h11, ↓reduceIte, decide_eq_false_iff_not]
    rintro ⟨_, _, tw, ww, hres, hQ, _⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hres
    exact fixedTargetWord_ne_zero d257 (hQ.symm.trans hres.1.symm)

end CslibFrontierTests.Crypto.BulletproofIPASecurity

end BulletproofIPASecuritySection

/-! ## BulletproofIPA Concrete Bounds and Tree Extraction -/

section BulletproofIPAConcreteSection

namespace CslibFrontierTests.Crypto.BulletproofIPAConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.TreeSpecialSound
  Cslib.Probability
open Cslib.Crypto.Protocols.BulletproofIPA
open NNReal

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Standard-basis IPA generators in `(Fin m → F) × (Fin m → F) × F`, satisfying
`IsEmpty (DLRelation ...)` and non-surjectivity (`¬ HasIpaWitness ... (0, 0, 1)`). -/
private def stdIpaGens (F : Type) [CommSemiring F] (m : ℕ) :
    IPAGens F ((Fin m → F) × (Fin m → F) × F) m where
  g i := (Pi.single i 1, 0, 0)
  h i := (0, Pi.single i 1, 0)
  u := (0, 0, 1)

private theorem isEmpty_dlRelation_stdIpaGens (F : Type) [Field F] (m : ℕ) :
    IsEmpty (DLRelation (stdIpaGens F m)) := by
  refine ⟨fun rel => ?_⟩
  have hsum := rel.sum_eq_zero
  have ha0 : ∀ i, rel.coeffs.a i = 0 := fun i => by
    have hi := congrFun (congrArg Prod.fst hsum) i
    simpa [ipaBasisCommit, stdIpaGens, Prod.fst_sum, Finset.sum_apply, Pi.single_apply,
      Finset.sum_ite_eq'] using hi
  have hb0 : ∀ i, rel.coeffs.b i = 0 := fun i => by
    have hi := congrFun (congrArg (fun p => Prod.fst (Prod.snd p)) hsum) i
    simpa [ipaBasisCommit, stdIpaGens, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
      Pi.single_apply, Finset.sum_ite_eq'] using hi
  have hz0 : rel.coeffs.z = 0 := by
    have hz := congrArg (fun p => Prod.snd (Prod.snd p)) hsum
    simpa [ipaBasisCommit, stdIpaGens, Prod.snd_sum] using hz
  rcases rel.nontrivial with ⟨i, hi⟩ | ⟨i, hi⟩ | hz'
  · exact hi (ha0 i)
  · exact hi (hb0 i)
  · exact hz' hz0

/-- Non-surjectivity witness for `stdIpaGens`: target `(0, 0, 1)` has no IPA witness whenever
`m` is positive or zero, confirming `ipaNoWitnessSoundnessGame` is satisfiable on `stdIpaGens`. -/
private theorem not_hasIpaWitness_stdIpaGens (F : Type) [Field F] (m : ℕ) :
    ¬ HasIpaWitness (stdIpaGens F m) ((0, 0, 1) : (Fin m → F) × (Fin m → F) × F) := by
  rintro ⟨w, hw⟩
  have ha0 : ∀ i, w.a i = 0 := fun i => by
    have hi := congrFun (congrArg Prod.fst hw) i
    simpa [ipaCommit, stdIpaGens, Prod.fst_sum, Finset.sum_apply, Pi.single_apply,
      Finset.sum_ite_eq'] using hi
  have hdot : dotProduct w.a w.b = 0 := by
    simp [dotProduct, ha0]
  have hz : dotProduct w.a w.b = (1 : F) := by
    have hp := congrArg (fun p => Prod.snd (Prod.snd p)) hw
    simpa [ipaCommit, stdIpaGens, Prod.snd_sum] using hp
  exact one_ne_zero (hz.symm.trans hdot)

/-- Concrete `4`-round information-theoretic IPA soundness in `stdIpaGens F (2 ^ 4)`. -/
private theorem ipa_stdBasis_concrete (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    [∀ n, DecidableEq (F n)]
    (prover : IpaProver F (fun n => (Fin (2 ^ 4) → F n) × (Fin (2 ^ 4) → F n) × F n)
      (fun _ => 4))
    (n : ℕ) :
    Game.succProbability (ipaNoWitnessSoundnessGame F
      (fun n => (Fin (2 ^ 4) → F n) × (Fin (2 ^ 4) → F n) × F n)
      (fun _ => 4) (fun n => stdIpaGens (F n) (2 ^ 4)) prover n) ≤
      (24 : ℝ≥0) / ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) := by
  simpa using succProbability_ipaNoWitnessSoundnessGame_le_of_noRelation F
    (fun n => (Fin (2 ^ 4) → F n) × (Fin (2 ^ 4) → F n) × F n)
    (fun _ => 4) (fun n => stdIpaGens (F n) (2 ^ 4))
    prover n (isEmpty_dlRelation_stdIpaGens (F n) (2 ^ 4))

/-- Asymptotic IPA soundness in `4`-round relation-free growing fields (`hGrow`). -/
private theorem ipa_asymptotic_recovery (F G : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)]
    (gens : ∀ n, IPAGens (F n) (G n) (2 ^ 4))
    (hNo : ∀ n, IsEmpty (DLRelation (gens n)))
    (hGrow : ∀ n, 2 ^ n + 1 ≤ Fintype.card (F n)) :
    Game.Indistinguishable (ipaNoWitnessSoundnessGame F G (fun _ => 4) gens)
      (fun _ _ => PMF.pure false) (fun _ => True) := by
  refine ipaInteractive_indistinguishable_of_noRelation F G (fun _ => 4) gens hNo ?_
  have hgeom : Negligible (fun n => (1 / 2 : ℝ≥0) ^ n) := negligible_geometric (by norm_num)
  have h24 : Negligible (fun n => (24 : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ n)) := by
    simpa only [mul_comm, Nat.cast_ofNat] using
      hgeom.polynomiallyBounded_mul (PolynomiallyBounded.const 24)
  refine negligible_of_le h24 fun n => ?_
  have hden : ((2 ^ n : ℕ) : ℝ≥0) ≤ ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hGrow n))
  have hle : ((6 * 4 : ℕ) : ℝ≥0) / ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) ≤
      (24 : ℝ≥0) / ((2 ^ n : ℕ) : ℝ≥0) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  refine hle.trans_eq ?_
  rw [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat, ← one_div, ← one_div_pow]

/-- Asymptotic IPA soundness in relation-free standard-basis modules `stdIpaGens (F n) (2 ^ 4)`. -/
private theorem ipa_stdBasis_asymptotic (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    [∀ n, DecidableEq (F n)] (hGrow : ∀ n, 2 ^ n + 1 ≤ Fintype.card (F n)) :
    Game.Indistinguishable (ipaNoWitnessSoundnessGame F
      (fun n => (Fin (2 ^ 4) → F n) × (Fin (2 ^ 4) → F n) × F n)
      (fun _ => 4) (fun n => stdIpaGens (F n) (2 ^ 4)))
      (fun _ _ => PMF.pure false) (fun _ => True) :=
  ipa_asymptotic_recovery F (fun n => (Fin (2 ^ 4) → F n) × (Fin (2 ^ 4) → F n) × F n)
    (fun n => stdIpaGens (F n) (2 ^ 4))
    (fun n => isEmpty_dlRelation_stdIpaGens (F n) (2 ^ 4)) hGrow

private def gens11_1 : IPAGens (ZMod 11) (ZMod 11) 2 where
  g := ![1, 2]
  h := ![3, 4]
  u := 1

private def w11_1 : IPAWitness (ZMod 11) 2 where
  a := ![1, 3]
  b := ![2, 4]

private noncomputable def honestProver11_1 :
    IpaProver (fun _ => ZMod 11) (fun _ => ZMod 11) (fun _ => 1) where
  State := fun _ => Option (ZMod 11)ˣ
  init := fun _ => PMF.pure (none, ipaCommit gens11_1 w11_1)
  roundStep := fun _ _ _ => PMF.pure (ipaCrossTerms (k := 0) gens11_1 w11_1, fun x => some x)
  final := fun _ s =>
    let x := s.getD 1
    let wf := ipaFoldWitness (k := 0) w11_1 x
    PMF.pure (wf.a 0, wf.b 0)

/-- Prime-order `ZMod 11` AFK22 tree-extraction test at `k = 1`: `honestProver11_1` accepts with
probability `1` while `DLRelation` is nonempty, giving linear extraction lower bound `2 / 5` via
`ipaTreeExtract_prob_ge_sum` and exact extraction probability `1` via
`ipaTreeExtract_prob_ge_exact`. -/
private theorem ipa_primeOrder_zmod11_one_round_accept_and_extract :
    let P := ipaProverToInteractive (honestProver11_1.roundStep 0) (honestProver11_1.final 0) 1 none
    let inst := (gens11_1, ipaCommit gens11_1 w11_1)
    P.acceptProb (ipaVerifyTree 1 inst.1 inst.2) = 1 ∧
      (2 : ℝ) / 5 ≤ ((ipaTreeExtract (ZMod 11) (ZMod 11) 1 inst P).map (fun r => r.1.isSome)
        true).toReal ∧
      (1 : ℝ) ≤ ((ipaTreeExtract (ZMod 11) (ZMod 11) 1 inst P).map (fun r => r.1.isSome)
        true).toReal := by
  intro P inst
  have hrun : runIpaRounds (honestProver11_1.roundStep 0) (honestProver11_1.final 0) 1 none
      inst.1 inst.2 = PMF.pure true := by
    dsimp only [honestProver11_1, runIpaRounds, inst, Bind.bind, Pure.pure]
    rw [PMF.pure_bind]
    refine (congrArg (PMF.uniformOfFintype (ZMod 11)ˣ).bind (funext fun x => ?_)).trans
      (PMF.bind_const _ (PMF.pure true))
    dsimp only [Option.getD_some]
    rw [PMF.pure_bind]
    refine congrArg PMF.pure (@decide_eq_true _ (Classical.propDecidable _) ?_)
    convert ipaCommit_fold (k := 0) gens11_1 w11_1 x using 2
    ext i <;> fin_cases i <;> rfl
  have hacc : P.acceptProb (ipaVerifyTree 1 inst.1 inst.2) = 1 :=
    (acceptProb_ipaProverToInteractive (honestProver11_1.roundStep 0) (honestProver11_1.final 0) 1
      (none : honestProver11_1.State 0) inst.1 inst.2).trans
      (by rw [hrun, PMF.pure_apply_self, ENNReal.toReal_one])
  have hsum := ipaTreeExtract_prob_ge_sum (ZMod 11) (ZMod 11) 1 inst P
  have hexact := ipaTreeExtract_prob_ge_exact (ZMod 11) (ZMod 11) 1
    (by rw [ZMod.card]; norm_num) inst P
  have hcard : Fintype.card (ZMod 11) = 11 := ZMod.card 11
  rw [hacc, hcard] at hsum
  have hsum' : (2 : ℝ) / 5 ≤
      ((ipaTreeExtract (ZMod 11) (ZMod 11) 1 inst P).map (fun r => r.1.isSome) true).toReal := by
    have hnum : (1 : ℝ) - (6 * (1 : ℕ) : ℝ) / ((11 - 1 : ℕ) : ℝ) = 2 / 5 := by norm_num
    linarith
  have hκ : knowledgeErrorProd (ipaRounds (ZMod 11) (ZMod 11) 1) (List.replicate 1 7) = 3 / 5 := by
    simp only [knowledgeErrorProd, retainProb, ipaRounds, List.replicate_succ, List.replicate_zero,
      ipaRoundSpec, Fintype.card_units, hcard]
    norm_num
  rw [hacc, hκ] at hexact
  have hexact' : (1 : ℝ) ≤
      ((ipaTreeExtract (ZMod 11) (ZMod 11) 1 inst P).map (fun r => r.1.isSome) true).toReal := by
    have hnum : ((1 : ℝ) - 3 / 5) / (1 - 3 / 5) = 1 := by norm_num
    linarith
  exact ⟨hacc, hsum', hexact'⟩

end CslibFrontierTests.Crypto.BulletproofIPAConcrete

end BulletproofIPAConcreteSection

/-! ## ChaumPedersenProtocol -/

section ChaumPedersenProtocolSection

namespace CslibFrontierTests.Crypto.ChaumPedersenProtocol

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
  Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Concrete evaluations -/

/-- The Schnorr group of prime order `11` inside `(ZMod 23)ˣ`, generated by `2`. -/
def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem smul_bits_d23 (a : ℕ) :
    schnorrGroups.encode d23 ((a : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) =
      (2 ^ a % 23).bits := by
  have hg : schnorrGroups.encode d23 (schnorrGroups.generator d23) =
      (d23 : SchnorrGroup.Desc).generatorResidue.bits :=
    SchnorrGroup.encode_generator (d23 : SchnorrGroup.Desc)
  rw [← schnorrGroups.smul_encode, hg]
  simp only [schnorrGroups, SchnorrGroup.smul, Nat.powMod_def, d23]
  rfl

private theorem d23_chaumPedersenVerifyWord_eq (au av aw at1 at2 : ℕ)
    (c z : ZMod (schnorrGroups.order d23)) :
    schnorrGroups.chaumPedersenVerifyWord BulletproofIPASecurity.d23CM
      ((0, d23), delimit (2 ^ au % 23).bits ++ (delimit (2 ^ av % 23).bits ++ (2 ^ aw % 23).bits),
        delimit (2 ^ at1 % 23).bits ++ (2 ^ at2 % 23).bits, c.val.bits, z.val.bits) =
      decide ((schnorrGroups.chaumPedersenFamily (0, d23)).Accepts
        ((au : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23,
         (av : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23,
         (aw : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)
        ((at1 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23,
         (at2 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)
        c z) := by
  have hs : schnorrGroups.chaumPedersenEncoding.statement (0, d23)
      ((au : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23,
       (av : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23,
       (aw : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) =
      delimit (2 ^ au % 23).bits ++ (delimit (2 ^ av % 23).bits ++ (2 ^ aw % 23).bits) := by
    change delimit (schnorrGroups.encode d23 _) ++
        (delimit (schnorrGroups.encode d23 _) ++ schnorrGroups.encode d23 _) = _
    rw [smul_bits_d23 au, smul_bits_d23 av, smul_bits_d23 aw]
  have ht : schnorrGroups.chaumPedersenEncoding.commitment (0, d23)
      ((at1 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23,
       (at2 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) =
      delimit (2 ^ at1 % 23).bits ++ (2 ^ at2 % 23).bits := by
    change delimit (schnorrGroups.encode d23 _) ++ schnorrGroups.encode d23 _ = _
    rw [smul_bits_d23 at1, smul_bits_d23 at2]
  have hc : schnorrGroups.chaumPedersenEncoding.challenge (0, d23) c = c.val.bits := rfl
  have hz : schnorrGroups.chaumPedersenEncoding.response (0, d23) z = z.val.bits := rfl
  rw [← hs, ← ht, ← hc, ← hz,
    schnorrGroups.verifierRealizedBy_chaumPedersenVerifyWord BulletproofIPASecurity.d23CM]
  rfl

/-- Concrete accepting Chaum–Pedersen transcript in `d23`: encoded statement
`(4, 8, 18) = (2^2, 2^3, 2^6)`, commitment `(4, 16) = (2^2, 2^4)`, challenge `1`, response
`5 = 2 + 1 * 3` (`2^5 = 9 = 4 * 8`, `4^5 = 12 = 16 * 18` mod `23`). -/
example : schnorrGroups.chaumPedersenVerifyWord BulletproofIPASecurity.d23CM
    ((0, d23), delimit (Nat.bits 4) ++ (delimit (Nat.bits 8) ++ Nat.bits 18),
      delimit (Nat.bits 4) ++ Nat.bits 16, Nat.bits 1, Nat.bits 5) = true := by
  rw [show Nat.bits 4 = (2 ^ 2 % 23).bits from rfl, show Nat.bits 8 = (2 ^ 3 % 23).bits from rfl,
    show Nat.bits 18 = (2 ^ 6 % 23).bits from rfl, show Nat.bits 16 = (2 ^ 4 % 23).bits from rfl,
    show Nat.bits 1 = ((1 : ZMod (schnorrGroups.order d23)).val).bits from rfl,
    show Nat.bits 5 = ((5 : ZMod (schnorrGroups.order d23)).val).bits from rfl,
    d23_chaumPedersenVerifyWord_eq 2 3 6 2 4 1 5, decide_eq_true_iff,
    PrimeOrderGroupFamily.chaumPedersenFamily, chaumPedersen_accepts_iff]
  simp only [Function.Embedding.refl_apply, one_smul]
  refine ⟨?_, ?_⟩ <;> module

/-- Changing the statement to the non-Diffie–Hellman triple `(4, 8, 2)` rejects the same
conversation words. -/
example : schnorrGroups.chaumPedersenVerifyWord BulletproofIPASecurity.d23CM
    ((0, d23), delimit (Nat.bits 4) ++ (delimit (Nat.bits 8) ++ Nat.bits 2),
      delimit (Nat.bits 4) ++ Nat.bits 16, Nat.bits 1, Nat.bits 5) = false := by
  rw [show Nat.bits 4 = (2 ^ 2 % 23).bits from rfl, show Nat.bits 8 = (2 ^ 3 % 23).bits from rfl,
    show Nat.bits 2 = (2 ^ 1 % 23).bits from rfl, show Nat.bits 16 = (2 ^ 4 % 23).bits from rfl,
    show Nat.bits 1 = ((1 : ZMod (schnorrGroups.order d23)).val).bits from rfl,
    show Nat.bits 5 = ((5 : ZMod (schnorrGroups.order d23)).val).bits from rfl,
    d23_chaumPedersenVerifyWord_eq 2 3 1 2 4 1 5, decide_eq_false_iff_not,
    PrimeOrderGroupFamily.chaumPedersenFamily, chaumPedersen_accepts_iff]
  rintro ⟨-, h2⟩
  simp only [Function.Embedding.refl_apply, one_smul] at h2
  have hzero : (5 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 = 0 := by
    calc
      (5 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 =
          (5 : ZMod (schnorrGroups.order d23)) •
            (((2 : ℕ) : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) -
          (((4 : ℕ) : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 +
            ((1 : ℕ) : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) := by
        module
      _ = 0 := sub_eq_zero.mpr h2
  refine schnorrGroups.generator_ne_zero d23 ((smul_eq_zero.mp hzero).resolve_left ?_)
  change (5 : ZMod 11) ≠ 0
  decide

/-- Changing the response to `6` rejects the valid Diffie–Hellman statement `(4, 8, 18)`. -/
example : schnorrGroups.chaumPedersenVerifyWord BulletproofIPASecurity.d23CM
    ((0, d23), delimit (Nat.bits 4) ++ (delimit (Nat.bits 8) ++ Nat.bits 18),
      delimit (Nat.bits 4) ++ Nat.bits 16, Nat.bits 1, Nat.bits 6) = false := by
  rw [show Nat.bits 4 = (2 ^ 2 % 23).bits from rfl, show Nat.bits 8 = (2 ^ 3 % 23).bits from rfl,
    show Nat.bits 18 = (2 ^ 6 % 23).bits from rfl, show Nat.bits 16 = (2 ^ 4 % 23).bits from rfl,
    show Nat.bits 1 = ((1 : ZMod (schnorrGroups.order d23)).val).bits from rfl,
    show Nat.bits 6 = ((6 : ZMod (schnorrGroups.order d23)).val).bits from rfl,
    d23_chaumPedersenVerifyWord_eq 2 3 6 2 4 1 6, decide_eq_false_iff_not,
    PrimeOrderGroupFamily.chaumPedersenFamily, chaumPedersen_accepts_iff]
  rintro ⟨h1, -⟩
  simp only [Function.Embedding.refl_apply, one_smul] at h1
  have hzero : (1 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 = 0 := by
    calc
      (1 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 =
          (6 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 -
          (((2 : ℕ) : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 +
            ((3 : ℕ) : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) := by
        module
      _ = 0 := sub_eq_zero.mpr h1
  exact schnorrGroups.generator_ne_zero d23 ((smul_eq_zero.mp hzero).resolve_left one_ne_zero)

/-- Malformed-word rejection witness on `d23`: `chaumPedersenVerifyWordUnchecked` accepts the
non-canonical commitment residue `27 ≡ 4 mod 23` and non-canonical scalar `z = 16 ≡ 5 mod 11`,
whereas `chaumPedersenVerifyWord d23CM` rejects non-subgroup elements (`Nat.bits 5`), non-canonical
residues (`Nat.bits 27`), non-canonical scalars (`Nat.bits 16`, `[false]`), non-canonical binary
elements (`[false]`), and malformed delimiter framings (`[true]`). -/
example :
    let yOk := encProd encBits (encProd encBits encBits) (Nat.bits 4, Nat.bits 8, Nat.bits 18)
    let tOk := encProd encBits encBits (Nat.bits 4, Nat.bits 16)
    let cm := BulletproofIPASecurity.d23CM
    schnorrGroups.chaumPedersenVerifyWordUnchecked
        ((0, d23), yOk, encProd encBits encBits (Nat.bits 27, Nat.bits 16),
          Nat.bits 1, Nat.bits 16) = true ∧
      schnorrGroups.chaumPedersenVerifyWord cm
        ((0, d23), encProd encBits (encProd encBits encBits) (Nat.bits 5, Nat.bits 8, Nat.bits 18),
          tOk, Nat.bits 1, Nat.bits 5) = false ∧
      schnorrGroups.chaumPedersenVerifyWord cm
        ((0, d23), yOk, encProd encBits encBits (Nat.bits 27, Nat.bits 16),
          Nat.bits 1, Nat.bits 5) = false ∧
      schnorrGroups.chaumPedersenVerifyWord cm
        ((0, d23), yOk, tOk, Nat.bits 1, Nat.bits 16) = false ∧
      schnorrGroups.chaumPedersenVerifyWord cm
        ((0, d23), yOk, tOk, [false], [false]) = false ∧
      schnorrGroups.chaumPedersenVerifyWord cm
        ((0, d23), encProd encBits (encProd encBits encBits) ([false], Nat.bits 8, Nat.bits 18),
          tOk, Nat.bits 1, Nat.bits 5) = false ∧
      schnorrGroups.chaumPedersenVerifyWord cm
        ((0, d23), yOk, [true], Nat.bits 1, Nat.bits 5) = false := by
  have h5 : BulletproofIPASecurity.d23CM.isElem d23 (Nat.bits 5) = false := by
    simp only [BulletproofIPASecurity.d23CM,
      DecodablePrimeOrderGroupFamily.toCanonicalElemMembership, schnorrDecodableGroups_isElem]
    decide
  have h27 : BulletproofIPASecurity.d23CM.isElem d23 (Nat.bits 27) = false := by
    simp only [BulletproofIPASecurity.d23CM,
      DecodablePrimeOrderGroupFamily.toCanonicalElemMembership, schnorrDecodableGroups_isElem]
    decide
  have h0 : BulletproofIPASecurity.d23CM.isElem d23 [false] = false := by
    simp only [BulletproofIPASecurity.d23CM,
      DecodablePrimeOrderGroupFamily.toCanonicalElemMembership, schnorrDecodableGroups_isElem]
    decide
  have hgen : schnorrGroups.encode d23 (schnorrGroups.generator d23) = Nat.bits 2 :=
    SchnorrGroup.encode_generator (d23 : SchnorrGroup.Desc)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [PrimeOrderGroupFamily.chaumPedersenVerifyWordUnchecked, hgen, undelimit_encProd,
      dropDelimited_encProd, encBits_apply]
    decide
  · simp [PrimeOrderGroupFamily.chaumPedersenVerifyWord, h5]
  · simp [PrimeOrderGroupFamily.chaumPedersenVerifyWord, h27]
  · simp [PrimeOrderGroupFamily.chaumPedersenVerifyWord, show schnorrGroups.order d23 = 11 from rfl,
      show ofBits (Nat.bits 16) = 16 from rfl]
  · simp [PrimeOrderGroupFamily.chaumPedersenVerifyWord, ofBits]
  · simp [PrimeOrderGroupFamily.chaumPedersenVerifyWord, h0]
  · simp [PrimeOrderGroupFamily.chaumPedersenVerifyWord, encProd_apply, undelimit, dropDelimited,
      delimit]

/-- Witness-free forgery against `chaumPedersenVerifyWordUnchecked` versus rejection by
`chaumPedersenVerifyWord`: on `forgedGroupFamily F`, setting `t = encProd ([true], [true])` and
`z = []` makes `chaumPedersenVerifyWordUnchecked` accept every canonically encoded statement
(including non-Diffie–Hellman triples) and every challenge `c`, whereas `chaumPedersenVerifyWord`
with `forgedCanonicalElemMembership cm` rejects unconditionally. -/
example (F : PrimeOrderGroupFamily) (cm : CanonicalElemMembership F) (n : ℕ) (d : F.Desc)
    (u v w : F.Carrier d) (c : List Bool) :
    let F' := BulletproofIPASecurity.forgedGroupFamily F
    let y := F'.chaumPedersenEncoding.statement (n, d) (u, v, w)
    let t := encProd encBits encBits ([true], [true])
    F'.chaumPedersenVerifyWordUnchecked ((n, d), y, t, c, []) = true ∧
      F'.chaumPedersenVerifyWord (BulletproofIPASecurity.forgedCanonicalElemMembership cm)
        ((n, d), y, t, c, []) = false := by
  let F' := BulletproofIPASecurity.forgedGroupFamily F
  refine ⟨?_, ?_⟩
  · dsimp only [PrimeOrderGroupFamily.chaumPedersenVerifyWordUnchecked]
    rw [show undelimit (encProd encBits encBits ([true], [true])) = [true] from
        undelimit_encProd_encBits _ _ _,
      show dropDelimited (encProd encBits encBits ([true], [true])) = [true] from
        dropDelimited_encProd_encBits _ _ _,
      show undelimit (F'.chaumPedersenEncoding.statement (n, d) (u, v, w)) = F'.encode d u from
        undelimit_encProd _ _ _ _,
      show ofBits [] = 0 from rfl]
    simp [F', BulletproofIPASecurity.forgedGroupFamily, F.smul_encode]
  · simp [PrimeOrderGroupFamily.chaumPedersenVerifyWord,
      BulletproofIPASecurity.forgedCanonicalElemMembership]

/-- Raw-word soundness witness: `chaumPedersenVerifyWord_eq_true_iff` rejects any transcript whose
statement is not in the canonical range of `chaumPedersenEncoding`. -/
example (F : PrimeOrderGroupFamily) (cm : CanonicalElemMembership F) (n : ℕ) (d : F.Desc)
    (t c z : List Bool) :
    (BulletproofIPASecurity.forgedGroupFamily F).chaumPedersenVerifyWord
      (BulletproofIPASecurity.forgedCanonicalElemMembership cm)
      ((n, d), encProd encBits (encProd encBits encBits) ([true], [true], [true]), t, c, z) =
      false := by
  let F' := BulletproofIPASecurity.forgedGroupFamily F
  let cm' := BulletproofIPASecurity.forgedCanonicalElemMembership cm
  let d' : F'.Desc := d
  change F'.chaumPedersenVerifyWord cm'
    ((n, d'), encProd encBits (encProd encBits encBits) ([true], [true], [true]), t, c, z) = false
  rw [Bool.eq_false_iff, ne_eq, F'.chaumPedersenVerifyWord_eq_true_iff cm']
  rintro ⟨u, v, w, -, -, -, -, hy, -⟩
  have h1 := congrArg undelimit hy
  simp only [PrimeOrderGroupFamily.chaumPedersenEncoding, undelimit_encProd, encBits_apply,
    PrimeOrderGroupFamily.encodeEmbedding, F', BulletproofIPASecurity.forgedGroupFamily] at h1
  cases h1

/-- Concrete `chaumPedersenExtract` in `d23`: `(1 - 2)⁻¹ * (5 - 8) = (-1)⁻¹ * (-3) = 3` in
`ZMod 11`. -/
example :
    let g := schnorrGroups.generator d23
    schnorrGroups.chaumPedersenExtract (0, d23) (g, g, g) (g, g) 1 5 2 8 = 3 := by
  decide

/-- A concrete non-Diffie–Hellman triple in `d23` has no witness, yet `chaumPedersenSimulator`
accepts on it with probability `1`. -/
example (c : ZMod (schnorrGroups.order d23)) :
    let g := schnorrGroups.generator d23
    let y := ((2 : ZMod (schnorrGroups.order d23)) • g,
      (3 : ZMod (schnorrGroups.order d23)) • g, (1 : ZMod (schnorrGroups.order d23)) • g)
    (¬ ∃ β : ZMod (schnorrGroups.order d23), β • g = y.2.1 ∧ β • y.1 = y.2.2) ∧
      (ProbComp.eval (schnorrGroups.chaumPedersenSimulator (0, d23) y c)).toOuterMeasure
        {tz | (schnorrGroups.chaumPedersenFamily (0, d23)).Accepts y tz.1 c tz.2} = 1 := by
  refine ⟨?_, schnorrGroups.accepts_chaumPedersenSimulator (0, d23) _ c⟩
  rintro ⟨β, h1, h2⟩
  have hβ3 : β - 3 = 0 := (smul_eq_zero.mp (by
    rw [sub_smul, sub_eq_zero]
    exact h1)).resolve_right (schnorrGroups.generator_ne_zero d23)
  have h5g : (5 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 = 0 := by
    calc
      (5 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 =
          β • ((2 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) -
          (1 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 -
          (2 : ZMod (schnorrGroups.order d23)) •
            ((β - 3) • schnorrGroups.generator d23) := by
        module
      _ = 0 := by rw [h2, sub_self, zero_sub, hβ3, zero_smul, smul_zero, neg_zero]
  refine schnorrGroups.generator_ne_zero d23 ((smul_eq_zero.mp h5g).resolve_left ?_)
  change (5 : ZMod 11) ≠ 0
  decide

/-- External-module transparency witness for exposed `chaumPedersenCommitWord`,
`chaumPedersenSimulator`, and `chaumPedersenSimulateWord`. -/
example (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (u v w : F.Carrier d) (c : ZMod (F.order d)) (y cb : List Bool) :
    F.chaumPedersenCommitWord ((n, d), y) = (do
        let s ← F.sampleExp n d
        return (encProd encBits encBits
            (F.smul (d, s, F.encode d (F.generator d)),
              F.smul (d, s, undelimit y)),
          (s % F.order d).bits)) ∧
      F.chaumPedersenSimulator (n, d) (u, v, w) c =
        ((fun z => ((z • F.generator d - c • v, z • u - c • w), z)) <$>
          ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d)) ∧
      F.chaumPedersenSimulateWord ((n, d), y, cb) = (do
        let s ← F.sampleExp n d
        return (encProd encBits encBits
            (F.add (d, F.smul (d, s, F.encode d (F.generator d)),
              F.smul (d, F.order d - ofBits cb % F.order d, undelimit (dropDelimited y))),
            F.add (d, F.smul (d, s, undelimit y),
              F.smul (d, F.order d - ofBits cb % F.order d, dropDelimited (dropDelimited y)))),
          (s % F.order d).bits)) :=
  ⟨rfl, rfl, rfl⟩

end CslibFrontierTests.Crypto.ChaumPedersenProtocol

end ChaumPedersenProtocolSection

/-! ## BulletproofIPA Multi-Round Soundness and Extraction -/

section MultiRoundSoundSection

namespace CslibFrontierTests.Crypto.MultiRoundSound

open Cslib Cslib.Probability Cslib.Probability.ControlTime Cslib.Crypto
open Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.Protocols.BulletproofIPA
open CslibFrontierTests.Crypto.PrimeFieldGroups Turing.MultiTapeTM
open scoped NNReal

private example :
    allFourSquaresDistinct 11 [1, 2, 3, 10] = false ∧
      allFourSquaresDistinct 11 [1, 2, 3, 4] = true ∧
      allFourSquaresDistinct 11 [1, 2, 3, 5] = true ∧
      allFourSquaresDistinct 7 [1, 2, 3, 4] = false ∧
      geomFour 2 = 5 ∧
      ipaDecompWordToVectorRel ⟨[1], [2], 3⟩ = ⟨0, [1, 2, 3]⟩ := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl⟩

private example (k₀ n : ℕ) (hk₀ : 1 ≤ k₀) (P : primeFields.IPAKProver) :
    Game.succProbability
      (primeFields.ipaKExtractSuccGame (fun _ => PMF.pure ⟨7, by decide⟩) k₀ P n) = 0 :=
  primeFields.ipaKExtractSuccGame_eq_zero_of_order_le_seven _ hk₀ P n fun d hd => by
    rw [PMF.mem_support_pure_iff] at hd
    subst hd
    decide

private def d7 : primeFields.Desc := ⟨7, by decide⟩

local instance : Fact (Nat.Prime (primeFields.order d7)) := ⟨d7.property⟩

private example :
    let setup : ℕ → PMF primeFields.Desc := fun _ => PMF.pure ⟨19, by decide⟩
    let gens : IPAGens (ZMod (primeFields.order d7)) (primeFields.Carrier d7) (2 ^ 0) :=
      ⟨fun _ => 1, fun _ => 1, 1⟩
    let w : IPAWitness (ZMod (primeFields.order d7)) (2 ^ 0) := ⟨fun _ => 1, fun _ => 1⟩
    let t : IPATree (ZMod (primeFields.order d7)) (primeFields.Carrier d7) 0 :=
      IPATree.leaf (w.a 0) (w.b 0)
    let Ptarget := ipaCommit gens w
    primeFields.ipaTreeAcceptProp d7 0 (gens.toWord primeFields d7)
        ⟨primeFields.encode d7 Ptarget, t.toWord primeFields d7⟩ ∧
      Game.succProbability
          (primeFields.ipaKAcceptGame setup 1 (primeFields.honestIPAKProver 1) 5) = 1 ∧
        (5 : ℝ) / 24 ≤
          (Game.succProbability
            (primeFields.ipaKExtractSuccGame setup 1 (primeFields.honestIPAKProver 1) 5) : ℝ) +
          (Game.succProbability
            (primeFields.ipaKExtractFailGame setup 1 (primeFields.honestIPAKProver 1) 5) : ℝ) := by
  intro setup gens w t Ptarget
  obtain ⟨hacc, hbound⟩ := primeFields.honestIPAKProver_completeness setup 1 5 fun d hd => by
    rw [PMF.mem_support_pure_iff] at hd
    subst hd
    decide
  have h19 := hbound (m := 19) (by decide) fun d hd => by
    rw [PMF.mem_support_pure_iff] at hd
    subst hd
    decide
  have hnum : (5 : ℝ) / 24 ≤ 1 - (geomFour 1 : ℝ) * (12 / ((19 : ℝ) - 1) + 4 / (2 : ℝ) ^ 5) := by
    norm_num [geomFour]
  exact ⟨⟨gens, Ptarget, t, rfl, rfl, rfl, rfl⟩, hacc, hnum.trans h19⟩

end CslibFrontierTests.Crypto.MultiRoundSound

end MultiRoundSoundSection
