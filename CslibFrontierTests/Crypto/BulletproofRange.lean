/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.BulletproofRange
import CslibFrontier.Crypto.Computational.BulletproofRange.Concrete
import CslibFrontierTests.Crypto.PrimeFieldGroups
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete and boundary tests for Bulletproofs range proofs

Checks over `ZMod 257` with `n = 2 ^ 2 = 4` bits and the value `v = 11`:
1. the binary digits of `11` and the boundary value `16 = 2 ^ 4`, which has no bit decomposition;
2. tampering with `t̂` breaks verification of an honest proof;
3. non-vacuity of the extractors' hypotheses: honest `4 ^ k`-leaf inner-product trees and an
   honest range-proof transcript tree are accepted.
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.BulletproofRange

open Cslib.Crypto.Protocols.BulletproofIPA Cslib.Crypto.Protocols.BulletproofRange

local instance : Fact (Nat.Prime 257) := ⟨by norm_num⟩

/-- A unit of `ZMod 257` from a literal and its inverse. -/
def u257 (n invN : ℕ) (h : (n : ZMod 257) * (invN : ZMod 257) = 1 := by decide) :
    (ZMod 257)ˣ :=
  ⟨n, invN, h, by rw [mul_comm, h]⟩

/-! ### Range encoding -/

theorem bits_eleven : (bits 4 11 : Fin 4 → ZMod 257) = ![1, 1, 0, 1] := by decide

/-- `16 = 2 ^ 4` is out of range for `4` bits, so it has no bit decomposition. -/
theorem not_isBitDecomp_sixteen :
    ¬ ∃ aL aR : Fin 4 → ZMod 257, IsBitDecomp (16 : ZMod 257) aL aR := by
  rw [← val_lt_two_pow_iff_isBitDecomp]
  decide

/-! ### Protocol tamper boundary -/

/-- Concrete parameters in the `ZMod 257`-module `ZMod 257`. -/
def pp : Params (ZMod 257) 2 := ⟨1, 3, ![7, 11, 13, 17], ![19, 23, 29, 31], 5⟩

/-- Concrete challenges. -/
def ch : Challenges (ZMod 257) 2 :=
  ⟨u257 2 129, 5, u257 7 147, u257 11 187, ![u257 3 86, u257 4 193]⟩

/-- Concrete prover coins. -/
def coins : Coins (ZMod 257) 2 := ⟨1, 2, ![1, 0, 1, 0], ![0, 1, 0, 1], 3, 4⟩

/-- Changing the claimed `t̂` breaks the polynomial-commitment check. -/
theorem not_verifies_tampered :
    ¬ Verifies pp ((11 : ZMod 257) • pp.g + 42 • pp.h) ch
      { prove pp 11 42 coins ch with tHat := (prove pp 11 42 coins ch).tHat + 1 } := by
  intro h
  have h₀ := (verifies_prove pp (v := 11) (by norm_num) 42 coins ch).1
  have h₁ := h.1
  simp only [Params.PolyCheck] at h₀ h₁
  have h₂ := h₁.trans h₀.symm
  simp [pp] at h₂

/-! ### Non-vacuity of the extractors' hypotheses -/

/-- Four nonzero challenges `1, 2, 3, 4` with pairwise distinct squares. -/
def x4 : Fin 4 → (ZMod 257)ˣ := ![u257 1 1, u257 2 129, u257 3 86, u257 4 193]

theorem x4_sq : Pairwise fun i j => (x4 i).val ^ 2 ≠ (x4 j).val ^ 2 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- The honest `4 ^ k`-leaf inner-product tree answering the challenges `x4` at every node. -/
def honestIPATree : (k : ℕ) → IPAGens (ZMod 257) (ZMod 257) (2 ^ k) →
    IPAWitness (ZMod 257) (2 ^ k) → IPATree (ZMod 257) (ZMod 257) k
  | 0, _, w => .leaf (w.a 0) (w.b 0)
  | k + 1, gens, w => .node (ipaCrossTerms gens w) x4 x4_sq fun i =>
    honestIPATree k (ipaFoldGenerators gens (x4 i)) (ipaFoldWitness w (x4 i))

theorem honestIPATree_accepts : (k : ℕ) → (gens : IPAGens (ZMod 257) (ZMod 257) (2 ^ k)) →
    (w : IPAWitness (ZMod 257) (2 ^ k)) → (honestIPATree k gens w).Accepts gens (ipaCommit gens w)
  | 0, gens, w => by
    simp only [honestIPATree, IPATree.Accepts]
    congr 1
    ext i <;> fin_cases i <;> rfl
  | k + 1, gens, w => fun i => by
    rw [← ipaCommit_fold]
    exact honestIPATree_accepts k _ _

/-- Three distinct nonzero challenges `1, 2, 3`. -/
def z3 : Fin 3 → (ZMod 257)ˣ := ![u257 1 1, u257 2 129, u257 3 86]

/-- The challenges answered at leaf `(j, m, s)` of `honestTree`. -/
def leafCh (j : Fin 4) (m s : Fin 3) : Challenges (ZMod 257) 2 := ⟨x4 j, z3 m, z3 s, 1, ch.xs⟩

/-- The honest range-proof transcript tree for `v = 11`, `γ = 42` with the prover coins `coins`:
`y ∈ {1, 2, 3, 4}`, `z, x ∈ {1, 2, 3}`, and vector parts `(l(x), r(x))` in the clear. -/
def honestTree : Tree (ZMod 257) (ZMod 257) 2 (IPAWitness (ZMod 257) 4) where
  A := (prove pp 11 42 coins ch).A
  S := (prove pp 11 42 coins ch).S
  y := x4
  y_injective := by decide
  z _ := z3
  z_injective _ := by decide
  T₁ j m := (prove pp 11 42 coins (leafCh j m 0)).T₁
  T₂ j m := (prove pp 11 42 coins (leafCh j m 0)).T₂
  x _ _ s := (z3 s : ZMod 257)
  x_injective _ _ := by decide
  leaf j m s :=
    ⟨(prove pp 11 42 coins (leafCh j m s)).τx, (prove pp 11 42 coins (leafCh j m s)).μ,
      (prove pp 11 42 coins (leafCh j m s)).tHat,
      ⟨lVec (bits 4 11) coins.sL (z3 m) (z3 s), rVec (bits 4 11 - 1) coins.sR (x4 j) (z3 m) (z3 s)⟩⟩

theorem honestTree_accepts :
    honestTree.Accepts pp (((11 : ℕ) : ZMod 257) • pp.g + 42 • pp.h) pp.OpensVec := by
  intro j m s
  refine ⟨(verifies_prove pp (v := 11) (by norm_num) 42 coins (leafCh j m s)).1, rfl, ?_⟩
  exact (pVec_eq_of_openings pp _ _ _ _ _ _ _ _ _).symm

/-! ### Concrete computational security tests -/

section ConcreteSecurity

open Cslib Cslib.Crypto Cslib.Probability.ControlTime
  CslibFrontierTests.Crypto.PrimeFieldGroups NNReal

private example (bit : Bool) (n : ℕ) :
    let d7 : PrimeDesc := ⟨7, by norm_num⟩
    let setup : ℕ → PMF PrimeDesc := fun _ => PMF.pure d7
    Game.succProbability (primeFields.rangeTreeAcceptGame setup (fun _ => 0)
        (primeFields.honestRangeTreeAdversary bit) n) = 1 ∧
      Game.succProbability (primeFields.rangeTreeSoundGame setup (fun _ => 0)
        (primeFields.honestRangeTreeAdversary bit) n) = 0 ∧
      Game.succProbability (primeFields.rangeTreeExtractSuccGame setup (fun _ => 0)
        (primeFields.honestRangeTreeAdversary bit) n) = 1 :=
  primeFields.honestRangeTree_completeness (fun _ => PMF.pure ⟨7, by norm_num⟩) bit n
    fun d hd => by
      have hd' : d = ⟨7, by norm_num⟩ := by simpa using hd
      subst hd'
      decide

private example :
    Game.succProbability (primeFields.rangeTreeSoundGame (fun _ => PMF.pure ⟨7, by norm_num⟩)
        (fun _ => 0) primeFields.rangeZeroHCollisionAdversary 4) = 0 ∧
      Game.succProbability (primeFields.rangeTreeSoundGame (fun _ => PMF.pure ⟨7, by norm_num⟩)
        (fun _ => 0) (primeFields.rangeSmallOrderCollisionAdversary 7) 4) = 1 ∧
      ¬ Game.SuccWithin (primeFields.rangeTreeSoundGame (fun _ => PMF.pure ⟨7, by norm_num⟩)
        (fun _ => 0)) primeFields.WithinRangeTreeControl (fun _ _ => 0) := by
  have h6 : ∀ d ∈ (PMF.pure (⟨7, by norm_num⟩ : PrimeDesc)).support,
      6 ≤ primeFields.order d := fun d hd => by
    have hd' : d = ⟨7, by norm_num⟩ := by simpa using hd
    subst hd'
    decide
  have h7 : ∀ d ∈ (PMF.pure (⟨7, by norm_num⟩ : PrimeDesc)).support,
      primeFields.order d ≤ 7 := fun d hd => by
    have hd' : d = ⟨7, by norm_num⟩ := by simpa using hd
    subst hd'
    decide
  have hzero := primeFields.succProbability_rangeTreeSoundGame_zeroHCollision_eq_zero
    (fun _ => PMF.pure ⟨7, by norm_num⟩) 4
  have hone := primeFields.succProbability_rangeTreeSoundGame_smallOrderCollision
    (fun _ => PMF.pure ⟨7, by norm_num⟩) 7 (n := 4) h6 h7
  refine ⟨hzero, hone, fun hs => ?_⟩
  obtain ⟨B, _, hw⟩ :=
    exists_withinControlProfile_of_isPPTOn (primeFields.isPPT_rangeSmallOrderCollisionAdversary 7)
  have hwin := hs 4 B (primeFields.rangeSmallOrderCollisionAdversary 7) (hw 4)
  rw [hone] at hwin
  exact not_le.mpr zero_lt_one hwin

end ConcreteSecurity

end CslibFrontierTests.Crypto.BulletproofRange
