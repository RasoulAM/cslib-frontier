/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedLamport.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedLamport.Reduction
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Bind

/-!
# Unsalted Separation Witness and Boundary Non-Vacuity Examples for Salted Lamport

Without a public salt (`Salt = Unit`), a zero-RO-query preprocessing adversary storing a single
preimage lookup table `R -> R` (for `K = R`) for coordinate `(0, true)` breaks Lamport `EUF-1-CMA`
with exact probability `1` (making 1 signing query on the all-`false` message and forging the
message that flips bit `0` to `true`) whenever `1 <= L` and `|R -> R| <= 2 ^ S`.

Combining this attack with `airom_saltedLamport_le_two` yields a concrete salted-vs-unsalted
separation (`= 1` unsalted, `>= 1 / 2`, vs `< 1 / 4` salted at `L = 1`, `K = R = BitString 5`,
`Salt = BitString 10`, `S = 160`, `T = 0`), followed by closed non-vacuity and boundary witnesses
including `T = 1` strictly below `1`, `P = 0`, `S = 0`, and `L = 0`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedLamport.unsaltedLamportAdversary`: zero-RO-query, 1-signing-query
  preprocessing forger against unsalted (`Salt = Unit`) Lamport signatures.

## Main results

* `Cslib.Crypto.AIROM.SaltedLamport.isQueryBounded_unsaltedLamportAdversary`: the unsalted forger
  makes zero online random-oracle queries.
* `Cslib.Crypto.AIROM.SaltedLamport.succProbability_unsaltedLamport_eq_one`: exact probability-`1`
  forgery without salt whenever `1 <= L` and `|R -> R| <= 2 ^ S`.
* `Cslib.Crypto.AIROM.SaltedLamport.salted_vs_unsalted_lamport_separation`: concrete separation
  witness (`>= 1 / 2` unsalted vs `< 1 / 4` salted).
-/

namespace Cslib.Crypto.AIROM.SaltedLamport

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Unsalted Preprocessing Break -/

private noncomputable def unsaltedPreimgTable {R : Type} [Nonempty R] {L : ℕ} (hL : 0 < L)
    (H : LamportOracleDom Unit L R → R) : R → R :=
  open scoped Classical in
  fun y =>
    if h : ∃ x : R, H ((), (⟨0, hL⟩, true), x) = y then Classical.choose h
    else Classical.arbitrary R

private def msgZero (L : ℕ) : BitString L := fun _ => false

private def msgFlipZero {L : ℕ} : BitString L := fun i => decide (i.val = 0)

/-- Zero-RO-query, 1-signing-query preprocessing adversary against unsalted (`Salt = Unit`)
Lamport signatures (for `K = R` and `0 < L`): stores a preimage lookup table for
`x |-> H ((), (0, true), x)`, requests a signature on `msgZero`, and replaces coordinate `0` of the
signature with the preimage of `pk (0, true)` to forge `msgFlipZero`. -/
public noncomputable def unsaltedLamportAdversary {R : Type}
    [Fintype R] [Nonempty R] [DecidableEq R] {L S : ℕ} (hL : 0 < L)
    (hS : Fintype.card (R → R) ≤ 2 ^ S) :
    AIROMAdversary (LamportOracleDom Unit L R) R S
      (SaltedLamportChallenge Unit L R R Unit) (SaltedLamportQuery L R Unit) where
  preprocess H := tableEmb hS (unsaltedPreimgTable hL H)
  online σ c :=
    match c.reply with
    | none => pure (.sign (msgZero L) ())
    | some (_, sig0) =>
      let x0 := Function.invFun (tableEmb hS) σ (c.pk (⟨0, hL⟩, true))
      pure (.forge msgFlipZero fun i => if i.val = 0 then x0 else sig0 i)

/-- `unsaltedLamportAdversary` makes zero online random-oracle queries per stage. -/
@[simp] public theorem isQueryBounded_unsaltedLamportAdversary {R : Type}
    [Fintype R] [Nonempty R] [DecidableEq R] {L S : ℕ} (hL : 0 < L)
    (hS : Fintype.card (R → R) ≤ 2 ^ S) :
    (unsaltedLamportAdversary hL hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedLamportAdversary]
    cases c.reply
    · exact .pure _ 0
    · exact .pure _ 0

/-- **Unsalted Lamport Preprocessing Break.** Without salt (`Salt = Unit`), whenever `0 < L` and
`|R -> R| <= 2 ^ S`, the zero-RO-query `unsaltedLamportAdversary` wins `EUF-1-CMA` with exact
probability `1`. -/
public theorem succProbability_unsaltedLamport_eq_one {R : Type}
    [Fintype R] [Nonempty R] [DecidableEq R] {L S : ℕ} (hL : 0 < L)
    (hS : Fintype.card (R → R) ≤ 2 ^ S) :
    Game.succProbability (saltedLamportGame (unsaltedLamportAdversary hL hS)) = 1 := by
  have hne : (msgFlipZero (L := L)) ≠ msgZero L := fun h => by
    have := congrFun h ⟨0, hL⟩
    simp [msgFlipZero, msgZero] at this
  have hgame : saltedLamportGame (unsaltedLamportAdversary hL hS) = PMF.pure true := by
    unfold saltedLamportGame airomGame saltedLamportExp
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun u _ => ?_).trans
      (PMF.bind_const _ _)
    cases u
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk _ => ?_).trans
      (PMF.bind_const _ _)
    rw [run_saltedLamportBody]
    dsimp only [unsaltedLamportAdversary]
    rw [Function.leftInverse_invFun (tableEmb hS).injective]
    have hpre : H ((), (⟨0, hL⟩, true), unsaltedPreimgTable hL H
        (lamportPk () H sk (⟨0, hL⟩, true))) = lamportPk () H sk (⟨0, hL⟩, true) := by
      have hex : ∃ x : R, H ((), (⟨0, hL⟩, true), x) = lamportPk () H sk (⟨0, hL⟩, true) :=
        ⟨sk (⟨0, hL⟩, true), rfl⟩
      unfold unsaltedPreimgTable
      rw [dite_eq_left hex]
      exact Classical.choose_spec hex
    have hver : lamportVerify (lamportPk () H sk) () H msgFlipZero
        (fun i => if i.val = 0 then
            unsaltedPreimgTable hL H (lamportPk () H sk (⟨0, hL⟩, true))
          else lamportSign sk (msgZero L) i) = true := by
      rw [lamportVerify, decide_eq_true_eq]
      intro i
      by_cases hi : i.val = 0
      · have hieq : i = ⟨0, hL⟩ := Fin.ext hi
        subst hieq
        simpa [msgFlipZero] using hpre
      · simp [msgFlipZero, msgZero, lamportSign, lamportPk, hi]
    simp [run_pure, pure_bind, hne, hver]
  rw [hgame]
  simp [Game.succProbability]

/-! ### Salted-vs-Unsalted Separation Witness -/

/-- **Salted vs. Unsalted Lamport Separation Witness.** At `L = 1`, `K = R = BitString 5`,
`S = 160`, and `T = 0` online random-oracle queries per stage: unsalted (`Salt = Unit`) Lamport is
forged with exact probability `1` (`>= 1 / 2`) by `unsaltedLamportAdversary`, whereas every
`(160, 0)`-`AI-ROM` adversary against salted Lamport with `Salt = BitString 10` forges with
probability strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_lamport_separation :
    (∃ (hS : Fintype.card (BitString 5 → BitString 5) ≤ 2 ^ 160),
      (unsaltedLamportAdversary (L := 1) Nat.one_pos hS).IsQueryBounded 0 ∧
      Game.succProbability
        (saltedLamportGame (unsaltedLamportAdversary (L := 1) Nat.one_pos hS)) = 1 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability
        (saltedLamportGame (unsaltedLamportAdversary (L := 1) Nat.one_pos hS)) : ℝ)) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (LamportOracleDom (BitString 10) 1 (BitString 5)) (BitString 5) 160
        (SaltedLamportChallenge (BitString 10) 1 (BitString 5) (BitString 5) State)
        (SaltedLamportQuery 1 (BitString 5) State)),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedLamportGame A) : ℝ) < 1 / 4) := by
  constructor
  · have hS : Fintype.card (BitString 5 → BitString 5) ≤ 2 ^ 160 := by
      rw [Fintype.card_fun, show Fintype.card (BitString 5) = 2 ^ 5 by simp [BitString], ← pow_mul]
      norm_num
    have h1 := succProbability_unsaltedLamport_eq_one (L := 1) Nat.one_pos hS
    exact ⟨hS, isQueryBounded_unsaltedLamportAdversary Nat.one_pos hS, h1, by
      rw [h1]
      norm_num⟩
  · intro State A hA
    have h := airom_saltedLamport_le_two (P := 498) (slack := 6) A hA (by norm_num) (by norm_num)
    have hSalt : Fintype.card (BitString 10) = 2 ^ 10 := by simp [BitString]
    have hKR : Fintype.card (BitString 5) = 2 ^ 5 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(6 : ℝ)) = 1 / 64 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    simp only [Nat.one_ne_zero, ↓reduceIte, hSalt, hKR, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

/-! ### Closed Non-Vacuity and Boundary Witnesses -/

private example :
    let O : BitFixingOracle (LamportOracleDom (BitString 4) 1 (BitString 4)) (BitString 4) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ _ => false }
    let B : SaltedLamportChallenge (BitString 4) 1 (BitString 4) (BitString 4) Unit →
        ProbOracleComp (fun _ : LamportOracleDom (BitString 4) 1 (BitString 4) => BitString 4)
          (SaltedLamportQuery 1 (BitString 4) Unit) :=
      fun _ => pure (.forge (msgZero 1) fun _ _ => false)
    (Game.succProbability (bfromGame O saltedLamportExp B) : ℝ) < 1 := by
  intro O B
  have h := bfrom_saltedLamport_le (T := 0) O B fun _ => .pure _ 0
  have hKR : Fintype.card (BitString 4) = 2 ^ 4 := by simp [BitString]
  simp only [Nat.one_ne_zero, ↓reduceIte, Nat.cast_zero, zero_div, zero_add, hKR] at h
  exact lt_of_le_of_lt h (by norm_num)

private example
    (A : AIROMAdversary (LamportOracleDom (BitString 10) 1 (BitString 5)) (BitString 5) 4
      (SaltedLamportChallenge (BitString 10) 1 (BitString 5) (BitString 5) Unit)
      (SaltedLamportQuery 1 (BitString 5) Unit))
    (hA : A.IsQueryBounded 1) :
    (Game.succProbability (saltedLamportGame A) : ℝ) < 1 := by
  have h := airom_saltedLamport_le_two (P := 40) (slack := 4) A hA (by norm_num) (by norm_num)
  have hSalt : Fintype.card (BitString 10) = 2 ^ 10 := by simp [BitString]
  have hKR : Fintype.card (BitString 5) = 2 ^ 5 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  simp only [Nat.one_ne_zero, ↓reduceIte, hSalt, hKR, h2pow] at h
  exact lt_of_le_of_lt h (by norm_num)

private example
    (A : AIROMAdversary (LamportOracleDom Unit 1 (BitString 4)) (BitString 4) 0
      (SaltedLamportChallenge Unit 1 (BitString 4) (BitString 4) Unit)
      (SaltedLamportQuery 1 (BitString 4) Unit))
    (hA : A.IsQueryBounded 1) :
    (Game.succProbability (saltedLamportGame A) : ℝ) < 1 := by
  have h := airom_saltedLamport_le_of_advice_zero rfl A hA
  have hKR : Fintype.card (BitString 4) = 2 ^ 4 := by simp [BitString]
  simp only [Nat.one_ne_zero, ↓reduceIte, hKR] at h
  exact lt_of_le_of_lt h (by norm_num)

private example
    (O : BitFixingOracle (LamportOracleDom Unit 0 (BitString 2)) (BitString 2) 0)
    (B : SaltedLamportChallenge Unit 0 (BitString 2) (BitString 2) Unit →
      ProbOracleComp (fun _ : LamportOracleDom Unit 0 (BitString 2) => BitString 2)
        (SaltedLamportQuery 0 (BitString 2) Unit))
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.succProbability (bfromGame O saltedLamportExp B) : ℝ) ≤ 1 := by
  simpa using bfrom_saltedLamport_le O B hB

end Cslib.Crypto.AIROM.SaltedLamport
