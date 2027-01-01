/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Bounds
import CslibFrontier.Probability.PMF.Bind

/-!
# Unsalted Preprocessing Forgery Attack and Salted Separation for FDH

Without a per-key public salt (`Salt = Unit`), an offline preprocessing adversary knowing the
random oracle `H` can precompute the forged signature `(f pk).symm (H ((), m0))` on a fixed message
`m0` for every public key `pk` whenever `|PK -> X| <= 2 ^ S`. Online, it forges with probability
`1` using zero random-oracle queries (`T = 0`) and zero signing queries (`q = 0`).

In contrast, with a public salt `a <- BitString 16`, every `(8, 0)`-`AI-ROM` adversary against
salted FDH over any keyed bijection `f : Unit -> Equiv (BitString 8) (BitString 8)` achieves
forgery probability strictly below `1 / 8`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedFDH.unsaltedFdhForgeAdversary`: zero-RO-query EUF-CMA preprocessing
  forger against unsalted (`Salt = Unit`) FDH.
* `Cslib.Crypto.AIROM.SaltedFDH.unsaltedFdhKoaForgeAdversary`: zero-RO-query EUF-KOA preprocessing
  forger against unsalted (`Salt = Unit`) FDH.

## Main results

* `Cslib.Crypto.AIROM.SaltedFDH.isQueryBounded_unsaltedFdhForgeAdversary`,
  `Cslib.Crypto.AIROM.SaltedFDH.isQueryBounded_unsaltedFdhKoaForgeAdversary`: both preprocessing
  forgers make zero online random-oracle queries.
* `Cslib.Crypto.AIROM.SaltedFDH.succProbability_unsaltedFdhForgeAdversary_eq_one`,
  `Cslib.Crypto.AIROM.SaltedFDH.succProbability_unsaltedFdhKoaForgeAdversary_eq_one`: exact
  probability-`1` forgery without salt whenever `|PK -> X| <= 2 ^ S`.
* `Cslib.Crypto.AIROM.SaltedFDH.salted_vs_unsalted_fdh_separation`: concrete separation witness
  (`= 1` unsalted vs `< 1 / 8` salted on `X = BitString 8`, `S = 8`, `T = 0`).
-/

namespace Cslib.Crypto.AIROM.SaltedFDH

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

private noncomputable def unsaltedFdhEmb {PK X : Type} [Fintype PK] [DecidableEq PK] [Fintype X]
    {S : ℕ} (hS : Fintype.card (PK → X) ≤ 2 ^ S) : (PK → X) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using hS))

/-- Zero-RO-query EUF-CMA preprocessing adversary against unsalted (`Salt = Unit`) FDH: whenever
`|PK -> X| <= 2 ^ S`, `preprocess H` stores `pk |-> (f pk).symm (H ((), m0))`, and `online` outputs
the precomputed forgery on `m0` with zero random-oracle and zero signing queries. -/
public noncomputable def unsaltedFdhForgeAdversary {PK M X State : Type}
    [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] (f : PK → X ≃ X) (m0 : M) {S : ℕ}
    (hS : Fintype.card (PK → X) ≤ 2 ^ S) :
    AIROMAdversary (Unit × M) X S (SaltedFdhChallenge PK Unit X State)
      (SaltedFdhQuery M Unit X State) where
  preprocess H := unsaltedFdhEmb hS fun pk => (f pk).symm (H ((), m0))
  online σ c := pure (.forge m0 ⟨(), Function.invFun (unsaltedFdhEmb hS) σ c.pk⟩)

/-- Zero-RO-query EUF-KOA preprocessing adversary against unsalted (`Salt = Unit`) FDH. -/
public noncomputable def unsaltedFdhKoaForgeAdversary {PK M X : Type}
    [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] (f : PK → X ≃ X) (m0 : M) {S : ℕ}
    (hS : Fintype.card (PK → X) ≤ 2 ^ S) :
    AIROMAdversary (Unit × M) X S (PK × Unit) (M × SaltedFdhSig Unit X) where
  preprocess H := unsaltedFdhEmb hS fun pk => (f pk).symm (H ((), m0))
  online σ c := pure (m0, ⟨(), Function.invFun (unsaltedFdhEmb hS) σ c.1⟩)

/-- `unsaltedFdhForgeAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedFdhForgeAdversary {PK M X State : Type}
    [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] (f : PK → X ≃ X) (m0 : M) {S : ℕ}
    (hS : Fintype.card (PK → X) ≤ 2 ^ S) :
    (unsaltedFdhForgeAdversary (State := State) f m0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- `unsaltedFdhKoaForgeAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedFdhKoaForgeAdversary {PK M X : Type}
    [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] (f : PK → X ≃ X) (m0 : M) {S : ℕ}
    (hS : Fintype.card (PK → X) ≤ 2 ^ S) :
    (unsaltedFdhKoaForgeAdversary f m0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted EUF-CMA Forgery Break.** Without salt (`Salt = Unit`), whenever `|PK -> X| <= 2 ^ S`,
`unsaltedFdhForgeAdversary` forges with exact probability `1` using zero online RO queries. -/
public theorem succProbability_unsaltedFdhForgeAdversary_eq_one {PK M X State : Type}
    [Fintype PK] [Nonempty PK] [DecidableEq PK]
    [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X] [DecidableEq X]
    (f : PK → X ≃ X) (q : ℕ) (m0 : M) {S : ℕ} (hS : Fintype.card (PK → X) ≤ 2 ^ S) :
    Game.succProbability (saltedFdhGame (Salt := Unit) f q
      (unsaltedFdhForgeAdversary (State := State) f m0 hS)) = 1 := by
  have hgame : saltedFdhGame (Salt := Unit) f q
      (unsaltedFdhForgeAdversary (State := State) f m0 hS) = PMF.pure true := by
    unfold saltedFdhGame airomGame saltedFdhExp unsaltedFdhForgeAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun pk _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => ?_).trans
      (PMF.bind_const _ _)
    rw [saltedFdhLoop]
    simp only [run_bind, run_pure, run_query, pure_bind, ProbComp.eval_pure]
    rw [Function.leftInverse_invFun (unsaltedFdhEmb hS).injective]
    simp
  rw [hgame]
  simp [Game.succProbability]

/-- **Unsalted EUF-KOA Forgery Break.** Without salt (`Salt = Unit`), whenever `|PK -> X| <= 2 ^ S`,
`unsaltedFdhKoaForgeAdversary` forges with exact probability `1` using zero online RO queries. -/
public theorem succProbability_unsaltedFdhKoaForgeAdversary_eq_one {PK M X : Type}
    [Fintype PK] [Nonempty PK] [DecidableEq PK]
    [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X] [DecidableEq X]
    (f : PK → X ≃ X) (m0 : M) {S : ℕ} (hS : Fintype.card (PK → X) ≤ 2 ^ S) :
    Game.succProbability (saltedFdhKoaGame (Salt := Unit) f
      (unsaltedFdhKoaForgeAdversary f m0 hS)) = 1 := by
  have hgame : saltedFdhKoaGame (Salt := Unit) f
      (unsaltedFdhKoaForgeAdversary f m0 hS) = PMF.pure true := by
    unfold saltedFdhKoaGame airomGame saltedFdhKoaExp unsaltedFdhKoaForgeAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, run_pure, run_query, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun pk _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => ?_).trans
      (PMF.bind_const _ _)
    rw [Function.leftInverse_invFun (unsaltedFdhEmb hS).injective]
    simp
  rw [hgame]
  simp [Game.succProbability]

/-- **Salted vs. Unsalted FDH Separation Witness.** For every bijection
`f : Unit -> Equiv (BitString 8) (BitString 8)`, with `M = BitString 8`, `S = 8`, `q = 1`, and
`T = 0` online random-oracle queries: unsalted (`Salt = Unit`) FDH is forged with probability `1`
by `unsaltedFdhForgeAdversary`, whereas every `(8, 0)`-`AI-ROM` adversary against salted FDH with
`Salt = BitString 16` has forgery probability strictly below `1 / 8`. -/
public theorem salted_vs_unsalted_fdh_separation (f : Unit → BitString 8 ≃ BitString 8) :
    (∃ (hS : Fintype.card (Unit → BitString 8) ≤ 2 ^ 8),
      (unsaltedFdhForgeAdversary (M := BitString 8) (State := Unit) f
        (fun _ => false) hS).IsQueryBounded 0 ∧
      Game.succProbability (saltedFdhGame (Salt := Unit) f 1
        (unsaltedFdhForgeAdversary (M := BitString 8) (State := Unit) f
          (fun _ => false) hS)) = 1) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (BitString 16 × BitString 8) (BitString 8) 8
        (SaltedFdhChallenge Unit (BitString 16) (BitString 8) State)
        (SaltedFdhQuery (BitString 8) (BitString 16) (BitString 8) State)),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedFdhGame f 1 A) : ℝ) < 1 / 8) := by
  constructor
  · have hS : Fintype.card (Unit → BitString 8) ≤ 2 ^ 8 := by simp [BitString]
    exact ⟨hS, isQueryBounded_unsaltedFdhForgeAdversary f (fun _ : Fin 8 => false) hS,
      succProbability_unsaltedFdhForgeAdversary_eq_one f 1 (fun _ : Fin 8 => false) hS⟩
  · intro State A hA
    have h := airom_saltedFdh_le_two_of_targetInvert_le (q := 1) (T := 0) (P := 24) (slack := 4)
      (eps_inv := 0) f A hA (by norm_num) (by norm_num) fun O σ => by simp [Game.succProbability]
    have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
    have hX : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, hX, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

/-! ### Non-Vacuity Witness -/

private example :
    (∃ (hS : Fintype.card (Unit → BitString 8) ≤ 2 ^ 8),
      (unsaltedFdhForgeAdversary (M := BitString 8) (State := Unit) (fun _ => Equiv.refl _)
        (fun _ => false) hS).IsQueryBounded 0 ∧
      Game.succProbability (saltedFdhGame (Salt := Unit) (fun _ => Equiv.refl _) 1
        (unsaltedFdhForgeAdversary (M := BitString 8) (State := Unit) (fun _ => Equiv.refl _)
          (fun _ => false) hS)) = 1) :=
  (salted_vs_unsalted_fdh_separation (fun _ => Equiv.refl _)).1

end Cslib.Crypto.AIROM.SaltedFDH
