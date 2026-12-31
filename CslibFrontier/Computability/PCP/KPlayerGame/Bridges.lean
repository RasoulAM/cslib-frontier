/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.MIP.Defs
public import CslibFrontier.Computability.PCP.KPlayerGame.Basic
public import CslibFrontier.Computability.PCP.KPlayerXOR.Basic
public import CslibFrontier.Computability.PCP.TwoProverGame.Anchoring
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.PCP.KPlayerXOR.ParallelRepetition
import CslibFrontier.Computability.PCP.ParallelRepetition
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.SupportEval
import CslibFrontier.Probability.IID.Fintype
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.Split

/-!
# Bridges and canonical benchmarks for `k`-player one-round nonlocal games

This module connects `Cslib.PCP.KPlayerGame` to the existing game and multiprover interactive proof
interfaces in `CslibFrontier` and defines two canonical three-player and `k`-player benchmarks:

1. **Exact bidirectional `k = 2` bridge (`ofTwoProverGame`, `toTwoProverGame`)**: embeds any
   `TwoProverGame` as a `Fin 2`-indexed `KPlayerGame` (reusing `KPlayerXORGame.twoPlayerAlph`) and
   converts any `Fin 2`-indexed `KPlayerGame` back to a `TwoProverGame`, preserving classical value,
   `n`-fold parallel repetition value, and `α`-anchored value, and transferring Holenstein's
   two-player parallel repetition theorem [Holenstein, Theorem 2.5][Holenstein2009]
   (`value_pow_le_twoPlayer`).
2. **Exact `KPlayerXORGame` bridge (`ofKPlayerXORGame`)**: views any `k`-player XOR game over
   `ZMod p` as a `KPlayerGame`, preserving classical value and `n`-fold parallel repetition value
   and transferring the exponential parallel repetition theorem for prime moduli
   [Braverman and Minzer, Theorem 1.3][BravermanMinzer2026]
   (`exists_value_pow_le_pow_of_kPlayerXORGame`).
3. **One-round `MIP` verifier hook (`oneRoundVerifier`)**: compiles a `Fin k`-player game with a
   `ProbComp` question sampler, question encoders, and answer decoders into a
   `FunctionOracleComp (Fin k) Bool` verifier interacting with
   `Cslib.Complexity.Prover.independent`.
   Because each prover is queried at most once, `Prover.independent_state_eq_of_ne` implies that any
   independent stateful randomized prover family realizes a local mixed strategy, yielding exact
   soundness (`acceptProb_oneRoundVerifier_le_value`) and completeness
   (`exists_prover_acceptProb_oneRoundVerifier_eq_value`).
4. **Canonical multiplayer benchmarks**:
   * **GHZ game** (`ghzGame`, [Mermin][Mermin1990];
     [Dinur, Harsha, Venkat, and Yuen, Section 1.2, p. 8][DinurHarshaVenkatYuen2017]): uniform over
     `{(1,0,0), (0,1,0), (0,0,1), (1,1,1)}` with winning condition `a ⊕ b ⊕ c = x ∧ y ∧ z`, proving
     `ghzGame.value = 3 / 4` (`value_ghzGame`).
   * **`k`-player anti-correlation game** (`antiCorrelationGame`,
     [Holmgren and Yang, ECCC TR18-121, Section 4, Definition 4.2][HolmgrenYang2019]; at `k = 3`,
     equivalent up to question-bit negation and `Fin 2 ≃ Bool` to the unrefereed ECCC preprint
     [Mittal, TR26-372, Appendix A, Definition A.1][Mittal2026]): uniform over weight-`(k - 1)`
     binary strings with answer set `Fin (k - 1)` and distinct-answer condition on `1`-inputs,
     proving `(antiCorrelationGame k).value = 2 / k` for all `2 ≤ k` and
     `(antiCorrelationGame 3).value = 2 / 3`.

## Main definitions

* `Cslib.PCP.KPlayerGame.ofTwoProverGame`, `Cslib.PCP.KPlayerGame.toTwoProverGame`: bidirectional
  `k = 2` bridges with `TwoProverGame`.
* `Cslib.PCP.KPlayerGame.ofKPlayerXORGame`: embedding from `KPlayerXORGame`.
* `Cslib.PCP.KPlayerGame.oneRoundVerifier`: one-round `MIP` verifier for a `Fin k`-player game.
* `Cslib.PCP.KPlayerGame.ghzGame`, `Cslib.PCP.KPlayerGame.antiCorrelationGame`: canonical
  multiplayer benchmark games.

## Main results

* `Cslib.PCP.KPlayerGame.value_ofTwoProverGame`, `Cslib.PCP.KPlayerGame.value_pow_ofTwoProverGame`,
  `Cslib.PCP.KPlayerGame.value_anchored_ofTwoProverGame`,
  `Cslib.PCP.KPlayerGame.value_pow_le_twoPlayer`: exact two-player compatibility and Holenstein
  transfer.
* `Cslib.PCP.KPlayerGame.value_ofKPlayerXORGame`,
  `Cslib.PCP.KPlayerGame.value_pow_ofKPlayerXORGame`,
  `Cslib.PCP.KPlayerGame.exists_value_pow_le_pow_of_kPlayerXORGame`: exact `KPlayerXORGame`
  compatibility and Braverman-Minzer transfer.
* `Cslib.PCP.KPlayerGame.acceptProb_oneRoundVerifier_le_value`,
  `Cslib.PCP.KPlayerGame.exists_prover_acceptProb_oneRoundVerifier_eq_value`: one-round `MIP`
  soundness and completeness against `Prover.independent`.
* `Cslib.PCP.KPlayerGame.value_ghzGame`, `Cslib.PCP.KPlayerGame.value_antiCorrelationGame`: exact
  classical values `3 / 4` and `2 / k`.

## References

* [T. Holenstein, *Parallel repetition: simplifications and the no-signaling case*][Holenstein2009]
* [N. D. Mermin, *Simple unified form for the major no-hidden-variables theorems*][Mermin1990]
* [I. Dinur, P. Harsha, R. Venkat, H. Yuen, *Multiplayer Parallel Repetition for Expander
  Games*][DinurHarshaVenkatYuen2017]
* [J. Holmgren, L. Yang, *The Parallel Repetition of Non-Signaling Games: Counterexamples and a
  Dichotomy*][HolmgrenYang2019]
* [M. Braverman, D. Minzer, *Parallel Repetition for k-Player XOR Games*][BravermanMinzer2026]
* [K. Mittal, *Exponential Parallel Repetition for All Multiplayer Games: An Exposition*
  (unrefereed ECCC preprint TR26-372)][Mittal2026]
* Builds on `CslibFrontier.Computability.PCP.TwoProverGame.Anchoring` authored by
  Christian Reitwiessner, `CslibFrontier.Probability.IID.Fintype` authored by Samuel Schlesinger
  and Abdulrahman Diaa, `CslibFrontier.Languages.Probabilistic.SupportEval` authored by
  Renfei Zhou, and `CslibFrontier.Probability.PMF.*` authored by Josha Dekker, Devon Tuma,
  Kexing Ying, Karn Seth, Samuel Schlesinger, and Renfei Zhou.
-/

public section

namespace Cslib.PCP.KPlayerGame

open Cslib.Complexity Cslib.Probability
open scoped BigOperators ENNReal unitInterval

universe u v

/-! ### Exact bidirectional `k = 2` bridge to `TwoProverGame` -/

section TwoProverBridge

/-- Embed a `TwoProverGame` as a `Fin 2`-indexed `KPlayerGame` using
`KPlayerXORGame.twoPlayerAlph`. -/
noncomputable def ofTwoProverGame {X Y : Type u} {A B : Type v} (G : TwoProverGame X Y A B) :
    KPlayerGame (Fin 2) (KPlayerXORGame.twoPlayerAlph X Y) (KPlayerXORGame.twoPlayerAlph A B) where
  questions := G.questions.map (piFinTwoEquiv (KPlayerXORGame.twoPlayerAlph X Y)).symm
  accepts q a := G.accepts (q 0) (q 1) (a 0) (a 1)

/-- Convert any `Fin 2`-indexed `KPlayerGame` into a `TwoProverGame`. -/
noncomputable def toTwoProverGame {Q : Fin 2 → Type u} {A : Fin 2 → Type v}
    (G : KPlayerGame (Fin 2) Q A) : TwoProverGame (Q 0) (Q 1) (A 0) (A 1) where
  questions := G.questions.map fun q => (q 0, q 1)
  accepts x y a b := G.accepts ((piFinTwoEquiv Q).symm (x, y)) ((piFinTwoEquiv A).symm (a, b))

/-- Question law of `ofTwoProverGame G`. -/
@[simp, scoped grind =]
theorem ofTwoProverGame_questions {X Y : Type u} {A B : Type v} (G : TwoProverGame X Y A B) :
    (ofTwoProverGame G).questions =
      G.questions.map (piFinTwoEquiv (KPlayerXORGame.twoPlayerAlph X Y)).symm := by
  rw [ofTwoProverGame]

/-- Acceptance predicate of `ofTwoProverGame G`. -/
@[simp, scoped grind =]
theorem ofTwoProverGame_accepts {X Y : Type u} {A B : Type v} (G : TwoProverGame X Y A B)
    (q : ∀ i : Fin 2, KPlayerXORGame.twoPlayerAlph X Y i)
    (a : ∀ i : Fin 2, KPlayerXORGame.twoPlayerAlph A B i) :
    (ofTwoProverGame G).accepts q a ↔ G.accepts (q 0) (q 1) (a 0) (a 1) := by
  rw [ofTwoProverGame]

/-- Question law of `toTwoProverGame G`. -/
@[simp, scoped grind =]
theorem toTwoProverGame_questions {Q : Fin 2 → Type u} {A : Fin 2 → Type v}
    (G : KPlayerGame (Fin 2) Q A) :
    (toTwoProverGame G).questions = G.questions.map fun q => (q 0, q 1) := by
  rw [toTwoProverGame]

/-- Acceptance predicate of `toTwoProverGame G` on unpacked tuples `(q 0, q 1)` and `(a 0, a 1)`. -/
@[simp]
theorem toTwoProverGame_accepts {Q : Fin 2 → Type u} {A : Fin 2 → Type v}
    (G : KPlayerGame (Fin 2) Q A) (q : ∀ i : Fin 2, Q i) (a : ∀ i : Fin 2, A i) :
    (toTwoProverGame G).accepts (q 0) (q 1) (a 0) (a 1) ↔ G.accepts q a := by
  rw [toTwoProverGame]
  simp only [show (q 0, q 1) = piFinTwoEquiv Q q from rfl,
    show (a 0, a 1) = piFinTwoEquiv A a from rfl, Equiv.symm_apply_apply]

/-- Round-trip identity: `toTwoProverGame (ofTwoProverGame G) = G`. -/
@[simp, scoped grind =]
theorem toTwoProverGame_ofTwoProverGame {X Y : Type u} {A B : Type v} (G : TwoProverGame X Y A B) :
    toTwoProverGame (ofTwoProverGame G) = G := by
  cases G with
  | mk questions accepts =>
    simp only [toTwoProverGame, ofTwoProverGame, PMF.map_comp]
    congr 1
    have hcomp : ((fun q => (q 0, q 1)) ∘
        (piFinTwoEquiv (KPlayerXORGame.twoPlayerAlph X Y)).symm) = (id : X × Y → X × Y) :=
      funext fun ⟨_, _⟩ => rfl
    rw [hcomp, PMF.map_id]

/-- `toTwoProverGame` preserves deterministic winning probabilities. -/
private theorem winProb_toTwoProverGame {Q : Fin 2 → Type u} {A : Fin 2 → Type v}
    (G : KPlayerGame (Fin 2) Q A) (ha : Q 0 → A 0) (hb : Q 1 → A 1) :
    (toTwoProverGame G).winProb ha hb =
      G.winProb ((piFinTwoEquiv fun i : Fin 2 => Q i → A i).symm (ha, hb)) := by
  rw [TwoProverGame.winProb, toTwoProverGame_questions, PMF.toOuterMeasure_map_apply, winProb_eq]
  congr 2
  ext q
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have hae : (fun i : Fin 2 =>
        (piFinTwoEquiv fun j : Fin 2 => Q j → A j).symm (ha, hb) i (q i)) =
      (piFinTwoEquiv A).symm (ha (q 0), hb (q 1)) := funext fun i => by fin_cases i <;> rfl
  dsimp only [toTwoProverGame]
  rw [show (q 0, q 1) = piFinTwoEquiv Q q from rfl, Equiv.symm_apply_apply, hae]

/-- `toTwoProverGame` preserves the classical value exactly. -/
@[simp, scoped grind =]
theorem value_toTwoProverGame {Q : Fin 2 → Type u} {A : Fin 2 → Type v}
    (G : KPlayerGame (Fin 2) Q A) :
    (toTwoProverGame G).value = G.value := by
  let stratEquiv := (piFinTwoEquiv fun i : Fin 2 => Q i → A i).symm
  rw [TwoProverGame.value, value_eq]
  simp_rw [winProb_toTwoProverGame]
  exact (ciSup_prod (f := fun p => G.winProb (stratEquiv p))
    ⟨1, Set.forall_mem_range.mpr fun _ => G.winProb_le_one _⟩).symm.trans
    (stratEquiv.iSup_congr fun _ => rfl)

/-- `ofTwoProverGame` preserves the classical value exactly. -/
@[simp, scoped grind =]
theorem value_ofTwoProverGame {X Y : Type u} {A B : Type v} (G : TwoProverGame X Y A B) :
    (ofTwoProverGame G).value = G.value := by
  rw [← value_toTwoProverGame, toTwoProverGame_ofTwoProverGame]

/-- `toTwoProverGame` preserves `n`-fold parallel repetition classical value exactly. -/
@[simp, scoped grind =]
theorem value_pow_toTwoProverGame {Q : Fin 2 → Type u} {A : Fin 2 → Type v}
    [∀ i, Finite (Q i)] (G : KPlayerGame (Fin 2) Q A) (n : ℕ) :
    ((toTwoProverGame G).pow n).value = (G.pow n).value := by
  have hgame : (toTwoProverGame G).pow n = toTwoProverGame (G.pow n) := by
    have hq : ((toTwoProverGame G).pow n).questions = (toTwoProverGame (G.pow n)).questions := by
      simp only [TwoProverGame.pow, toTwoProverGame_questions, pow_questions,
        Probability.PMF.pi_map, PMF.map_comp]
      rfl
    have ha : ((toTwoProverGame G).pow n).accepts = (toTwoProverGame (G.pow n)).accepts := by
      funext x y a b
      dsimp only [TwoProverGame.pow, toTwoProverGame]
      rw [pow_accepts]
      refine propext (forall_congr' fun r => ?_)
      have hxq : (fun i : Fin 2 =>
            (piFinTwoEquiv fun j => Fin n → Q j).symm (x, y) i r) =
          (piFinTwoEquiv Q).symm (x r, y r) := funext fun i => by fin_cases i <;> rfl
      have hxa : (fun i : Fin 2 =>
            (piFinTwoEquiv fun j => Fin n → A j).symm (a, b) i r) =
          (piFinTwoEquiv A).symm (a r, b r) := funext fun i => by fin_cases i <;> rfl
      rw [hxq, hxa]
    exact congrArg₂ TwoProverGame.mk hq ha
  rw [hgame, value_toTwoProverGame]

/-- `ofTwoProverGame` preserves `n`-fold parallel repetition classical value exactly. -/
@[simp, scoped grind =]
theorem value_pow_ofTwoProverGame {X Y : Type u} {A B : Type v} [Finite X] [Finite Y]
    (G : TwoProverGame X Y A B) (n : ℕ) :
    ((ofTwoProverGame G).pow n).value = (G.pow n).value := by
  rw [← value_pow_toTwoProverGame, toTwoProverGame_ofTwoProverGame]

/-- `toTwoProverGame` preserves `α`-anchored classical value exactly. -/
@[simp, scoped grind =]
theorem value_anchored_toTwoProverGame {Q : Fin 2 → Type u} {A : Fin 2 → Type v}
    (G : KPlayerGame (Fin 2) Q A) (α : I) :
    ((toTwoProverGame G).anchored α).value = (G.anchored α).value := by
  let stratEquiv := (piFinTwoEquiv fun i : Fin 2 => Option (Q i) → A i).symm
  have hwin (ha : Option (Q 0) → A 0) (hb : Option (Q 1) → A 1) :
      ((toTwoProverGame G).anchored α).winProb ha hb =
        (G.anchored α).winProb (stratEquiv (ha, hb)) := by
    rw [TwoProverGame.winProb_anchored, G.winProb_anchored, Fintype.card_fin,
      winProb_toTwoProverGame]
    congr 4
    funext i x
    fin_cases i <;> rfl
  rw [TwoProverGame.value, value_eq]
  simp_rw [hwin]
  exact (ciSup_prod (f := fun p => (G.anchored α).winProb (stratEquiv p))
    ⟨1, Set.forall_mem_range.mpr fun _ => (G.anchored α).winProb_le_one _⟩).symm.trans
    (stratEquiv.iSup_congr fun _ => rfl)

/-- `ofTwoProverGame` preserves `α`-anchored classical value exactly. -/
@[simp, scoped grind =]
theorem value_anchored_ofTwoProverGame {X Y : Type u} {A B : Type v}
    (G : TwoProverGame X Y A B) (α : I) :
    ((ofTwoProverGame G).anchored α).value = (G.anchored α).value := by
  rw [← value_anchored_toTwoProverGame, toTwoProverGame_ofTwoProverGame]

/-- **Holenstein's two-player parallel repetition theorem transferred to `KPlayerGame (Fin 2)`**
([Holenstein, Theorem 2.5][Holenstein2009]): for any finite two-player game `G` with
`2 ≤ |A 0| * |A 1|`, `(G.pow n).value ≤ (1 - (1 - G.value)^3 / 6000)^(n / log₂(|A 0| * |A 1|))`. -/
theorem value_pow_le_twoPlayer {Q : Fin 2 → Type u} {A : Fin 2 → Type v}
    [∀ i, Finite (Q i)] [Fintype (A 0)] [Fintype (A 1)]
    (G : KPlayerGame (Fin 2) Q A)
    (hA : 2 ≤ Fintype.card (A 0) * Fintype.card (A 1)) (n : ℕ) :
    (G.pow n).value ≤ (1 - (1 - G.value) ^ 3 / 6000) ^
      ((n : ℝ) / Real.logb 2 (Fintype.card (A 0) * Fintype.card (A 1))) := by
  rw [← value_pow_toTwoProverGame, ← value_toTwoProverGame]
  exact (toTwoProverGame G).value_pow_le hA n

end TwoProverBridge

/-! ### Exact bridge to `KPlayerXORGame` -/

section XORBridge

/-- View a `k`-player XOR game over `ZMod p` as a general `KPlayerGame`. -/
def ofKPlayerXORGame {p k : ℕ} {Q : Fin k → Type*} (Ψ : KPlayerXORGame p k Q) :
    KPlayerGame (Fin k) Q (fun _ => ZMod p) where
  questions := Ψ.questions
  accepts q a := ∑ i : Fin k, a i = Ψ.target q

/-- Question law of `ofKPlayerXORGame Ψ`. -/
@[simp, scoped grind =]
theorem ofKPlayerXORGame_questions {p k : ℕ} {Q : Fin k → Type*} (Ψ : KPlayerXORGame p k Q) :
    (ofKPlayerXORGame Ψ).questions = Ψ.questions := by
  rw [ofKPlayerXORGame]

/-- Acceptance predicate of `ofKPlayerXORGame Ψ`. -/
@[simp, scoped grind =]
theorem ofKPlayerXORGame_accepts {p k : ℕ} {Q : Fin k → Type*} (Ψ : KPlayerXORGame p k Q)
    (q : ∀ i : Fin k, Q i) (a : Fin k → ZMod p) :
    (ofKPlayerXORGame Ψ).accepts q a ↔ ∑ i : Fin k, a i = Ψ.target q := by
  rw [ofKPlayerXORGame]

/-- `ofKPlayerXORGame` preserves deterministic winning probabilities. -/
@[simp, scoped grind =]
theorem winProb_ofKPlayerXORGame {p k : ℕ} {Q : Fin k → Type*} (Ψ : KPlayerXORGame p k Q)
    (f : ∀ i : Fin k, Q i → ZMod p) :
    (ofKPlayerXORGame Ψ).winProb f = Ψ.winProb f := by
  rw [winProb_eq, KPlayerXORGame.winProb_eq, ofKPlayerXORGame_questions]
  rfl

/-- `ofKPlayerXORGame` preserves classical value. -/
@[simp, scoped grind =]
theorem value_ofKPlayerXORGame {p k : ℕ} {Q : Fin k → Type*} (Ψ : KPlayerXORGame p k Q) :
    (ofKPlayerXORGame Ψ).value = Ψ.value := by
  simp only [value_eq, KPlayerXORGame.value_eq, winProb_ofKPlayerXORGame]

/-- `ofKPlayerXORGame` preserves `n`-fold parallel repetition winning probabilities. -/
@[simp, scoped grind =]
theorem winProb_pow_ofKPlayerXORGame {p k : ℕ} {Q : Fin k → Type*} [∀ i, Finite (Q i)]
    (Ψ : KPlayerXORGame p k Q) (n : ℕ) (f : ∀ i : Fin k, (Fin n → Q i) → Fin n → ZMod p) :
    ((ofKPlayerXORGame Ψ).pow n).winProb f = Ψ.powWinProb n f := by
  rw [winProb_eq, pow_questions, ofKPlayerXORGame_questions, PMF.toOuterMeasure_map_apply,
    KPlayerXORGame.powWinProb_eq]
  congr 2
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, pow_accepts, ofKPlayerXORGame_accepts]

/-- `ofKPlayerXORGame` preserves `n`-fold parallel repetition value. -/
@[simp, scoped grind =]
theorem value_pow_ofKPlayerXORGame {p k : ℕ} {Q : Fin k → Type*} [∀ i, Finite (Q i)]
    (Ψ : KPlayerXORGame p k Q) (n : ℕ) :
    ((ofKPlayerXORGame Ψ).pow n).value = Ψ.powValue n := by
  simp only [value_eq, KPlayerXORGame.powValue_eq, winProb_pow_ofKPlayerXORGame]

/-- **Braverman-Minzer parallel repetition theorem transferred to `KPlayerGame`**
([Braverman and Minzer, Section 1.2, Theorem 1.3][BravermanMinzer2026]): if `ofKPlayerXORGame Ψ`
over a prime field `𝔽_p` has value strictly less than `1`, then its `n`-fold parallel repetition
value decays exponentially as `(1 - ε) ^ n`. -/
theorem exists_value_pow_le_pow_of_kPlayerXORGame {p k : ℕ} [Fact p.Prime] {Q : Fin k → Type*}
    [∀ i, Finite (Q i)] (Ψ : KPlayerXORGame p k Q)
    (hval : (ofKPlayerXORGame Ψ).value < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ n : ℕ, ((ofKPlayerXORGame Ψ).pow n).value ≤ (1 - ε) ^ n := by
  obtain ⟨ε, hε_pos, hε_le, hdecay⟩ :=
    Ψ.exists_powValue_le_pow_of_value_lt_one (by rwa [← value_ofKPlayerXORGame])
  exact ⟨ε, hε_pos, hε_le, fun n => by
    rw [value_pow_ofKPlayerXORGame]
    exact hdecay n⟩

end XORBridge

/-! ### One-round `MIP` verifier hook against `Prover.independent` -/

section MIPBridge

/-- Query provers `0, ..., m - 1` once each with `msgs` and decode their replies via `decA`. -/
private def queryPrefix {k : ℕ} {A : Fin k → Type}
    (msgs : Fin k → List Bool) (decA : ∀ i : Fin k, List Bool → A i) :
    ∀ (m : ℕ) (hm : m ≤ k),
      FunctionOracleComp (Fin k) (∀ i : Fin m, A ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)
  | 0, _ => pure fun i => Fin.elim0 i
  | m + 1, hm => do
      let prev ← queryPrefix msgs decA m (Nat.le_of_succ_le hm)
      let reply ← ProbOracleComp.query (⟨m, hm⟩, msgs ⟨m, hm⟩)
      pure (Fin.snoc (α := fun i : Fin (m + 1) => A ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)
        prev (decA ⟨m, hm⟩ reply))

/-- Querying only provers `< m` leaves the private state of every prover `j ≥ m` unchanged. -/
private theorem run_queryPrefix_state_eq {k : ℕ} {A : Fin k → Type}
    (P : Fin k → Prover Unit) (msgs : Fin k → List Bool) (decA : ∀ i : Fin k, List Bool → A i) :
    ∀ (m : ℕ) (hm : m ≤ k) (s : (Prover.independent P).State)
      (x : (∀ i : Fin m, A ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) × (Prover.independent P).State),
      x ∈ ((Prover.independent P).run (queryPrefix msgs decA m hm) s).support →
      ∀ j : Fin k, m ≤ j.val → x.2 j = s j
  | 0, _, s, x, hx, j, _ => by
      simp only [queryPrefix, Prover.run_pure, PMF.mem_support_pure_iff] at hx
      rw [hx]
  | m + 1, hm, s, x, hx, j, hj => by
      simp only [queryPrefix, Prover.run_bind, Prover.run_query, Prover.run_pure,
        PMF.mem_support_bind_iff] at hx
      obtain ⟨⟨prev, s₁⟩, h1, ⟨reply, s₂⟩, h2, h3⟩ := hx
      rw [PMF.mem_support_pure_iff] at h3
      have hne : j ≠ ⟨m, hm⟩ := fun h => by
        have hv : j.val = m := congrArg Fin.val h
        omega
      have hs₂ : s₂ j = s₁ j :=
        Prover.independent_state_eq_of_ne P (⟨m, hm⟩, msgs ⟨m, hm⟩) s₁ s₂ reply hne h2
      have hs₁ : s₁ j = s j :=
        run_queryPrefix_state_eq P msgs decA m (Nat.le_of_succ_le hm) s (prev, s₁) h1 j (by omega)
      have hx2 : x.2 = s₂ := congrArg Prod.snd h3
      rw [hx2, hs₂, hs₁]

/-- Single-step unfolding of `queryPrefix` using `run_queryPrefix_state_eq`: the `(m + 1)`-th
prover still starts from its initial state `s ⟨m, hm⟩`. -/
private theorem run_queryPrefix_succ_map_fst {k : ℕ} {A : Fin k → Type}
    (P : Fin k → Prover Unit) (msgs : Fin k → List Bool) (decA : ∀ i : Fin k, List Bool → A i)
    (m : ℕ) (hm : m + 1 ≤ k) (s : (Prover.independent P).State) :
    ((Prover.independent P).run (queryPrefix msgs decA (m + 1) hm) s).map Prod.fst =
      (((Prover.independent P).run (queryPrefix msgs decA m (Nat.le_of_succ_le hm)) s).map
        Prod.fst).bind fun prev =>
        (((P ⟨m, hm⟩).respond ((), msgs ⟨m, hm⟩)).run (s ⟨m, hm⟩)).map fun y =>
          Fin.snoc (α := fun i : Fin (m + 1) => A ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)
            prev (decA ⟨m, hm⟩ y.1) := by
  rw [PMF.bind_map]
  simp only [queryPrefix, Prover.run_bind, Prover.run_query, Prover.run_pure, pmf_norm]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun x hx => ?_
  have hs : x.2 ⟨m, hm⟩ = s ⟨m, hm⟩ :=
    run_queryPrefix_state_eq P msgs decA m (Nat.le_of_succ_le hm) s x hx ⟨m, hm⟩ le_rfl
  change ((((P ⟨m, hm⟩).respond ((), msgs ⟨m, hm⟩)).run (x.2 ⟨m, hm⟩)).map _).bind _ = _
  simp only [hs, pmf_norm]
  rfl

/-- Running `queryPrefix m` against `Prover.independent P` produces an independent product of the
first `m` provers' single-query decoded answer distributions. -/
private theorem run_queryPrefix_map_fst {k : ℕ} {A : Fin k → Type} [∀ i, Finite (A i)]
    (P : Fin k → Prover Unit) (msgs : Fin k → List Bool) (decA : ∀ i : Fin k, List Bool → A i) :
    ∀ (m : ℕ) (hm : m ≤ k) (s : (Prover.independent P).State),
      ((Prover.independent P).run (queryPrefix msgs decA m hm) s).map Prod.fst =
        Probability.PMF.pi fun i : Fin m =>
          (((P ⟨i.val, lt_of_lt_of_le i.isLt hm⟩).respond
            ((), msgs ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)).run
            (s ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)).map fun y =>
            decA ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ y.1
  | 0, _, s => by
      ext a
      have ha : a = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      subst ha
      simp [queryPrefix, Prover.run_pure, Probability.PMF.pi_apply]
  | m + 1, hm, s => by
      rw [run_queryPrefix_succ_map_fst,
        run_queryPrefix_map_fst P msgs decA m (Nat.le_of_succ_le hm) s,
        Probability.PMF.pi_fin_succ_last_dep]
      congr 1 with prev : 1
      rw [PMF.map_comp]
      rfl

/-- Sample independent player strategies for provers `0, ..., m - 1` from per-prover distributions
`τ`, using `default` for players `≥ m`. -/
private noncomputable def sampleStrategies {k : ℕ} {Q A : Fin k → Type}
    (τ : ∀ i : Fin k, PMF (Q i → A i)) (default : ∀ i : Fin k, Q i → A i) :
    ∀ (m : ℕ) (_hm : m ≤ k), PMF (∀ i : Fin k, Q i → A i)
  | 0, _ => PMF.pure default
  | m + 1, hm =>
      (sampleStrategies τ default m (Nat.le_of_succ_le hm)).bind fun f =>
        (τ ⟨m, hm⟩).map fun g => Function.update f ⟨m, hm⟩ g

/-- Coupling `queryPrefix` on a question tuple `q` to an independent strategy sample `τ`, without
requiring finite question or answer alphabets. -/
private theorem run_queryPrefix_map_fst_eq_sample {k : ℕ} {Q A : Fin k → Type}
    (P : Fin k → Prover Unit) (encQ : ∀ i : Fin k, Q i → List Bool)
    (decA : ∀ i : Fin k, List Bool → A i) (τ : ∀ i : Fin k, PMF (Q i → A i))
    (default : ∀ i : Fin k, Q i → A i) (s : (Prover.independent P).State)
    (q : ∀ i : Fin k, Q i)
    (hτ : ∀ i : Fin k, (τ i).map (fun g => g (q i)) =
      (((P i).respond ((), encQ i (q i))).run (s i)).map fun y => decA i y.1) :
    ∀ (m : ℕ) (hm : m ≤ k),
      ((Prover.independent P).run (queryPrefix (fun i => encQ i (q i)) decA m hm) s).map Prod.fst =
        (sampleStrategies τ default m hm).map fun f (i : Fin m) =>
          f ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ (q ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)
  | 0, _ => by
      simp only [queryPrefix, sampleStrategies, Prover.run_pure, pmf_norm]
      exact congrArg PMF.pure (funext fun i => Fin.elim0 i)
  | m + 1, hm => by
      let idx : Fin k := ⟨m, hm⟩
      let α : Fin (m + 1) → Type := fun i => A ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
      rw [run_queryPrefix_succ_map_fst,
        run_queryPrefix_map_fst_eq_sample P encQ decA τ default s q hτ m (Nat.le_of_succ_le hm)]
      simp only [sampleStrategies, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun f => ?_)
      let prev : ∀ i : Fin m, α i.castSucc :=
        fun i => f ⟨i.val, lt_of_lt_of_le i.castSucc.isLt hm⟩
          (q ⟨i.val, lt_of_lt_of_le i.castSucc.isLt hm⟩)
      have hstep : ((((P idx).respond ((), encQ idx (q idx))).run (s idx)).map fun y =>
            Fin.snoc (α := α) prev (decA idx y.1)) =
          (τ idx).map fun g => Fin.snoc (α := α) prev (g (q idx)) := by
        simpa only [PMF.map_comp, Function.comp_def] using
          congrArg (PMF.map (Fin.snoc (α := α) prev)) (hτ idx).symm
      rw [hstep]
      refine congrArg (fun h => (τ idx).map h) (funext fun g => funext fun i => ?_)
      refine Fin.lastCases (by simp [idx, Fin.snoc_last]) (fun j => ?_) i
      have hne : (⟨j.val, lt_of_lt_of_le j.castSucc.isLt hm⟩ : Fin k) ≠ ⟨m, hm⟩ := fun h => by
        have hv : j.val = m := congrArg Fin.val h
        omega
      simp [prev, Fin.snoc_castSucc, Function.update_of_ne hne]

/-- One-round `MIP` verifier executing a finite `k`-player game `G`: sample a question tuple via
`sampler`, send each player `i` their encoded question `encQ i (q i)` once, decode replies via
`decA`, and output `decide (G.accepts q a)`. -/
def oneRoundVerifier {k : ℕ} {Q A : Fin k → Type}
    (G : KPlayerGame (Fin k) Q A) [∀ q a, Decidable (G.accepts q a)]
    (sampler : ProbComp (∀ i : Fin k, Q i))
    (encQ : ∀ i : Fin k, Q i → List Bool)
    (decA : ∀ i : Fin k, List Bool → A i) : FunctionOracleComp (Fin k) Bool := do
  let q ← ProbOracleComp.sample sampler
  let a ← queryPrefix (fun i => encQ i (q i)) decA k le_rfl
  pure (decide (G.accepts q a))

/-- Exact real-valued acceptance probability of `G.oneRoundVerifier` against any independent
stateful prover family `P : Fin k → Prover Unit`: it equals `G.answersWinProb` for the product of
each prover's single-query decoded response distributions. -/
theorem acceptProb_oneRoundVerifier_toReal {k : ℕ} {Q A : Fin k → Type}
    [∀ i, Finite (A i)] (G : KPlayerGame (Fin k) Q A) [∀ q a, Decidable (G.accepts q a)]
    (sampler : ProbComp (∀ i : Fin k, Q i)) (hsampler : ProbComp.eval sampler = G.questions)
    (encQ : ∀ i : Fin k, Q i → List Bool) (decA : ∀ i : Fin k, List Bool → A i)
    (P : Fin k → Prover Unit) :
    (acceptProb (G.oneRoundVerifier sampler encQ decA) (Prover.independent P)).toReal =
      G.answersWinProb fun q => Probability.PMF.pi fun i =>
        (((P i).respond ((), encQ i (q i))).run (P i).init).map fun x => decA i x.1 := by
  have hlaw : ((Prover.independent P).run (G.oneRoundVerifier sampler encQ decA)
        (Prover.independent P).init).map Prod.fst =
      (G.questions.bind fun q =>
        (Probability.PMF.pi fun i =>
          (((P i).respond ((), encQ i (q i))).run (P i).init).map fun x => decA i x.1).map
          (q, ·)).map fun qa => decide (G.accepts qa.1 qa.2) := by
    simp only [oneRoundVerifier, Prover.run_bind, Prover.run_sample, Prover.run_pure, hsampler,
      pmf_norm]
    refine congrArg (PMF.bind G.questions) (funext fun q => ?_)
    have hq := congrArg (PMF.map fun a => decide (G.accepts q a))
      (run_queryPrefix_map_fst P (fun i => encQ i (q i)) decA k le_rfl (Prover.independent P).init)
    rw [PMF.map_comp] at hq
    exact hq
  rw [acceptProb, hlaw, Cslib.Probability.PMF.map_decide_apply_true, answersWinProb_eq]

/-- **One-round `MIP` soundness**: no independent stateful randomized prover family
`P : Fin k → Prover Unit` can convince `G.oneRoundVerifier` with probability exceeding `G.value`. -/
theorem acceptProb_oneRoundVerifier_le_value {k : ℕ} {Q A : Fin k → Type}
    (G : KPlayerGame (Fin k) Q A) [∀ q a, Decidable (G.accepts q a)]
    (sampler : ProbComp (∀ i : Fin k, Q i)) (hsampler : ProbComp.eval sampler = G.questions)
    (encQ : ∀ i : Fin k, Q i → List Bool) (decA : ∀ i : Fin k, List Bool → A i)
    (P : Fin k → Prover Unit) :
    acceptProb (G.oneRoundVerifier sampler encQ decA) (Prover.independent P) ≤
      ENNReal.ofReal G.value := by
  classical
  let S : Finset (∀ i : Fin k, Q i) := (hsampler ▸ ProbComp.eval_support_finite sampler).toFinset
  let T (i : Fin k) : Finset (Q i) := S.image (· i)
  let extS (i : Fin k) (g : {x : Q i // x ∈ T i} → A i) (x : Q i) : A i :=
    if hx : x ∈ T i then g ⟨x, hx⟩ else decA i []
  let τ (i : Fin k) : PMF (Q i → A i) :=
    (Probability.PMF.piFintype fun x : {x : Q i // x ∈ T i} =>
      (((P i).respond ((), encQ i x.val)).run (P i).init).map fun y => decA i y.1).map (extS i)
  let μ : PMF (∀ i : Fin k, Q i → A i) :=
    sampleStrategies τ (fun i _ => decA i []) k le_rfl
  have hlaw : ((Prover.independent P).run (G.oneRoundVerifier sampler encQ decA)
        (Prover.independent P).init).map Prod.fst =
      (μ.bind fun f => G.questions.map fun q => (q, fun i => f i (q i))).map
        fun qa => decide (G.accepts qa.1 qa.2) := by
    rw [show ((Prover.independent P).run (G.oneRoundVerifier sampler encQ decA)
          (Prover.independent P).init).map Prod.fst =
        G.questions.bind fun q => μ.map fun f => decide (G.accepts q fun i => f i (q i)) by
      simp only [oneRoundVerifier, Prover.run_bind, Prover.run_sample, Prover.run_pure, hsampler,
        pmf_norm]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun q hq => ?_
      have hτ (i : Fin k) : (τ i).map (fun g => g (q i)) =
          (((P i).respond ((), encQ i (q i))).run (P i).init).map fun y => decA i y.1 := by
        have hqT : q i ∈ T i := Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hq)
        rw [PMF.map_comp,
          show ((fun g : Q i → A i => g (q i)) ∘ extS i) = fun g => g ⟨q i, hqT⟩ from
            funext fun g => by simp [extS, hqT]]
        exact Probability.PMF.piFintype_map_eval _ (⟨q i, hqT⟩ : {x : Q i // x ∈ T i})
      have hq' := congrArg (PMF.map fun a => decide (G.accepts q a))
        (run_queryPrefix_map_fst_eq_sample P encQ decA τ (fun i _ => decA i [])
          (Prover.independent P).init q hτ k le_rfl)
      rw [PMF.map_comp, PMF.map_comp] at hq'
      exact hq']
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact PMF.bind_comm _ _ _
  refine (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) G.value_nonneg).mpr ?_
  rw [hlaw, Cslib.Probability.PMF.map_decide_apply_true]
  exact G.winProb_shared_le_value μ fun i x f => f i x

/-- **One-round `MIP` completeness**: when question encodings are injective and answer decoders
have right inverses, an optimal deterministic strategy yields a stateless independent prover family
achieving `acceptProb = ENNReal.ofReal G.value`. -/
theorem exists_prover_acceptProb_oneRoundVerifier_eq_value {k : ℕ} {Q A : Fin k → Type}
    (G : KPlayerGame (Fin k) Q A) [∀ q a, Decidable (G.accepts q a)]
    (sampler : ProbComp (∀ i : Fin k, Q i)) (hsampler : ProbComp.eval sampler = G.questions)
    (encQ : ∀ i : Fin k, Q i → List Bool) (hEncQ : ∀ i, Function.Injective (encQ i))
    (decA : ∀ i : Fin k, List Bool → A i) (encA : ∀ i : Fin k, A i → List Bool)
    (hDecA : ∀ i a, decA i (encA i a) = a) :
    ∃ P : Fin k → Prover Unit,
      acceptProb (G.oneRoundVerifier sampler encQ decA) (Prover.independent P) =
        ENNReal.ofReal G.value := by
  classical
  have : ∀ i : Fin k, Nonempty (A i) := fun i => ⟨decA i []⟩
  obtain ⟨f, hf⟩ := G.exists_winProb_eq_value_of_finite_support
    (hsampler ▸ ProbComp.eval_support_finite sampler)
  let P : Fin k → Prover Unit := fun i =>
    Prover.stateless fun msg =>
      Function.extend (encQ i) (fun x => encA i (f i x)) (fun _ => []) msg.2
  have hpure : ∀ (m : ℕ) (hm : m ≤ k),
      sampleStrategies (fun i => PMF.pure (f i)) f m hm = PMF.pure f := fun m =>
    Nat.rec (fun _ => rfl) (fun m ih hm => by
      simp only [sampleStrategies, ih (Nat.le_of_succ_le hm), PMF.pure_bind, PMF.pure_map,
        Function.update_eq_self]) m
  refine ⟨P, ?_⟩
  rw [acceptProb, ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  congr 1
  have hlaw : ((Prover.independent P).run (G.oneRoundVerifier sampler encQ decA)
        (Prover.independent P).init).map Prod.fst =
      G.questions.map fun q => decide (G.accepts q fun i => f i (q i)) := by
    simp only [oneRoundVerifier, Prover.run_bind, Prover.run_sample, Prover.run_pure, hsampler,
      pmf_norm]
    refine congrArg (PMF.bind G.questions) (funext fun q => ?_)
    have hτ (i : Fin k) : (PMF.pure (f i)).map (fun g => g (q i)) =
        (((P i).respond ((), encQ i (q i))).run (P i).init).map fun y => decA i y.1 := by
      simp only [P, Prover.stateless, StateT.run, PMF.pure_map, (hEncQ i).extend_apply, hDecA]
    have hq := congrArg (PMF.map fun a => decide (G.accepts q a))
      (run_queryPrefix_map_fst_eq_sample P encQ decA (fun i => PMF.pure (f i)) f
        (Prover.independent P).init q hτ k le_rfl)
    rw [hpure k le_rfl, PMF.map_comp, PMF.pure_map, PMF.pure_map] at hq
    exact hq
  rw [hlaw, Cslib.Probability.PMF.map_decide_apply_true, ← hf, winProb_eq]

end MIPBridge

/-! ### Canonical multiplayer benchmarks: GHZ game and `k`-player anti-correlation game -/

section Benchmarks

/-- The four supported question triples of the three-player GHZ game ([Mermin][Mermin1990];
[Dinur, Harsha, Venkat, and Yuen, Section 1.2, p. 8][DinurHarshaVenkatYuen2017]):
`(1,0,0)`, `(0,1,0)`, `(0,0,1)`, and `(1,1,1)`. -/
def ghzQuestion : Fin 4 → (Fin 3 → Bool)
  | ⟨0, _⟩ => ![true, false, false]
  | ⟨1, _⟩ => ![false, true, false]
  | ⟨2, _⟩ => ![false, false, true]
  | ⟨3, _⟩ => ![true, true, true]

/-- First GHZ question triple: `(true, false, false)`. -/
@[simp, scoped grind =]
theorem ghzQuestion_zero : ghzQuestion 0 = ![true, false, false] := by
  rw [ghzQuestion.eq_def]

/-- Second GHZ question triple: `(false, true, false)`. -/
@[simp, scoped grind =]
theorem ghzQuestion_one : ghzQuestion 1 = ![false, true, false] := by
  rw [ghzQuestion.eq_def]

/-- Third GHZ question triple: `(false, false, true)`. -/
@[simp, scoped grind =]
theorem ghzQuestion_two : ghzQuestion 2 = ![false, false, true] := by
  rw [ghzQuestion.eq_def]

/-- Fourth GHZ question triple: `(true, true, true)`. -/
@[simp, scoped grind =]
theorem ghzQuestion_three : ghzQuestion 3 = ![true, true, true] := by
  rw [ghzQuestion.eq_def]

/-- `ghzQuestion` is injective. -/
theorem ghzQuestion_injective : Function.Injective ghzQuestion := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd (congrFun h 0) (by decide)
    | exact absurd (congrFun h 1) (by decide)

/-- The **three-player GHZ game** ([Mermin][Mermin1990];
[Dinur, Harsha, Venkat, and Yuen, Section 1.2, p. 8][DinurHarshaVenkatYuen2017]): questions are
drawn uniformly from `{(1,0,0), (0,1,0), (0,0,1), (1,1,1)}` and bit answers `(a, b, c)` are
accepted iff `a ⊕ b ⊕ c = x ∧ y ∧ z`. -/
noncomputable def ghzGame : KPlayerGame (Fin 3) (fun _ => Bool) (fun _ => Bool) where
  questions := (Probability.PMF.uniformOfFintype (Fin 4)).map ghzQuestion
  accepts q a := xor (xor (a 0) (a 1)) (a 2) = (q 0 && q 1 && q 2)

/-- Question law of `ghzGame`. -/
@[scoped grind =]
theorem ghzGame_questions :
    ghzGame.questions = (Probability.PMF.uniformOfFintype (Fin 4)).map ghzQuestion := by
  rw [ghzGame]

/-- Acceptance predicate of `ghzGame`. -/
@[simp, scoped grind =]
theorem ghzGame_accepts (q a : Fin 3 → Bool) :
    ghzGame.accepts q a ↔ xor (xor (a 0) (a 1)) (a 2) = (q 0 && q 1 && q 2) := by
  rw [ghzGame]

/-- Decidability of `ghzGame.accepts`. -/
instance (q a : Fin 3 → Bool) : Decidable (ghzGame.accepts q a) :=
  decidable_of_iff (xor (xor (a 0) (a 1)) (a 2) = (q 0 && q 1 && q 2)) (ghzGame_accepts q a).symm

/-- Each of the four GHZ question triples has probability `1 / 4`. -/
@[simp, scoped grind =]
theorem ghzGame_questions_apply (i : Fin 4) :
    ghzGame.questions (ghzQuestion i) = (4 : ℝ≥0∞)⁻¹ := by
  rw [ghzGame_questions, Cslib.Probability.PMF.map_apply_of_injective _ ghzQuestion_injective i,
    Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat]

/-- Support characterization of `ghzGame`: odd-parity triples `q 0 ⊕ q 1 ⊕ q 2 = true`. -/
theorem mem_support_ghzGame_iff (q : Fin 3 → Bool) :
    q ∈ ghzGame.questions.support ↔ xor (xor (q 0) (q 1)) (q 2) = true := by
  rw [ghzGame_questions, PMF.support_map, Set.mem_image]
  constructor
  · rintro ⟨i, -, rfl⟩
    fin_cases i <;> decide
  · intro hodd
    have hex : ∃ i : Fin 4, ghzQuestion i = q := by
      have hq : q = ![q 0, q 1, q 2] := funext fun j => by fin_cases j <;> rfl
      rw [hq]
      cases h0 : q 0 <;> cases h1 : q 1 <;> cases h2 : q 2 <;> simp [h0, h1, h2] at hodd
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨3, rfl⟩
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, by simp, hi⟩

/-- The all-`false` strategy wins `ghzGame` with probability `3 / 4`. -/
theorem winProb_ghzGame_const : ghzGame.winProb (fun _ _ => false) = 3 / 4 := by
  rw [winProb_eq, ghzGame_questions, PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fin.sum_univ_four]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, ghzGame_accepts, ghzQuestion,
    Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv]
  norm_num

/-- Every deterministic strategy for `ghzGame` loses on at least one of the four triples, so its
winning probability is at most `3 / 4`. -/
theorem winProb_ghzGame_le (f : Fin 3 → Bool → Bool) : ghzGame.winProb f ≤ 3 / 4 := by
  have hex : ∃ i : Fin 4, ¬ ghzGame.accepts (ghzQuestion i) (fun j => f j (ghzQuestion i j)) := by
    by_contra hall
    push Not at hall
    have h0 : (f 0 true ^^ f 1 false ^^ f 2 false) = false := (ghzGame_accepts _ _).mp (hall 0)
    have h1 : (f 0 false ^^ f 1 true ^^ f 2 false) = false := (ghzGame_accepts _ _).mp (hall 1)
    have h2 : (f 0 false ^^ f 1 false ^^ f 2 true) = false := (ghzGame_accepts _ _).mp (hall 2)
    have h3 : (f 0 true ^^ f 1 true ^^ f 2 true) = true := (ghzGame_accepts _ _).mp (hall 3)
    revert h0 h1 h2 h3
    generalize f 0 false = a0
    generalize f 0 true = a1
    generalize f 1 false = b0
    generalize f 1 true = b1
    generalize f 2 false = c0
    generalize f 2 true = c1
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases c0 <;> cases c1 <;> decide
  obtain ⟨i, hi⟩ := hex
  have hle := ghzGame.winProb_le_one_sub_of_not_accepts f hi
  rw [ghzGame_questions_apply i, ENNReal.toReal_inv] at hle
  norm_num at hle
  linarith

/-- **Classical value of the GHZ game** ([Mermin][Mermin1990];
[Dinur, Harsha, Venkat, and Yuen, Section 1.2, p. 8][DinurHarshaVenkatYuen2017]):
`ghzGame.value = 3 / 4`. -/
@[simp, scoped grind =]
theorem value_ghzGame : ghzGame.value = 3 / 4 :=
  le_antisymm (ghzGame.value_le (by norm_num) winProb_ghzGame_le)
    (winProb_ghzGame_const ▸ ghzGame.winProb_le_value _)

/-- The GHZ game does not have complete support (for example `(false, false, false)` has zero
probability). -/
theorem not_hasCompleteSupport_ghzGame : ¬ ghzGame.HasCompleteSupport := by
  intro hcs
  have h := (mem_support_ghzGame_iff (fun _ => false)).mp (ghzGame.hasCompleteSupport_iff.mp hcs _)
  simp at h

/-- The GHZ game is not a free game. -/
theorem not_isFreeGame_ghzGame : ¬ ghzGame.IsFreeGame := by
  intro hfree
  have h0 : ghzGame.questions (fun _ => false) = 0 := by
    rw [PMF.apply_eq_zero_iff, mem_support_ghzGame_iff]
    decide
  have hfac := hfree.questions_apply (fun _ => false)
  rw [h0] at hfac
  have hmarg (j : Fin 3) : (ghzGame.questions.map fun x => x j) false ≠ 0 := by
    rw [← PMF.mem_support_iff, PMF.support_map]
    fin_cases j <;>
      first
      | exact ⟨ghzQuestion 1, (mem_support_ghzGame_iff _).mpr (by decide), rfl⟩
      | exact ⟨ghzQuestion 0, (mem_support_ghzGame_iff _).mpr (by decide), rfl⟩
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => hmarg j) hfac.symm

/-- Weight-`(k - 1)` binary query tuple with `false` at coordinate `ℓ` and `true` elsewhere
([Holmgren and Yang, ECCC TR18-121, Section 4, Definition 4.2][HolmgrenYang2019]). -/
def antiCorrelationQuestion {k : ℕ} (ℓ : Fin k) : Fin k → Bool :=
  fun i => decide (i ≠ ℓ)

/-- Coordinate evaluation of `antiCorrelationQuestion`: `false` at `ℓ` and `true` elsewhere. -/
@[simp, scoped grind =]
theorem antiCorrelationQuestion_apply {k : ℕ} (ℓ i : Fin k) :
    antiCorrelationQuestion ℓ i = decide (i ≠ ℓ) := by
  rw [antiCorrelationQuestion]

/-- `antiCorrelationQuestion` is injective. -/
theorem antiCorrelationQuestion_injective {k : ℕ} :
    Function.Injective (antiCorrelationQuestion (k := k)) := by
  intro ℓ₁ ℓ₂ h
  have h1 := congrFun h ℓ₁
  simp only [antiCorrelationQuestion, ne_eq, not_true_eq_false, decide_false, Bool.false_eq,
    decide_eq_false_iff_not, not_not] at h1
  exact h1

/-- The **`k`-player anti-correlation game**
([Holmgren and Yang, ECCC TR18-121, Section 4, Definition 4.2][HolmgrenYang2019]; at `k = 3`,
equivalent up to question-bit negation and `Fin 2 ≃ Bool` to the unrefereed ECCC preprint
[Mittal, TR26-372, Appendix A, Definition A.1][Mittal2026]): the verifier picks `ℓ : Fin k`
uniformly, sends `false` to player `ℓ` and `true` to all other players, and accepts answers in
`Fin (k - 1)` iff all distinct players receiving `true` give distinct answers. -/
noncomputable def antiCorrelationGame (k : ℕ) [NeZero k] :
    KPlayerGame (Fin k) (fun _ => Bool) (fun _ => Fin (k - 1)) where
  questions := (Probability.PMF.uniformOfFintype (Fin k)).map antiCorrelationQuestion
  accepts q a := ∀ i j : Fin k, i ≠ j → q i = true → q j = true → a i ≠ a j

/-- Question law of `antiCorrelationGame k`. -/
@[scoped grind =]
theorem antiCorrelationGame_questions (k : ℕ) [NeZero k] :
    (antiCorrelationGame k).questions =
      (Probability.PMF.uniformOfFintype (Fin k)).map antiCorrelationQuestion := by
  rw [antiCorrelationGame]

/-- Acceptance predicate of `antiCorrelationGame k`. -/
@[simp]
theorem antiCorrelationGame_accepts (k : ℕ) [NeZero k]
    (q : Fin k → Bool) (a : Fin k → Fin (k - 1)) :
    (antiCorrelationGame k).accepts q a ↔
      ∀ i j : Fin k, i ≠ j → q i = true → q j = true → a i ≠ a j := by
  rw [antiCorrelationGame]

/-- Each supported query `antiCorrelationQuestion ℓ` has probability `1 / k`. -/
@[simp, scoped grind =]
theorem antiCorrelationGame_questions_apply (k : ℕ) [NeZero k] (ℓ : Fin k) :
    (antiCorrelationGame k).questions (antiCorrelationQuestion ℓ) = (k : ℝ≥0∞)⁻¹ := by
  rw [antiCorrelationGame_questions,
    Cslib.Probability.PMF.map_apply_of_injective _ antiCorrelationQuestion_injective ℓ,
    Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]

/-- Support characterization of `antiCorrelationGame k`. -/
theorem mem_support_antiCorrelationGame_iff (k : ℕ) [NeZero k] (q : Fin k → Bool) :
    q ∈ (antiCorrelationGame k).questions.support ↔ ∃ ℓ : Fin k, q = antiCorrelationQuestion ℓ := by
  rw [antiCorrelationGame_questions, PMF.support_map, Set.mem_image]
  simp [eq_comm]

/-- By the pigeonhole principle on `Fin k → Fin (k - 1)`, every deterministic strategy for
`antiCorrelationGame k` wins on at most `2` of the `k` queries, so its winning probability is at
most `2 / k`. -/
theorem winProb_antiCorrelationGame_le (k : ℕ) [NeZero k]
    (f : Fin k → Bool → Fin (k - 1)) :
    (antiCorrelationGame k).winProb f ≤ 2 / (k : ℝ) := by
  classical
  have hpos := NeZero.pos k
  have hlt : Fintype.card (Fin (k - 1)) < Fintype.card (Fin k) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨i₀, j₀, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin k => f i true) hlt
  rw [winProb_eq, antiCorrelationGame_questions, PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hsub : (Finset.univ.filter fun ℓ : Fin k => (antiCorrelationGame k).accepts
      (antiCorrelationQuestion ℓ) (fun i => f i (antiCorrelationQuestion ℓ i))) ⊆ {i₀, j₀} := by
    intro ℓ hℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, antiCorrelationGame_accepts] at hℓ
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hi : antiCorrelationQuestion ℓ i₀ = true := by simp [Ne.symm hnot.1]
    have hj : antiCorrelationQuestion ℓ j₀ = true := by simp [Ne.symm hnot.2]
    have hneq := hℓ i₀ j₀ hne hi hj
    rw [hi, hj] at hneq
    exact hneq heq
  rw [show (∑ ℓ : Fin k, if ℓ ∈ antiCorrelationQuestion ⁻¹'
      {q | (antiCorrelationGame k).accepts q fun i => f i (q i)} then
      (Probability.PMF.uniformOfFintype (Fin k) ℓ).toReal else 0) =
      ((Finset.univ.filter fun ℓ : Fin k => (antiCorrelationGame k).accepts
        (antiCorrelationQuestion ℓ) (fun i => f i (antiCorrelationQuestion ℓ i))).card : ℝ) /
        (k : ℝ) by
    rw [← Finset.sum_filter]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Probability.PMF.uniformOfFintype_apply,
      Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv]]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_le_two) (Nat.cast_nonneg k)

/-- **Exact classical value of the `k`-player anti-correlation game** for all `k ≥ 2`:
`(antiCorrelationGame k).value = 2 / k`. -/
theorem value_antiCorrelationGame (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    (antiCorrelationGame k).value = 2 / (k : ℝ) := by
  classical
  refine le_antisymm
    ((antiCorrelationGame k).value_le (by positivity) (winProb_antiCorrelationGame_le k)) ?_
  let f : Fin k → Bool → Fin (k - 1) :=
    fun i _ => ⟨if i.val = 0 then 0 else i.val - 1, by split_ifs <;> omega⟩
  have hwin (ℓ : Fin k) (hℓ : ℓ.val < 2) : (antiCorrelationGame k).accepts
      (antiCorrelationQuestion ℓ) (fun i => f i (antiCorrelationQuestion ℓ i)) := by
    rw [antiCorrelationGame_accepts]
    intro i j hij hi hj hEq
    simp only [antiCorrelationQuestion_apply, decide_eq_true_eq] at hi hj
    have hi' : i.val ≠ ℓ.val := fun h => hi (Fin.ext h)
    have hj' : j.val ≠ ℓ.val := fun h => hj (Fin.ext h)
    have hval := congrArg Fin.val hEq
    dsimp only [f] at hval
    split_ifs at hval <;> exact hij (Fin.ext (by omega))
  have hge : 2 / (k : ℝ) ≤ (antiCorrelationGame k).winProb f := by
    rw [winProb_eq, antiCorrelationGame_questions, PMF.toOuterMeasure_map_apply,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hne01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin k)))
      (f := fun ℓ : Fin k =>
        if ℓ ∈ antiCorrelationQuestion ⁻¹'
            {q | (antiCorrelationGame k).accepts q fun i => f i (q i)} then
          (Probability.PMF.uniformOfFintype (Fin k) ℓ).toReal else 0)
      (fun _ _ _ => by split_ifs <;> positivity)
    rw [Finset.sum_pair hne01] at hsum_le
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hwin ⟨0, by omega⟩ (by simp),
      hwin ⟨1, by omega⟩ (by simp), ↓reduceIte, Probability.PMF.uniformOfFintype_apply,
      Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast] at hsum_le ⊢
    linarith [show (k : ℝ)⁻¹ + (k : ℝ)⁻¹ = 2 / (k : ℝ) by ring]
  exact hge.trans ((antiCorrelationGame k).winProb_le_value f)

/-- Classical value of the three-player anti-correlation game is `2 / 3`
([Holmgren and Yang, Section 4][HolmgrenYang2019]; unrefereed ECCC preprint
[Mittal, TR26-372, Appendix A][Mittal2026]). -/
@[simp, scoped grind =]
theorem value_antiCorrelationGame_three : (antiCorrelationGame 3).value = 2 / 3 := by
  simpa using value_antiCorrelationGame 3 (by omega)

end Benchmarks

/-! ### Inline non-vacuity and boundary witnesses -/

section BoundaryWitnesses

/-- Non-vacuity witness exercising the `k = 2` bridge (`ofTwoProverGame` + Holenstein transfer),
the `KPlayerXORGame` bridge (`ofKPlayerXORGame`), GHZ anchoring, and the `k = 2` vs `k = 3`
anti-correlation boundary. -/
private example (n : ℕ) :
    let G2 : TwoProverGame Bool Bool Bool Bool :=
      { questions := Probability.PMF.uniformOfFintype (Bool × Bool)
        accepts := fun x y a b => xor a b = (x && y) }
    let Ψ : KPlayerXORGame 2 3 (fun _ => Bool) :=
      { questions := ghzGame.questions
        target := fun q => if q 0 && q 1 && q 2 then 1 else 0 }
    ((ofTwoProverGame G2).pow n).value ≤
      (1 - (1 - (ofTwoProverGame G2).value) ^ 3 / 6000) ^
        ((n : ℝ) / Real.logb 2 (2 * 2)) ∧
    ((ofKPlayerXORGame Ψ).pow n).value = Ψ.powValue n ∧
    (antiCorrelationGame 2).value = 1 ∧
    (antiCorrelationGame 3).value = 2 / 3 ∧
    (ghzGame.anchored ⟨1 / 2, by norm_num, by norm_num⟩).value = 31 / 32 := by
  intro G2 Ψ
  refine ⟨by simpa only [Fintype.card_bool, Nat.cast_ofNat] using
      value_pow_le_twoPlayer (ofTwoProverGame G2) (by decide) n,
    value_pow_ofKPlayerXORGame Ψ n,
    by norm_num [value_antiCorrelationGame 2 (by omega)], value_antiCorrelationGame_three,
    by norm_num [ghzGame.value_anchored, value_ghzGame, Fintype.card_fin]⟩

/-- Non-vacuity witness exercising `oneRoundVerifier` soundness and completeness on `ghzGame`
with a concrete `ProbComp` sampler and injective encodings. -/
private example :
    let sampler : ProbComp (Fin 3 → Bool) := ghzQuestion <$> ProbComp.unifFin 3
    let encQ : ∀ _ : Fin 3, Bool → List Bool := fun _ b => [b]
    let decA : ∀ _ : Fin 3, List Bool → Bool := fun _ w => w.headD false
    (∀ P : Fin 3 → Prover Unit,
      acceptProb (ghzGame.oneRoundVerifier sampler encQ decA) (Prover.independent P) ≤
        ENNReal.ofReal (3 / 4)) ∧
    (∃ P : Fin 3 → Prover Unit,
      acceptProb (ghzGame.oneRoundVerifier sampler encQ decA) (Prover.independent P) =
        ENNReal.ofReal (3 / 4)) := by
  intro sampler encQ decA
  have hsampler : ProbComp.eval sampler = ghzGame.questions := by
    simp only [sampler, ghzGame_questions, ProbComp.eval_map, ProbComp.eval_unifFin]
  refine ⟨fun P => by simpa only [value_ghzGame] using
      ghzGame.acceptProb_oneRoundVerifier_le_value sampler hsampler encQ decA P, by
    simpa only [value_ghzGame] using
      ghzGame.exists_prover_acceptProb_oneRoundVerifier_eq_value sampler hsampler encQ
        (fun _ _ _ h => (List.cons.inj h).left) decA (fun _ b => [b]) (fun _ _ => rfl)⟩

end BoundaryWitnesses

end Cslib.PCP.KPlayerGame
