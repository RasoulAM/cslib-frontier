/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSig.Defs
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSig.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.Negligible

/-!
# Unsalted Preprocessing Attack, Salted Separation, and Non-Vacuity for Blind Signatures

Without a per-key public salt (`Salt = Unit`), an offline preprocessing adversary knowing the
random oracle `H` stores the signatures `(f pk).symm (H ((), m0))` on a fixed message `m0` for every
public key whenever `|PK -> G| <= 2 ^ S`, and wins the one-more unforgeability game with exact
probability `1` using zero signer queries and zero online random-oracle queries.

With a public salt `a <- BitString 16`, every `(8, 0)`-`AI-ROM` adversary making no signer queries
wins with probability strictly below `1 / 4` over every keyed bijection on
`G8 = Multiplicative (Fin 8 -> ZMod 2)`. This salted bound is unconditional: an inverter making no
chosen-target oracle queries wins the one-more inversion experiment with probability at most
`1 / |X|` (`ctiExp_le_of_isQueryBounded_zero`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedBlindSig.unsaltedBlindSigForgeAdversary`: the zero-query unsalted
  preprocessing one-more forger.

## Main results

* `Cslib.Crypto.AIROM.SaltedBlindSig.ctiExp_le_of_isQueryBounded_zero`: zero-query inverters win
  the chosen-target one-more inversion experiment with probability at most `1 / |X|`.
* `Cslib.Crypto.AIROM.SaltedBlindSig.succProbability_unsaltedBlindSigForgeAdversary_eq_one`:
  exact probability-`1` unsalted one-more forgery.
* `Cslib.Crypto.AIROM.SaltedBlindSig.salted_vs_unsalted_blindSig_separation`: concrete separation
  witness (`>= 1 / 2` unsalted vs `< 1 / 4` salted).
-/

namespace Cslib.Crypto.AIROM.SaltedBlindSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Zero-Query Chosen-Target Inversion -/

private theorem uniformOracle_ctiWin_le {PK L X : Type} [Fintype L] [DecidableEq L] [Fintype X]
    [Nonempty X] [DecidableEq X] (fwd : PK → X → X) (pk : PK) (n : ℕ) (out : List (L × X)) :
    ((uniformOracle L X).bind fun t => PMF.pure (ctiWin fwd pk t n out)) true ≤
      (Fintype.card X : ℝ≥0∞)⁻¹ := by
  cases out with
  | nil => simp [ctiWin]
  | cons p rest =>
    obtain ⟨l0, x0⟩ := p
    have hsub : (fun t => ctiWin fwd pk t n ((l0, x0) :: rest)) ⁻¹' {true} ⊆
        {t | ∀ x ∈ ({l0} : Finset L), t x = (fun _ => fwd pk x0) x} := by
      intro t ht
      simp only [Set.mem_preimage, Set.mem_singleton_iff, ctiWin, List.all_cons, Bool.and_eq_true,
        decide_eq_true_eq] at ht
      obtain ⟨_, h0, _⟩ := ht
      simp [h0.symm]
    have hcyl := uniformOracle_cylinder_toReal (D := L) (R := X) {l0} (fun _ => fwd pk x0)
    rw [Finset.card_singleton, pow_one, one_div] at hcyl
    rw [show ((uniformOracle L X).bind fun t => PMF.pure (ctiWin fwd pk t n ((l0, x0) :: rest))) =
        (uniformOracle L X).map (fun t => ctiWin fwd pk t n ((l0, x0) :: rest)) from rfl,
      ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    refine ((uniformOracle L X).toOuterMeasure.mono hsub).trans_eq ?_
    change (uniformOracle L X).toOuterMeasure {t | ∀ x ∈ ({l0} : Finset L), t x = fwd pk x0} = _
    rw [← ENNReal.ofReal_toReal (Probability.PMF.toOuterMeasure_ne_top _ _), hcyl,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]

/-- An inverter making no chosen-target oracle queries wins the chosen-target one-more inversion
experiment with probability at most `1 / |X|`: its output is independent of the uniform targets. -/
public theorem ctiExp_le_of_isQueryBounded_zero {PK L X κ : Type} [Fintype PK] [Nonempty PK]
    [Fintype L] [DecidableEq L] [Fintype X] [Nonempty X] [DecidableEq X]
    (f : PK → X ≃ X) (ρ : PMF κ)
    {R : κ → PK → ProbOracleComp (fun _ : L ⊕ X => X) (List (L × X))}
    (hR : ∀ k pk, (R k pk).IsQueryBounded 0) :
    (Game.succProbability (ctiExp f ρ R) : ℝ) ≤ 1 / (Fintype.card X : ℝ) := by
  have hin (k : κ) (pk : PK) : ((uniformOracle L X).bind fun t =>
      ProbComp.eval (((R k pk).runState (ctiOracle f pk t)).run 0 >>= fun z =>
        pure (ctiWin (fun pk x => f pk x) pk t z.2 z.1))) true ≤ (Fintype.card X : ℝ≥0∞)⁻¹ := by
    let t0 : L → X := fun _ => Classical.arbitrary X
    have hν (t : L → X) : ProbComp.eval (((R k pk).runState (ctiOracle f pk t)).run 0) =
        ProbComp.eval (((R k pk).runState (ctiOracle f pk t0)).run 0) := by
      rw [eval_runState, eval_runState]
      exact runWith_of_isQueryBounded_zero _ _ (hR k pk) 0
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, hν]
    rw [PMF.bind_comm]
    exact Probability.PMF.bind_apply_le_on_support _ fun z _ =>
      uniformOracle_ctiWin_le (fun pk x => f pk x) pk z.2 z.1
  have hall : ctiExp f ρ R true ≤ (Fintype.card X : ℝ≥0∞)⁻¹ := by
    unfold ctiExp
    exact Probability.PMF.bind_apply_le_on_support _ fun k _ =>
      Probability.PMF.bind_apply_le_on_support _ fun pk _ => hin k pk
  rw [Game.coe_succProbability, one_div]
  refine (ENNReal.toReal_mono (by simp) hall).trans_eq ?_
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-! ### Unsalted Preprocessing Attack -/

private noncomputable def unsaltedBlindSigEmb {PK G : Type} [Fintype PK] [DecidableEq PK]
    [Fintype G] {S : ℕ} (hS : Fintype.card (PK → G) ≤ 2 ^ S) : (PK → G) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using hS))

/-- Zero-query unsalted (`Salt = Unit`) preprocessing one-more forger: whenever
`|PK -> G| <= 2 ^ S`, `preprocess H` stores `pk |-> (f pk).symm (H ((), m0))`, and `online` outputs
the single precomputed forgery on `m0` with zero signer and zero random-oracle queries. -/
public noncomputable def unsaltedBlindSigForgeAdversary {PK M G State : Type} [Mul G]
    [Fintype PK] [DecidableEq PK] [Fintype G] [Nonempty G] (f : PK → G ≃* G) (m0 : M) {S : ℕ}
    (hS : Fintype.card (PK → G) ≤ 2 ^ S) :
    AIROMAdversary (Unit × M) G S (BlindSigChallenge PK Unit G State)
      (BlindSigQuery M G State) where
  preprocess H := unsaltedBlindSigEmb hS fun pk => (f pk).symm (H ((), m0))
  online σ c := pure (.forge [(m0, Function.invFun (unsaltedBlindSigEmb hS) σ c.pk)])

/-- `unsaltedBlindSigForgeAdversary` makes zero online random-oracle queries. -/
public theorem isQueryBounded_unsaltedBlindSigForgeAdversary {PK M G State : Type} [Mul G]
    [Fintype PK] [DecidableEq PK] [Fintype G] [Nonempty G] (f : PK → G ≃* G) (m0 : M) {S : ℕ}
    (hS : Fintype.card (PK → G) ≤ 2 ^ S) :
    (unsaltedBlindSigForgeAdversary (State := State) f m0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted One-More Forgery Break.** Without salt (`Salt = Unit`), whenever
`|PK -> G| <= 2 ^ S`, `unsaltedBlindSigForgeAdversary` outputs one valid forgery after zero signer
queries with exact probability `1`, for every signer-query budget `q`. -/
public theorem succProbability_unsaltedBlindSigForgeAdversary_eq_one {PK M G State : Type} [Mul G]
    [Fintype PK] [Nonempty PK] [DecidableEq PK] [Fintype M] [DecidableEq M]
    [Fintype G] [Nonempty G] [DecidableEq G]
    (f : PK → G ≃* G) (q : ℕ) (m0 : M) {S : ℕ} (hS : Fintype.card (PK → G) ≤ 2 ^ S) :
    Game.succProbability (blindSigGame (Salt := Unit) f q
      (unsaltedBlindSigForgeAdversary (State := State) f m0 hS)) = 1 := by
  have hgame : blindSigGame (Salt := Unit) f q
      (unsaltedBlindSigForgeAdversary (State := State) f m0 hS) = PMF.pure true := by
    unfold blindSigGame airomGame blindSigExp unsaltedBlindSigForgeAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun pk _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun u _ => ?_).trans
      (PMF.bind_const _ _)
    obtain ⟨⟩ := u
    rw [blindSigLoop]
    simp only [run_bind, run_pure, pure_bind, List.length_singleton, List.map_cons, List.map_nil,
      List.nodup_singleton, and_self, ↓reduceIte, blindSigVerifyAll, run_query,
      Function.leftInverse_invFun (unsaltedBlindSigEmb hS).injective _]
    simp
  rw [hgame]
  simp [Game.succProbability]

/-! ### Salted Separation -/

local notation "G8" => Multiplicative (Fin 8 → ZMod 2)

private theorem card_G8 : Fintype.card G8 = 2 ^ 8 := by
  simp [ZMod.card]

/-- **Salted vs. Unsalted Blind Signature Separation Witness.** For every keyed bijection
`f : Unit -> MulEquiv G8 G8` on `G8 = Multiplicative (Fin 8 -> ZMod 2)`, with messages in
`BitString 8`, `S = 8` advice bits, `q = 0` signer queries, and `T = 0` online random-oracle
queries: unsalted (`Salt = Unit`) blind signatures are one-more forged with probability `>= 1 / 2`
by `unsaltedBlindSigForgeAdversary`, whereas every `(8, 0)`-`AI-ROM` adversary against salted blind
signatures with `Salt = BitString 16` wins with probability strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_blindSig_separation (f : Unit → G8 ≃* G8) :
    (∃ hS : Fintype.card (Unit → G8) ≤ 2 ^ 8,
      (unsaltedBlindSigForgeAdversary (M := BitString 8) (State := Unit) f
        (fun _ => false) hS).IsQueryBounded 0 ∧
      1 / 2 ≤ (Game.succProbability (blindSigGame (Salt := Unit) f 0
        (unsaltedBlindSigForgeAdversary (M := BitString 8) (State := Unit) f
          (fun _ => false) hS)) : ℝ)) ∧
    (∀ {State : Type} (A : AIROMAdversary (BitString 16 × BitString 8) G8 8
        (BlindSigChallenge Unit (BitString 16) G8 State) (BlindSigQuery (BitString 8) G8 State)),
      A.IsQueryBounded 0 → (Game.succProbability (blindSigGame f 0 A) : ℝ) < 1 / 4) := by
  constructor
  · have hS : Fintype.card (Unit → G8) ≤ 2 ^ 8 := by simp
    refine ⟨hS, isQueryBounded_unsaltedBlindSigForgeAdversary f (fun _ : Fin 8 => false) hS, ?_⟩
    rw [succProbability_unsaltedBlindSigForgeAdversary_eq_one f 0 (fun _ : Fin 8 => false) hS]
    norm_num
  · intro State A hA
    have hInv (O : BitFixingOracle (BitString 16 × BitString 8) G8 12) (σ : BitString 8) :
        (Game.succProbability (ctiExp (fun pk => (f pk).toEquiv) (blindSigCoins O)
          (blindSigInverter 0 (A.online σ))) : ℝ) ≤ 1 / 256 := by
      refine (ctiExp_le_of_isQueryBounded_zero _ _ fun k pk =>
        (isQueryBounded_blindSigInverter (q := 0) (hA.online_bounded σ) k pk).mono
          (by norm_num)).trans_eq ?_
      rw [card_G8]
      norm_num
    have h := (airom_blindSig_le_two_of_cti_le (q := 0) (T := 0) (P := 12) (slack := 4) f A hA
      (by norm_num) (by norm_num) hInv).2
    have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

/-! ### Closed Non-Vacuity Witnesses -/

private theorem isQueryBounded_blindSigInverter_const {PK Salt M G State : Type}
    [DecidableEq Salt] (q : ℕ) (out : List (M × G)) (k : Salt × (Salt × M → G)) (pk : PK) :
    (blindSigInverter (State := State) q
      (fun _ => pure (BlindSigQuery.forge out)) k pk).IsQueryBounded 0 := by
  obtain ⟨a, H0⟩ := k
  simp only [blindSigInverter]
  rw [blindSigInvLoop]
  simpa using (OracleComp.IsCostBounded.pure out 0 :
    (pure out : ProbOracleComp (fun _ : M ⊕ G => G) (List (M × G))).IsQueryBounded 0)

/-- Closed `T = 1` concrete `AI-ROM` non-vacuity witness with `q = 1`, `S = 4`, `P = 32`,
`Salt = BitString 16`, and `eps = 1 / 256` from `ctiExp_le_of_isQueryBounded_zero`; the resulting
bound `2 * (32 / 2 ^ 16 + 1 / 256) + 1 / 16` is below `1 / 8 < 1`. -/
private example :
    let f : Unit → G8 ≃* G8 := fun _ => MulEquiv.refl _
    let A : AIROMAdversary (BitString 16 × BitString 4) G8 4
        (BlindSigChallenge Unit (BitString 16) G8 Unit) (BlindSigQuery (BitString 4) G8 Unit) :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (.forge [(fun _ => false, 1)]) }
    (Game.succProbability (blindSigGame f 1 A) : ℝ) ≤ 1 / 8 := by
  intro f A
  have h := (airom_blindSig_le_two_of_cti_le (q := 1) (T := 1) (P := 32) (slack := 4)
    (eps := 1 / 256) f A (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)
    (by norm_num) (by norm_num) fun O σ =>
      (ctiExp_le_of_isQueryBounded_zero _ _ (isQueryBounded_blindSigInverter_const 1 _)).trans_eq
        (by norm_num [card_G8])).2
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, h2pow] at h
  exact le_trans h (by norm_num)

/-- Closed `S = 0` pure-ROM non-vacuity witness: the junk-free corollary gives exactly the
`1 / 256` chosen-target bound. -/
private example :
    let f : Unit → G8 ≃* G8 := fun _ => MulEquiv.refl _
    let A : AIROMAdversary (BitString 16 × BitString 4) G8 0
        (BlindSigChallenge Unit (BitString 16) G8 Unit) (BlindSigQuery (BitString 4) G8 Unit) :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (.forge [(fun _ => false, 1)]) }
    (Game.succProbability (blindSigGame f 3 A) : ℝ) ≤ 1 / 256 := by
  intro f A
  exact rom_blindSig_le_of_cti_le f A fun O σ =>
      (ctiExp_le_of_isQueryBounded_zero _ _ (isQueryBounded_blindSigInverter_const 3 _)).trans_eq
        (by norm_num [card_G8])

/-- Closed `T = 1` asymptotic non-vacuity witness for `negligible_airom_blindSig_of_cti_le` with
`Salt n = BitString n`, `G n = Multiplicative (Fin n -> ZMod 2)`, `S n = n`, `q n = n`, `T n = 1`,
and `eps n = 1 / 2 ^ n`. -/
private example
    (f : ∀ n, Unit → Multiplicative (Fin n → ZMod 2) ≃* Multiplicative (Fin n → ZMod 2)) :
    let A (n : ℕ) : AIROMAdversary (BitString n × Unit) (Multiplicative (Fin n → ZMod 2)) n
        (BlindSigChallenge Unit (BitString n) (Multiplicative (Fin n → ZMod 2)) Unit)
        (BlindSigQuery Unit (Multiplicative (Fin n → ZMod 2)) Unit) :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (.forge [((), 1)]) }
    Negligible (fun n => Game.succProbability (blindSigGame (f n) n (A n))) := by
  intro A
  have hSalt : Negligible (fun n => ((n + 1 : ℕ) : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0)) := by
    have hle : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
        ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by simp [BitString]
    negligible using hle
  have hInv : Negligible (fun n : ℕ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) := by
    have hle : ∀ n : ℕ, (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun _ => le_rfl
    negligible using hle
  refine negligible_airom_blindSig_of_cti_le (T := fun _ => 1) (by fun_prop) (by fun_prop)
    hSalt hInv f A
    (.of_forall fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)
    (.of_forall fun n O σ => NNReal.coe_le_coe.mp ?_)
  refine (ctiExp_le_of_isQueryBounded_zero _ _ (isQueryBounded_blindSigInverter_const n _)).trans_eq
    ?_
  simp [ZMod.card]

end Cslib.Crypto.AIROM.SaltedBlindSig
