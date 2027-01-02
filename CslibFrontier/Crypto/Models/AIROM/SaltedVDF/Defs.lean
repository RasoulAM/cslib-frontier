/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Protocols.WesolowskiVDF

/-!
# Salted Random-Oracle Wesolowski VDF: Definitions and Experiments

Core definitions, salted completeness, query bounds, and security games for a salted random-oracle
Wesolowski-style Verifiable Delay Function built on
`Cslib.Crypto.Protocols.PietrzakVDF.eval` and `Cslib.Crypto.Protocols.WesolowskiVDF`:

* Evaluation: `PietrzakVDF.eval x t = x ^ (2 ^ t)`.
* Fiat-Shamir prime challenge: `l = lOf (H (a, (x, y, time)))`.
* Proof: `WesolowskiVDF.prove x t l = x ^ (2 ^ t / l)`.
* Verification: `WesolowskiVDF.verify x y pi t l` (with `Nat.powMod`-backed decidability).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedVDF.VdfStatement`, `Cslib.Crypto.AIROM.SaltedVDF.VdfClaim`,
  `Cslib.Crypto.AIROM.SaltedVDF.SaltedVdfDomain`, `Cslib.Crypto.AIROM.SaltedVDF.SaltedVdfOnline`,
  `Cslib.Crypto.AIROM.SaltedVDF.SaltedVdfAdversary`: structured statement/claim records and
  adversary interfaces.
* `Cslib.Crypto.AIROM.SaltedVDF.saltedVdfProve`,
  `Cslib.Crypto.AIROM.SaltedVDF.saltedVdfVerify`: salted random-oracle Wesolowski VDF
  evaluation, proving, and verification.
* `Cslib.Crypto.AIROM.SaltedVDF.saltedVdfSoundnessCheck`,
  `Cslib.Crypto.AIROM.SaltedVDF.saltedVdfSoundnessExperiment`,
  `Cslib.Crypto.AIROM.SaltedVDF.saltedVdfSoundnessGame`: adaptive cheating-prover soundness
  experiment and `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedVDF.saltedVdfDivisorHitCheck`,
  `Cslib.Crypto.AIROM.SaltedVDF.saltedVdfDivisorHitExperiment`,
  `Cslib.Crypto.AIROM.SaltedVDF.saltedVdfDivisorHitGame`: prime-challenge order-divisor hitting
  experiment and `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedVDF.plantTargetOracle`, `Cslib.Crypto.AIROM.SaltedVDF.vdfRootStage1`,
  `Cslib.Crypto.AIROM.SaltedVDF.vdfRootStage2`,
  `Cslib.Crypto.AIROM.SaltedVDF.saltedVdfAdaptiveRootGame`: two-stage adaptive-root extraction game
  committing to `u = y * (x ^ (2 ^ t))^-1` before sampling the fresh challenge `lStar`.

## Main results

* `Cslib.Crypto.AIROM.SaltedVDF.saltedVdfVerify_prove`: exact completeness for all `t, l : Nat`.
* `Cslib.Crypto.AIROM.SaltedVDF.isQueryBounded_saltedVdfSoundnessExperiment`,
  `Cslib.Crypto.AIROM.SaltedVDF.isQueryBounded_saltedVdfDivisorHitExperiment`: experiment query
  bounds (`T + 1`).
* `Cslib.Crypto.AIROM.SaltedVDF.succProbability_saltedVdfAdaptiveRootGame_const`: sanity and
  non-vacuity formula for constant adversaries in `saltedVdfAdaptiveRootGame`.
-/

namespace Cslib.Crypto.AIROM.SaltedVDF

open Cslib.Crypto.Protocols
open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Scheme Records and Adversary Types -/

/-- A Wesolowski VDF statement `(x, y, time)` hashed with the public salt to derive the Fiat-Shamir
challenge. -/
public structure VdfStatement (G Time : Type) where
  /-- Base group element `x`. -/
  x : G
  /-- Claimed VDF output `y`. -/
  y : G
  /-- Encoded delay parameter `time`. -/
  time : Time
  deriving DecidableEq

public instance {G Time : Type} [Fintype G] [Fintype Time] : Fintype (VdfStatement G Time) :=
  Fintype.ofEquiv (G × G × Time)
    { toFun := fun (x, y, time) => ⟨x, y, time⟩
      invFun := fun s => (s.x, s.y, s.time)
      left_inv := fun (_, _, _) => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- A cheating or honest prover's VDF output carrying a statement `stmt` and Wesolowski proof
`proof`. -/
public structure VdfClaim (G Time : Type) where
  /-- Statement `(x, y, time)` being proved. -/
  stmt : VdfStatement G Time
  /-- Wesolowski proof `pi = x ^ (2 ^ t / l)`. -/
  proof : G
  deriving DecidableEq

/-- Random oracle domain `Salt x VdfStatement G Time` for the salted Wesolowski VDF. -/
public abbrev SaltedVdfDomain (Salt G Time : Type) : Type :=
  Salt × VdfStatement G Time

/-- Online adversary for salted Wesolowski VDF games: receives public salt `a` and outputs a
`VdfClaim G Time`. -/
public abbrev SaltedVdfOnline (Salt G Time Chall : Type) : Type :=
  Salt → ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) (VdfClaim G Time)

/-- `(S, T)`-`AI-ROM` adversary for salted Wesolowski VDF games. -/
public abbrev SaltedVdfAdversary (Salt G Time Chall : Type) (S : ℕ) : Type :=
  AIROMAdversary (SaltedVdfDomain Salt G Time) Chall S Salt (VdfClaim G Time)

/-! ### Salted Random-Oracle Wesolowski VDF Operations -/

/-- Salted random-oracle Wesolowski VDF evaluation and proof generation under oracle `H` and public
salt `a`. -/
@[expose] public def saltedVdfProve {Salt G Time Chall : Type} [CommGroup G]
    (steps : Time → ℕ) (lOf : Chall → ℕ) (H : SaltedVdfDomain Salt G Time → Chall)
    (a : Salt) (x : G) (time : Time) : VdfClaim G Time :=
  let y := PietrzakVDF.eval x (steps time)
  let l := lOf (H (a, ⟨x, y, time⟩))
  ⟨⟨x, y, time⟩, WesolowskiVDF.prove x (steps time) l⟩

/-- Salted random-oracle Wesolowski VDF verification under oracle `H` and public salt `a` (backed by
`WesolowskiVDF.instDecidableVerify` using `Nat.powMod`). -/
@[expose] public def saltedVdfVerify {Salt G Time Chall : Type} [CommGroup G] [DecidableEq G]
    (steps : Time → ℕ) (lOf : Chall → ℕ) (H : SaltedVdfDomain Salt G Time → Chall)
    (a : Salt) (claim : VdfClaim G Time) : Bool :=
  decide (WesolowskiVDF.verify claim.stmt.x claim.stmt.y claim.proof (steps claim.stmt.time)
    (lOf (H (a, claim.stmt))))

/-- **Salted RO Completeness.** Honest salted Wesolowski proofs always pass `saltedVdfVerify`. -/
@[simp] public theorem saltedVdfVerify_prove {Salt G Time Chall : Type} [CommGroup G]
    [DecidableEq G] (steps : Time → ℕ) (lOf : Chall → ℕ)
    (H : SaltedVdfDomain Salt G Time → Chall) (a : Salt) (x : G) (time : Time) :
    saltedVdfVerify steps lOf H a (saltedVdfProve steps lOf H a x time) = true := by
  simp [saltedVdfVerify, saltedVdfProve, WesolowskiVDF.verify_prove]

/-! ### Adaptive Soundness, Prime-Divisor, and Adaptive-Root Experiments -/

/-- Single-salt adaptive soundness check: run `p` to obtain `claim`, query the Fiat-Shamir
challenge `c <- H (a, claim.stmt)`, and accept iff
`claim.stmt.y != PietrzakVDF.eval claim.stmt.x (steps t)` and `WesolowskiVDF.verify` holds. -/
@[expose] public noncomputable def saltedVdfSoundnessCheck {Salt G Time Chall : Type}
    [CommGroup G] [DecidableEq G] (steps : Time → ℕ) (lOf : Chall → ℕ) (a : Salt)
    (p : ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) (VdfClaim G Time)) :
    ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) Bool := do
  let claim ← p
  let c ← ProbOracleComp.query (a, claim.stmt)
  let t := steps claim.stmt.time
  return decide (claim.stmt.y ≠ PietrzakVDF.eval claim.stmt.x t ∧
    WesolowskiVDF.verify claim.stmt.x claim.stmt.y claim.proof t (lOf c))

/-- Adaptive soundness experiment for salted Wesolowski VDF: samples uniform public salt `a <- Salt`
and runs `saltedVdfSoundnessCheck steps lOf a (B a)`. -/
@[expose] public noncomputable def saltedVdfSoundnessExperiment {Salt G Time Chall : Type}
    [Fintype Salt] [Nonempty Salt] [CommGroup G] [DecidableEq G]
    (steps : Time → ℕ) (lOf : Chall → ℕ) (B : SaltedVdfOnline Salt G Time Chall) :
    ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  saltedVdfSoundnessCheck steps lOf a (B a)

/-- The `AI-ROM` adaptive soundness game for salted Wesolowski VDF. -/
@[expose] public noncomputable def saltedVdfSoundnessGame {Salt G Time Chall : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype Time] [DecidableEq Time]
    [Fintype Chall] [Nonempty Chall] {S : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ) (A : SaltedVdfAdversary Salt G Time Chall S) : Game :=
  airomGame (saltedVdfSoundnessExperiment steps lOf) A

/-- Single-salt prime-divisor hitting check: accepts iff
`claim.stmt.y != PietrzakVDF.eval claim.stmt.x t` and the Fiat-Shamir challenge
`lOf (H (a, claim.stmt))` divides
`orderOf (claim.stmt.y * (PietrzakVDF.eval claim.stmt.x t)^-1)`. -/
@[expose] public noncomputable def saltedVdfDivisorHitCheck {Salt G Time Chall : Type}
    [CommGroup G] [DecidableEq G] (steps : Time → ℕ) (lOf : Chall → ℕ) (a : Salt)
    (p : ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) (VdfClaim G Time)) :
    ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) Bool := do
  let claim ← p
  let c ← ProbOracleComp.query (a, claim.stmt)
  let t := steps claim.stmt.time
  return decide (claim.stmt.y ≠ PietrzakVDF.eval claim.stmt.x t ∧
    lOf c ∣ orderOf (claim.stmt.y * (PietrzakVDF.eval claim.stmt.x t)⁻¹))

/-- Prime-challenge order-divisor hitting experiment for salted Wesolowski VDF. -/
@[expose] public noncomputable def saltedVdfDivisorHitExperiment {Salt G Time Chall : Type}
    [Fintype Salt] [Nonempty Salt] [CommGroup G] [DecidableEq G]
    (steps : Time → ℕ) (lOf : Chall → ℕ) (B : SaltedVdfOnline Salt G Time Chall) :
    ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  saltedVdfDivisorHitCheck steps lOf a (B a)

/-- The `AI-ROM` prime-challenge order-divisor hitting game for salted Wesolowski VDF. -/
@[expose] public noncomputable def saltedVdfDivisorHitGame {Salt G Time Chall : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype Time] [DecidableEq Time]
    [Fintype Chall] [Nonempty Chall] {S : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ) (A : SaltedVdfAdversary Salt G Time Chall S) : Game :=
  airomGame (saltedVdfDivisorHitExperiment steps lOf) A

/-- `saltedVdfSoundnessExperiment` lifts a `T`-query prover to a `(T + 1)`-query experiment. -/
public theorem isQueryBounded_saltedVdfSoundnessExperiment {Salt G Time Chall : Type}
    [Fintype Salt] [Nonempty Salt] [CommGroup G] [DecidableEq G] {T : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ)
    {B : SaltedVdfOnline Salt G Time Chall} (hB : ∀ a, (B a).IsQueryBounded T) :
    (saltedVdfSoundnessExperiment steps lOf B).IsQueryBounded (T + 1) := by
  unfold saltedVdfSoundnessExperiment saltedVdfSoundnessCheck
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (hB a).bind fun claim =>
      (IsQueryBounded.query (a, claim.stmt)).bind fun _ => .pure _ 0).mono (by omega)

/-- `saltedVdfDivisorHitExperiment` lifts a `T`-query prover to a `(T + 1)`-query experiment. -/
public theorem isQueryBounded_saltedVdfDivisorHitExperiment {Salt G Time Chall : Type}
    [Fintype Salt] [Nonempty Salt] [CommGroup G] [DecidableEq G] {T : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ)
    {B : SaltedVdfOnline Salt G Time Chall} (hB : ∀ a, (B a).IsQueryBounded T) :
    (saltedVdfDivisorHitExperiment steps lOf B).IsQueryBounded (T + 1) := by
  unfold saltedVdfDivisorHitExperiment saltedVdfDivisorHitCheck
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (hB a).bind fun claim =>
      (IsQueryBounded.query (a, claim.stmt)).bind fun _ => .pure _ 0).mono (by omega)

/-! ### Two-Stage Adaptive-Root Extraction Game -/

/-- Deterministic oracle answering `H0` off salt `a`, `lStar` at `(a, sTarget)`, and `h` elsewhere
on salt `a`. -/
@[expose] public def plantTargetOracle {Salt G Time Chall : Type}
    [DecidableEq Salt] [DecidableEq G] [DecidableEq Time]
    (a : Salt) (H0 : SaltedVdfDomain Salt G Time → Chall)
    (h : VdfStatement G Time → Chall) (sTarget : VdfStatement G Time) (lStar : Chall) :
    SaltedVdfDomain Salt G Time → Chall :=
  fun q =>
    let (a', s') := q
    if a' ≠ a then H0 (a', s') else if s' = sTarget then lStar else h s'

/-- Stage 1 of the two-stage Wesolowski adaptive-root game: runs `p` against `H0` off salt `a` and
`h` on salt `a` until either the `targetIdx`-th distinct fresh salt-`a` query `(a, s)` arrives
(pausing before any challenge `lStar` is sampled) or `p` returns an unqueried `claim` when
`seen.length = targetIdx`. Returns `none` if `targetIdx` is not reached. -/
@[expose] public def vdfRootStage1 {Salt G Time Chall : Type}
    [DecidableEq Salt] [DecidableEq G] [DecidableEq Time]
    (a : Salt) (H0 : SaltedVdfDomain Salt G Time → Chall)
    (h : VdfStatement G Time → Chall) (targetIdx : ℕ) :
    ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) (VdfClaim G Time) →
    List (VdfStatement G Time) →
    ProbComp (Option (VdfStatement G Time × (Chall → ProbComp (VdfClaim G Time))))
  | .pure claim, seen =>
    if claim.stmt ∉ seen ∧ seen.length = targetIdx then
      pure (some (claim.stmt, fun _ => pure claim))
    else pure none
  | .liftBind q cont, seen =>
    match q with
    | .inl n => ProbComp.unifFin n >>= fun c => vdfRootStage1 a H0 h targetIdx (cont c) seen
    | .inr (a', s) =>
      if a' ≠ a then vdfRootStage1 a H0 h targetIdx (cont (H0 (a', s))) seen
      else if s ∈ seen then vdfRootStage1 a H0 h targetIdx (cont (h s)) seen
      else if seen.length = targetIdx then
        pure (some (s, fun lStar =>
          ProbOracleComp.run (cont lStar) fun q' => pure (plantTargetOracle a H0 h s lStar q')))
      else vdfRootStage1 a H0 h targetIdx (cont (h s)) (s :: seen)

/-- Stage 2 of the two-stage Wesolowski adaptive-root game: given Stage 1's committed statement `s`
(which fixes `u = s.y * (PietrzakVDF.eval s.x (steps s.time))^-1`) and continuation `resume`,
samples an independent uniform challenge `lStar <- Chall`, runs `claim <- resume lStar`, extracts
`w = claim.proof * (WesolowskiVDF.prove s.x (steps s.time) (lOf lStar))^-1`, and accepts iff
`u != 1 /\ w ^ (lOf lStar) = u`. -/
@[expose] public noncomputable def vdfRootStage2 {G Time Chall : Type}
    [CommGroup G] [DecidableEq G] [Fintype Chall] [Nonempty Chall]
    (steps : Time → ℕ) (lOf : Chall → ℕ)
    (out : Option (VdfStatement G Time × (Chall → ProbComp (VdfClaim G Time)))) :
    ProbComp Bool :=
  match out with
  | none => pure false
  | some (s, resume) => do
    let lStar ← $ᵗ Chall
    let claim ← resume lStar
    let t := steps s.time
    let u := s.y * (PietrzakVDF.eval s.x t)⁻¹
    let w := claim.proof * (WesolowskiVDF.prove s.x t (lOf lStar))⁻¹
    return decide (u ≠ 1 ∧ w ^ (lOf lStar) = u)

/-- Two-stage adaptive-root extraction game for salted Wesolowski VDF: samples uniform salt
`a <- Salt`, base oracle `H0 <- O.toPMF`, fresh salt-`a` slice `h <- uniformOracle`, and uniform
target query index `idx <- Fin (T + 1)`, runs Stage 1 (`vdfRootStage1`) to commit to a statement
`s` before `lStar` exists, and evaluates Stage 2 (`vdfRootStage2`) against fresh `lStar <- Chall`.
Carries no adversary efficiency class or inverter efficiency witness, so bounding it directly is a
reduction step rather than a standalone adaptive-root hardness assumption. -/
@[expose] public noncomputable def saltedVdfAdaptiveRootGame {Salt G Time Chall : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype Time] [DecidableEq Time]
    [Fintype Chall] [Nonempty Chall] {P : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ) (T : ℕ)
    (O : BitFixingOracle (SaltedVdfDomain Salt G Time) Chall P)
    (B : SaltedVdfOnline Salt G Time Chall) : Game :=
  (PMF.uniformOfFintype Salt).bind fun a =>
    O.toPMF.bind fun H0 =>
      (uniformOracle (VdfStatement G Time) Chall).bind fun h =>
        (PMF.uniformOfFintype (Fin (T + 1))).bind fun idx =>
          ProbComp.eval (vdfRootStage1 a H0 h idx.val (B a) [] >>= vdfRootStage2 steps lOf)

/-- Sanity and non-vacuity formula: a constant adversary outputting `claim` succeeds in
`saltedVdfAdaptiveRootGame` with probability `((T + 1) * |Chall|)^-1 * |{c | root succeeds}|`. -/
public theorem succProbability_saltedVdfAdaptiveRootGame_const {Salt G Time Chall : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype Time] [DecidableEq Time]
    [Fintype Chall] [Nonempty Chall] {P T : ℕ}
    (steps : Time → ℕ) (lOf : Chall → ℕ)
    (O : BitFixingOracle (SaltedVdfDomain Salt G Time) Chall P) (claim : VdfClaim G Time) :
    (Game.succProbability (saltedVdfAdaptiveRootGame steps lOf T O
      fun _ => pure claim) : ℝ) =
      (((Finset.univ.filter fun c : Chall =>
        let t := steps claim.stmt.time
        let u := claim.stmt.y * (PietrzakVDF.eval claim.stmt.x t)⁻¹
        let w := claim.proof * (WesolowskiVDF.prove claim.stmt.x t (lOf c))⁻¹
        u ≠ 1 ∧ w ^ (lOf c) = u).card : ℕ) : ℝ) /
        (((T + 1 : ℕ) : ℝ) * (Fintype.card Chall : ℝ)) := by
  let t := steps claim.stmt.time
  let u := claim.stmt.y * (PietrzakVDF.eval claim.stmt.x t)⁻¹
  let ok (c : Chall) : Prop :=
    u ≠ 1 ∧ (claim.proof * (WesolowskiVDF.prove claim.stmt.x t (lOf c))⁻¹) ^ lOf c = u
  have hinner (a : Salt) (H0 : SaltedVdfDomain Salt G Time → Chall)
      (h : VdfStatement G Time → Chall) :
      ((PMF.uniformOfFintype (Fin (T + 1))).bind fun idx =>
        ProbComp.eval (vdfRootStage1 a H0 h idx.val (pure claim) [] >>= vdfRootStage2 steps lOf))
        true = ((T + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          ((Finset.univ.filter fun c : Chall => ok c).card : ℝ≥0∞) *
          (Fintype.card Chall : ℝ≥0∞)⁻¹ := by
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (0 : Fin (T + 1))]
    · have hst1 : vdfRootStage1 a H0 h 0 (pure claim) [] =
          pure (some (claim.stmt, fun _ => pure claim)) := by
        change vdfRootStage1 a H0 h 0 (.pure claim) [] = _
        simp [vdfRootStage1]
      rw [Fin.val_zero, hst1, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, vdfRootStage2, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_apply, PMF.pure_apply, tsum_fintype,
        pure_bind, eq_comm (a := true), decide_eq_true_eq, ← Finset.mul_sum, Finset.sum_boole]
      rw [mul_left_comm, mul_comm ((Fintype.card Chall : ℝ≥0∞)⁻¹)]
    · intro idx _ hne
      have hval : idx.val ≠ 0 := fun h0 => hne (Fin.ext h0)
      have hst1 : vdfRootStage1 a H0 h idx.val (pure claim) [] = pure none := by
        change vdfRootStage1 a H0 h idx.val (.pure claim) [] = _
        simp [vdfRootStage1, Ne.symm hval]
      rw [hst1, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
      simp [vdfRootStage2, ProbComp.eval_pure]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hgame : saltedVdfAdaptiveRootGame steps lOf T O (fun _ => pure claim) true =
      ((T + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun c : Chall => ok c).card : ℝ≥0∞) *
        (Fintype.card Chall : ℝ≥0∞)⁻¹ := by
    unfold saltedVdfAdaptiveRootGame
    simp only [PMF.bind_apply, hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, hgame, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  ring

end Cslib.Crypto.AIROM.SaltedVDF
