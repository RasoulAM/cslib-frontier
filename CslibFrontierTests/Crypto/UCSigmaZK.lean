/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.ExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Repetition
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.SimStep
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Steps
import CslibFrontier.Crypto.Protocols.UC.Functionality.NIZKConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.ZeroKnowledgeConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Languages.Probabilistic.BitString.UniformBits
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Set.Finite.List

set_option linter.privateModule false

/-!
# UC Sigma zero-knowledge functionality, PPT, and encoding tests
-/

/-!
## Tests for Language-Membership UC Zero-Knowledge from Sigma Protocols

Module-mode client tests exercising the public API of `fzkMembership`, `fcomVal`, and
`sigmaZKProtocol`:

1. **Ideal functionality `fzkMembership` and `fcomVal` execution tests**: end-to-end UC execution
   of `fzkMembership testRel` on valid and invalid witnesses (`eval_exec_fzkMembership_valid`,
   `eval_exec_fzkMembership_invalid`), plus polymorphic `eval_exec_fcomVal_receiptBeforeOpen`
   verifying that premature `deliverOpen` before `deliverCommit` leaves `fcomVal sender E`
   unchanged (`none`), `deliverCommit` releases `some .receipt`, and subsequent `deliverOpen`
   releases `some (.opened v)`.
2. **Non-surjective linear Schnorr instantiation over `ZMod 7 × ZMod 7`** with generator `(1, 0)`:
   proves `(0, 1)` genuinely has no witness (`schnorr7ProdRel_not_mem`), checks that
   `fzkMembership schnorr7ProdRel` rejects `corruptProve (0, 1)` and accepts `corruptProve (3, 0)`,
   instantiates concrete `RealizesWithin` (advantage at most `1 / 7`,
   `realizesWithin_schnorr7Prod`), asymptotic `Realizes` via `(κ + 1)`-fold parallel repetition
   (`realizes_schnorr7Prod_repeated`), UC composition with any protocol realizing
   `fcomVal 1 (List (ZMod 7))` (`realizes_compose_schnorr7Prod_repeated`), and honest-run
   completeness (`eval_exec_honest_schnorr7Prod`, `eval_exec_honest_schnorr7Prod_repeated`).
-/

section

namespace CslibFrontierTests.Crypto.UCSigmaZK

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.SigmaProtocol
open scoped NNReal

/-! ### 1. End-to-end `fzkMembership` and `fcomVal` execution tests -/

/-- Concrete test relation on `Bool × Fin 3`: only statement `1` has a valid witness (`true`). -/
def testRel (w : Bool) (x : Fin 3) : Prop := w = true ∧ x = 1

local instance : DecidableRel testRel := fun w x => inferInstanceAs (Decidable (w = true ∧ x = 1))

/-- End-to-end honest UC execution environment for `fzkMembership testRel`: proves `(x, w)`,
delivers via the backdoor, and checks whether verifier `1` observes `some (.verified x)`. -/
def fzkMembershipHonestEnv (x : Fin 3) (w : Bool) :
    Environment 2 (ZKInput (Fin 3) Bool) (ZKOutput (Fin 3))
      (RoutedNetQ 2 (ZKInput (Fin 3) Bool) (ZKBackdoor (Fin 3)))
      (RoutedNetR (ZKOutput (Fin 3)) (Option (Fin 3))) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (Sum.inl (0, ZKInput.prove x w))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr ZKBackdoor.deliver))
    let out ← ProbOracleComp.query (Sum.inl (1, ZKInput.query))
    return decide (out = some (.verified x))

private theorem stateT_run_map {σ α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : α → β) (x : StateT σ m α) (s : σ) :
    (f <$> x : StateT σ m β) s = (fun p => (f p.1, p.2)) <$> x s :=
  StateT.run_map f x s

theorem eval_exec_fzkMembership_valid (κ : ℕ) (z : List Bool) :
    (exec (fzkMembership testRel).toProtocol (dummyAdversary 2 _ _) ∅
      (fzkMembershipHonestEnv 1 true) κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  simp [Machine.run, Machine.link, fzkMembershipHonestEnv, IdealFunctionality.toProtocol,
    fzkMembership, testRel, corruptRouter, StateT.run, stateT_run_map]

theorem eval_exec_fzkMembership_invalid (κ : ℕ) (z : List Bool) :
    (exec (fzkMembership testRel).toProtocol (dummyAdversary 2 _ _) ∅
      (fzkMembershipHonestEnv 1 false) κ z).eval = PMF.pure false := by
  rw [exec_dummyAdversary]
  simp [Machine.run, Machine.link, fzkMembershipHonestEnv, IdealFunctionality.toProtocol,
    fzkMembership, testRel, corruptRouter, StateT.run, stateT_run_map]

/-- Environment exercising the receipt-before-open delivery order on `fcomVal sender E`:
committer `sender` commits `v` and immediately opens; the adversary sends a premature `deliverOpen`
before `deliverCommit` (receiver `recv` still reads `none`), then sends `deliverCommit` (receiver
reads `some .receipt`), then sends `deliverOpen` (receiver reads `some (.opened v)`). -/
def fcomValReceiptOrderEnv {E : Type} [DecidableEq E] (sender recv : Fin 2) (v : E) :
    Environment 2 (ValComInput E) (ValComOutput E)
      (RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (RoutedNetR (ValComOutput E) (Option (ValComOutput E))) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (Sum.inl (sender, ValComInput.commit v))
    let _ ← ProbOracleComp.query (Sum.inl (sender, ValComInput.openCom))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr CommitmentBackdoor.deliverOpen))
    let rPremature ← ProbOracleComp.query (Sum.inl (recv, ValComInput.query))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr CommitmentBackdoor.deliverCommit))
    let rReceipt ← ProbOracleComp.query (Sum.inl (recv, ValComInput.query))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr CommitmentBackdoor.deliverOpen))
    let rOpened ← ProbOracleComp.query (Sum.inl (recv, ValComInput.query))
    return decide (rPremature = none ∧ rReceipt = some .receipt ∧ rOpened = some (.opened v))

/-- Premature `deliverOpen` leaves `fcomVal sender E` unchanged until `deliverCommit` is sent,
after which `deliverOpen` releases `some (.opened v)` to receiver `recv`. -/
theorem eval_exec_fcomVal_receiptBeforeOpen {E : Type} [DecidableEq E]
    (sender recv : Fin 2) (hne : recv ≠ sender) (v : E) (κ : ℕ) (z : List Bool) :
    (exec (fcomVal sender E).toProtocol (dummyAdversary 2 _ _) ∅
      (fcomValReceiptOrderEnv sender recv v) κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  simp [Machine.run, Machine.link, fcomValReceiptOrderEnv, IdealFunctionality.toProtocol,
    fcomVal, ValComState.stepInput, ValComState.stepBackdoor, ValComState.committed,
    ValComState.applyOpen, ValComState.applyDeliverCommit, ValComState.applyDeliverOpen,
    ValComState.receiverView, corruptRouter, hne, StateT.run, stateT_run_map]

/-! ### 2. Non-surjective linear Schnorr instantiation over `ZMod 7 × ZMod 7` -/

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Generator `(1, 0)` spanning a proper 1-dimensional subspace of `ZMod 7 × ZMod 7`. -/
abbrev schnorr7ProdGen : ZMod 7 × ZMod 7 := (1, 0)

/-- Linear Schnorr Sigma protocol in `ZMod 7 × ZMod 7` with generator `(1, 0)`. -/
noncomputable abbrev schnorr7Prod :
    SigmaProtocol (ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) (ZMod 7) :=
  schnorr (Function.Embedding.refl (ZMod 7)) schnorr7ProdGen

/-- Non-surjective relation proved by `schnorr7Prod`: `w • (1, 0) = x`. -/
def schnorr7ProdRel (w : ZMod 7) (x : ZMod 7 × ZMod 7) : Prop := w • schnorr7ProdGen = x

local instance : DecidableRel schnorr7ProdRel := fun w x =>
  inferInstanceAs (Decidable (w • schnorr7ProdGen = x))

/-- Explicit `ProbComp` commitment sampler for `schnorr7Prod`. -/
noncomputable def schnorr7ProdCommit (_ : ZMod 7) (_ : ZMod 7 × ZMod 7) :
    ProbComp ((ZMod 7 × ZMod 7) × ZMod 7) := do
  let r ← ProbComp.uniform (ZMod 7)
  return (r • schnorr7ProdGen, r)

private noncomputable def schnorr7ProdSim (x : ZMod 7 × ZMod 7) (e : ZMod 7) :
    ProbComp ((ZMod 7 × ZMod 7) × ZMod 7) := do
  let z ← ProbComp.uniform (ZMod 7)
  return (z • schnorr7ProdGen - e • x, z)

private theorem schnorr7ProdCommit_realized :
    schnorr7Prod.CommitRealizedBy schnorr7ProdCommit := by
  intro w x
  simp only [schnorr7ProdCommit, schnorr7Prod, schnorr, linear, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_uniform, PMF.map, Function.comp_def,
    LinearMap.toSpanSingleton_apply]

private theorem isQueryBounded_replicate_one {α : Type} {p : ProbComp α}
    (hp : p.IsQueryBounded 1) : ∀ k, (OracleComp.replicate k p).IsQueryBounded k
  | 0 => by simpa [OracleComp.replicate_zero] using OracleComp.IsCostBounded.pure [] 0
  | k + 1 => by
    rw [OracleComp.replicate_succ, Nat.add_comm]
    exact hp.bind fun _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (isQueryBounded_replicate_one hp k)

private theorem schnorr7ProdCommit_bounded (w : ZMod 7) (x : ZMod 7 × ZMod 7) :
    (schnorr7ProdCommit w x).IsQueryBounded 1 := by
  simpa [schnorr7ProdCommit] using
    (ProbComp.isQueryBounded_uniform (ZMod 7)).bind fun r =>
      OracleComp.IsCostBounded.pure (r • schnorr7ProdGen, r) 0

private theorem schnorr7ProdSim_bounded (x : ZMod 7 × ZMod 7) (e : ZMod 7) :
    (schnorr7ProdSim x e).IsQueryBounded 1 := by
  simpa [schnorr7ProdSim] using
    (ProbComp.isQueryBounded_uniform (ZMod 7)).bind fun z =>
      OracleComp.IsCostBounded.pure (z • schnorr7ProdGen - e • x, z) 0

private theorem schnorr7ProdSim_eval (x : ZMod 7 × ZMod 7) (e : ZMod 7) :
    (schnorr7ProdSim x e).eval =
      linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod 7) (ZMod 7 × ZMod 7) schnorr7ProdGen)
        id (Function.Embedding.refl (ZMod 7)) x e := by
  simp only [schnorr7ProdSim, linearSimulate, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.map, Function.comp_def, LinearMap.toSpanSingleton_apply,
    Function.Embedding.refl_apply, id_eq]

/-- Genuine negative statement: `(0, 1) : ZMod 7 × ZMod 7` has no witness under `schnorr7ProdRel`.
-/
theorem schnorr7ProdRel_not_mem : ¬ ∃ w : ZMod 7, schnorr7ProdRel w (0, 1) := by
  rintro ⟨w, hw⟩
  have h2 := congrArg Prod.snd hw
  simp [schnorr7ProdGen] at h2

/-- `fzkMembership schnorr7ProdRel` rejects `corruptProve (0, 1)` (outside the language) and
accepts `corruptProve (3, 0)` (in the language with witness `3`). -/
example :
    let s0 : ZKState (ZMod 7 × ZMod 7) := { corrupt0 := true }
    (((fzkMembership schnorr7ProdRel).onBackdoor (.corruptProve (0, 1))).run s0) = pure (none, s0) ∧
    (((fzkMembership schnorr7ProdRel).onBackdoor (.corruptProve (3, 0))).run s0) =
      pure (none, { corrupt0 := true, stmt := some (3, 0), delivered := false }) := by
  refine ⟨?_, ?_⟩
  · simp [fzkMembership, schnorr7ProdRel_not_mem, StateT.run]
  · have hmem : ∃ w : ZMod 7, schnorr7ProdRel w (3, 0) :=
      ⟨3, by simp [schnorr7ProdRel, schnorr7ProdGen]⟩
    simp [fzkMembership, hmem, StateT.run]

/-- Concrete single-round UC realization of `fzkMembership schnorr7ProdRel` on the non-surjective
`(ZMod 7) × (ZMod 7)` relation with advantage at most `1 / 7` (uniform challenge atom `1 / 7`). -/
theorem realizesWithin_schnorr7Prod :
    RealizesWithin
      (sigmaZKProtocol (constParams schnorr7ProdRel schnorr7Prod schnorr7ProdCommit))
      (fzkMembership schnorr7ProdRel) (compSimPoly (1 + Polynomial.C 1 + 2))
      (fun _ _ _ => (7 : ℝ≥0)⁻¹) := by
  have h := realizesWithin_sigmaZK_const (R := schnorr7ProdRel) schnorr7Prod
    schnorr7ProdCommit schnorr7ProdSim schnorr7ProdCommit_realized schnorr7ProdSim_bounded
    schnorr_specialSoundness schnorr_specialHVZK schnorr7ProdSim_eval
  simpa [ZMod.card] using h

/-- Asymptotic UC realization of `fzkMembership schnorr7ProdRel` via `(κ + 1)`-fold parallel
repetition on the non-surjective `(ZMod 7) × (ZMod 7)` relation. -/
theorem realizes_schnorr7Prod_repeated :
    Realizes
      (sigmaZKProtocol (listRepetitionParams schnorr7ProdRel schnorr7Prod schnorr7ProdCommit))
      (fzkMembership schnorr7ProdRel) :=
  realizes_sigmaZK_listRepetition (R := schnorr7ProdRel) schnorr7Prod (by simp [ZMod.card])
    schnorr7ProdCommit schnorr7ProdSim schnorr7ProdCommit_realized schnorr7ProdSim_bounded
    schnorr_specialSoundness schnorr_specialHVZK schnorr7ProdSim_eval

/-- UC composition instantiation: replacing `fcomVal 1 (List (ZMod 7))` in parallel-repeated
`schnorr7Prod` by any protocol `π` realizing `fcomVal 1 (List (ZMod 7))` realizes
`fzkMembership schnorr7ProdRel`. -/
theorem realizes_compose_schnorr7Prod_repeated {NQ NR : Type}
    {π : Protocol 2 (ValComInput (List (ZMod 7))) (ValComOutput (List (ZMod 7))) NQ NR}
    (hπ : Realizes π (fcomVal 1 (List (ZMod 7)))) :
    Realizes
      (UC.compose
        (sigmaZKHybrid (listRepetitionParams schnorr7ProdRel schnorr7Prod schnorr7ProdCommit)) π)
      (fzkMembership schnorr7ProdRel) :=
  Realizes.compose_trans
    (sigmaZKHybrid_polyBounded
      (listRepetitionParams schnorr7ProdRel schnorr7Prod schnorr7ProdCommit)
      (pCom := Polynomial.X + 1) (pCh := Polynomial.X + 1)
      (fun κ w x => by
        have h := (isQueryBounded_replicate_one (schnorr7ProdCommit_bounded w x) (κ + 1)).bind
          fun tss => OracleComp.IsCostBounded.pure (tss.map Prod.fst, tss.map Prod.snd) 0
        simpa [listRepetitionParams, listRepetition, schnorr7Prod, schnorr, linear,
          Polynomial.eval_add] using h)
      (fun κ => by
        simpa [listRepetitionParams, Polynomial.eval_add] using
          isQueryBounded_replicate_one (ProbComp.isQueryBounded_uniform (ZMod 7)) (κ + 1)))
    hπ realizes_schnorr7Prod_repeated

/-- Honest-run completeness instantiation for single-round `schnorr7Prod` on `((3, 0), 3)`. -/
theorem eval_exec_honest_schnorr7Prod (κ : ℕ) (aux : List Bool) :
    (exec (sigmaZKProtocol (constParams schnorr7ProdRel schnorr7Prod schnorr7ProdCommit))
      (dummyAdversary 2 _ _) ∅ (sigmaZKHonestEnv (3, 0) 3) κ aux).eval = PMF.pure true :=
  eval_exec_sigmaZKHonestEnv_const (R := schnorr7ProdRel) schnorr7Prod schnorr7ProdCommit
    schnorr7ProdCommit_realized schnorr_specialHVZK
    (by simp [schnorr7ProdRel, schnorr7ProdGen]) κ aux

/-- Honest-run completeness instantiation for parallel-repeated `schnorr7Prod` on `((3, 0), 3)`. -/
theorem eval_exec_honest_schnorr7Prod_repeated (κ : ℕ) (aux : List Bool) :
    (exec (sigmaZKProtocol (listRepetitionParams schnorr7ProdRel schnorr7Prod schnorr7ProdCommit))
      (dummyAdversary 2 _ _) ∅ (sigmaZKHonestEnv (3, 0) 3) κ aux).eval = PMF.pure true :=
  eval_exec_sigmaZKHonestEnv_listRepetition (R := schnorr7ProdRel) schnorr7Prod schnorr7ProdCommit
    schnorr7ProdCommit_realized schnorr_specialHVZK
    (by simp [schnorr7ProdRel, schnorr7ProdGen]) κ aux

end CslibFrontierTests.Crypto.UCSigmaZK

end

/-!
## Module-Mode Client Tests for Strict-PPT `SigmaZK` and Parallel Repetition

Ordinary `module` client (zero public declarations, zero linter suppressions) exercising
`Ports.lean`, `SimBounds.lean`, `Certificates.lean`, `Realize.lean`, and `Repetition.lean`:

1. Concrete wire-layout `decide` checks matching the `Ports.lean` docstrings and off-image total
   decoding on short/empty words.
2. Definitional `rfl` checks matching `sigmaZKRealNetPort` with `Computational.outerNetPort` and
   `zkPartyPort` party-index computability.
3. Pre-padded state codec checks (`encSimState` pad length and off-image pad restoration).
4. Admissibility of both `dummyAdversary` and a concrete non-dummy stateless adversary dropping
   routed party queries (`.inl _ ↦ .inl none`).
5. Non-vacuous end-to-end instantiation of `sigmaZK_emulatesOn_admissible` and
   `sigmaZKDummyWitness` on the non-empty equality relation `w = x` over `Bool` with `(κ + 1)`-bit
   uniform challenges (`BitString.sampleList`) over unbounded `List Bool` carriers, exposing both
   full universal `Computational.Witness` conclusions alongside the interactive proving-and-delivery
   environment `sigmaZKHonestEnv true true` (strict-PPT certified via `sigmaZKHonestEnv_isPPT`,
   with honest-run completeness `PMF.pure true` at `C = ∅`).
6. Concrete toy `(ZMod 2)²` parallel-repeated `SigmaProtocol.schnorr` witness exercising
   `sigmaZK_listRepetition_emulatesOn_admissible`, exposing the full universal
   `Computational.Witness` alongside `dummyAdversary` + `sigmaZKHonestEnv (1, 1) 1` closeness and
   honest-run completeness (`PMF.pure true` at `C = ∅`), plus concrete `listRepetitionSim`
   evaluations at the padding and trimming challenge-list boundaries.
-/

namespace CslibFrontierTests.Crypto.UCSigmaZKPPT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.SigmaZKInternal Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Concrete wire-layout and off-image decoding checks -/

example :
    (zkBackPort Decoder.bool).query .query = [false, false] ∧
      (zkBackPort Decoder.bool).query .deliver = [false, true] ∧
      (zkBackPort Decoder.bool).query (.corruptProve true) = [true, true] ∧
      (zkBackPort Decoder.bool).reply none = [] ∧
      (zkBackPort Decoder.bool).reply (some false) = [true, false] := by
  decide

example :
    (valComBackPort Decoder.bool).query .query = [] ∧
      (valComBackPort Decoder.bool).query .deliverCommit = [true, false] ∧
      (valComBackPort Decoder.bool).query .deliverOpen = [true, true] ∧
      (valComBackPort Decoder.bool).reply none = [] ∧
      (valComBackPort Decoder.bool).reply (some .receipt) = [true] ∧
      (valComBackPort Decoder.bool).reply (some (.opened true)) = [true, true, true] := by
  decide

example :
    (valComInputPort Decoder.bool).query (.commit false) = [false, false] ∧
      (valComInputPort Decoder.bool).query .openCom = [true, false] ∧
      (valComInputPort Decoder.bool).query .query = [true, true] ∧
      (valComInputPort Decoder.bool).reply .receipt = [] ∧
      (valComInputPort Decoder.bool).reply (.opened true) = [true, true] := by
  decide

example :
    (sigmaZKNetPort Decoder.bool Decoder.bool Decoder.bool).query .initChallenge = [false] ∧
      (sigmaZKNetPort Decoder.bool Decoder.bool Decoder.bool).query .readCommit =
        [false, true, false] ∧
      (sigmaZKNetPort Decoder.bool Decoder.bool Decoder.bool).query .readResp =
        [false, true, true] ∧
      (sigmaZKNetPort Decoder.bool Decoder.bool Decoder.bool).query (.deliverResp true) =
        [true, true, true] ∧
      (sigmaZKNetPort Decoder.bool Decoder.bool Decoder.bool).reply .ack = [] := by
  decide

example :
    (zkInputPort Decoder.bool Decoder.bool).query .query = [] ∧
      (zkInputPort Decoder.bool Decoder.bool).query (.prove true false) =
        [true, true, true, false, false] ∧
      (zkPartyPort Decoder.bool Decoder.bool).queryDecoder.decode [] = (0, ZKInput.query) ∧
      (zkBackPort Decoder.bool).replyDecoder.decode [] = none ∧
      (zkBackPort Decoder.bool).replyDecoder.decode [true] = some false := by
  decide

/-! ### 2. Definitional `outerNetPort` and `WordPort.party` layout checks -/

example {W X T E Z : Type} {encX : X ↪ List Bool} {encW : W ↪ List Bool}
    {encT : T ↪ List Bool} {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) :
    sigmaZKRealNetPort decX decW decT decE decZ =
      Computational.outerNetPort (zkPartyPort decX decW) (sigmaZKNetPort decX decT decZ)
        (valComPartyPort decE) (valComBackPort decE) :=
  rfl

example {W X : Type} {encX : X ↪ List Bool} {encW : W ↪ List Bool}
    (decX : Decoder encX) (decW : Decoder encW) :
    zkIdealNetPort decX decW = WordPort.sum (zkPartyPort decX decW) (zkBackPort decX) ∧
      ComputableInPolyTime
        (fun w => ((zkPartyPort decX decW).queryDecoder.decode w).1)
        encBits (encFinite (Fin 2)) :=
  ⟨rfl, WordPort.computable_partyIndex (zkInputPort decX decW)⟩

/-! ### 3. Pre-padded state codec: reserve pad length and off-image normalization -/

example :
    let wc := simStateWordCodec 3 2 Decoder.bool Decoder.bool Decoder.bits Decoder.bool
    let e : List Bool := [true, false]
    let s : SigmaZKSimState Bool Bool (List Bool) Bool :=
      ⟨.active e ⟨false, false, false⟩, .idle, none, false⟩
    let offImg : List Bool :=
      encPaddedRep encBool encBool encBits encBool (false, s.fcom, .idle, .inl 0)
    (wc.enc s).length = offImg.length + 12 ∧
      wc.decode offImg = s ∧
      wc.decode (wc.enc (wc.decode offImg)) = s := by
  intro wc e s offImg
  have hd : wc.decode offImg = s := by
    simp only [wc, offImg, simStateWordCodec, Decoder.decode_enc]; rfl
  exact ⟨by decide, hd, by rw [hd, wc.decode_enc]⟩

/-! ### 4. Non-dummy `SigmaZKAdversaryAdmissible` witness (drops `.inl _` party queries) -/

example :
    let realP := sigmaZKRealNetPort Decoder.bool Decoder.bool Decoder.bool
      (Decoder.list Decoder.bool) Decoder.bool
    let dropPartyAdv : ExecAdversary 2 (ZKInput Bool Bool) (ZKOutput Bool)
        (SigmaZKFullNetQ Bool Bool (List Bool) Bool)
        (SigmaZKFullNetR Bool Bool (List Bool) Bool)
        (RoutedNetQ 2 (ZKInput Bool Bool) (SigmaZKFullNetQ Bool Bool (List Bool) Bool))
        (RoutedNetR (ZKOutput Bool) (SigmaZKFullNetR Bool Bool (List Bool) Bool)) :=
      fun _ _ => {
        State := PUnit
        init := pure .unit
        handle := fun q s => match q with
          | .inl _ => pure (.inl none, s)
          | .inr r => (fun rep => (rep, s)) <$> ProbOracleComp.query (Sum.inr r)
      }
    SigmaZKAdversaryAdmissible Decoder.bool Decoder.bool Decoder.bool
      (Decoder.list Decoder.bool) Decoder.bool realP dropPartyAdv := by
  intro realP dropPartyAdv
  let hcert : PPTCertificate dropPartyAdv (WordInterface.net realP) (WordInterface.net realP) := by
    let eH := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
    have hrb : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        x.1.replyBound) eH encUnary := by unfold eH encHandlerCall; fun_prop
    have hq := realP.queryDecoder.computableInPolyTime.comp
      (by unfold eH encHandlerCall; fun_prop :
        ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.1.2)
          eH encBits)
    have hfwd := ((IsOraclePPTOn.query_take () hq.encoding_comp hrb).map
      realP.replyDecoder.computableInPolyTime).map
        ((ComputableInPolyTime.id'.encoding_comp).prod
          (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)))
    have hdrop : IsOraclePPTOn (Operation := Unit) eH (encProd encBits encBits)
        (fun _ => pure (realP.reply (.inl none), [])) :=
      (ComputableInPolyTime.const (realP.reply (.inl none), [])).isOraclePPTOn
    refine {
      codec := fun _ _ => ⟨encUnit, fun _ => .unit, fun _ => rfl⟩
      init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => by
        simp [dropPartyAdv]
      normalize := .const []
      handle := (IsOraclePPTOn.cond
        ((ComputableInPolyTime.sumElim (.const true) (.const false)).comp hq) hdrop hfwd).congr
        fun x _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
          dsimp only [wordHandle, dropPartyAdv, StateT.run, ProbOracleComp.lowerWith,
            Function.comp_apply]
          have hcase (q : RoutedNetQ 2 (ZKInput Bool Bool)
              (SigmaZKFullNetQ Bool Bool (List Bool) Bool)) :
              (if Sum.elim (fun _ => true) (fun _ => false) q = true then
                pure (realP.reply (.inl none), ([] : List Bool))
              else
                (fun a => (realP.reply a, [])) <$> realP.replyDecoder.decode <$>
                  List.take x.1.replyBound <$> ProbOracleComp.query ((), realP.query q)) =
              (fun result => (realP.reply result.1, encUnit result.2)) <$>
                ProbOracleComp.simulate ((WordInterface.net realP).lowerQuery x.1.replyBound)
                  (match q with
                    | .inl _ => pure (.inl none, PUnit.unit)
                    | .inr r => (fun rep => (rep, PUnit.unit)) <$>
                        ProbOracleComp.query (Sum.inr r)) := by
            cases q <;>
              simp only [Sum.elim_inl, Sum.elim_inr, ↓reduceIte, Bool.false_eq_true,
                ProbOracleComp.simulate_pure, ProbOracleComp.simulate_bind,
                ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net,
                map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply] <;> rfl
          exact hcase (realP.queryDecoder.decode x.2.1.2))
      growth := fun _ _ => 0
      growth_poly := PolyBounded.const 0
      preserve := fun _ _ _ _ hr => by
        obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr; exact le_rfl }
  refine ⟨hcert.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit), ?_⟩
  obtain ⟨cq, dq, hq⟩ := realP.queryDecoder.computableInPolyTime.polyBounded_length.exists_le
  refine ⟨fun _ req => cq * (req.length + 1) ^ dq, by fun_prop, fun _ _ req _ => ?_⟩
  cases hdec : realP.queryDecoder.decode req with
  | inl _ => exact OracleComp.QueriesSatisfy.pure _
  | inr r =>
    have hb := hq req; rw [hdec] at hb
    refine (OracleComp.queriesSatisfy_map_iff _ _).mpr (OracleComp.QueriesSatisfy.query ?_)
    rcases r with (_ | _ | ⟨x, t⟩ | _ | _) | (⟨i, e | _ | _⟩ | _) <;> try trivial
    · exact ⟨(length_encX_le_sigmaZKRealNetPort_deliverCommit _ _ _ _ _ x t).trans hb,
        (length_encT_le_sigmaZKRealNetPort_deliverCommit _ _ _ _ _ x t).trans hb⟩
    · exact (length_encE_le_sigmaZKRealNetPort_commit _ _ _ _ _ i e).trans hb

/-! ### 5. Non-vacuous end-to-end witness for `sigmaZK_emulatesOn_admissible` -/

private def retagPrefix (fromPfx toPfx w : List Bool) : Option (List Bool) :=
  if w.take fromPfx.length = fromPfx then some (toPfx ++ w.drop fromPfx.length) else none

@[local fun_prop]
private theorem computableInPolyTime_retagPrefix (fromPfx toPfx : List Bool) :
    ComputableInPolyTime (retagPrefix fromPfx toPfx) encBits (encSilentOption encBits) := by
  realize_ppt [retagPrefix]

private theorem sigmaZKHonestEnv_isPPT {W X T E Z : Type} [DecidableEq X]
    {encX : X ↪ List Bool} {encW : W ↪ List Bool} {encT : T ↪ List Bool}
    {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) (x : X) (w : W) :
    (sigmaZKHonestEnv (T := T) (E := E) (Z := Z) x w).IsPPT
      (zkPartyPort decX decW) (sigmaZKRealNetPort decX decW decT decE decZ) := by
  let pParty := zkPartyPort decX decW
  let pReal := sigmaZKRealNetPort decX decW decT decE decZ
  let call (e : EnvParam) (ch : Unit ⊕ Unit) (msg : List Bool) :
      FunctionOracleComp (Unit ⊕ Unit) (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query (ch, msg)
  let prog (e : EnvParam) : FunctionOracleComp (Unit ⊕ Unit) Bool := do
    let _ ← call e (.inl ()) (pParty.query (0, .prove x w))
    let _ ← call e (.inr ()) (pReal.query (.inr (.inl .initChallenge)))
    let _ ← call e (.inr ()) (pReal.query (.inr (.inr (.inr .deliverCommit))))
    let rcW ← call e (.inr ()) (pReal.query (.inr (.inl .readCommit)))
    (retagPrefix [true, false, true, false, true] [true, false, true, false]
      (pReal.reply (pReal.replyDecoder.decode rcW))).elim (pure false) fun qDelC => do
      let _ ← call e (.inr ()) qDelC
      let _ ← call e (.inr ()) (pReal.query (.inr (.inr (.inr .deliverOpen))))
      let rrW ← call e (.inr ()) (pReal.query (.inr (.inl .readResp)))
      (retagPrefix [true, false, true, true, true] [true, false, true, true]
        (pReal.reply (pReal.replyDecoder.decode rrW))).elim (pure false) fun qDelR => do
        let _ ← call e (.inr ()) qDelR
        let outW ← call e (.inl ()) (pParty.query (1, .query))
        return decide (pParty.replyDecoder.decode outW = some (.verified x))
  have hprog : IsOraclePPTOn encEnvParam encBool prog := by
    realize_ppt [prog, call]
  have hcomTag (r : RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)) :
      retagPrefix [true, false, true, false, true] [true, false, true, false] (pReal.reply r) =
        match r with
        | .inr (.inl (.commitMsg (some (x', t)))) =>
            some (pReal.query (.inr (.inl (.deliverCommit x' t))))
        | _ => none := by
    rcases r with _ | ((_ | ⟨x', t⟩) | (_ | z) | _) | _ <;> rfl
  have hrespTag (r : RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)) :
      retagPrefix [true, false, true, true, true] [true, false, true, true] (pReal.reply r) =
        match r with
        | .inr (.inl (.respMsg (some z))) => some (pReal.query (.inr (.inl (.deliverResp z))))
        | _ => none := by
    rcases r with _ | ((_ | ⟨x', t⟩) | (_ | z) | _) | _ <;> rfl
  refine hprog.of_eq fun e => ?_
  simp only [prog, call, sigmaZKHonestEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.exec, WordInterface.sum,
    WordInterface.net, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, bind_map_left]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun rcW => ?_
  rw [hcomTag]
  rcases pReal.replyDecoder.decode (List.take e.replyBound rcW) with
    _ | ((_ | ⟨x', t⟩) | (_ | z) | _) | _ <;> try rfl
  simp only [Option.elim_some, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    WordInterface.lowerQuery, Sum.map_inr, Sum.elim_inr, bind_map_left]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun rrW => ?_
  rw [hrespTag]
  rcases pReal.replyDecoder.decode (List.take e.replyBound rrW) with
    _ | ((_ | ⟨_, _⟩) | (_ | z) | _) | _ <;> rfl

example (C : Finset (Fin 2)) :
    let decE := Decoder.bits
    let pParty := zkPartyPort Decoder.bool Decoder.bool
    let pReal := sigmaZKRealNetPort Decoder.bool Decoder.bool Decoder.bool decE Decoder.bool
    let idProto : SigmaProtocol Bool Bool Bool (List Bool) Bool := {
      State := Unit
      commit := fun _ x => PMF.pure (x, ())
      respond := fun w _ _ _ => w
      verify := fun x t _ z => decide (x = t ∧ x = z)
    }
    let cfg : SigmaZKParams Bool Bool Bool (List Bool) Bool := {
      rel := fun w x => w = x
      proto := fun _ => idProto
      sampleCommit := fun _ _ x => pure (x, ())
      sampleChallenge := fun κ => BitString.sampleList (κ + 1)
    }
    let simComp : ℕ → Bool → List Bool → ProbComp (Bool × Bool) :=
      fun _ x _ => pure (x, x)
    let honestEnv := sigmaZKHonestEnv (T := Bool) (E := List Bool) (Z := Bool) true true
    (∃ w x, cfg.rel w x) ∧
      Computational.Witness pParty pReal
        (sigmaZKSourceProfile Decoder.bool Decoder.bool Decoder.bool decE Decoder.bool pReal)
        (sigmaZKTargetProfile Decoder.bool Decoder.bool _ _)
        (sigmaZKProtocol cfg) (fzkMembership (fun w x : Bool => w = x)).toProtocol
        (dummyAdversary 2 _ _) (sigmaZKSim cfg simComp) ∧
      (∃ S,
        Computational.Witness pParty pReal
          (sigmaZKSourceProfile Decoder.bool Decoder.bool Decoder.bool decE Decoder.bool pReal)
          (sigmaZKTargetProfile Decoder.bool Decoder.bool _ _)
          (sigmaZKProtocol cfg) (fzkMembership (fun w x : Bool => w = x)).toProtocol
          (dummyAdversary 2 _ _) S ∧
        (sigmaZKSourceProfile Decoder.bool Decoder.bool Decoder.bool decE Decoder.bool pReal).Tests
          pParty pReal (dummyAdversary 2 _ _) C honestEnv ∧
        (sigmaZKTargetProfile Decoder.bool Decoder.bool _ _).Tests pParty pReal S C honestEnv ∧
        Negligible (fun κ => Game.advantage
          (Computational.sampled
            (exec (sigmaZKProtocol cfg) (dummyAdversary 2 _ _) C honestEnv) (fun _ => pure []) κ)
          (Computational.sampled
            (exec (fzkMembership (fun w x : Bool => w = x)).toProtocol S C honestEnv)
            (fun _ => pure []) κ))) ∧
      (∀ κ aux,
        (exec (sigmaZKProtocol cfg) (dummyAdversary 2 _ _) ∅ honestEnv κ aux).eval =
          PMF.pure true) := by
  intro decE pParty pReal idProto cfg simComp honestEnv
  have hverify : SigmaProtocol.EfficientVerifier cfg.proto
      (sigmaZKEncoding encBool encBool encBits encBool) := by
    refine ⟨fun p =>
      decide (Decoder.bool.decode p.2.1 = Decoder.bool.decode p.2.2.1 ∧
        Decoder.bool.decode p.2.1 = Decoder.bool.decode p.2.2.2.2), ?_, fun _ _ _ _ _ => rfl⟩
    have hdec : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool × List Bool × List Bool =>
          (Decoder.bool.decode p.2.1, Decoder.bool.decode p.2.2.1,
            Decoder.bool.decode p.2.2.2.2))
        (encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits))))
        (encProd encBool (encProd encBool encBool)) := by
      fun_prop
    exact (ComputableInPolyTime.of_finite
      (fun q : Bool × Bool × Bool => decide (q.1 = q.2.1 ∧ q.1 = q.2.2))).comp hdec
  have hsim : SigmaProtocol.Simulator.IsPPT
      (sigmaZKEncoding encBool encBool encBits encBool) simComp := by
    refine SigmaProtocol.Simulator.IsPPT.of_word
      (program := fun p => pure (p.2.1, p.2.1)) ?_ fun _ x _ => by
        rw [ProbComp.eval_pure, PMF.pure_map, ProbComp.eval_pure]; rfl
    exact (by fun_prop :
      ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => (p.2.1, p.2.1))
        (SigmaProtocol.encSimulatorWordInput encUnary) (encProd encBits encBits)).isPPTOn
  have hppt : cfg.IsPPT simComp encBool encBool encBits encBool :=
    { verify := hverify
      sampleChallenge :=
        (by fun_prop : ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encUnary).sampleList
      sim := hsim }
  have hsec : SigmaZKSecurity cfg simComp (fun _ => 0) (fun κ => (1 : ℝ≥0) / 2 ^ (κ + 1)) :=
    { commit_realized := fun _ _ _ => rfl
      sound := fun _ =>
        ⟨fun _ _ _ z _ _ => z, fun _ _ _ _ _ _ _ hv _ => (of_decide_eq_true hv).2.symm⟩
      hvzk := fun _ w x hR _ => by
        subst hR
        simp only [cfg, idProto, simComp, SigmaProtocol.transcript, PMF.pure_map,
          ProbComp.eval_pure, ENNReal.coe_zero]
        exact CloseTo.refl _
      challenge_atom := fun κ es => by
        simpa [cfg, BitString.eval_sampleList, ENNReal.coe_div] using
          BitString.uniformList_apply_le (κ + 1) es }
  have hα : Negligible (fun κ => (1 : ℝ≥0) / 2 ^ (κ + 1)) :=
    negligible_of_le negligible_one_div_two_pow fun κ => by
      gcongr
      · norm_num
      · omega
  have hemul := sigmaZK_emulatesOn_admissible cfg Decoder.bool Decoder.bool Decoder.bool decE
    Decoder.bool pReal hppt hsec negligible_zero hα
  obtain ⟨S, hw⟩ := hemul (dummyAdversary 2 _ _)
    (sigmaZKSourceProfile_eligible_dummy Decoder.bool Decoder.bool Decoder.bool decE Decoder.bool)
  have htest : (sigmaZKSourceProfile Decoder.bool Decoder.bool Decoder.bool decE Decoder.bool
      pReal).Tests pParty pReal (dummyAdversary 2 _ _) C honestEnv :=
    ⟨sigmaZKHonestEnv_isPPT Decoder.bool Decoder.bool Decoder.bool decE Decoder.bool true true,
      trivial⟩
  have hdraw : IsPPTOn encUnary encBits (fun _ : ℕ => (pure [] : ProbComp (List Bool))) :=
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  have hdw := sigmaZKDummyWitness cfg Decoder.bool Decoder.bool Decoder.bool decE Decoder.bool
    hppt hsec negligible_zero hα
  have hcomp : ∀ κ aux,
      (exec (sigmaZKProtocol cfg) (dummyAdversary 2 _ _) ∅ honestEnv κ aux).eval = PMF.pure true :=
    fun κ aux => eval_exec_sigmaZKHonestEnv cfg κ rfl (fun _ _ => rfl)
      (fun _ _ tz htz => by
        simp only [cfg, idProto, SigmaProtocol.transcript, PMF.pure_map,
          PMF.mem_support_pure_iff] at htz
        subst htz; rfl) aux
  exact ⟨⟨true, true, rfl⟩, hdw, ⟨S, hw, htest, hw.carry C honestEnv htest,
    hw.close C honestEnv htest (fun _ => pure []) hdraw⟩, hcomp⟩

/-! ### 6. Toy `(ZMod 2)²` parallel-repeated Schnorr witness (end-to-end) -/

example :
    let rel (α : ZMod 2) (u : ZMod 2 × ZMod 2) : Prop := α • ((1, 1) : ZMod 2 × ZMod 2) = u
    rel 1 (1, 1) ∧ ¬ ∃ α : ZMod 2, rel α (1, 0) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨α, h⟩; fin_cases α <;> cases h

example (C : Finset (Fin 2)) :
    let z2Eq : ZMod 2 ≃ Bool := {
      toFun := fun a => decide (a = 1)
      invFun := fun b => if b then 1 else 0
      left_inv := fun a => by fin_cases a <;> rfl
      right_inv := fun b => by cases b <;> decide
    }
    let encZ2 := z2Eq.toEmbedding.trans encBool
    let decZ2 : Decoder encZ2 := Decoder.bool.mapEquiv z2Eq
    let decZ2Sq := Decoder.pair decZ2 decZ2
    let rel (α : ZMod 2) (u : ZMod 2 × ZMod 2) : Prop := α • ((1, 1) : ZMod 2 × ZMod 2) = u
    let proto := SigmaProtocol.schnorr z2Eq.symm.toEmbedding ((1, 1) : ZMod 2 × ZMod 2)
    let commit (_ : ZMod 2) (_ : ZMod 2 × ZMod 2) : ProbComp ((ZMod 2 × ZMod 2) × ZMod 2) := do
      let b ← ProbComp.uniform Bool; let r := z2Eq.symm b
      return (r • ((1, 1) : ZMod 2 × ZMod 2), r)
    let sim (u : ZMod 2 × ZMod 2) (c : Bool) : ProbComp ((ZMod 2 × ZMod 2) × ZMod 2) := do
      let b ← ProbComp.uniform Bool; let z := z2Eq.symm b
      return (z • ((1, 1) : ZMod 2 × ZMod 2) - z2Eq.symm c • u, z)
    let params := listRepetitionParams rel proto commit
    let pParty := zkPartyPort decZ2Sq decZ2
    let pReal := sigmaZKRealNetPort decZ2Sq decZ2 (Decoder.list decZ2Sq)
      (Decoder.list Decoder.bool) (Decoder.list decZ2)
    let honestEnv := sigmaZKHonestEnv (T := List (ZMod 2 × ZMod 2)) (E := List Bool)
      (Z := List (ZMod 2)) ((1, 1) : ZMod 2 × ZMod 2) (1 : ZMod 2)
    (∃ S,
      Computational.Witness pParty pReal
        (sigmaZKSourceProfile decZ2Sq decZ2 (Decoder.list decZ2Sq) (Decoder.list Decoder.bool)
          (Decoder.list decZ2) pReal)
        (sigmaZKTargetProfile decZ2Sq decZ2 _ _)
        (sigmaZKProtocol params)
        (fzkMembership (fun (α : ZMod 2) (u : ZMod 2 × ZMod 2) =>
          α • ((1, 1) : ZMod 2 × ZMod 2) = u)).toProtocol
        (dummyAdversary 2 _ _) S ∧
      (sigmaZKSourceProfile decZ2Sq decZ2 (Decoder.list decZ2Sq) (Decoder.list Decoder.bool)
        (Decoder.list decZ2) pReal).Tests pParty pReal (dummyAdversary 2 _ _) C honestEnv ∧
      (sigmaZKTargetProfile decZ2Sq decZ2 _ _).Tests pParty pReal S C honestEnv ∧
      Negligible (fun k => Game.advantage
        (Computational.sampled
          (exec (sigmaZKProtocol params) (dummyAdversary 2 _ _) C honestEnv) (fun _ => pure []) k)
        (Computational.sampled
          (exec (fzkMembership (fun (α : ZMod 2) (u : ZMod 2 × ZMod 2) =>
            α • ((1, 1) : ZMod 2 × ZMod 2) = u)).toProtocol S C honestEnv)
          (fun _ => pure []) k))) ∧
    (∀ k aux,
      (exec (sigmaZKProtocol params) (dummyAdversary 2 _ _) ∅ honestEnv k aux).eval =
        PMF.pure true) ∧
    (∀ tz ∈ (listRepetitionSim false sim 1 (1, 1) [true]).eval.support,
      tz.1.length = 2 ∧ tz.2.length = 1 ∧
        (tz.1.zip ([true].zip tz.2)).all
          (fun (t, e, z) => proto.verify (1, 1) t e z) = true) ∧
    (∀ tz ∈ (listRepetitionSim false sim 0 (1, 1) [true, false]).eval.support,
      tz.1.length = 1 ∧ tz.2.length = 1 ∧
        (listRepetition proto 1).verify (1, 1) tz.1 [true] tz.2 = true) := by
  intro z2Eq encZ2 decZ2 decZ2Sq rel proto commit sim params pParty pReal honestEnv
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hunif : (ProbComp.uniform Bool).eval.map z2Eq.symm = PMF.uniformOfFintype (ZMod 2) := by
    ext a
    rw [ProbComp.eval_uniform, PMF.map_apply, Probability.PMF.uniformOfFintype_apply,
      tsum_eq_single (z2Eq a)]
    · simp [Probability.PMF.uniformOfFintype_apply]
    · intro b hb; simp [show a ≠ z2Eq.symm b from fun h => hb (by rw [h, z2Eq.apply_symm_apply])]
  have hcom : proto.CommitRealizedBy commit := fun _ _ => by
    simp only [commit, proto, SigmaProtocol.schnorr, SigmaProtocol.linear, ProbComp.eval_bind,
      ProbComp.eval_pure, ← hunif, PMF.map_comp, Function.comp_def,
      LinearMap.toSpanSingleton_apply]; rfl
  have hsimEq (u : ZMod 2 × ZMod 2) (c : Bool) : (sim u c).eval =
      SigmaProtocol.linearSimulate
        (fun _ => LinearMap.toSpanSingleton (ZMod 2) (ZMod 2 × ZMod 2) (1, 1))
        id z2Eq.symm.toEmbedding u c := by
    simp only [sim, SigmaProtocol.linearSimulate, ProbComp.eval_bind, ProbComp.eval_pure,
      ← hunif, PMF.map_comp, Function.comp_def, LinearMap.toSpanSingleton_apply, id_eq,
      Equiv.coe_toEmbedding]; rfl
  have hver : SigmaProtocol.EfficientVerifier (fun _ : ℕ => proto)
      (sigmaZKEncoding (encProd encZ2 encZ2) (encProd encZ2 encZ2) encBool encZ2) := by
    refine ⟨fun p => proto.verify (decZ2Sq.decode p.2.1) (decZ2Sq.decode p.2.2.1)
      (Decoder.bool.decode p.2.2.2.1) (decZ2.decode p.2.2.2.2), ?_, fun _ x t e z => by
      simp only [Decoder.decode_enc]⟩
    have hdec : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool × List Bool × List Bool =>
          (decZ2Sq.decode p.2.1, decZ2Sq.decode p.2.2.1,
            Decoder.bool.decode p.2.2.2.1, decZ2.decode p.2.2.2.2))
        (encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits))))
        (encProd (encProd encZ2 encZ2) (encProd (encProd encZ2 encZ2) (encProd encBool encZ2))) :=
      by fun_prop
    exact (ComputableInPolyTime.of_finite (encOut := encBool)
      (fun q : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) × Bool × ZMod 2 =>
        proto.verify q.1 q.2.1 q.2.2.1 q.2.2.2)).comp hdec
  have hsimPPT : SigmaProtocol.Simulator.IsPPT
      (sigmaZKEncoding (encProd encZ2 encZ2) (encProd encZ2 encZ2) encBool encZ2)
      (fun _ => sim) := by
    refine SigmaProtocol.Simulator.IsPPT.of_word (program := fun p => do
      let b ← ProbComp.uniform Bool
      let z := z2Eq.symm b
      let u := decZ2Sq.decode p.2.1
      let c := Decoder.bool.decode p.2.2
      return (encProd encZ2 encZ2 (z • ((1, 1) : ZMod 2 × ZMod 2) - z2Eq.symm c • u), encZ2 z))
      ?_ fun _ x e => by
      simp only [sim, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind,
        Function.comp_def, PMF.pure_bind, Decoder.decode_enc]
      rfl
    let simPair : (ℕ × List Bool × List Bool) → Bool → List Bool × List Bool := fun p b =>
      (encProd encZ2 encZ2 (z2Eq.symm b • ((1, 1) : ZMod 2 × ZMod 2) -
        z2Eq.symm (Decoder.bool.decode p.2.2) • decZ2Sq.decode p.2.1),
        encZ2 (z2Eq.symm b))
    have hdec : ComputableInPolyTime
        (fun q : (ℕ × List Bool × List Bool) × Bool =>
          (decZ2Sq.decode q.1.2.1, Decoder.bool.decode q.1.2.2, q.2))
        (encProd (SigmaProtocol.encSimulatorWordInput encUnary) encBool)
        (encProd (encProd encZ2 encZ2) (encProd encBool encBool)) := by
      unfold SigmaProtocol.encSimulatorWordInput; fun_prop
    have hleft : ComputableInPolyTime (fun q => (simPair q.1 q.2).1)
        (encProd (SigmaProtocol.encSimulatorWordInput encUnary) encBool) encBits :=
      ((ComputableInPolyTime.of_finite (encOut := encProd encZ2 encZ2)
        (fun r : (ZMod 2 × ZMod 2) × Bool × Bool =>
          z2Eq.symm r.2.2 • ((1, 1) : ZMod 2 × ZMod 2) -
            z2Eq.symm r.2.1 • r.1)).comp hdec).encoding_comp
    have hright : ComputableInPolyTime (fun q => (simPair q.1 q.2).2)
        (encProd (SigmaProtocol.encSimulatorWordInput encUnary) encBool) encBits :=
      ((ComputableInPolyTime.of_finite (encOut := encZ2) (fun b : Bool => z2Eq.symm b)).comp
        (by unfold SigmaProtocol.encSimulatorWordInput; fun_prop)).encoding_comp
    have hstep : ComputableInPolyTime (fun q => simPair q.1 q.2)
        (encProd (SigmaProtocol.encSimulatorWordInput encUnary) encBool)
        (encProd encBits encBits) :=
      hleft.prod hright
    have hunifPPT : IsPPTOn (SigmaProtocol.encSimulatorWordInput encUnary) encBool
        (fun _ => ProbComp.uniform Bool) := isPPTOn_uniform_bool _
    exact (hunifPPT.map_with (f := simPair) hstep).congr fun _ => by
      simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure]; rfl
  have hemul := sigmaZK_listRepetition_emulatesOn_admissible proto (by decide) commit sim
    decZ2Sq decZ2 decZ2Sq Decoder.bool decZ2 pReal hver
    (isPPTOn_uniform_bool encUnary) hsimPPT hcom SigmaProtocol.schnorr_specialSoundness
    SigmaProtocol.schnorr_specialHVZK hsimEq
  obtain ⟨S, hw⟩ := hemul (dummyAdversary 2 _ _)
    (sigmaZKSourceProfile_eligible_dummy decZ2Sq decZ2 _ _ _)
  have htest : (sigmaZKSourceProfile decZ2Sq decZ2 (Decoder.list decZ2Sq)
      (Decoder.list Decoder.bool) (Decoder.list decZ2) pReal).Tests
      pParty pReal (dummyAdversary 2 _ _) C honestEnv :=
    ⟨sigmaZKHonestEnv_isPPT decZ2Sq decZ2 (Decoder.list decZ2Sq) (Decoder.list Decoder.bool)
      (Decoder.list decZ2) (1, 1) 1, trivial⟩
  have hdraw : IsPPTOn encUnary encBits (fun _ : ℕ => (pure [] : ProbComp (List Bool))) :=
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  have hcomp : ∀ k aux,
      (exec (sigmaZKProtocol params) (dummyAdversary 2 _ _) ∅ honestEnv k aux).eval =
        PMF.pure true :=
    fun k aux => eval_exec_sigmaZKHonestEnv_listRepetition proto commit hcom
      SigmaProtocol.schnorr_specialHVZK (by decide) k aux
  refine ⟨⟨S, hw, htest, hw.carry C honestEnv htest,
      hw.close C honestEnv htest (fun _ => pure []) hdraw⟩, hcomp, ?_, ?_⟩
  · intro tz htz
    have hpad : (([true] ++ List.replicate (1 + 1 - [true].length) false).take (1 + 1) :
        List Bool) = [true, false] := by decide
    rw [listRepetitionSim, hpad] at htz
    simp only [sim, List.length_singleton, List.mapM_cons, List.mapM_nil, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, List.take_succ_cons, List.take_zero,
      List.map_cons, List.map_nil, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at htz
    rcases htz with ⟨b0, -, b1, -, rfl⟩
    simp [proto, SigmaProtocol.schnorr, SigmaProtocol.linear]
  · intro tz htz
    have htrim : (([true, false] ++ List.replicate (0 + 1 - [true, false].length) false).take
        (0 + 1) : List Bool) = [true] := by decide
    rw [listRepetitionSim, htrim] at htz
    simp only [sim, List.length_cons, List.length_nil, List.mapM_cons, List.mapM_nil,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, List.take_succ_cons,
      List.map_cons, List.map_nil, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at htz
    rcases htz with ⟨b0, -, rfl⟩
    simp [listRepetition, proto, SigmaProtocol.schnorr, SigmaProtocol.linear]

end CslibFrontierTests.Crypto.UCSigmaZKPPT

/-!
## Encoding-word regression test for `SigmaZKInternal.SimCall`

Checks by `rfl` that `Cslib.Crypto.Protocols.UC.SigmaZKInternal.encSimCall` agrees bit-for-bit
with the former right-nested `encProd` tuple encoding.
-/

namespace CslibFrontierTests.Crypto.SigmaZKSimCall

open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.SigmaZKInternal Turing.MultiTapeTM

-- `encSimCall` agrees bit-for-bit with the former right-nested tuple encoding.
example {W X T E Z : Type}
    {encX : X ↪ List Bool} {encW : W ↪ List Bool} {encT : T ↪ List Bool}
    {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) (x : SimCall W X T E Z) :
    encSimCall decX decW decT decE decZ x =
      encProd (encPPTParam 2)
        (encProd (sigmaZKRealNetPort decX decW decT decE decZ).query
          (encRawState encX encT encE encZ))
        (x.param, x.query, x.state) := rfl

end CslibFrontierTests.Crypto.SigmaZKSimCall

/-!
## Concrete Witness-Indistinguishability, Soundness, and Non-Vacuity Tests for `fzkMembership`

Non-vacuity and sharpness checks exercising all `8` declarations of
`CslibFrontier/Crypto/Protocols/UC/Functionality/ZeroKnowledgeConcrete.lean` (`0` new user test
exports):
* unconditional `0`-error witness indistinguishability (`exec_fzkMembership_mapWitnessEnv_eq`,
  `fzkMembership_witnessIndistinguishable_indistinguishableWithin`) on the multi-witness relation
  `evenBitRel` (where `Equiv.swap 0 2` genuinely swaps distinct valid witnesses `0 ≠ 2`, unlike
  unique-witness Schnorr DLog `schnorr7ProdRel`) across arbitrary `C : Finset (Fin 2)` and
  `{Resource}` / `Within`, contrasted against a `private` `2`-query `fzkLeaky` witness-leakage
  variant;
* unconditional `0`-error ideal soundness (`execMachine_fzkMembership_mem_support_sound`,
  `fzkMembership_soundnessProgram_support_false`, `fzkMembership_soundness_succWithin`) at `C = {0}`
  in `zkSoundnessGame`, contrasted against a `private` `2`-query `fzkUnchecked` variant failing at
  `< 1 / 2` via `Game.SuccWithin.not_of_lt`.
-/

namespace CslibFrontierTests.Crypto.ConcreteFzkMembership

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

private def evenBitRel : ℕ → Bool → Prop
  | w, true => w % 2 = 0
  | _, false => False

private theorem evenBitRel_swap_iff (x : Bool) (w : ℕ) :
    evenBitRel (Equiv.swap 0 2 w) x ↔ evenBitRel w x := by
  cases x
  · rfl
  · simp only [evenBitRel]
    rcases eq_or_ne w 0 with rfl | h0
    · decide
    · rcases eq_or_ne w 2 with rfl | h2
      · decide
      · rw [Equiv.swap_apply_of_ne_of_ne h0 h2]

private inductive ZKLeakyBackdoor (X : Type) : Type
  | base (q : ZKBackdoor X)
  | leakWitness

private inductive ZKLeakyBackR (X W : Type) : Type
  | stmt (s : Option X)
  | wit (w : Option W)

private structure ZKLeakyState (X W : Type) : Type where
  base : ZKState X := {}
  wit : Option W := none

private noncomputable def fzkLeaky (R : ℕ → Bool → Prop) :
    IdealFunctionality 2 (ZKInput Bool ℕ) (ZKOutput Bool) (ZKLeakyBackdoor Bool)
      (ZKLeakyBackR Bool ℕ) where
  State := ZKLeakyState Bool ℕ
  init _ C := pure { base := { corrupt0 := decide ((0 : Fin 2) ∈ C) } }
  onInput i inp s :=
    letI := Classical.propDecidable
    if i = 0 then
      match inp with
      | .prove x w =>
        if s.base.stmt.isNone then
          if R w x then pure (none, { base := { s.base with stmt := some x }, wit := some w })
          else pure (none, s)
        else pure (none, s)
      | .query => pure (none, s)
    else
      match inp with
      | .query => if s.base.delivered then pure (s.base.stmt.map .verified, s) else pure (none, s)
      | .prove _ _ => pure (none, s)
  onBackdoor q s :=
    letI := Classical.propDecidable
    match q with
    | .base .query => pure (.stmt s.base.stmt, s)
    | .base (.corruptProve x) =>
      if s.base.corrupt0 && s.base.stmt.isNone then
        if ∃ w, R w x then pure (.stmt none, { s with base := { s.base with stmt := some x } })
        else pure (.stmt none, s)
      else pure (.stmt none, s)
    | .base .deliver =>
      if s.base.stmt.isSome then
        pure (.stmt none, { s with base := { s.base with delivered := true } })
      else pure (.stmt none, s)
    | .leakWitness => pure (.wit s.wit, s)

private def zkWitnessLeakEnv (x₀ : Bool) (w₀ : ℕ) :
    Environment 2 (ZKInput Bool ℕ) (ZKOutput Bool)
      (RoutedNetQ 2 (ZKInput Bool ℕ) (ZKLeakyBackdoor Bool))
      (RoutedNetR (ZKOutput Bool) (ZKLeakyBackR Bool ℕ)) :=
  fun _ _ => do
    let _ ← queryParty 0 (.prove x₀ w₀)
    let r ← queryAdv (.inr .leakWitness)
    match r with
    | .inr (.wit (some w)) => return decide (w = w₀)
    | _ => return false

private theorem zkWitnessLeakEnv_isQueryBounded (x₀ : Bool) (w₀ : ℕ) (κ : ℕ) (z : List Bool) :
    (zkWitnessLeakEnv x₀ w₀ κ z).IsQueryBounded 2 := by
  dsimp only [zkWitnessLeakEnv, queryParty, queryAdv]
  refine ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => ?_).mono (by decide : 1 + 1 ≤ 2)
  refine ((ProbOracleComp.IsQueryBounded.query _).bind fun r => ?_).mono (by decide : 1 + 0 ≤ 1)
  rcases r with _ | ⟨_ | ⟨_ | _⟩⟩ <;> exact .pure _ 0

private theorem fzkLeaky_not_indistinguishableWithin (R : ℕ → Bool → Prop)
    (hw₀ : R 0 true) (hw₂ : R 2 true)
    (f : Bool → ℕ → ℕ) (hf0 : f true 0 = 2) (κ : ℕ) :
    ¬ Game.IndistinguishableWithin
      (fun Z κ' => (exec (fzkLeaky R).toProtocol (dummyAdversary 2 _ _) ∅
        (mapWitnessEnv f Z) κ' []).eval)
      (fun Z κ' => (exec (fzkLeaky R).toProtocol (dummyAdversary 2 _ _) ∅ Z κ' []).eval)
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine Game.IndistinguishableWithin.not_of_lt κ 2 (zkWitnessLeakEnv true 0)
    (zkWitnessLeakEnv_isQueryBounded true 0 κ []) ?_
  have hL :
      (exec (fzkLeaky R).toProtocol (dummyAdversary 2 _ _) ∅
        (mapWitnessEnv f (zkWitnessLeakEnv true 0)) κ []).eval = PMF.pure false := by
    rw [exec_dummyAdversary]
    simp [Machine.run, Machine.link, mapWitnessEnv, zkWitnessLeakEnv, queryParty, queryAdv,
      IdealFunctionality.toProtocol, fzkLeaky, corruptRouter, routeNet, StateT.run, hf0, hw₂]
    simp [Functor.map, StateT.map, -PFunctor.FreeM.map_eq_map]
  have hR :
      (exec (fzkLeaky R).toProtocol (dummyAdversary 2 _ _) ∅
        (zkWitnessLeakEnv true 0) κ []).eval = PMF.pure true := by
    rw [exec_dummyAdversary]
    simp [Machine.run, Machine.link, zkWitnessLeakEnv, queryParty, queryAdv,
      IdealFunctionality.toProtocol, fzkLeaky, corruptRouter, routeNet, StateT.run, hw₀]
    simp [Functor.map, StateT.map, -PFunctor.FreeM.map_eq_map]
  rw [hL, hR, Game.advantage_pure_of_ne (by decide)]
  norm_num

private noncomputable def fzkUnchecked (R : ℕ → Bool → Prop) :
    IdealFunctionality 2 (ZKInput Bool ℕ) (ZKOutput Bool) (ZKBackdoor Bool) (Option Bool) where
  State := ZKState Bool
  init _ C := pure { corrupt0 := decide ((0 : Fin 2) ∈ C) }
  onInput := (fzkMembership R).onInput
  onBackdoor q s :=
    match q with
    | .query => pure (s.stmt, s)
    | .corruptProve x =>
      if s.corrupt0 && s.stmt.isNone then pure (none, { s with stmt := some x })
      else pure (none, s)
    | .deliver =>
      if s.stmt.isSome then pure (none, { s with delivered := true }) else pure (none, s)

private def zkCorruptProveAttack (x₀ : Bool) :
    Environment 2 (ZKInput Bool ℕ) (ZKOutput Bool)
      (RoutedNetQ 2 (ZKInput Bool ℕ) (ZKBackdoor Bool))
      (RoutedNetR (ZKOutput Bool) (Option Bool)) :=
  fun _ _ => do
    let _ ← queryAdv (.inr (.corruptProve x₀))
    let _ ← queryAdv (.inr .deliver)
    return false

private theorem zkCorruptProveAttack_isQueryBounded (x₀ : Bool) (κ : ℕ) (z : List Bool) :
    (zkCorruptProveAttack x₀ κ z).IsQueryBounded 2 := by
  dsimp only [zkCorruptProveAttack, queryAdv]
  refine ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => ?_).mono (by decide : 1 + 1 ≤ 2)
  exact ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0).mono
    (by decide : 1 + 0 ≤ 1)

/-- Witness-indistinguishability checks for `fzkMembership` on the multi-witness relation
`evenBitRel` (`Equiv.swap 0 2` swaps distinct valid witnesses `0` and `2`) across `{Resource}` /
`Within` / `C`, vs. a `2`-query break of `fzkLeaky`. -/
example {Resource : Type*}
    (Within : ℕ → Resource → Environment 2 (ZKInput Bool ℕ) (ZKOutput Bool)
      (RoutedNetQ 2 (ZKInput Bool ℕ) (ZKBackdoor Bool))
      (RoutedNetR (ZKOutput Bool) (Option Bool)) → Prop)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (evenBitRel 0 true ∧ evenBitRel 2 true ∧ Equiv.swap 0 2 0 ≠ 0 ∧ ¬ ∃ w, evenBitRel w false) ∧
    (exec (fzkMembership evenBitRel).toProtocol (dummyAdversary 2 _ _) C
        (mapWitnessEnv (fun _ => Equiv.swap 0 2)
          (fun _ _ => queryParty 0 (.prove true 0) >>= fun _ => pure true)) κ [] =
      exec (fzkMembership evenBitRel).toProtocol (dummyAdversary 2 _ _) C
        (fun _ _ => queryParty 0 (.prove true 0) >>= fun _ => pure true) κ []) ∧
    Game.IndistinguishableWithin
      (fun Z κ' => (exec (fzkMembership evenBitRel).toProtocol (dummyAdversary 2 _ _) C
        (mapWitnessEnv (fun _ => Equiv.swap 0 2) Z) κ' []).eval)
      (fun Z κ' => (exec (fzkMembership evenBitRel).toProtocol (dummyAdversary 2 _ _) C
        Z κ' []).eval)
      Within (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin
      (fun Z κ' => (exec (fzkLeaky evenBitRel).toProtocol (dummyAdversary 2 _ _) ∅
        (mapWitnessEnv (fun _ => Equiv.swap 0 2) Z) κ' []).eval)
      (fun Z κ' => (exec (fzkLeaky evenBitRel).toProtocol (dummyAdversary 2 _ _) ∅
        Z κ' []).eval)
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨⟨by simp [evenBitRel], by simp [evenBitRel], by decide, by simp [evenBitRel]⟩,
   exec_fzkMembership_mapWitnessEnv_eq evenBitRel _ evenBitRel_swap_iff _ C _ κ [],
   fzkMembership_witnessIndistinguishable_indistinguishableWithin evenBitRel _ evenBitRel_swap_iff _
     C [] Within,
   fzkLeaky_not_indistinguishableWithin evenBitRel (by simp [evenBitRel]) (by simp [evenBitRel])
     _ rfl κ⟩

/-- Concrete ideal soundness of `fzkMembership evenBitRel` at `C = {0}` across `{Resource}` and
`Within`, vs. a `2`-query `Game.WithinQueries` break on `fzkUnchecked evenBitRel`. -/
example {Resource : Type*}
    (Within : ℕ → Resource → Environment 2 (ZKInput Bool ℕ) (ZKOutput Bool)
      (RoutedNetQ 2 (ZKInput Bool ℕ) (ZKBackdoor Bool))
      (RoutedNetR (ZKOutput Bool) (Option Bool)) → Prop)
    (κ : ℕ) :
    Game.SuccWithin (zkSoundnessGame (fzkMembership evenBitRel).toProtocol evenBitRel
        (dummyAdversary 2 _ _) {0} [])
      Within (fun _ _ => 0) ∧
    (∀ st₀ st₁ b,
      st₀ ∈ (execMachine (fzkMembership evenBitRel).toProtocol
        (dummyAdversary 2 _ _) κ {0}).init.eval.support →
      (b, st₁) ∈ (Machine.closeEval
        ((execMachine (fzkMembership evenBitRel).toProtocol
          (dummyAdversary 2 _ _) κ {0}).runFrom
          (zkSoundnessProgram evenBitRel (zkCorruptProveAttack false) κ []) st₀)).support →
      st₁.2.stmt ≠ some false) ∧
    (∀ Z, ¬ true ∈ (zkSoundnessGame (fzkMembership evenBitRel).toProtocol evenBitRel
        (dummyAdversary 2 _ _) {0} [] Z κ).support) ∧
    ¬ Game.SuccWithin (zkSoundnessGame (fzkUnchecked evenBitRel).toProtocol evenBitRel
        (dummyAdversary 2 _ _) {0} [])
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨fzkMembership_soundness_succWithin evenBitRel (dummyAdversary 2 _ _) {0} [] Within,
    ?_, ?_, ?_⟩
  · intro st₀ st₁ b hst₀ hx hfalse
    obtain ⟨_, hw⟩ := execMachine_fzkMembership_mem_support_sound evenBitRel
      (dummyAdversary 2 _ _) κ {0}
      (zkSoundnessProgram evenBitRel (zkCorruptProveAttack false) κ []) hst₀ hx false hfalse
    exact hw
  · intro Z hmem
    exact Bool.false_ne_true
      (fzkMembership_soundnessProgram_support_false evenBitRel (dummyAdversary 2 _ _) {0} [] Z κ
        hmem).symm
  · refine Game.SuccWithin.not_of_lt κ 2 (zkCorruptProveAttack false)
      (zkCorruptProveAttack_isQueryBounded false κ []) ?_
    have hwin :
        Game.succProbability (zkSoundnessGame (fzkUnchecked evenBitRel).toProtocol evenBitRel
          (dummyAdversary 2 _ _) {0} [] (zkCorruptProveAttack false) κ) = 1 := by
      rw [Game.succProbability_eq_one_iff]
      change (exec (fzkUnchecked evenBitRel).toProtocol (dummyAdversary 2 _ _) {0}
        (fun κ' z => zkSoundnessProgram evenBitRel (zkCorruptProveAttack false) κ' z) κ []).eval =
        PMF.pure true
      rw [exec_dummyAdversary]
      uc_norm [Machine.run, Machine.link, zkSoundnessProgram, monitorVerifierSoundness,
        isUnsoundZKReply, zkCorruptProveAttack, queryAdv, queryParty, IdealFunctionality.toProtocol,
        fzkUnchecked, fzkMembership, corruptRouter, routeNet, interp_norm, StateT.run_modify,
        evenBitRel]
      simp [StateT.run, uc_norm, pmf_norm]
    rw [hwin]
    norm_num

/-! ### Consuming `.query` and `.prove`-accepting `zkSoundnessGame` witnesses -/

private def zkPopOnceProto : Protocol 2 (ZKInput Bool ℕ) (ZKOutput Bool) Unit Unit :=
  fun _ _ =>
    { State := Bool
      init := pure false
      handle
        | .inl (1, .query), false => pure (some (.verified false), true)
        | .inl _, s => pure (none, s)
        | .inr _, s => pure ((), s) }

private def zkProveAcceptProto : Protocol 2 (ZKInput Bool ℕ) (ZKOutput Bool) Unit Unit :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl (1, .prove _ _), s => pure (some (.verified false), s)
        | .inl _, s => pure (none, s)
        | .inr _, s => pure ((), s) }

private def zkPollOnceEnv :
    Environment 2 (ZKInput Bool ℕ) (ZKOutput Bool)
      (RoutedNetQ 2 (ZKInput Bool ℕ) Unit) (RoutedNetR (ZKOutput Bool) Unit) :=
  fun _ _ => queryParty (1 : Fin 2) .query >>= fun _ => pure false

private def zkProveVerifierEnv :
    Environment 2 (ZKInput Bool ℕ) (ZKOutput Bool)
      (RoutedNetQ 2 (ZKInput Bool ℕ) Unit) (RoutedNetR (ZKOutput Bool) Unit) :=
  fun _ _ => queryParty (1 : Fin 2) (.prove false 0) >>= fun _ => pure false

private theorem succProbability_zkPopOnce_eq_one (κ : ℕ) :
    Game.succProbability (zkSoundnessGame zkPopOnceProto evenBitRel
        (dummyAdversary 2 _ _) ∅ [] zkPollOnceEnv κ) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  change (exec zkPopOnceProto (dummyAdversary 2 _ _) ∅
    (fun κ' z => zkSoundnessProgram evenBitRel zkPollOnceEnv κ' z) κ []).eval = PMF.pure true
  rw [exec_dummyAdversary]
  uc_norm [Machine.run, Machine.link, zkSoundnessProgram, monitorVerifierSoundness,
    isUnsoundZKReply, zkPollOnceEnv, queryParty, zkPopOnceProto, corruptRouter, routeNet,
    interp_norm, StateT.run_modify, ite_true, ite_false, evenBitRel]
  simp [StateT.run, uc_norm, pmf_norm]

private theorem succProbability_zkProveAccept_eq_one (κ : ℕ) :
    Game.succProbability (zkSoundnessGame zkProveAcceptProto evenBitRel
        (dummyAdversary 2 _ _) ∅ [] zkProveVerifierEnv κ) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  change (exec zkProveAcceptProto (dummyAdversary 2 _ _) ∅
    (fun κ' z => zkSoundnessProgram evenBitRel zkProveVerifierEnv κ' z) κ []).eval = PMF.pure true
  rw [exec_dummyAdversary]
  uc_norm [Machine.run, Machine.link, zkSoundnessProgram, monitorVerifierSoundness,
    isUnsoundZKReply, zkProveVerifierEnv, queryParty, zkProveAcceptProto, corruptRouter, routeNet,
    interp_norm, StateT.run_modify, ite_true, ite_false, evenBitRel]
  simp [StateT.run, uc_norm, pmf_norm]

/-- Negative witnesses for `zkSoundnessGame`: both a consuming pop-once `.query` protocol
(`zkPopOnceProto`) and a `.prove`-accepting protocol (`zkProveAcceptProto`) are caught with
probability `1` by a 1-query environment. -/
example (κ : ℕ) :
    Game.succProbability (zkSoundnessGame zkPopOnceProto evenBitRel
        (dummyAdversary 2 _ _) ∅ [] zkPollOnceEnv κ) = 1 ∧
      ¬ Game.SuccWithin (zkSoundnessGame zkPopOnceProto evenBitRel (dummyAdversary 2 _ _) ∅ [])
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      Game.succProbability (zkSoundnessGame zkProveAcceptProto evenBitRel
        (dummyAdversary 2 _ _) ∅ [] zkProveVerifierEnv κ) = 1 ∧
      ¬ Game.SuccWithin (zkSoundnessGame zkProveAcceptProto evenBitRel (dummyAdversary 2 _ _) ∅ [])
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hq1 : (zkPollOnceEnv κ []).IsQueryBounded 1 :=
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
  have hq2 : (zkProveVerifierEnv κ []).IsQueryBounded 1 :=
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
  exact ⟨succProbability_zkPopOnce_eq_one κ,
    Game.SuccWithin.not_of_lt κ 1 zkPollOnceEnv hq1
      ((succProbability_zkPopOnce_eq_one κ).symm ▸ by norm_num),
    succProbability_zkProveAccept_eq_one κ,
    Game.SuccWithin.not_of_lt κ 1 zkProveVerifierEnv hq2
      ((succProbability_zkProveAccept_eq_one κ).symm ▸ by norm_num)⟩

/-! ### Stateful two-phase `nizkSoundnessGame` positive and negative witnesses -/

private structure LockedNonceState : Type where
  nonce : List Bool
  locked : Bool := false
  accepted : Bool := false

private def nizkLockedNonceProto :
    Protocol 1 NIZKInput NIZKOutput (Option (List Bool)) (Option (List Bool)) :=
  fun κ _ =>
    { State := LockedNonceState
      init := do
        let r ← Cslib.BitString.uniformBits κ
        return { nonce := r }
      handle
        | .inl (_, .verify _ _), s =>
          if !s.locked then pure (some (.verifyHandle 0), { s with locked := true })
          else pure (none, s)
        | .inl (_, .pollVerify 0), s => pure (some (.verified s.accepted), s)
        | .inl _, s => pure (none, s)
        | .inr none, s => pure (if !s.locked then some s.nonce else none, s)
        | .inr (some g), s =>
          pure (none, if s.locked && g == s.nonce then { s with accepted := true } else s) }

private def nizkLockedNonceAttack :
    NIZKSoundnessAdv 0
      (RoutedNetQ 1 NIZKInput (Option (List Bool)))
      (RoutedNetR NIZKOutput (Option (List Bool))) (List Bool) where
  submit _ _ := do
    let r ← queryAdv (n := 1) (In := NIZKInput) (Out := NIZKOutput) (.inr none)
    match r with
    | .inr (some nonce) => return { stmt := [], proof := [], state := nonce }
    | _ => return { stmt := [], proof := [], state := [] }
  settle _ _ st _ _ _ := do
    let _ ← queryAdv (n := 1) (In := NIZKInput) (Out := NIZKOutput) (.inr (some st))
    return ()

private theorem nizkLockedNonceAttack_isQueryBounded (κ : ℕ) :
    (nizkSoundnessProgram (fun _ _ _ => false) (fun _ => 0) 0 κ []
      nizkLockedNonceAttack).IsQueryBounded 4 := by
  have hsub : (nizkLockedNonceAttack.submit κ []).IsQueryBounded 1 := by
    dsimp only [nizkLockedNonceAttack, queryAdv]
    refine ((ProbOracleComp.IsQueryBounded.query _).bind fun r => ?_).mono (by omega : 1 + 0 ≤ 1)
    rcases r with _ | (_ | _) <;> exact .pure _ 0
  have hset : ∀ st s p h, (nizkLockedNonceAttack.settle κ [] st s p h).IsQueryBounded 1 :=
    fun _ _ _ _ => ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0).mono
      (by omega : 1 + 0 ≤ 1)
  dsimp only [nizkSoundnessProgram]
  refine (hsub.bind fun c => ?_).mono (by omega : 1 + 3 ≤ 4)
  refine ((ProbOracleComp.IsQueryBounded.query _).bind fun out => ?_).mono (by omega : 1 + 2 ≤ 3)
  rcases out with _ | (_ | _ | h | _)
  · exact .pure _ 2
  · exact .pure _ 2
  · exact .pure _ 2
  · refine ((hset c.state c.stmt c.proof h).bind fun _ => ?_).mono (by omega : 1 + 1 ≤ 2)
    refine ((ProbOracleComp.IsQueryBounded.query _).bind fun ver => ?_).mono (by omega : 1 + 0 ≤ 1)
    rcases ver with _ | (_ | _ | _ | b) <;> try exact .pure _ 0
    cases b <;> exact .pure _ 0
  · exact .pure _ 2

private theorem succProbability_nizkLockedNonce_eq_one (κ : ℕ) :
    Game.succProbability (nizkSoundnessGame nizkLockedNonceProto (fun _ _ _ => false) (fun _ => 0)
        (dummyAdversary 1 _ _) ∅ 0 [] nizkLockedNonceAttack κ) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  change (exec nizkLockedNonceProto (dummyAdversary 1 _ _) ∅
    (fun κ' z => nizkSoundnessProgram (fun _ _ _ => false) (fun _ => 0) 0 κ' z
      nizkLockedNonceAttack) κ []).eval = PMF.pure true
  rw [exec_dummyAdversary]
  uc_norm [Machine.run, Machine.link, nizkLockedNonceProto, corruptRouter, routeNet,
    nizkSoundnessProgram, nizkLockedNonceAttack, queryAdv, queryParty, StateT.run,
    Finset.notMem_empty, Bool.not_false, Bool.true_and, beq_self_eq_true, ite_true, ite_false,
    Bool.false_eq_true, and_false, exists_const, not_false_eq_true, decide_true]
  exact PMF.bind_const _ _

/-- Positive soundness of `fnizk` and negative stateful 2-query attack against
`nizkLockedNonceProto` winning `nizkSoundnessGame` with probability `1` under `dummyAdversary`. -/
example (κ : ℕ) :
    let R : ℕ → List Bool → List Bool → Bool := fun _ _ _ => false
    let WithinQ : ℕ → ℕ → NIZKSoundnessAdv 0
        (RoutedNetQ 1 NIZKInput (Option (List Bool)))
        (RoutedNetR NIZKOutput (Option (List Bool))) (List Bool) → Prop :=
      fun k q adv =>
        Game.WithinQueries k q (fun k' z => nizkSoundnessProgram R (fun _ => 0) 0 k' z adv)
    (∀ (adv : NIZKSoundnessAdv 0 (RoutedNetQ 1 NIZKInput NIZKBackQ)
        (RoutedNetR NIZKOutput NIZKBackR) (List Bool)) b,
      b ∈ (nizkSoundnessGame (fnizk 0 R (fun _ => 0) (fun _ => 0) (fun _ => 0)).toProtocol
        R (fun _ => 0) (dummyAdversary 1 _ _) ∅ 0 [] adv κ).support → b = false) ∧
    Game.SuccWithin
      (nizkSoundnessGame (fnizk 0 R (fun _ => 0) (fun _ => 0) (fun _ => 0)).toProtocol
        R (fun _ => 0) (dummyAdversary 1 _ _) ∅ 0 [])
      (fun (_ : ℕ) (_ : ℕ) (_ : NIZKSoundnessAdv 0 _ _ (List Bool)) => True) (fun _ _ => 0) ∧
    Game.succProbability (nizkSoundnessGame nizkLockedNonceProto R (fun _ => 0)
        (dummyAdversary 1 _ _) ∅ 0 [] nizkLockedNonceAttack κ) = 1 ∧
    ¬ Game.SuccWithin (nizkSoundnessGame nizkLockedNonceProto R (fun _ => 0)
        (dummyAdversary 1 _ _) ∅ 0 []) WithinQ (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨fun adv b hb => fnizk_soundnessProgram_support_false _ _ _ _ _ ∅ 0 [] adv κ hb,
   fnizk_soundness_succWithin _ _ _ _ _ ∅ 0 [] _,
   succProbability_nizkLockedNonce_eq_one κ,
   Game.SuccWithin.not_of_lt κ 4 nizkLockedNonceAttack (nizkLockedNonceAttack_isQueryBounded κ)
     ((succProbability_nizkLockedNonce_eq_one κ).symm ▸ by norm_num)⟩

end CslibFrontierTests.Crypto.ConcreteFzkMembership

/-!
## 7. `Profile.execCut` Target Hardening (`#10521`)

Module-mode client tests exercising every public declaration of
`CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK/ExecCut.lean` and
`SigmaZKInternal.closeEval_sigmaZKProtocol_handle` across arbitrary static corruption sets `C`:

1. **Unbounded `X = List Bool` and `(κ, z)`-scaling non-vacuity**: `(κ + 1)`-fold repeated Sigma
   protocol over unbounded statements, commitments, challenges, and responses, with an interactive
   environment `scaleEnv` whose request cost grows without any constant bound in either `κ` or `z`.
2. **Minimal-hypothesis checks**: non-steady `storeReplyAdv` (fails both
   `SteadyAdversaryAdmissible` and `SigmaZKAdversaryAdmissible`), non-cost-bounded `relayRespAdv`
   (satisfies `SigmaZKAdversaryAdmissible`, fails `AdversaryRequestCostBounded` and
   `SteadyAdversaryAdmissible`), and arbitrary (not assumed computable) relations, verifiers,
   `PolynomiallyBounded` length bounds, and non-PPT-assumed adversaries.
3. **Finite-carrier closed real execution**: `boolFinCfg` (`W = X = T = E = Z = Bool`) certified
   via `SigmaZKInternal.closeEval_sigmaZKProtocol_handle`, exercising
   `adversaryRequestCostBounded_sigmaZKSim`, `Computational.execCap_of_cost`,
   `isPPT_exec_of_cost`, and `isPPT_real_exec_sigmaZK_execCut` (without explicit length-bound
   hypotheses).
4. **`[Finite X]` boundary separation**: `sigmaZKSim` fails `AdversaryRequestCostBounded` over
   `X = List Bool`.
5. **`#10521` echo-doubling separation**: `(doubleAdv, iterEchoEnv)` is admitted by
   `sigmaZKTargetProfile` and rejected by `sigmaZKExecCutTarget`, and `iterEchoEnv` is rejected by
   `HasPolyRequestCost` and `sigmaZKExecCutSource`.
-/

namespace CslibFrontierTests.Crypto.SigmaZKExecCut

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC Cslib.Probability
  Turing.MultiTapeTM
open scoped NNReal

/-! ### 7.1 Unbounded `X = List Bool` and `(κ, z)`-scaling non-vacuity -/

private noncomputable abbrev predSigma {X : Type} (ok : X → Bool) :
    SigmaProtocol Bool X Bool Bool Bool where
  State := Unit
  commit _ _ := PMF.pure (false, ())
  respond _ _ _ _ := true
  verify x t c z := if ok x then (!t && z) else (t == c)

private def listLangDec (x : List Bool) : Bool :=
  if x.take 1 = [true] then true else false

private def listRel (w : Bool) (x : List Bool) : Prop :=
  w = true ∧ x.take 1 = [true]

private instance : DecidableRel listRel :=
  fun w x => inferInstanceAs (Decidable (w = true ∧ x.take 1 = [true]))

private noncomputable abbrev listBaseSigma := predSigma listLangDec

private def listSampleCommit (_ : Bool) (_ : List Bool) : ProbComp (Bool × Unit) :=
  pure (false, ())

private def listBaseSimComp (x : List Bool) (c : Bool) : ProbComp (Bool × Bool) :=
  pure (if listLangDec x then false else c, true)

private noncomputable def listBaseSimPMF (x : List Bool) (c : Bool) : PMF (Bool × Bool) :=
  PMF.pure (if listLangDec x then false else c, true)

private theorem listBase_commitRealized : listBaseSigma.CommitRealizedBy listSampleCommit :=
  fun _ _ => ProbComp.eval_pure _

private theorem listBase_sound :
    listBaseSigma.SpecialSoundness listRel (fun _ _ _ _ _ _ => true) := by
  intro y t c z c' z' hne hy hy'
  by_cases hx : y.take 1 = [true]
  · exact ⟨rfl, hx⟩
  · simp only [SigmaProtocol.Accepts, listLangDec, hx, ↓reduceIte,
      Bool.false_eq_true, beq_iff_eq] at hy hy'
    exact absurd (hy.symm.trans hy') hne

private theorem listBase_hvzk : listBaseSigma.SpecialHVZK listRel listBaseSimPMF := by
  refine ⟨fun y c tz htz => ?_, fun w x hwx c => ?_⟩
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp htz
    by_cases hx : y.take 1 = [true] <;>
      simp [SigmaProtocol.Accepts, listLangDec, hx]
  · obtain ⟨rfl, hx⟩ := hwx
    simp [listBaseSimPMF, SigmaProtocol.transcript, listBaseSigma, predSigma, listLangDec, hx]

private theorem listBase_hver :
    SigmaProtocol.EfficientVerifier (fun _ : ℕ => listBaseSigma)
      (sigmaZKEncoding encBits encBool encBool encBool) := by
  refine ⟨fun p =>
    let t := Decoder.bool.decode p.2.2.1
    let c := Decoder.bool.decode p.2.2.2.1
    let z := Decoder.bool.decode p.2.2.2.2
    if p.2.1.take 1 = [true] then (!t && z) else (t == c), by realize_ppt, fun _ y t c z => ?_⟩
  dsimp only
  simp only [Decoder.decode_enc, listLangDec, encBits_apply]
  by_cases hx : y.take 1 = [true] <;> simp [hx]

private theorem listBase_hsimPPT :
    SigmaProtocol.Simulator.IsPPT (sigmaZKEncoding encBits encBool encBool encBool)
      (fun _ => listBaseSimComp) := by
  let prog (p : ℕ × List Bool × List Bool) : ProbComp (List Bool × List Bool) :=
    pure (encBool (if p.2.1.take 1 = [true] then false else Decoder.bool.decode p.2.2),
      encBool true)
  have _ := Decoder.bool.computableInPolyTime
  refine SigmaProtocol.Simulator.IsPPT.of_word (program := prog)
    (by realize_ppt [prog, SigmaProtocol.encSimulatorWordInput]) fun _ y c => ?_
  simp only [listBaseSimComp, listLangDec, prog, ProbComp.eval_pure, Decoder.decode_enc,
    encBits_apply, PMF.pure_map, Prod.map_apply]
  by_cases hx : y.take 1 = [true] <;> simp [hx]

private abbrev decBoolList : Decoder (encList encBool) := Decoder.list Decoder.bool
private abbrev ListRepFQ := SigmaZKFullNetQ (List Bool) (List Bool) (List Bool) (List Bool)
private abbrev ListRepFR := SigmaZKFullNetR (List Bool) (List Bool) (List Bool) (List Bool)
private abbrev ListRepQ := RoutedNetQ 2 (ZKInput (List Bool) Bool) ListRepFQ
private abbrev ListRepR := RoutedNetR (ZKOutput (List Bool)) ListRepFR
private abbrev ListRepAdv :=
  ExecAdversary 2 (ZKInput (List Bool) Bool) (ZKOutput (List Bool)) ListRepFQ ListRepFR
    (List Bool) (List Bool)
private abbrev listPartyPort := zkPartyPort Decoder.bits Decoder.bool
private abbrev listRawNetPort :=
  sigmaZKRawNetPort Decoder.bits decBoolList decBoolList decBoolList
private abbrev listRepNetPort :=
  sigmaZKRealNetPort Decoder.bits Decoder.bool decBoolList decBoolList decBoolList

private noncomputable abbrev listRepCfg :=
  listRepetitionParams listRel listBaseSigma listSampleCommit
private abbrev listRepSim := listRepetitionSim false listBaseSimComp

private theorem listRep_isPPT :
    listRepCfg.IsPPT listRepSim encBits (encList encBool) (encList encBool) (encList encBool) :=
  listRepetitionParams_isPPT listBaseSigma false listSampleCommit listBaseSimComp listBase_hver
    (by realize_ppt) listBase_hsimPPT

private theorem listRep_security :
    SigmaZKSecurity listRepCfg listRepSim (fun _ => 0) (fun κ => ((2 : ℝ≥0)⁻¹) ^ (κ + 1)) :=
  sigmaZKSecurity_listRepetition listBaseSigma false listSampleCommit listBaseSimComp
    listBase_commitRealized listBase_sound listBase_hvzk (fun _ _ => ProbComp.eval_pure _)

private theorem negligible_half_pow_succ :
    Negligible (fun κ => ((2 : ℝ≥0)⁻¹) ^ (κ + 1)) := by
  simpa [one_div] using negligible_one_div_two_pow.shift 1

private theorem fzkListRel_isPPT :
    (fzkMembership listRel).toProtocol.IsPPT listPartyPort (zkBackPort Decoder.bits) :=
  (fzkMembership_isPPT Decoder.bits Decoder.bool listRel
    (fun w x => w && listLangDec x)
    (fun w x => by cases w <;> by_cases hx : x.take 1 = [true] <;> simp [listRel, listLangDec, hx])
    (by realize_ppt [listLangDec])
    listLangDec
    (fun x => by by_cases hx : x.take 1 = [true] <;> simp [listRel, listLangDec, hx])
    (by realize_ppt [listLangDec])).toProtocol

private theorem length_encList_bool (l : List Bool) :
    (encList encBool l).length = 3 * l.length := by
  rw [length_encList_of_forall encBool l (k := 1) (fun b _ => by cases b <;> rfl)]
  omega

private theorem polyBounded_linear (c : ℕ) :
    Cslib.PolynomiallyBounded (fun n => c * (n + 1)) :=
  Cslib.polynomiallyBounded_iff_le.mpr ⟨c, 1, fun _ => by simp⟩

private theorem listRep_ch_len (κ : ℕ) (e : List Bool)
    (he : e ∈ (listRepCfg.sampleChallenge κ).eval.support) :
    (encList encBool e).length ≤ 3 * (κ + 1) := by
  dsimp only [listRepCfg, listRepetitionParams] at he
  rw [ProbComp.eval_replicate_iid, PMF.mem_support_map_iff] at he
  rcases he with ⟨v, _, rfl⟩
  simp only [length_encList_bool, List.length_ofFn, le_refl]

private theorem listRep_com_len (κ : ℕ) (w : Bool) (x : List Bool)
    (ts : List Bool × List Unit) (_ : listRel w x)
    (hts : ts ∈ (listRepCfg.sampleCommit κ w x).eval.support) :
    (encList encBool ts.1).length ≤ 3 * (κ + (encBool w).length + (encBits x).length + 1) := by
  rw [listRep_security.commit_realized κ w x] at hts
  rcases (PMF.mem_support_map_iff _ _ _).mp hts with ⟨v, _, rfl⟩
  simp only [length_encList_bool, List.length_map, List.length_ofFn]
  omega

private theorem listRep_resp_len (κ : ℕ) (w : Bool) (x : List Bool)
    (ts : List Bool × List Unit) (e : List Bool) (_ : listRel w x)
    (hts : ts ∈ (listRepCfg.sampleCommit κ w x).eval.support) :
    (encList encBool ((listRepCfg.proto κ).respond w x ts.2 e)).length ≤
      3 * (κ + (encBool w).length + (encBits x).length + (encList encBool e).length + 1) := by
  rw [listRep_security.commit_realized κ w x] at hts
  rcases (PMF.mem_support_map_iff _ _ _).mp hts with ⟨v, _, rfl⟩
  simp only [listRepCfg, listRepetitionParams, listRepetition, length_encList_bool,
    List.length_zipWith, List.length_map, List.length_ofFn]
  omega

private theorem listRep_sim_len (κ : ℕ) (x e : List Bool) (tz : List Bool × List Bool)
    (htz : tz ∈ (listRepSim κ x e).eval.support) :
    (encList encBool tz.1).length + (encList encBool tz.2).length ≤
      6 * (κ + (encBits x).length + (encList encBool e).length + 1) := by
  have hmapM : ∀ l : List Bool, l.mapM (listBaseSimComp x) =
      pure (l.map fun c => (if listLangDec x then false else c, true)) := fun l => by
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [List.mapM_cons, listBaseSimComp, ih]
  dsimp only [listRepSim, listRepetitionSim] at htz
  rw [hmapM, pure_bind, ProbComp.eval_pure, PMF.mem_support_pure_iff] at htz
  subst htz
  simp only [length_encList_bool, List.length_map, List.length_take, List.length_append,
    List.length_replicate]
  omega

private def scaleStmt (κ : ℕ) (z : List Bool) : List Bool :=
  true :: (encUnary κ ++ z)

private def proveQueryWord (x : List Bool) : List Bool :=
  listPartyPort.query (0, .prove x true)

@[local fun_prop]
private theorem computable_encUnary_bits :
    ComputableInPolyTime (fun κ : ℕ => encUnary κ) encUnary encBits :=
  .of_eq fun _ => rfl

@[local fun_prop]
private theorem computable_proveQueryWord :
    ComputableInPolyTime proveQueryWord encBits encBits := by
  have h : ComputableInPolyTime (fun x : List Bool => ((0 : Fin 2), some (x, true)))
      encBits (encProd (encFinEnum (Fin 2)) (encSilentOption (encProd encBits encBool))) := by
    realize_ppt
  exact h.encoding_comp.of_enc_eq fun _ => rfl

private theorem length_proveQueryWord (x : List Bool) :
    (proveQueryWord x).length = 2 * x.length + (2 * (encFinEnum (Fin 2) 0).length + 4) := by
  enc_len [proveQueryWord, listPartyPort, zkPartyPort, WordPort.party, zkInputPort,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]

private def scaleEnv :
    Environment 2 (ZKInput (List Bool) Bool) (ZKOutput (List Bool)) ListRepQ ListRepR :=
  fun κ z => do
    let _ ← queryParty 0 (.prove (scaleStmt κ z) true)
    let _ ← queryAdv (.inr (.inl .initChallenge))
    let _ ← queryAdv (.inr (.inl .readCommit))
    let _ ← queryAdv (.inr (.inl .readResp))
    let _ ← queryParty 1 .query
    return true

private theorem scaleEnv_isPPT : scaleEnv.IsPPT listPartyPort listRepNetPort := by
  let call (e : EnvParam) (ch : Unit ⊕ Unit) (msg : List Bool) :
      FunctionOracleComp (Unit ⊕ Unit) (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query (ch, msg)
  let prog (e : EnvParam) : FunctionOracleComp (Unit ⊕ Unit) Bool := do
    let _ ← call e (.inl ()) (proveQueryWord (scaleStmt e.secParam e.aux))
    let _ ← call e (.inr ()) (listRepNetPort.query (.inr (.inl .initChallenge)))
    let _ ← call e (.inr ()) (listRepNetPort.query (.inr (.inl .readCommit)))
    let _ ← call e (.inr ()) (listRepNetPort.query (.inr (.inl .readResp)))
    let _ ← call e (.inl ()) (listPartyPort.query (1, .query))
    return true
  have hprog : IsOraclePPTOn encEnvParam encBool prog := by realize_ppt [prog, call, scaleStmt]
  refine hprog.congr fun _ _ _ _ => ?_
  dsimp only [scaleEnv, queryParty, queryAdv, ProbOracleComp.lowerWith, prog, call, proveQueryWord]
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure, WordInterface.lowerQuery, WordInterface.exec, WordInterface.sum,
    WordInterface.net, Sum.elim_inl, Sum.elim_inr, bind_map_left]
  rfl

private theorem scaleEnv_cost : HasPolyRequestCost listPartyPort listRepNetPort scaleEnv := by
  let iE := WordInterface.exec listPartyPort listRepNetPort
  let cRest := (2 * (encFinEnum (Fin 2) 0).length + 7) +
    iE.requestCost (.inr (.inr (.inr (.inl .initChallenge)))) +
    iE.requestCost (.inr (.inr (.inr (.inl .readCommit)))) +
    iE.requestCost (.inr (.inr (.inr (.inl .readResp)))) +
    iE.requestCost (.inr (.inl (1, .query)))
  refine ⟨fun p => 2 * (p.1 + p.2.length) + cRest, by realize_ppt, fun κ z => ?_⟩
  have hp : iE.requestCost (.inr (.inl (0, .prove (scaleStmt κ z) true))) =
      2 * (κ + z.length) + (2 * (encFinEnum (Fin 2) 0).length + 7) := by
    change (proveQueryWord (scaleStmt κ z)).length + 1 = _
    rw [length_proveQueryWord]
    simp only [scaleStmt, List.length_cons, List.length_append, encUnary_apply,
      List.length_replicate]
    omega
  dsimp only [scaleEnv, queryParty, queryAdv]
  exact ((OracleComp.IsCostBounded.query (cost := iE.requestCost) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := iE.requestCost) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := iE.requestCost) _).bind fun _ =>
        (OracleComp.IsCostBounded.query (cost := iE.requestCost) _).bind fun _ =>
          (OracleComp.IsCostBounded.query (cost := iE.requestCost) _).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Definitional checks for `sigmaZKExecCutSource` and `sigmaZKExecCutTarget`, plus non-triviality
of `listRel`. -/
theorem sigmaZK_execCut_profile_defeq {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (R : Bool → List Bool → Prop) :
    let src := sigmaZKExecCutSource Decoder.bits Decoder.bool decBoolList decBoolList decBoolList
      control
    src.Eligible = (sigmaZKSourceProfile Decoder.bits Decoder.bool decBoolList decBoolList
      decBoolList control).Eligible ∧
    src.tester = (fun _ _ Zenv => HasPolyRequestCost listPartyPort control Zenv) ∧
    sigmaZKExecCutTarget Decoder.bits Decoder.bool control R =
      Computational.Profile.execCut listPartyPort (zkBackPort Decoder.bits) control
        (fzkMembership R).toProtocol ∧
    listRel true [true] ∧ ¬ ∃ w, listRel w [] :=
  ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, fun ⟨_, _, h⟩ => by simp at h⟩

/-- `scaleEnv` has a polynomial request-cost bound, yet no constant bound along either `κ` (at
`z = []`) or `z` (at `κ = 0`). -/
theorem sigmaZK_execCut_scaleEnv_unbounded :
    let iE := WordInterface.exec listPartyPort listRepNetPort
    HasPolyRequestCost listPartyPort listRepNetPort scaleEnv ∧
    (∀ c, ∃ κ, ¬ OracleComp.IsCostBounded iE.requestCost (scaleEnv κ []) c) ∧
    (∀ c, ∃ z, ¬ OracleComp.IsCostBounded iE.requestCost (scaleEnv 0 z) c) := by
  have hlb (κ : ℕ) (z : List Bool) (c : ℕ)
      (h : OracleComp.IsCostBounded (WordInterface.exec listPartyPort listRepNetPort).requestCost
        (scaleEnv κ z) c) : κ + z.length + 1 ≤ c := by
    have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp h).1
    change (proveQueryWord (scaleStmt κ z)).length + 1 ≤ c at h1
    rw [length_proveQueryWord] at h1
    simp only [scaleStmt, List.length_cons, List.length_append, encUnary_apply,
      List.length_replicate] at h1
    omega
  exact ⟨scaleEnv_cost, fun c => ⟨c, fun h => by
      have := hlb c [] c h
      simp at this⟩,
    fun c => ⟨List.replicate c false, fun h => by
      have := hlb 0 (List.replicate c false) c h
      simp at this⟩⟩

/-- Positive `(κ, z)`-scaling non-vacuity across every static corruption set `C` over unbounded
`X = T = E = Z = List Bool`: exercises `sigmaZK_execCut_dummy_witness` (including `.carry`, `.close`
on the growing sampler `fun κ => pure (encUnary κ)`, and `.isPPT_ideal_exec`),
`sigmaZK_execCut_witness`, `sigmaZK_emulatesOn_execCut_admissible`,
`sigmaZK_listRepetition_emulatesOn_execCut_admissible`, `isPPT_ideal_exec_sigmaZK_dummy_execCut`,
and `isPPT_ideal_exec_sigmaZK_execCut`. -/
theorem sigmaZK_execCut_positive_nonvacuity (C : Finset (Fin 2)) :
    let src := sigmaZKExecCutSource Decoder.bits Decoder.bool decBoolList decBoolList decBoolList
      listRepNetPort
    let tgt := sigmaZKExecCutTarget Decoder.bits Decoder.bool listRepNetPort listRel
    let dAdv := dummyAdversary 2 ListRepQ ListRepR
    let draw : ℕ → ProbComp (List Bool) := fun κ => pure (encUnary κ)
    tgt.Tests listPartyPort listRepNetPort (sigmaZKSim listRepCfg listRepSim) C scaleEnv ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (sigmaZKProtocol listRepCfg) dAdv C scaleEnv) draw κ)
      (Computational.sampled
        (exec (fzkMembership listRel).toProtocol (sigmaZKSim listRepCfg listRepSim) C scaleEnv)
        draw κ)) ∧
    Computational.Witness listPartyPort listRepNetPort src tgt (sigmaZKProtocol listRepCfg)
      (fzkMembership listRel).toProtocol dAdv (compSim (sigmaZKSim listRepCfg listRepSim) dAdv) ∧
    Computational.EmulatesOn listPartyPort listRepNetPort src tgt (sigmaZKProtocol listRepCfg)
      (fzkMembership listRel).toProtocol ∧
    IsPPT encBool (fun κ z => exec (fzkMembership listRel).toProtocol
      (sigmaZKSim listRepCfg listRepSim) C scaleEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (fzkMembership listRel).toProtocol
      (compSim (sigmaZKSim listRepCfg listRepSim) dAdv) C scaleEnv κ z) := by
  intro src tgt dAdv draw
  have hElig : src.Eligible listRepNetPort dAdv :=
    sigmaZKSourceProfile_eligible_dummy Decoder.bits Decoder.bool decBoolList decBoolList
      decBoolList
  have hZ : src.Tests listPartyPort listRepNetPort dAdv C scaleEnv :=
    ⟨scaleEnv_isPPT, scaleEnv_cost⟩
  have hDummy := sigmaZK_execCut_dummy_witness listRepCfg Decoder.bits Decoder.bool decBoolList
    decBoolList decBoolList listRep_isPPT listRep_security negligible_zero negligible_half_pow_succ
  have _ : IsPPT encBool (fun κ z => exec (fzkMembership listRel).toProtocol
      (sigmaZKSim listRepCfg listRepSim) C scaleEnv κ z) :=
    hDummy.isPPT_ideal_exec rfl (fun hT => hT.2)
      (WordPort.computable_partyIndex (zkInputPort Decoder.bits Decoder.bool)) fzkListRel_isPPT hZ
  have _ := sigmaZK_emulatesOn_execCut_admissible listRepCfg Decoder.bits Decoder.bool decBoolList
    decBoolList decBoolList listRepNetPort listRep_isPPT listRep_security negligible_zero
    negligible_half_pow_succ
  have hRepEm := sigmaZK_listRepetition_emulatesOn_execCut_admissible listBaseSigma (by decide)
    listSampleCommit listBaseSimComp Decoder.bits Decoder.bool Decoder.bool Decoder.bool
    Decoder.bool
    listRepNetPort listBase_hver (by realize_ppt) listBase_hsimPPT listBase_commitRealized
    listBase_sound listBase_hvzk (fun _ _ => ProbComp.eval_pure _)
  exact ⟨hDummy.carry C scaleEnv hZ,
    hDummy.close C scaleEnv hZ draw computable_encUnary_bits.isPPTOn,
    sigmaZK_execCut_witness listRepCfg Decoder.bits Decoder.bool decBoolList decBoolList decBoolList
      listRepNetPort listRep_isPPT listRep_security negligible_zero negligible_half_pow_succ
      dAdv hElig,
    hRepEm,
    isPPT_ideal_exec_sigmaZK_dummy_execCut listRepCfg Decoder.bits Decoder.bool decBoolList
      decBoolList decBoolList listRep_isPPT fzkListRel_isPPT C scaleEnv_isPPT scaleEnv_cost,
    isPPT_ideal_exec_sigmaZK_execCut listRepCfg Decoder.bits Decoder.bool decBoolList decBoolList
      decBoolList listRepNetPort listRep_isPPT fzkListRel_isPPT hElig.1 hElig.2.sendsBounded C
      scaleEnv_isPPT scaleEnv_cost⟩

/-- Exercises `execCap_fzkMembership_sigmaZKSim_of_cost`, `protocolCap_sigmaZKProtocol_of_len`, and
`execCap_sigmaZKProtocol_of_len` on the unbounded repeated instance `listRepCfg` with `scaleEnv`
across every static corruption set `C`. -/
theorem sigmaZK_execCut_listRep_caps (C : Finset (Fin 2)) :
    let dAdv := dummyAdversary 2 ListRepQ ListRepR
    Computational.ExecCap listPartyPort (zkBackPort Decoder.bits) listRepNetPort
      (fzkMembership listRel).toProtocol (sigmaZKSim listRepCfg listRepSim) C scaleEnv ∧
    Computational.ProtocolCap listPartyPort listRawNetPort (sigmaZKProtocol listRepCfg)
      dAdv C scaleEnv ∧
    Computational.ExecCap listPartyPort listRawNetPort listRepNetPort (sigmaZKProtocol listRepCfg)
      dAdv C scaleEnv := by
  have hElig := sigmaZKSourceProfile_eligible_dummy Decoder.bits Decoder.bool decBoolList
    decBoolList decBoolList
  have _ := listRep_isPPT.sim_isPPTOn
  exact ⟨execCap_fzkMembership_sigmaZKSim_of_cost listRepCfg listRepSim Decoder.bits Decoder.bool
      decBoolList decBoolList decBoolList (polyBounded_linear 3) (polyBounded_linear 6)
      listRep_ch_len listRep_sim_len C scaleEnv scaleEnv_cost,
    protocolCap_sigmaZKProtocol_of_len listRepCfg Decoder.bits Decoder.bool decBoolList decBoolList
      decBoolList listRepNetPort (polyBounded_linear 3) (polyBounded_linear 3)
      (polyBounded_linear 3) listRep_ch_len listRep_com_len listRep_resp_len hElig.2.sendsBounded
      C scaleEnv scaleEnv_cost,
    execCap_sigmaZKProtocol_of_len listRepCfg Decoder.bits Decoder.bool decBoolList decBoolList
      decBoolList listRepNetPort (polyBounded_linear 3) (polyBounded_linear 3)
      (polyBounded_linear 3) listRep_ch_len listRep_com_len listRep_resp_len hElig.1
      hElig.2.sendsBounded C scaleEnv scaleEnv_cost⟩

/-! ### 7.2 Minimal-hypothesis checks: non-steady, non-cost-bounded, and arbitrary parameters -/

private def bitsControlPort : WordPort (List Bool) (List Bool) where
  query := encBits
  queryDecoder := Decoder.bits
  reply := encBits
  replyDecoder := Decoder.bits

private def bitsScaleEnv :
    Environment 2 (ZKInput (List Bool) Bool) (ZKOutput (List Bool)) (List Bool) (List Bool) :=
  fun κ z => do
    let _ ← queryParty 0 (.prove (scaleStmt κ z) true)
    let _ ← queryAdv (scaleStmt κ z)
    return true

private theorem bitsScaleEnv_isPPT : bitsScaleEnv.IsPPT listPartyPort bitsControlPort := by
  let prog (e : EnvParam) : FunctionOracleComp (Unit ⊕ Unit) Bool := do
    let _ ← List.take e.replyBound <$>
      ProbOracleComp.query ((.inl () : Unit ⊕ Unit), proveQueryWord (scaleStmt e.secParam e.aux))
    let _ ← List.take e.replyBound <$>
      ProbOracleComp.query ((.inr () : Unit ⊕ Unit), scaleStmt e.secParam e.aux)
    return true
  have hprog : IsOraclePPTOn encEnvParam encBool prog := by realize_ppt [prog, scaleStmt]
  refine hprog.congr fun _ _ _ _ => ?_
  dsimp only [bitsScaleEnv, queryParty, queryAdv, ProbOracleComp.lowerWith, prog, proveQueryWord]
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure, WordInterface.lowerQuery, WordInterface.exec, WordInterface.sum,
    WordInterface.net, Sum.elim_inl, Sum.elim_inr, bind_map_left]
  rfl

private theorem bitsScaleEnv_cost :
    HasPolyRequestCost listPartyPort bitsControlPort bitsScaleEnv := by
  let iE := WordInterface.exec listPartyPort bitsControlPort
  let c0 := 2 * (encFinEnum (Fin 2) 0).length + 9
  refine ⟨fun p => 3 * (p.1 + p.2.length) + c0, by realize_ppt, fun κ z => ?_⟩
  have hp : iE.requestCost (.inr (.inl (0, .prove (scaleStmt κ z) true))) =
      2 * (κ + z.length) + (2 * (encFinEnum (Fin 2) 0).length + 7) := by
    change (proveQueryWord (scaleStmt κ z)).length + 1 = _
    rw [length_proveQueryWord]
    simp only [scaleStmt, List.length_cons, List.length_append, encUnary_apply,
      List.length_replicate]
    omega
  have ha : iE.requestCost (.inr (.inr (scaleStmt κ z))) = κ + z.length + 2 := by
    change (scaleStmt κ z).length + 1 = _
    simp only [scaleStmt, List.length_cons, List.length_append, encUnary_apply,
      List.length_replicate]
  dsimp only [bitsScaleEnv, queryParty, queryAdv]
  exact ((OracleComp.IsCostBounded.query (cost := iE.requestCost) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := iE.requestCost) _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private abbrev doubleAdv (NQ NR : Type) : Adversary 2 (List Bool) (List Bool) NQ NR :=
  fun _ _ => { State := Unit, init := pure (), handle := fun w s => pure (w ++ w, s) }

private theorem doubleAdv_isPPT {NQ NR : Type} (net : WordPort NQ NR) :
    (doubleAdv NQ NR).IsPPT net bitsControlPort := by
  refine ⟨{
    codec := fun _ _ => ⟨encUnit, fun _ => (), fun _ => rfl⟩
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
      (encUnit ())).isPPTOn.congr fun _ => by simp [doubleAdv]
    handle := by
      have h : ComputableInPolyTime
          (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => (x.2.1.2 ++ x.2.1.2, []))
          (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) (encProd encBits encBits) := by
        unfold encHandlerCall
        realize_ppt
      exact h.isPPTOn.isOraclePPTOn.congr fun _ _ _ _ => rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hr => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      exact le_rfl }⟩

private theorem doubleAdv_requestCostBounded {NQ NR : Type} (net : WordPort NQ NR) :
    AdversaryRequestCostBounded net bitsControlPort (doubleAdv NQ NR) :=
  ⟨fun _ _ => 0, .const 0, fun _ _ _ => .pure _ 0⟩

private abbrev listRepReadResp : ListRepQ := .inr (.inl .readResp)

private noncomputable def storeReplyAdv : ListRepAdv := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => do
      let r ← ProbOracleComp.query (spec := netSpec _ _) listRepReadResp
      return (s, listRepNetPort.reply r) }

private theorem storeReplyAdv_isPPT :
    storeReplyAdv.IsPPT listRepNetPort bitsControlPort := by
  let iN := WordInterface.net listRepNetPort
  let EArg := encHandlerCall (encPPTParam 2)
    (encFinite (WordInterface.net bitsControlPort).Channel) encBits
  obtain ⟨bound, hbound_poly, hbound_le⟩ := iN.exists_polyBounded_reply_take (n := 2)
  obtain ⟨c, d, hcd⟩ := hbound_poly.exists_le
  have hq : IsOraclePPTOn (Operation := iN.Channel) EArg encBits fun x =>
      iN.reply listRepReadResp <$> ProbOracleComp.lowerWith iN x.1.replyBound
        (ProbOracleComp.query (spec := netSpec _ _) listRepReadResp) :=
    iN.isOraclePPTOn_lowerWith_query (.const (iN.channel listRepReadResp))
      (.const (iN.request listRepReadResp)) (by
        unfold EArg encHandlerCall
        fun_prop)
  have hmap := hq.map_with (output := encProd encBits encBits) (f := fun x w => (x.2.2, w))
    (by realize_ppt)
  have hfst := (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => by
      simp [storeReplyAdv]
      rfl
    handle := hmap.of_eq fun _ => by
      dsimp only [wordHandle, storeReplyAdv, StateT.run, iN]
      rw [ProbOracleComp.lowerWith_bind]
      simp only [Functor.map_map, ProbOracleComp.lowerWith_pure]
      rfl
    normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
    growth := fun p _ => bound p
    growth_poly := ((PolyBounded.const c).mul ((hfst.add (.const 1)).pow d)).mono fun x => hcd x.1
    preserve := fun p _ _ _ hy => by
      rw [wordHandle] at hy
      dsimp only [storeReplyAdv, StateT.run] at hy
      rw [ProbOracleComp.lowerWith_bind] at hy
      simp only [ProbOracleComp.lowerWith_pure] at hy
      obtain ⟨z, hz, hyz⟩ := OracleComp.mem_supportWith_map_iff.mp hy
      obtain ⟨r, hr, hzr⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
      rw [OracleComp.eq_of_mem_supportWith_pure hzr] at hyz
      obtain ⟨rfl, rfl⟩ := hyz.symm
      obtain ⟨u, hu, rfl⟩ :=
        iN.exists_word_of_mem_support_lowerWith_query p.replyBound listRepReadResp hr
      have hb := hbound_le p listRepReadResp u
      rw [List.take_of_length_le hu] at hb
      exact hb.trans (Nat.le_add_left _ _) }⟩

private theorem not_steadyCert_storeReplyAdv :
    ¬ ∃ cert : PPTCertificate storeReplyAdv (WordInterface.net listRepNetPort)
        (WordInterface.net bitsControlPort),
      ∀ (p : PPTParam 2) (b : ℕ) (req : List Bool),
        cert.growth ⟨p.secParam, b, p.corrupted⟩ req ≤ cert.growth p req := by
  rintro ⟨cert, hsteady⟩
  let r : ℕ → ListRepR := fun k => .inr (.inl (.respMsg (some (List.replicate k true))))
  have hr_inj : Function.Injective r := fun j k h => by
    have h' : List.replicate j true = List.replicate k true := by simpa [r] using h
    simpa using congrArg List.length h'
  let st : ℕ → List Bool := fun k => (cert.codec 0 ∅).enc (listRepNetPort.reply (r k))
  let s₀ : (storeReplyAdv 0 ∅).State := ([] : List Bool)
  let req : (WordInterface.net bitsControlPort).Channel × List Bool := ((), [])
  let L := ((cert.codec 0 ∅).enc s₀).length + cert.growth ⟨0, 0, ∅⟩ []
  have hle (k : ℕ) : (st k).length ≤ L := by
    have hmem : (encBits [], st k) ∈ OracleComp.support
        (wordHandle storeReplyAdv (WordInterface.net listRepNetPort)
          (WordInterface.net bitsControlPort) cert.codec ⟨0, (listRepNetPort.reply (r k)).length, ∅⟩
          req ((cert.codec 0 ∅).enc s₀)) := by
      rw [wordHandle, WordCodec.decode_enc]
      dsimp only [storeReplyAdv, StateT.run, s₀]
      rw [ProbOracleComp.lowerWith_bind]
      refine OracleComp.mem_supportWith_map_iff.mpr ⟨([], listRepNetPort.reply (r k)),
        OracleComp.mem_supportWith_bind_iff.mpr ⟨r k,
          (WordInterface.net listRepNetPort).mem_support_lowerWith_query
            listRepReadResp (r k) _ le_rfl, ?_⟩, rfl⟩
      rw [ProbOracleComp.lowerWith_pure]
      exact Set.mem_singleton_self _
    exact (cert.preserve _ req s₀ _ hmem).trans (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ _ []) _)
  exact Set.infinite_range_of_injective (f := st)
    (fun _ _ h => hr_inj (listRepNetPort.reply.injective ((cert.codec 0 ∅).enc.injective h)))
    ((List.finite_length_le Bool L).subset (Set.range_subset_iff.mpr hle))

/-- Non-steady adversary check across every static corruption set `C`: `storeReplyAdv` fails both
`SteadyAdversaryAdmissible` and `SigmaZKAdversaryAdmissible`, yet satisfies
`sigmaZKSendsBounded_of_requestCostBounded`, `protocolCap_fzkMembership_compSim_sigmaZKSim`,
`execCap_fzkMembership_compSim_sigmaZKSim_of_cost`, `execCap_sigmaZKProtocol_of_len`, and
`isPPT_ideal_exec_sigmaZK_execCut` with the `(κ, z)`-scaling environment `bitsScaleEnv`. -/
theorem sigmaZK_execCut_nonsteady_storeReply (C : Finset (Fin 2)) :
    ¬ SteadyAdversaryAdmissible listRepNetPort bitsControlPort storeReplyAdv ∧
    ¬ SigmaZKAdversaryAdmissible Decoder.bits Decoder.bool decBoolList decBoolList decBoolList
      bitsControlPort storeReplyAdv ∧
    Computational.ProtocolCap listPartyPort (zkBackPort Decoder.bits)
      (fzkMembership listRel).toProtocol (compSim (sigmaZKSim listRepCfg listRepSim) storeReplyAdv)
      C bitsScaleEnv ∧
    Computational.ExecCap listPartyPort (zkBackPort Decoder.bits) bitsControlPort
      (fzkMembership listRel).toProtocol (compSim (sigmaZKSim listRepCfg listRepSim) storeReplyAdv)
      C bitsScaleEnv ∧
    Computational.ExecCap listPartyPort listRawNetPort bitsControlPort (sigmaZKProtocol listRepCfg)
      storeReplyAdv C bitsScaleEnv ∧
    IsPPT encBool (fun κ z => exec (fzkMembership listRel).toProtocol
      (compSim (sigmaZKSim listRepCfg listRepSim) storeReplyAdv) C bitsScaleEnv κ z) := by
  have hAcost : AdversaryRequestCostBounded listRepNetPort bitsControlPort storeReplyAdv :=
    ⟨fun _ _ => (listRepNetPort.query listRepReadResp).length + 1 + 0, .const _,
      fun _ _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩
  have hAsends := sigmaZKSendsBounded_of_requestCostBounded hAcost
  exact ⟨fun h => not_steadyCert_storeReplyAdv h.steady,
    fun h => not_steadyCert_storeReplyAdv h.steady,
    protocolCap_fzkMembership_compSim_sigmaZKSim listRepCfg listRepSim Decoder.bits Decoder.bool
      bitsControlPort hAsends C bitsScaleEnv bitsScaleEnv_cost,
    execCap_fzkMembership_compSim_sigmaZKSim_of_cost listRepCfg listRepSim Decoder.bits Decoder.bool
      decBoolList decBoolList decBoolList bitsControlPort (polyBounded_linear 3)
      (polyBounded_linear 6) listRep_ch_len listRep_sim_len storeReplyAdv_isPPT hAsends C
      bitsScaleEnv bitsScaleEnv_cost,
    execCap_sigmaZKProtocol_of_len listRepCfg Decoder.bits Decoder.bool decBoolList decBoolList
      decBoolList bitsControlPort (polyBounded_linear 3) (polyBounded_linear 3)
      (polyBounded_linear 3) listRep_ch_len listRep_com_len listRep_resp_len storeReplyAdv_isPPT
      hAsends C bitsScaleEnv bitsScaleEnv_cost,
    isPPT_ideal_exec_sigmaZK_execCut listRepCfg Decoder.bits Decoder.bool decBoolList decBoolList
      decBoolList bitsControlPort listRep_isPPT fzkListRel_isPPT storeReplyAdv_isPPT hAsends C
      bitsScaleEnv_isPPT bitsScaleEnv_cost⟩

private def relayRespAdv : ListRepAdv := fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun _ _ => do
      let r ← ProbOracleComp.query (spec := netSpec _ _) listRepReadResp
      let z := match r with | .inr (.inl (.respMsg (some z))) => z | _ => []
      let _ ← ProbOracleComp.query (spec := netSpec _ _) (.inr (.inl (.deliverResp z)))
      return ([], ()) }

private theorem relayRespAdv_isPPT :
    relayRespAdv.IsPPT listRepNetPort bitsControlPort := by
  let fwd (w : List Bool) : List Bool :=
    if w.take 5 = [true, false, true, true, true] then [true, false, true, true] ++ w.drop 5
    else [true, false, true, true]
  let prog (x : PPTParam 2 × (Unit × List Bool) × List Bool) :
      FunctionOracleComp Unit (List Bool × List Bool) := do
    let rw0 ← List.take x.1.replyBound <$>
      ProbOracleComp.query ((), listRepNetPort.query listRepReadResp)
    let _ ← List.take x.1.replyBound <$>
      ProbOracleComp.query ((), fwd (listRepNetPort.reply (listRepNetPort.replyDecoder.decode rw0)))
    return ([], [])
  have hprog : IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits)
      (encProd encBits encBits) prog := by
    unfold encHandlerCall
    realize_ppt [prog, fwd]
  have hfwd (r : ListRepR) :
      fwd (listRepNetPort.reply r) = listRepNetPort.query (.inr (.inl (.deliverResp
        (match r with | .inr (.inl (.respMsg (some z))) => z | _ => [])))) := by
    rcases r with _ | ((_ | ⟨_, _⟩) | (_ | _) | _) | _ <;> rfl
  refine ⟨{
    codec := fun _ _ => ⟨encUnit, fun _ => (), fun _ => rfl⟩
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
      (encUnit ())).isPPTOn.congr fun _ => by
        simp [relayRespAdv]
        rfl
    handle := hprog.of_eq fun x => by
      simp only [prog, wordHandle, relayRespAdv, StateT.run, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
        WordInterface.lowerQuery, WordInterface.net, map_eq_bind_pure_comp,
        bind_assoc, pure_bind, Function.comp_apply, hfwd]
      rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hr => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      exact le_rfl }⟩

private theorem not_requestCostBounded_relayRespAdv :
    ¬ AdversaryRequestCostBounded listRepNetPort bitsControlPort relayRespAdv := by
  rintro ⟨B, _, hB⟩
  let p0 : PPTParam 2 := ⟨0, 0, ∅⟩
  let N := B p0 [] + 1
  let r : ListRepR := .inr (.inl (.respMsg (some (List.replicate N true))))
  have hcb := hB p0 [] ()
  have hcont := (OracleComp.IsCostBounded.liftBind_iff.mp hcb).2 r
  have h2 := (OracleComp.IsCostBounded.liftBind_iff.mp hcont).1
  dsimp only [r] at h2
  have hlen : N ≤ (WordInterface.net listRepNetPort).requestCost
      (.inr (.inr (.inl (.deliverResp (List.replicate N true))))) := by
    have hx := length_encList_bool (List.replicate N true)
    rw [List.length_replicate] at hx
    dsimp only [WordInterface.net, WordInterface.requestCost, Sum.elim_inr, listRepNetPort,
      sigmaZKRealNetPort, sigmaZKRawNetPort, sigmaZKNetPort, WordPort.sum]
    enc_len [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk,
      SigmaZKNetQ.equivSum]
  omega

/-- Non-`AdversaryRequestCostBounded` adversary check across every static corruption set `C`:
`relayRespAdv` satisfies `SigmaZKAdversaryAdmissible` (hence `SigmaZKSendsBounded` via
`SigmaZKAdversaryAdmissible.sendsBounded`) while failing `AdversaryRequestCostBounded` and
`SteadyAdversaryAdmissible`, yet is accepted by `sigmaZK_execCut_witness`,
`execCap_fzkMembership_compSim_sigmaZKSim_of_cost`, `execCap_sigmaZKProtocol_of_len`, and
`isPPT_ideal_exec_sigmaZK_execCut`. -/
theorem sigmaZK_execCut_noncost_relayResp (C : Finset (Fin 2)) :
    let src := sigmaZKExecCutSource Decoder.bits Decoder.bool decBoolList decBoolList decBoolList
      bitsControlPort
    let tgt := sigmaZKExecCutTarget Decoder.bits Decoder.bool bitsControlPort listRel
    ¬ AdversaryRequestCostBounded listRepNetPort bitsControlPort relayRespAdv ∧
    ¬ SteadyAdversaryAdmissible listRepNetPort bitsControlPort relayRespAdv ∧
    Computational.Witness listPartyPort bitsControlPort src tgt (sigmaZKProtocol listRepCfg)
      (fzkMembership listRel).toProtocol relayRespAdv
      (compSim (sigmaZKSim listRepCfg listRepSim) relayRespAdv) ∧
    Computational.ExecCap listPartyPort (zkBackPort Decoder.bits) bitsControlPort
      (fzkMembership listRel).toProtocol (compSim (sigmaZKSim listRepCfg listRepSim) relayRespAdv)
      C bitsScaleEnv ∧
    Computational.ExecCap listPartyPort listRawNetPort bitsControlPort (sigmaZKProtocol listRepCfg)
      relayRespAdv C bitsScaleEnv ∧
    IsPPT encBool (fun κ z => exec (fzkMembership listRel).toProtocol
      (compSim (sigmaZKSim listRepCfg listRepSim) relayRespAdv) C bitsScaleEnv κ z) := by
  obtain ⟨cert⟩ := relayRespAdv_isPPT
  have hadm : SigmaZKAdversaryAdmissible Decoder.bits Decoder.bool decBoolList decBoolList
      decBoolList bitsControlPort relayRespAdv :=
    ⟨cert.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton Unit),
      fun _ _ => 0, .const 0, fun _ _ _ _ =>
        (OracleComp.QueriesSatisfy.query trivial).bind fun _ =>
          (OracleComp.QueriesSatisfy.query trivial).bind fun _ => .pure _⟩
  exact ⟨not_requestCostBounded_relayRespAdv,
    fun h => not_requestCostBounded_relayRespAdv h.requestCostBounded,
    sigmaZK_execCut_witness listRepCfg Decoder.bits Decoder.bool decBoolList decBoolList decBoolList
      bitsControlPort listRep_isPPT listRep_security negligible_zero negligible_half_pow_succ
      relayRespAdv ⟨⟨cert⟩, hadm⟩,
    execCap_fzkMembership_compSim_sigmaZKSim_of_cost listRepCfg listRepSim Decoder.bits Decoder.bool
      decBoolList decBoolList decBoolList bitsControlPort (polyBounded_linear 3)
      (polyBounded_linear 6) listRep_ch_len listRep_sim_len ⟨cert⟩ hadm.sendsBounded C
      bitsScaleEnv bitsScaleEnv_cost,
    execCap_sigmaZKProtocol_of_len listRepCfg Decoder.bits Decoder.bool decBoolList decBoolList
      decBoolList bitsControlPort (polyBounded_linear 3) (polyBounded_linear 3)
      (polyBounded_linear 3) listRep_ch_len listRep_com_len listRep_resp_len ⟨cert⟩
      hadm.sendsBounded C bitsScaleEnv bitsScaleEnv_cost,
    isPPT_ideal_exec_sigmaZK_execCut listRepCfg Decoder.bits Decoder.bool decBoolList decBoolList
      decBoolList bitsControlPort listRep_isPPT fzkListRel_isPPT ⟨cert⟩ hadm.sendsBounded C
      bitsScaleEnv_isPPT bitsScaleEnv_cost⟩

/-- General `fzkMembership` caps over an arbitrary (not assumed decidable or computable) relation
`R : Bool → List Bool → Prop` and a non-PPT-assumed ideal adversary `S` across every `C`. -/
theorem sigmaZK_execCut_arbitrary_fzk_caps (R : Bool → List Bool → Prop)
    (advBit : List Bool → Bool) (C : Finset (Fin 2)) :
    let S : FzkMembershipAdversary (List Bool) Bool (List Bool) (List Bool) :=
      fun _ _ => { State := Unit, init := pure (), handle := fun w s => pure ([advBit w], s) }
    Computational.ProtocolCap listPartyPort (zkBackPort Decoder.bits)
      (fzkMembership R).toProtocol S C bitsScaleEnv ∧
    Computational.ExecCap listPartyPort (zkBackPort Decoder.bits) bitsControlPort
      (fzkMembership R).toProtocol (doubleAdv _ _) C bitsScaleEnv := by
  intro S
  have hScost : AdversaryRequestCostBounded (zkIdealNetPort Decoder.bits Decoder.bool)
      bitsControlPort S := ⟨fun _ _ => 0, .const 0, fun _ _ _ => .pure _ 0⟩
  exact ⟨protocolCap_fzkMembership_of_cost R Decoder.bits Decoder.bool C bitsScaleEnv
      (hasPolyRequestCost_absorbAdversary listPartyPort (zkIdealNetPort Decoder.bits Decoder.bool)
        bitsControlPort hScost C bitsScaleEnv bitsScaleEnv_cost),
    execCap_fzkMembership_of_cost R Decoder.bits Decoder.bool bitsControlPort
      (doubleAdv_isPPT _) (doubleAdv_requestCostBounded _) C bitsScaleEnv bitsScaleEnv_cost⟩

/-- Arbitrary (not assumed computable) parameters, `flag`-gated `PolynomiallyBounded` length bounds,
and a non-PPT-assumed real adversary `arbAdv` directly witnessing `SigmaZKSendsBounded`, across
every static corruption set `C`. -/
theorem sigmaZK_execCut_arbitrary_params (R : Bool → List Bool → Prop) [DecidableRel R]
    (ver : List Bool → Bool) (flag : ℕ → Bool) (advBit : List Bool → Bool) (C : Finset (Fin 2)) :
    let cfg : SigmaZKParams Bool (List Bool) (List Bool) (List Bool) (List Bool) :=
      { rel := R
        proto := fun κ =>
          { State := Unit
            commit := fun _ _ => PMF.pure ([], ())
            respond := fun _ _ _ _ => if flag κ then List.replicate κ true else []
            verify := fun x _ _ _ => ver x }
        sampleCommit := fun κ _ _ => pure (if flag κ then List.replicate κ true else [], ())
        sampleChallenge := fun κ => pure (if flag κ then List.replicate (2 * κ) true else []) }
    let sim : ℕ → List Bool → List Bool → ProbComp (List Bool × List Bool) :=
      fun κ _ _ => pure (if flag κ then List.replicate κ true else [], [])
    let arbAdv : ListRepAdv := fun κ _ =>
      { State := Unit
        init := pure ()
        handle := fun w _ => do
          let _ ← ProbOracleComp.query (spec := netSpec _ _)
            (.inr (.inl (.deliverCommit (if flag κ then List.replicate κ true else []) [])))
          return ([advBit w], ()) }
    SigmaZKSendsBounded encBits (encList encBool) (encList encBool) bitsControlPort arbAdv ∧
    Computational.ExecCap listPartyPort (zkBackPort Decoder.bits) listRepNetPort
      (fzkMembership R).toProtocol (sigmaZKSim cfg sim) C scaleEnv ∧
    Computational.ProtocolCap listPartyPort (zkBackPort Decoder.bits)
      (fzkMembership R).toProtocol (compSim (sigmaZKSim cfg sim) arbAdv) C bitsScaleEnv ∧
    Computational.ExecCap listPartyPort (zkBackPort Decoder.bits) bitsControlPort
      (fzkMembership R).toProtocol (compSim (sigmaZKSim cfg sim) (doubleAdv _ _)) C bitsScaleEnv ∧
    Computational.ProtocolCap listPartyPort listRawNetPort (sigmaZKProtocol cfg)
      arbAdv C bitsScaleEnv ∧
    Computational.ExecCap listPartyPort listRawNetPort bitsControlPort (sigmaZKProtocol cfg)
      (doubleAdv _ _) C bitsScaleEnv := by
  intro cfg sim arbAdv
  let b : ℕ → ℕ := fun n => if flag n then 6 * n + 6 else 3 * n + 3
  have hb : Cslib.PolynomiallyBounded b :=
    Cslib.polynomiallyBounded_iff_le.mpr ⟨6, 1, fun n => by
      simp only [b, pow_one]
      split_ifs <;> omega⟩
  have hrep : ∀ κ n, κ ≤ n →
      (encList encBool (if flag κ then List.replicate κ true else [])).length ≤ b n :=
    fun κ n hκ => by
      dsimp only [b]
      split_ifs <;> simp [length_encList_bool] <;> omega
  have hCh : ∀ κ e, e ∈ (cfg.sampleChallenge κ).eval.support →
      (encList encBool e).length ≤ b κ := fun κ e he => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp he
    dsimp only [b]
    split_ifs <;> simp [length_encList_bool]
    omega
  have hCom : ∀ κ w x ts, cfg.rel w x → ts ∈ (cfg.sampleCommit κ w x).eval.support →
      (encList encBool ts.1).length ≤ b (κ + (encBool w).length + (encBits x).length) :=
    fun κ _ _ _ _ hts => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hts
      exact hrep κ _ (by omega)
  have hResp : ∀ κ w x ts e, cfg.rel w x → ts ∈ (cfg.sampleCommit κ w x).eval.support →
      (encList encBool ((cfg.proto κ).respond w x ts.2 e)).length ≤
        b (κ + (encBool w).length + (encBits x).length + (encList encBool e).length) :=
    fun κ _ _ _ _ _ _ => hrep κ _ (by omega)
  have hSim : ∀ κ x e tz, tz ∈ (sim κ x e).eval.support →
      (encList encBool tz.1).length + (encList encBool tz.2).length ≤
        b (κ + (encBits x).length + (encList encBool e).length) := fun κ _ _ _ htz => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp htz
    simpa [length_encList_bool] using hrep κ _ (by omega)
  have hAsends : SigmaZKSendsBounded encBits (encList encBool) (encList encBool)
      bitsControlPort arbAdv :=
    ⟨b, hb, fun κ _ q _ => (OracleComp.QueriesSatisfy.query (by
      dsimp only [b]
      split_ifs <;> simp [length_encList_bool] <;> omega)).bind fun _ => .pure _⟩
  exact ⟨hAsends,
    execCap_fzkMembership_sigmaZKSim_of_cost cfg sim Decoder.bits Decoder.bool decBoolList
      decBoolList decBoolList hb hb hCh hSim C scaleEnv scaleEnv_cost,
    protocolCap_fzkMembership_compSim_sigmaZKSim cfg sim Decoder.bits Decoder.bool bitsControlPort
      hAsends C bitsScaleEnv bitsScaleEnv_cost,
    execCap_fzkMembership_compSim_sigmaZKSim_of_cost cfg sim Decoder.bits Decoder.bool decBoolList
      decBoolList decBoolList bitsControlPort hb hb hCh hSim (doubleAdv_isPPT _)
      (sigmaZKSendsBounded_of_requestCostBounded (doubleAdv_requestCostBounded listRepNetPort))
      C bitsScaleEnv bitsScaleEnv_cost,
    protocolCap_sigmaZKProtocol_of_len cfg Decoder.bits Decoder.bool decBoolList decBoolList
      decBoolList bitsControlPort hb hb hb hCh hCom hResp hAsends C bitsScaleEnv bitsScaleEnv_cost,
    execCap_sigmaZKProtocol_of_len cfg Decoder.bits Decoder.bool decBoolList decBoolList decBoolList
      bitsControlPort hb hb hb hCh hCom hResp (doubleAdv_isPPT _)
      (sigmaZKSendsBounded_of_requestCostBounded (doubleAdv_requestCostBounded listRepNetPort))
      C bitsScaleEnv bitsScaleEnv_cost⟩

/-! ### 7.3 Finite-carrier closed real execution and `closeEval_sigmaZKProtocol_handle` -/

private def boolRel (w x : Bool) : Prop := w = true ∧ x = true

private instance : DecidableRel boolRel :=
  fun w x => inferInstanceAs (Decidable (w = true ∧ x = true))

private noncomputable abbrev boolFinCfg : SigmaZKParams Bool Bool Bool Bool Bool where
  rel := boolRel
  proto _ := predSigma id
  sampleCommit _ _ _ := pure (false, ())
  sampleChallenge _ := pure true

private instance : DecidableRel boolFinCfg.rel :=
  fun w x => inferInstanceAs (Decidable (w = true ∧ x = true))

private def boolFinSimComp (_ : ℕ) (x e : Bool) : ProbComp (Bool × Bool) :=
  pure (if x then false else e, true)

private instance : Finite (ZKInput Bool Bool) :=
  Finite.of_equiv (Option (Bool × Bool))
    ⟨fun | none => .query | some (x, w) => .prove x w,
     fun | .query => none | .prove x w => some (x, w),
     by rintro (_ | ⟨_, _⟩) <;> rfl, by rintro (_ | _) <;> rfl⟩

private instance : Finite (SigmaZKNetQ Bool Bool Bool) :=
  Finite.of_equiv _ (SigmaZKNetQ.equivSum (X := Bool) (T := Bool) (Z := Bool)).symm

private instance : Finite (ValComInput Bool) :=
  Finite.of_equiv _ (ValComInput.equivSum (E := Bool)).symm

private instance : Finite CommitmentBackdoor :=
  Finite.of_equiv (Option Bool)
    ⟨fun | none => .query | some false => .deliverCommit | some true => .deliverOpen,
     fun | .query => none | .deliverCommit => some false | .deliverOpen => some true,
     by rintro (_ | _ | _) <;> rfl, by rintro (_ | _ | _) <;> rfl⟩

private instance : Finite CommitmentPhase :=
  Finite.of_equiv (Bool × Bool × Bool)
    ⟨fun (a, b, c) => ⟨a, b, c⟩, fun p => (p.opened, p.recDelivered, p.openDelivered),
     fun _ => rfl, fun _ => rfl⟩

private instance : Finite (ValComState Bool) :=
  Finite.of_equiv _ (SigmaZKInternal.fcomEquiv (E := Bool)).symm

private instance : Finite (ZKVerifierState Bool Bool Bool) :=
  Finite.of_equiv _ (SigmaZKInternal.verEquiv (X := Bool) (T := Bool) (E := Bool)).symm

private instance : Finite (ZKProverState Bool Bool Bool Unit Bool) :=
  Finite.of_equiv (Unit ⊕ (Bool × Bool) ⊕ (Bool × Bool × Bool) ⊕ (Bool × Bool × Bool))
    ⟨fun | .inl () => .idle | .inr (.inl (x, w)) => .ready x w
         | .inr (.inr (.inl (x, w, t))) => .sentCommit x w t ()
         | .inr (.inr (.inr (x, t, z))) => .sentResp x t z,
     fun | .idle => .inl () | .ready x w => .inr (.inl (x, w))
         | .sentCommit x w t _ => .inr (.inr (.inl (x, w, t)))
         | .sentResp x t z => .inr (.inr (.inr (x, t, z))),
     by rintro (_ | _ | _ | _) <;> rfl, by rintro (_ | _ | ⟨_, _, _, ⟨⟩⟩ | _) <;> rfl⟩

private abbrev BoolFinQ := (Fin 2 × ZKInput Bool Bool) ⊕ SigmaZKFullNetQ Bool Bool Bool Bool
private abbrev BoolFinR := SigmaZKFullNetR Bool Bool Bool Bool
private abbrev BoolFinRR := RoutedNetR (ZKOutput Bool) BoolFinR
private abbrev BoolFinState :=
  (ZKProverState Bool Bool Bool Unit Bool × ZKVerifierState Bool Bool Bool) × ValComState Bool
private noncomputable instance : Fintype BoolFinState := Fintype.ofFinite BoolFinState
private abbrev bfP := zkPartyPort Decoder.bool Decoder.bool
private abbrev bfR := sigmaZKRawNetPort Decoder.bool Decoder.bool Decoder.bool Decoder.bool
private abbrev bfI := WordInterface.protocol bfP bfR
private abbrev BfCall := PPTParam 2 × (bfI.Channel × List Bool) × List Bool
private noncomputable abbrev encBfCall :=
  encHandlerCall (encPPTParam 2) (encFinite bfI.Channel) encBits

private theorem boolFin_realStep_pure (C : Finset (Fin 2))
    (q : SigmaZKInternal.ExecQ Bool Bool Bool Bool Bool) (s : BoolFinState) :
    ∃ v : SigmaZKInternal.ExecSpec Bool Bool Bool Bool Bool q × BoolFinState,
      ∀ κ, SigmaZKInternal.realStep boolFinCfg κ C q s = PMF.pure v := by
  rcases s with ⟨⟨p, v⟩, fc⟩
  obtain ⟨mp, hmp⟩ : ∃ mp : Option (Bool × Bool) × ZKProverState Bool Bool Bool Unit Bool,
      ∀ κ, SigmaZKInternal.ensureProverCommitPMF boolFinCfg κ p fc = PMF.pure mp := by
    cases p <;> dsimp only [SigmaZKInternal.ensureProverCommitPMF]
    case ready =>
      cases hrv : fc.receiverView <;> simp [ProbComp.eval_pure, PMF.pure_map]
    all_goals exact ⟨_, fun _ => rfl⟩
  have her : ∀ κ, SigmaZKInternal.ensureProverRespVal boolFinCfg κ p fc =
      SigmaZKInternal.ensureProverRespVal boolFinCfg 0 p fc := fun _ => by cases p <;> rfl
  rcases q with ⟨i, inp⟩ | ⟨_, _⟩ | oq | rq
  · fin_cases i <;> cases inp <;> cases p <;> rcases v with _ | _ | _ | (_ | _) <;>
      dsimp only [SigmaZKInternal.realStep, SigmaZKInternal.realStepOf] <;>
      split_ifs <;> exact ⟨_, fun _ => rfl⟩
  · exact ⟨(.inl none, ((p, v), fc)), fun _ => rfl⟩
  · cases oq <;> cases v <;>
      simp only [SigmaZKInternal.realStep, SigmaZKInternal.realStepOf, hmp, her, boolFinCfg,
        predSigma, ProbComp.eval_pure, PMF.pure_map] <;>
      split_ifs <;> exact ⟨_, fun _ => rfl⟩
  · let res := ValComState.stepRouted 1 C rq fc
    exact ⟨(.inr (.inr res.1), ((p, v), res.2)), fun _ => rfl⟩

private theorem boolFin_closeEval_pure (C : Finset (Fin 2)) (q : BoolFinQ) (s : BoolFinState) :
    ∃ v : protocolSpec 2 (ZKInput Bool Bool) (ZKOutput Bool)
        (SigmaZKFullNetQ Bool Bool Bool Bool) (SigmaZKFullNetR Bool Bool Bool Bool) q ×
          BoolFinState,
      ∀ κ, Machine.closeEval (((sigmaZKProtocol boolFinCfg κ C).handle q).run s) = PMF.pure v := by
  rcases q with ⟨i, inp⟩ | fq
  · by_cases hi : i ∈ C
    · refine ⟨(none, s), fun κ => ?_⟩
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at hi <;>
        simp [sigmaZKProtocol, compose, Machine.comp, hybridWrap, hybridWrapWith, sigmaZKHybrid,
          liftParty, StateT.run, hi] <;> rfl
    · obtain ⟨v, hv⟩ := boolFin_realStep_pure C (.inl (i, inp)) s
      refine ⟨v, fun κ => ?_⟩
      have hce := SigmaZKInternal.closeEval_sigmaZKProtocol_handle boolFinCfg κ C (.inl (i, inp)) s
      rw [corruptRouter_handle_inl_of_notMem _ _ hi] at hce
      exact hce.trans (hv κ)
  · obtain ⟨⟨r, s'⟩, hv⟩ := boolFin_realStep_pure C (.inr (.inr fq)) s
    let d (κ : ℕ) : PMF (BoolFinR × BoolFinState) :=
      Machine.closeEval (((sigmaZKProtocol boolFinCfg κ C).handle (.inr fq)).run s)
    let inj (z : BoolFinR × BoolFinState) : BoolFinRR × BoolFinState := (.inr z.1, z.2)
    have hmap (κ : ℕ) : (d κ).map inj = PMF.pure (r, s') := by
      have hce := SigmaZKInternal.closeEval_sigmaZKProtocol_handle boolFinCfg κ C (.inr (.inr fq)) s
      rw [corruptRouter_handle_inr_inr] at hce
      have hrm := StateT.run_map (Sum.inr (α := Option (ZKOutput Bool)))
        ((sigmaZKProtocol boolFinCfg κ C).handle (.inr fq)) s
      exact (Machine.closeEval_map _ _).symm.trans
        ((congrArg Machine.closeEval hrm).symm.trans (hce.trans (hv κ)))
    obtain ⟨⟨r0, t0⟩, hr0⟩ := (d 0).support_nonempty
    have hmem : inj (r0, t0) ∈ (PMF.pure (r, s')).support :=
      hmap 0 ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨(r0, t0), hr0, rfl⟩
    obtain rfl : Sum.inr r0 = r := (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)).1
    let proj : BoolFinRR × BoolFinState → BoolFinR × BoolFinState :=
      fun | (.inr a, t) => (a, t) | (.inl _, t) => (r0, t)
    refine ⟨(r0, s'), fun κ => ?_⟩
    have hp := congrArg (PMF.map proj) (hmap κ)
    rw [PMF.map_comp, PMF.pure_map] at hp
    exact (PMF.map_id (d κ)).symm.trans hp

private theorem boolFinProtocol_isPPT : (sigmaZKProtocol boolFinCfg).IsPPT bfP bfR := by
  let decS := @Decoder.finite BoolFinState _ ⟨((.idle, .idle), .idle)⟩
  let stepFn C q s := (boolFin_closeEval_pure C q s).choose
  have hqw : ComputableInPolyTime (fun x : BfCall => x.2.1.2) encBfCall encBits := by
    realize_ppt [encBfCall, encHandlerCall]
  have hdq : ComputableInPolyTime (fun x : BfCall => bfI.decodeQuery x.2.1.1 x.2.1.2)
      encBfCall (encFinite BoolFinQ) := by
    have hchb := (ComputableInPolyTime.of_finite (encIn := encFinite bfI.Channel)
      (encOut := encBool) (fun | .inl () => true | .inr () => false)).comp
      (show ComputableInPolyTime (fun x : BfCall => x.2.1.1) encBfCall _ by
        realize_ppt [encBfCall, encHandlerCall])
    have ht := (ComputableInPolyTime.of_finite (encIn := bfP.query) (encOut := encFinite BoolFinQ)
      Sum.inl).comp (bfP.queryDecoder.computableInPolyTime.comp hqw)
    have hf := (ComputableInPolyTime.of_finite (encIn := bfR.query) (encOut := encFinite BoolFinQ)
      Sum.inr).comp (bfR.queryDecoder.computableInPolyTime.comp hqw)
    exact (hchb.ite ht hf).of_enc_eq fun | ⟨_, ⟨.inl (), _⟩, _⟩ | ⟨_, ⟨.inr (), _⟩, _⟩ => rfl
  have htag : ComputableInPolyTime (fun x : BfCall => (x.1.corrupted,
      bfI.decodeQuery x.2.1.1 x.2.1.2, decS.decode x.2.2)) encBfCall (encProd
      (encFinite (Finset (Fin 2))) (encProd (encFinite BoolFinQ) (encFinite BoolFinState))) :=
    (by realize_ppt [encBfCall, encHandlerCall] : ComputableInPolyTime _ _ _).prod
      (hdq.prod (decS.computableInPolyTime.comp (by realize_ppt [encBfCall, encHandlerCall])))
  have hout := (ComputableInPolyTime.of_finite (encOut := encProd encBits encBits)
    fun t : Finset (Fin 2) × BoolFinQ × BoolFinState => (bfI.reply t.2.1 (stepFn t.1 t.2.1 t.2.2).1,
      encFinite BoolFinState (stepFn t.1 t.2.1 t.2.2).2)).comp htag
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder decS
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
      (encFinite BoolFinState ((.idle, .idle), .idle))).isPPTOn.congr fun _ => by
        simp [sigmaZKProtocol, compose, Machine.comp, hybridWrap, sigmaZKHybrid, fcomVal,
          corruptRouter, IdealFunctionality.toProtocol, ProbComp.eval_pure]
        rfl
    handle := hout.isPPTOn.isOraclePPTOn.congr fun x _ o sO => by
      dsimp only [wordHandle, Function.comp_apply]
      rw [ProbOracleComp.sample_pure, ProbOracleComp.runWith_pure, ProbOracleComp.runWith_map,
        runWith_lowerWith_empty, PMF.map_comp]
      let q := bfI.decodeQuery x.2.1.1 x.2.1.2
      have hce := (boolFin_closeEval_pure x.1.corrupted q (decS.decode x.2.2)).choose_spec
        x.1.secParam
      exact ((congrArg (PMF.map fun a => ((bfI.reply q a.1, encFinite BoolFinState a.2), sO))
        hce).trans (PMF.pure_map _ _)).symm
    normalize := WordCodec.computable_normalize_ofDecoder decS
    growth := fun _ _ => Finset.univ.sup fun s : BoolFinState => (encFinite BoolFinState s).length
    growth_poly := PolyBounded.const _
    preserve := fun _ _ s _ hres => by
      obtain ⟨r, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      exact (Finset.le_sup (f := fun x : BoolFinState => (encFinite BoolFinState x).length)
        (@Finset.mem_univ BoolFinState _ r.2)).trans
        (Nat.le_add_left _ ((WordCodec.ofDecoder decS).enc s).length) }⟩

private def execCutBoolFinEnv :
    Environment 2 (ZKInput Bool Bool) (ZKOutput Bool)
      (RoutedNetQ 2 (ZKInput Bool Bool) (SigmaZKFullNetQ Bool Bool Bool Bool))
      (RoutedNetR (ZKOutput Bool) (SigmaZKFullNetR Bool Bool Bool Bool)) :=
  fun _ _ => do
    let _ ← queryParty 0 (.prove true true)
    let _ ← queryParty 1 .query
    return true

/-- Exercises `adversaryRequestCostBounded_sigmaZKSim`, `Computational.execCap_of_cost`,
`isPPT_exec_of_cost`, `isPPT_real_exec_sigmaZK_execCut` (with no explicit length-bound hypotheses),
and `SigmaZKInternal.closeEval_sigmaZKProtocol_handle` on the finite-carrier instance `boolFinCfg`
across every static corruption set `C`. -/
theorem sigmaZK_execCut_finite_real_exec (C : Finset (Fin 2)) (κ : ℕ) :
    let party := zkPartyPort Decoder.bool Decoder.bool
    let net := sigmaZKRealNetPort Decoder.bool Decoder.bool Decoder.bool Decoder.bool Decoder.bool
    let raw := sigmaZKRawNetPort Decoder.bool Decoder.bool Decoder.bool Decoder.bool
    let dAdv := dummyAdversary 2
      (RoutedNetQ 2 (ZKInput Bool Bool) (SigmaZKFullNetQ Bool Bool Bool Bool))
      (RoutedNetR (ZKOutput Bool) (SigmaZKFullNetR Bool Bool Bool Bool))
    AdversaryRequestCostBounded (zkIdealNetPort Decoder.bool Decoder.bool) net
      (sigmaZKSim boolFinCfg boolFinSimComp) ∧
    Computational.ExecCap party raw net (sigmaZKProtocol boolFinCfg) dAdv C execCutBoolFinEnv ∧
    IsPPT encBool (fun k z => exec (sigmaZKProtocol boolFinCfg) dAdv C execCutBoolFinEnv k z) ∧
    Machine.closeEval (((corruptRouter C (sigmaZKProtocol boolFinCfg κ C)).handle
        (.inl (0, .prove true true))).run (((.idle, .idle), .idle) : BoolFinState)) =
      SigmaZKInternal.realStep boolFinCfg κ C (.inl (0, .prove true true))
        ((.idle, .idle), .idle) := by
  intro party net raw dAdv
  have hZ : execCutBoolFinEnv.IsPPT party net := by
    let prog (e : EnvParam) : FunctionOracleComp (Unit ⊕ Unit) Bool := do
      let _ ← List.take e.replyBound <$>
        ProbOracleComp.query ((.inl () : Unit ⊕ Unit), party.query (0, .prove true true))
      let _ ← List.take e.replyBound <$>
        ProbOracleComp.query ((.inl () : Unit ⊕ Unit), party.query (1, .query))
      return true
    have hprog : IsOraclePPTOn encEnvParam encBool prog := by realize_ppt [prog]
    refine hprog.congr fun _ _ _ _ => ?_
    dsimp only [execCutBoolFinEnv, queryParty, ProbOracleComp.lowerWith, prog]
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_pure, WordInterface.lowerQuery, WordInterface.exec, WordInterface.sum,
      Sum.elim_inl, bind_map_left]
    rfl
  have hCost : HasPolyRequestCost party net execCutBoolFinEnv := by
    let iE := WordInterface.exec party net
    let c0 := iE.requestCost (.inr (.inl (0, .prove true true))) +
      iE.requestCost (.inr (.inl (1, .query)))
    refine ⟨fun _ => c0, .const c0, fun _ _ => ?_⟩
    dsimp only [execCutBoolFinEnv, queryParty]
    exact ((OracleComp.IsCostBounded.query (cost := iE.requestCost) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := iE.requestCost) _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  have hAcost := adversaryRequestCostBounded_dummyAdversary 2 net
  have _ := isPPT_real_exec_sigmaZK_execCut boolFinCfg Decoder.bool Decoder.bool Decoder.bool
    Decoder.bool Decoder.bool net boolFinProtocol_isPPT (Adversary.isPPT_dummyAdversary 2 _)
    (sigmaZKSendsBounded_of_requestCostBounded hAcost) C hZ hCost
  exact ⟨adversaryRequestCostBounded_sigmaZKSim boolFinCfg boolFinSimComp Decoder.bool
      Decoder.bool Decoder.bool Decoder.bool Decoder.bool,
    Computational.execCap_of_cost party raw net
      (WordPort.computable_partyIndex (zkInputPort Decoder.bool Decoder.bool)) boolFinProtocol_isPPT
      (Adversary.isPPT_dummyAdversary 2 _) hAcost C execCutBoolFinEnv hCost,
    isPPT_exec_of_cost (WordPort.computable_partyIndex (zkInputPort Decoder.bool Decoder.bool))
      boolFinProtocol_isPPT (Adversary.isPPT_dummyAdversary 2 _) hAcost C hZ hCost,
    SigmaZKInternal.closeEval_sigmaZKProtocol_handle boolFinCfg κ C (.inl (0, .prove true true))
      ((.idle, .idle), .idle)⟩

/-- Also exercises `Computational.execCap_of_cost`, `isPPT_exec_of_cost`, and
`isPPT_real_exec_sigmaZK_execCut` (without explicit length bounds or `AdversaryRequestCostBounded`)
with the non-dummy adversary `doubleAdv` and a `(κ, z)`-scaling `bitsControlPort` environment across
every static corruption set `C`. -/
theorem sigmaZK_execCut_finite_real_exec_double (C : Finset (Fin 2)) :
    let Zenv : Environment 2 (ZKInput Bool Bool) (ZKOutput Bool) (List Bool) (List Bool) :=
      fun κ z => do
        let _ ← queryAdv (scaleStmt κ z)
        return true
    Computational.ExecCap bfP bfR bitsControlPort (sigmaZKProtocol boolFinCfg)
      (doubleAdv _ _) C Zenv ∧
    IsPPT encBool (fun k z => exec (sigmaZKProtocol boolFinCfg) (doubleAdv _ _) C Zenv k z) := by
  intro Zenv
  let prog (e : EnvParam) : FunctionOracleComp (Unit ⊕ Unit) Bool := do
    let _ ← List.take e.replyBound <$>
      ProbOracleComp.query ((.inr () : Unit ⊕ Unit), scaleStmt e.secParam e.aux)
    return true
  have hZ : Zenv.IsPPT bfP bitsControlPort :=
    (show IsOraclePPTOn encEnvParam encBool prog by realize_ppt [prog, scaleStmt]).congr
      fun _ _ _ _ => by
        simp only [Zenv, queryAdv, ProbOracleComp.lowerWith, prog, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
          WordInterface.exec, WordInterface.sum, WordInterface.net, Sum.elim_inr, bind_map_left]
        rfl
  have hCost : HasPolyRequestCost bfP bitsControlPort Zenv := by
    let iE := WordInterface.exec bfP bitsControlPort
    refine ⟨fun p => p.1 + p.2.length + 2, by realize_ppt, fun κ z => ?_⟩
    have ha : iE.requestCost (.inr (.inr (scaleStmt κ z))) = κ + z.length + 2 := by
      change (scaleStmt κ z).length + 1 = _
      simp only [scaleStmt, List.length_cons, List.length_append, encUnary_apply,
        List.length_replicate]
    dsimp only [Zenv, queryAdv]
    exact ((OracleComp.IsCostBounded.query (cost := iE.requestCost) _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  have _ := isPPT_exec_of_cost
    (WordPort.computable_partyIndex (zkInputPort Decoder.bool Decoder.bool)) boolFinProtocol_isPPT
    (doubleAdv_isPPT _) (doubleAdv_requestCostBounded _) C hZ hCost
  exact ⟨Computational.execCap_of_cost bfP bfR bitsControlPort
      (WordPort.computable_partyIndex (zkInputPort Decoder.bool Decoder.bool)) boolFinProtocol_isPPT
      (doubleAdv_isPPT _) (doubleAdv_requestCostBounded _) C Zenv hCost,
    isPPT_real_exec_sigmaZK_execCut boolFinCfg Decoder.bool Decoder.bool Decoder.bool Decoder.bool
      Decoder.bool bitsControlPort boolFinProtocol_isPPT (doubleAdv_isPPT _)
      ⟨fun _ => 0, Cslib.polynomiallyBounded_iff_le.mpr ⟨0, 0, fun _ => le_rfl⟩,
        fun _ _ _ _ => .pure _⟩ C hZ hCost⟩

/-! ### 7.4 Boundary separation: `[Finite X]` cannot be dropped from cost bound -/

private noncomputable def listStmtCfg : SigmaZKParams Bool (List Bool) Bool Bool Bool where
  rel _ _ := True
  proto _ := ⟨Unit, fun _ _ => PMF.pure (false, ()), fun _ _ _ _ => true, fun _ _ _ _ => true⟩
  sampleCommit _ _ _ := pure (false, ())
  sampleChallenge _ := pure true

private def listStmtSim (_ : ℕ) (_ : List Bool) (_ : Bool) : ProbComp (Bool × Bool) :=
  pure (false, true)

/-- Boundary test: over an infinite statement carrier (`X = List Bool`), `sigmaZKSim` fails
`AdversaryRequestCostBounded` because `deliverResp` on `{0}` from `.opened e x t` emits
`corruptProve x` of length `≥ x.length` on a constant-size `deliverResp true` query. -/
theorem not_adversaryRequestCostBounded_sigmaZKSim_listStmt :
    ¬ AdversaryRequestCostBounded (zkIdealNetPort Decoder.bits Decoder.bool)
      (sigmaZKRealNetPort Decoder.bits Decoder.bool Decoder.bool Decoder.bool Decoder.bool)
      (sigmaZKSim listStmtCfg listStmtSim) := by
  rintro ⟨B, _, hB⟩
  let realP := sigmaZKRealNetPort Decoder.bits Decoder.bool Decoder.bool Decoder.bool Decoder.bool
  let idealN := zkIdealNetPort Decoder.bits Decoder.bool
  let q : RoutedNetQ 2 (ZKInput (List Bool) Bool) (SigmaZKFullNetQ (List Bool) Bool Bool Bool) :=
    .inr (.inl (.deliverResp true))
  let p0 : PPTParam 2 := ⟨0, 0, {0}⟩
  let N := B p0 (realP.query q) + 1
  let x : List Bool := List.replicate N true
  let s : SigmaZKSimState (List Bool) Bool Bool Bool :=
    { fcom := .active true ⟨true, true, true⟩, verifier := .opened true x true,
      simTranscript := some (x, false, true), respSent := false }
  have hcb := hB p0 (realP.query q) s
  rw [realP.queryDecoder.decode_enc] at hcb
  have hq : (((sigmaZKSim listStmtCfg listStmtSim 0 {0}).handle q).run s) =
      PFunctor.FreeM.liftBind (Sum.inr (Sum.inr (.corruptProve x))) (fun _ =>
        ProbOracleComp.query (.inr (.deliver : ZKBackdoor (List Bool))) >>= fun _ =>
          pure (.inr (.inl .ack), { s with verifier := .done (some x) })) := by
    simp [sigmaZKSim, listStmtCfg, StateT.run, q, ProbOracleComp.query, OracleComp.query, s]
  rw [hq, OracleComp.IsCostBounded.liftBind_iff] at hcb
  have h1 : (WordInterface.net idealN).requestCost (Sum.inr (.inr (.corruptProve x))) ≤
      B p0 (realP.query q) := hcb.1
  have hlen : N ≤ (WordInterface.net idealN).requestCost (Sum.inr (.inr (.corruptProve x))) := by
    dsimp only [WordInterface.net, WordInterface.requestCost, Sum.elim_inr, idealN, zkIdealNetPort,
      zkBackPort, WordPort.sum, x]
    enc_len [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk,
      List.length_replicate]
  omega

/-! ### 7.5 `#10521` echo-doubling separation -/

private abbrev boolIdealDoubleAdv :=
  doubleAdv (RoutedNetQ 2 (ZKInput Bool Bool) (ZKBackdoor Bool))
    (RoutedNetR (ZKOutput Bool) (Option Bool))

private def iterEchoStep (w : List Bool) :
    ProbOracleComp (execSpec 2 (ZKInput Bool Bool) (ZKOutput Bool) (List Bool) (List Bool))
      (List Bool) :=
  queryAdv w

private def iterEchoEnv :
    Environment 2 (ZKInput Bool Bool) (ZKOutput Bool) (List Bool) (List Bool) :=
  fun κ _ => do
    let _ ← OracleComp.iterate (2 * κ + 3) iterEchoStep [true]
    return false

private theorem iterEchoEnv_isPPT :
    iterEchoEnv.IsPPT (zkPartyPort Decoder.bool Decoder.bool) bitsControlPort := by
  let iE := WordInterface.exec (zkPartyPort Decoder.bool Decoder.bool) bitsControlPort
  let stepW (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query ((.inr () : iE.Channel), w)
  have hstep : IsOraclePPTOn (encProd encEnvParam encBits) encBits
      (fun pair => stepW pair.1 pair.2) := by realize_ppt [stepW]
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => 2 * e.secParam + 3) (initial := fun _ : EnvParam => [true])
    (by realize_ppt [encEnvParam]) (ComputableInPolyTime.const [true]) hstep
    (growth := fun e : EnvParam => e.replyBound) (by growth_poly [encEnvParam])
    fun e _ next hnext => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ _).trans (Nat.le_add_left _ _)
  refine (hloop.map (ComputableInPolyTime.const (encOut := encBool) false)).congr
    fun e _ _ _ => ?_
  dsimp only [iterEchoEnv, ProbOracleComp.lowerWith]
  rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure]
  have hsim : ProbOracleComp.simulate (iE.lowerQuery e.replyBound)
      (OracleComp.iterate (2 * e.secParam + 3) iterEchoStep [true]) =
      OracleComp.iterate (2 * e.secParam + 3) (stepW e) [true] := by
    induction (2 * e.secParam + 3) with
    | zero => rfl
    | succ n ih =>
      rw [OracleComp.iterate_succ, OracleComp.iterate_succ, ProbOracleComp.simulate_bind, ih]
      congr 1
  rw [hsim, map_eq_pure_bind]

private theorem liftDoubleAdv_run (C : Finset (Fin 2)) (κ b : ℕ) {State : Type}
    (oracle : (WordInterface.exec (zkPartyPort Decoder.bool Decoder.bool)
      (zkIdealNetPort Decoder.bool Decoder.bool)).Channel × List Bool →
        StateT State PMF (List Bool))
    (sO : State) (w : List Bool) :
    ((w ++ w, ()), sO) ∈ (ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith
      (WordInterface.exec (zkPartyPort Decoder.bool Decoder.bool)
        (zkIdealNetPort Decoder.bool Decoder.bool)) b
      (((liftAdversary (n := 2) (In := ZKInput Bool Bool) (Out := ZKOutput Bool)
        (boolIdealDoubleAdv κ C)).handle (.inr w)).run ())) sO).support := by
  have h : (((liftAdversary (n := 2) (In := ZKInput Bool Bool) (Out := ZKOutput Bool)
      (boolIdealDoubleAdv κ C)).handle (.inr w)).run ()) =
      (pure (w ++ w, ()) : ProbOracleComp (execSpec 2 (ZKInput Bool Bool) (ZKOutput Bool)
        (RoutedNetQ 2 (ZKInput Bool Bool) (ZKBackdoor Bool))
        (RoutedNetR (ZKOutput Bool) (Option Bool)))
        (execSpec 2 (ZKInput Bool Bool) (ZKOutput Bool) (List Bool) (List Bool) (.inr w) ×
          (liftAdversary (n := 2) (In := ZKInput Bool Bool) (Out := ZKOutput Bool)
            (boolIdealDoubleAdv κ C)).State)) := by
    rw [liftAdversary_handle_inr]
    exact Machine.liftRightProgram_pure _ _
  rw [h, ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
  exact (PMF.mem_support_pure_iff _ _).mpr rfl

private theorem repliesFitOn_iterEchoLoop (C : Finset (Fin 2)) (κ b L : ℕ) {State : Type}
    (oracle : (WordInterface.exec (zkPartyPort Decoder.bool Decoder.bool)
      (zkIdealNetPort Decoder.bool Decoder.bool)).Channel × List Bool →
        StateT State PMF (List Bool))
    (sO : State) (n : ℕ) (w : List Bool)
    (k : List Bool → ProbOracleComp
      (execSpec 2 (ZKInput Bool Bool) (ZKOutput Bool) (List Bool) (List Bool)) Bool)
    (hfit : RepliesFitOn (liftAdversary (boolIdealDoubleAdv κ C))
      (WordInterface.exec (zkPartyPort Decoder.bool Decoder.bool)
        (zkIdealNetPort Decoder.bool Decoder.bool))
      (WordInterface.exec (zkPartyPort Decoder.bool Decoder.bool) bitsControlPort)
      b L oracle (OracleComp.iterate (n + 1) iterEchoStep w >>= k) () sO) :
    w.length * 2 ^ (n + 1) ≤ L := by
  induction n generalizing w sO with
  | zero =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    change RepliesFitOn (liftAdversary (boolIdealDoubleAdv κ C)) _ _ b L oracle
      (PFunctor.FreeM.liftBind (Sum.inr (.inr w)) fun x =>
        OracleComp.iterate 0 iterEchoStep x >>= k) () sO at hfit
    match hfit with
    | .query fits _ =>
      have hlen := fits _ (liftDoubleAdv_run C κ b oracle sO w)
      simp only [WordInterface.exec, WordInterface.sum, WordInterface.net, bitsControlPort,
        encBits_apply, List.length_append] at hlen
      omega
  | succ n ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    change RepliesFitOn (liftAdversary (boolIdealDoubleAdv κ C)) _ _ b L oracle
      (PFunctor.FreeM.liftBind (Sum.inr (.inr w)) fun x =>
        OracleComp.iterate (n + 1) iterEchoStep x >>= k) () sO at hfit
    match hfit with
    | .query _ next =>
      have hrec := ih sO (w ++ w) (next _ (liftDoubleAdv_run C κ b oracle sO w))
      simp only [List.length_append, Nat.pow_succ] at hrec ⊢
      nlinarith

/-- Positive control: `sigmaZKTargetProfile` admits `(boolIdealDoubleAdv, iterEchoEnv)`. -/
theorem sigmaZKTargetProfile_admits_double_iter (C : Finset (Fin 2)) :
    (sigmaZKTargetProfile Decoder.bool Decoder.bool (List Bool) (List Bool)).Eligible
      bitsControlPort boolIdealDoubleAdv ∧
    (sigmaZKTargetProfile Decoder.bool Decoder.bool (List Bool) (List Bool)).Tests
      (zkPartyPort Decoder.bool Decoder.bool) bitsControlPort boolIdealDoubleAdv C iterEchoEnv :=
  ⟨⟨doubleAdv_isPPT _, trivial⟩, ⟨iterEchoEnv_isPPT, trivial⟩⟩

/-- Negative separation (`#10521`): `sigmaZKExecCutTarget` rejects
`(boolIdealDoubleAdv, iterEchoEnv)` across every static corruption set `C`, proving
`Profile.execCut` strictly strengthens `sigmaZKTargetProfile`. -/
theorem not_sigmaZKExecCutTarget_double_iter (C : Finset (Fin 2)) :
    ¬ (sigmaZKExecCutTarget Decoder.bool Decoder.bool bitsControlPort boolRel).Tests
      (zkPartyPort Decoder.bool Decoder.bool) bitsControlPort boolIdealDoubleAdv C iterEchoEnv := by
  intro hTests
  have hCap := ((Computational.Profile.tests_execCut_iff (zkPartyPort Decoder.bool Decoder.bool)
    (zkBackPort Decoder.bool) bitsControlPort (fzkMembership boolRel).toProtocol
    boolIdealDoubleAdv C iterEchoEnv).mp hTests).2.1
  obtain ⟨cap, hcapPoly, hcapFit⟩ := hCap
  obtain ⟨c, d, hc⟩ := hcapPoly.polyBounded_length.exists_le
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((negligible_one_div_two_pow (d + 1)) (Iio_mem_nhds one_pos))
  let κ := max N (c + 1)
  have hinit : () ∈ (liftAdversary (n := 2) (In := ZKInput Bool Bool) (Out := ZKOutput Bool)
      (boolIdealDoubleAdv κ C)).init.eval.support := by
    dsimp only [boolIdealDoubleAdv, doubleAdv, liftAdversary, Machine.liftRight]
    simp [ProbComp.eval_pure]
    rfl
  have hfit := hcapFit ⟨κ, 0, []⟩ Unit (fun _ => pure []) () () hinit
  have hpow := repliesFitOn_iterEchoLoop C κ 0 (cap ⟨κ, 0, []⟩) (fun _ => pure []) ()
    (2 * κ + 2) [true] (fun _ => pure false) hfit
  have hpoly : cap ⟨κ, 0, []⟩ ≤ c * (2 * κ + 3) ^ d := by
    have h1 := hc ⟨κ, 0, []⟩
    have hlen : (encEnvParam ⟨κ, 0, []⟩).length = 2 * κ + 2 := by
      enc_len [encEnvParam_apply, encEnvParamFields]
    simp only [encUnary_apply, List.length_replicate, hlen] at h1
    exact h1
  have hneg := hN (2 * κ + 3) (by omega)
  dsimp only at hneg
  simp only [Set.mem_Iio, one_div] at hneg
  have hmul : (c : ℝ≥0) * (2 * κ + 3 : ℝ≥0) ^ d < (2 * κ + 3 : ℝ≥0) ^ (d + 1) := by
    have hc_lt : (c : ℝ≥0) < (2 * κ + 3 : ℝ≥0) := by exact_mod_cast (by omega : c < 2 * κ + 3)
    have hpow_pos : (0 : ℝ≥0) < (2 * κ + 3 : ℝ≥0) ^ d := pow_pos (by positivity) d
    simpa [pow_succ'] using mul_lt_mul_of_pos_right hc_lt hpow_pos
  have htwo : (2 * κ + 3 : ℝ≥0) ^ (d + 1) < (2 : ℝ≥0) ^ (2 * κ + 3) := by
    rw [← div_eq_mul_inv, div_lt_one (by positivity)] at hneg
    push_cast at hneg
    exact hneg
  have hcmp : (cap ⟨κ, 0, []⟩ : ℝ≥0) < (2 : ℝ≥0) ^ (2 * κ + 3) :=
    lt_of_le_of_lt (by exact_mod_cast hpoly) (hmul.trans htwo)
  have hcap_lt : cap ⟨κ, 0, []⟩ < 2 ^ (2 * κ + 3) := by exact_mod_cast hcmp
  rw [Nat.pow_succ'] at hcap_lt
  simp only [List.length_singleton, Nat.one_mul] at hpow
  omega

/-- Corollary (`#10521`): `iterEchoEnv` also fails `HasPolyRequestCost` and is rejected by
`sigmaZKExecCutSource` for every real adversary `A` and every static corruption set `C`. -/
theorem not_sigmaZKExecCutSource_iterEchoEnv (C : Finset (Fin 2))
    (A : ExecAdversary 2 (ZKInput Bool Bool) (ZKOutput Bool)
      (SigmaZKFullNetQ Bool Bool Bool Bool) (SigmaZKFullNetR Bool Bool Bool Bool)
      (List Bool) (List Bool)) :
    ¬ HasPolyRequestCost (zkPartyPort Decoder.bool Decoder.bool) bitsControlPort iterEchoEnv ∧
    ¬ (sigmaZKExecCutSource Decoder.bool Decoder.bool Decoder.bool Decoder.bool Decoder.bool
        bitsControlPort).Tests (zkPartyPort Decoder.bool Decoder.bool) bitsControlPort A C
        iterEchoEnv := by
  have hno : ¬ HasPolyRequestCost (zkPartyPort Decoder.bool Decoder.bool) bitsControlPort
      iterEchoEnv := fun hcost =>
    not_sigmaZKExecCutTarget_double_iter C ⟨iterEchoEnv_isPPT,
      execCap_fzkMembership_of_cost boolRel Decoder.bool Decoder.bool bitsControlPort
        (doubleAdv_isPPT _) (doubleAdv_requestCostBounded _) C iterEchoEnv hcost⟩
  exact ⟨hno, fun hT => hno hT.2⟩

end CslibFrontierTests.Crypto.SigmaZKExecCut
