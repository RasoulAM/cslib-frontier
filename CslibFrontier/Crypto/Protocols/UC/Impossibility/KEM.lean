/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.KEM.Protocol
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Functionality.KEMConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.SupportEval
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.SuppCases

/-!
# Plain-Model Impossibility Trade-Offs for Ideal UC KEM (`fkem`)

This module proves original quantitative lower bounds and statistical call-bounded UC impossibility
theorems for the plain-model `PlainKEMScheme.toProtocol` wrapper against the ideal two-party
pull-port key encapsulation mechanism functionality `fkem`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/KEM.lean`) at `C = empty` (no corrupted parties),
using the static-corruption call-bounded UC execution model
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`) and the wrapper of
`CslibFrontier/Crypto/Protocols/UC/Impossibility/KEM/Protocol.lean`.

## Honest scope and model boundaries

In `PlainKEMScheme.toProtocol`, `deliverKeyGen` ignores its parameter so receiver `0` always
outputs its own sampled public key `pk0` on `0.poll`. Because `fkem`'s `(KEMInput, KEMOutput)`
interface routes `pk0` from receiver `0`'s `poll` to sender `1`'s `encap pk0` and `c` from sender
`1`'s `poll` to receiver `0`'s `decap c` through the environment `Z`, forwarding `pk0` already acts
as an authenticated public-key channel in the computational setting.

Accordingly, this module proves **statistical (unbounded-local-computation) call-bounded UC
impossibility** only (distinct from computational PPT IND-CCA realization):

- A computationally unbounded environment `keyPredictEnv guess` with constant call budget `6` (`0`
  private samples) computes a MAP predictor `guess pk c` maximizing `Pr[K = k | pk, c]` and
  achieves success probability at least `scheme.correctProb kappa` against `scheme.toProtocol`.
- Against `fkem sampleKey` (even with an unbounded simulator `S`), every `kemSessionGuessEnv`
  succeeds with probability at most `eps` whenever every atom of `(sampleKey kappa).eval` is at
  most `eps` (and at most `((2 : NNReal) ^ keyLen kappa)^(-1)` for `fkemUniform keyLen`).
- `UC.EmulatesWithin`, `UC.RealizesWithin`, and `UC.Realizes` are statistical, call-bounded
  notions: local computation is unbounded and budgets count external queries plus private coin
  samples. Simulators receive the static corruption set `C` (here `C = empty`) and are fixed before
  the environment is chosen; environment-dependent simulators are not covered.
- Pull-model witnesses `echoKEMScheme` (`correctProb = 1`, `maxAtom = 1/4`, advantage `>= 3/4`
  against `fkemUniform (fun _ => 2)`) and `randKEMScheme` (threshold-boundary witness with
  `correctProb = maxAtom = 1/4`; does not claim `Game.advantage = 0` or realization of
  `fkemUniform`) are provided at the end of the module and reused by
  `CslibFrontier/Crypto/Protocols/UC/Impossibility/KEM/TypedPush.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.keyPredictEnv`: constant-budget MAP predictor environment at
  `C = empty`.
* `Cslib.Crypto.Protocols.UC.echoKEMScheme`: closed pull-model witness shared with
  `CslibFrontier/Crypto/Protocols/UC/Impossibility/KEM/TypedPush.lean`.

## Main results

* `Cslib.Crypto.Protocols.UC.uniformBits_atom_le`: per-atom upper bound for `BitString.uniformBits`.
* `Cslib.Crypto.Protocols.UC.succProbability_exec_fkem_sessionGuess_le`,
  `succProbability_exec_fkemUniform_sessionGuess_le`: ideal-world upper bounds at `C = empty` for
  arbitrary simulators.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_keyPredictEnv`,
  `eval_exec_real_keyPredictEnv`, `exists_mapPredictor`: budget, exact law, and MAP lower bound.
* `Cslib.Crypto.Protocols.UC.correctProb_le_maxAtom_add_advantage`,
  `not_emulatesDummyWithin_fkem`, `not_realizesWithin_fkem`, `not_realizes_fkem`,
  `not_realizes_fkemUniform`: trade-off and statistical impossibility for `toProtocol`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions.
* [R. Cramer, V. Shoup, *Design and Analysis of Practical Public-Key Encryption Schemes Secure
  against Adaptive Chosen Ciphertext Attack*][CramerShoup2003], Section 7.1.2: KEM context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped NNReal ENNReal

/-! ### Ideal-world decoupling for `fkem` at `C = empty` -/

namespace Internal

private def maskNetReply : RoutedNetR KEMHiddenOutput KEMBackR → RoutedNetR KEMOutput KEMBackR
  | .inl _ => .inl none
  | .inr br => .inr br

private def maskAdversary {AdvQ AdvR : Type}
    (S : ExecAdversary 2 KEMInput KEMOutput KEMBackQ KEMBackR AdvQ AdvR) :
    ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR :=
  fun κ C =>
    { State := (S κ C).State
      init := (S κ C).init
      handle := fun q s =>
        OracleComp.interpret
          (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
            (fun nq => maskNetReply <$> ProbOracleComp.query nq))
          (((S κ C).handle q).run s) }

private theorem closeEval_execMachine_maskAdversary
    (sampleKey : ℕ → ProbComp (List Bool)) {AdvQ AdvR : Type}
    (S : ExecAdversary 2 KEMInput KEMOutput KEMBackQ KEMBackR AdvQ AdvR)
    (κ : ℕ) (aq : AdvQ) (stS : (S κ ∅).State) (s : KEMState) :
    Machine.closeEval (((execMachine (kemHiddenFunctionality sampleKey).toProtocol
        (maskAdversary S) κ ∅).handle (.inr aq)).run
          ((stS : (liftAdversary (maskAdversary S κ ∅)).State),
            (s : (corruptRouter ∅ ((kemHiddenFunctionality sampleKey).toProtocol κ ∅)).State))) =
      Machine.closeEval (((execMachine (fkem sampleKey).toProtocol S κ ∅).handle (.inr aq)).run
        ((stS : (liftAdversary (S κ ∅)).State),
          (s : (corruptRouter ∅ ((fkem sampleKey).toProtocol κ ∅)).State))) := by
  have h1 := execMachine_handle_inr (kemHiddenFunctionality sampleKey).toProtocol (maskAdversary S)
    κ ∅ aq (stS, s)
  have h2 := execMachine_handle_inr (fkem sampleKey).toProtocol S κ ∅ aq (stS, s)
  rw [h1, h2, Machine.closeEval_map, Machine.closeEval_map, closeEval_runFrom_liftNet,
    closeEval_runFrom_liftNet]
  refine congrArg
    (PMF.map (fun x : (AdvR × (S κ ∅).State) × KEMState => (x.1.1, (x.1.2, x.2)))) ?_
  dsimp only [maskAdversary, StateT.run, netSpec]
  have hmap := ProbOracleComp.runWith_map_response_state (α := AdvR × (S κ ∅).State)
    (fun _ => maskNetReply)
    (fun q t => Machine.closeEval
      (((corruptRouter ∅ ((kemHiddenFunctionality sampleKey).toProtocol κ ∅)).handle
        (.inr q)).run t))
    (fun q t => Machine.closeEval
      (((corruptRouter ∅ ((fkem sampleKey).toProtocol κ ∅)).handle (.inr q)).run t))
    _root_.id (fun q s' => ?_) ((S κ ∅).handle aq stS) s
  · dsimp only [_root_.id] at hmap
    exact (PMF.map_id _).symm.trans hmap
  · dsimp only [_root_.id]
    let sK : KEMState := s'
    rcases q with ⟨i, x⟩ | bq
    · rw [closeEval_corruptRouter_inr_inl_notMem ∅
        ((kemHiddenFunctionality sampleKey).toProtocol κ ∅) (Finset.notMem_empty i) x sK,
        closeEval_corruptRouter_inr_inl_notMem ∅
        ((fkem sampleKey).toProtocol κ ∅) (Finset.notMem_empty i) x sK]
      exact (PMF.pure_map _ _).trans (by simp [maskNetReply]; rfl)
    · rw [closeEval_corruptRouter_inr_inr ∅
        ((kemHiddenFunctionality sampleKey).toProtocol κ ∅) bq sK,
        closeEval_corruptRouter_inr_inr ∅
        ((fkem sampleKey).toProtocol κ ∅) bq sK]
      simp only [IdealFunctionality.toProtocol, kemHiddenFunctionality, fkem, StateT.run,
        Machine.closeEval, Machine.closeProgram_sample]
      exact PMF.map_comp _ _ _

private def kemPreEncapInv (s : KEMState) : Prop :=
  s.receiverCorrupt = false ∧ s.pending1 = none ∧ s.ready1 = none ∧
    ∀ pk, s.ready0 = some (.publicKey pk) → s.pk = some pk

private theorem kemPreEncapInv_onBackdoor (sampleKey : ℕ → ProbComp (List Bool))
    (bq : KEMBackQ) (s : KEMState) (hs : kemPreEncapInv s)
    {r : KEMBackR × KEMState} (hr : r ∈ (s.onBackdoor sampleKey bq).eval.support) :
    kemPreEncapInv r.2 := by
  rcases hs with ⟨hcor, hp1, hr1, hpk⟩
  cases bq <;> simp only [KEMState.onBackdoor, hp1] at hr
  · rcases h0 : s.pending0 with _ | (_ | _) <;> simp only [h0] at hr <;>
      (try split_ifs at hr) <;> supp_cases hr <;> exact ⟨hcor, hp1, hr1, hpk⟩
  · supp_cases hr; exact ⟨hcor, hp1, hr1, hpk⟩
  · split_ifs at hr <;> supp_cases hr
    · exact ⟨hcor, rfl, hr1, fun _ h => by cases h; rfl⟩
    · exact ⟨hcor, hp1, hr1, hpk⟩
  · supp_cases hr; exact ⟨hcor, hp1, hr1, hpk⟩
  · rcases h0 : s.pending0 with _ | (_ | _) <;> simp only [h0] at hr <;> supp_cases hr <;>
      exact ⟨hcor, by first | exact hp1 | rfl, hr1, fun pk h => by
        first | exact hpk pk h | (dsimp only at h; split_ifs at h <;> cases h)⟩

private def kemPostEncapInv (pkOut : List Bool) (s : KEMState) : Prop :=
  s.receiverCorrupt = false ∧ s.pk = some pkOut ∧
    ((s.pending1 = some pkOut ∧ s.ready1 = none) ∨
      (s.pending1 = none ∧ ∃ c k, s.ready1 = some (c, k) ∧ s.table.lookup c = some k))

private theorem kemPostEncapInv_onBackdoor (sampleKey : ℕ → ProbComp (List Bool))
    {pkOut : List Bool} (bq : KEMBackQ) (s : KEMState) (hs : kemPostEncapInv pkOut s)
    {r : KEMBackR × KEMState} (hr : r ∈ (s.onBackdoor sampleKey bq).eval.support) :
    kemPostEncapInv pkOut r.2 := by
  rcases hs with ⟨hcor, hpk, hst⟩
  cases bq with
  | readPending0 | readPending1 | deliverKeyGen _ | deliverDecap _ =>
    rcases h0 : s.pending0 with _ | (_ | _) <;> simp only [KEMState.onBackdoor, h0, hpk,
      Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hr <;>
      (try split_ifs at hr) <;> supp_cases hr <;> exact ⟨hcor, by first | exact hpk | rfl, hst⟩
  | deliverEncap _ _ =>
    rcases hst with ⟨hp1, hr1⟩ | ⟨hp1, htbl⟩
    · simp only [KEMState.onBackdoor, hp1, hcor, Bool.not_false, hpk, beq_self_eq_true,
        Bool.and_self, ↓reduceIte] at hr
      split_ifs at hr <;> [supp_cases hr; supp_cases hr with ⟨k, _, rfl⟩]
      · exact ⟨hcor, hpk, Or.inl ⟨hp1, hr1⟩⟩
      · exact ⟨rfl, rfl, Or.inr ⟨rfl, _, k, rfl, by simp⟩⟩
    · supp_cases hr [KEMState.onBackdoor, hp1]; exact ⟨hcor, hpk, Or.inr ⟨hp1, htbl⟩⟩

private theorem execMachine_fkem_inr_inv (sampleKey : ℕ → ProbComp (List Bool))
    {AdvQ AdvR : Type} (S : ExecAdversary 2 KEMInput KEMOutput KEMBackQ KEMBackR AdvQ AdvR)
    (κ : ℕ) (P : KEMState → Prop)
    (hBack : ∀ bq s, P s → ∀ r ∈ (s.onBackdoor sampleKey bq).eval.support, P r.2)
    (aq : AdvQ) (stS : (S κ ∅).State) {s : KEMState} (hs : P s)
    {r : execSpec 2 KEMInput KEMOutput AdvQ AdvR (.inr aq)}
    {st' : (execMachine (fkem sampleKey).toProtocol S κ ∅).State}
    (hy : (r, st') ∈ (Machine.closeEval (((execMachine (fkem sampleKey).toProtocol S κ ∅).handle
      (.inr aq)).run (stS, s))).support) : P st'.2 := by
  have h1 := execMachine_handle_inr (fkem sampleKey).toProtocol S κ ∅ aq (stS, s)
  rw [h1, Machine.mem_support_closeEval_map] at hy
  rcases hy with ⟨⟨⟨_, _⟩, _⟩, hz, hmk⟩
  exact (Prod.mk.inj (Prod.mk.inj hmk).2).2 ▸
    corruptRouter_ideal_liftNet_invariant_of_mem_support_runFrom (fkem sampleKey) κ ∅ P
      (fun _ _ _ h => by cases h) hBack (((S κ ∅).handle aq).run stS) hs hz

private theorem runFrom_execMachine_inl_le
    (sampleKey : ℕ → ProbComp (List Bool)) {AdvQ AdvR α β : Type}
    (S : ExecAdversary 2 KEMInput KEMOutput KEMBackQ KEMBackR AdvQ AdvR)
    (κ : ℕ) (i : Fin 2) (x : KEMInput) (stS : (S κ ∅).State) (s : KEMState)
    (k₁ : Option KEMOutput → ProbOracleComp (execSpec 2 KEMInput KEMOutput AdvQ AdvR) α)
    (k₂ : Option KEMHiddenOutput →
      ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) β)
    (p₁ : α × (execMachine (fkem sampleKey).toProtocol S κ ∅).State → Bool)
    (p₂ : β × (execMachine (kemHiddenFunctionality sampleKey).toProtocol
      (maskAdversary S) κ ∅).State → Bool)
    (hk : ((Machine.closeEval ((execMachine (fkem sampleKey).toProtocol S κ ∅).runFrom
        (k₁ (s.onInput i x).1) (stS, (s.onInput i x).2))).map p₁) true ≤
      ((Machine.closeEval ((execMachine (kemHiddenFunctionality sampleKey).toProtocol
        (maskAdversary S) κ ∅).runFrom (k₂ ((s.onInput i x).1.map KEMOutput.mask))
        (stS, (s.onInput i x).2))).map p₂) true) :
    ((Machine.closeEval ((execMachine (fkem sampleKey).toProtocol S κ ∅).runFrom
        (queryParty i x >>= k₁) (stS, s))).map p₁) true ≤
      ((Machine.closeEval ((execMachine (kemHiddenFunctionality sampleKey).toProtocol
        (maskAdversary S) κ ∅).runFrom (queryParty i x >>= k₂) (stS, s))).map p₂) true := by
  let st₁ : (execMachine (fkem sampleKey).toProtocol S κ ∅).State := (stS, s)
  let st₂ : (execMachine (kemHiddenFunctionality sampleKey).toProtocol
    (maskAdversary S) κ ∅).State := (stS, s)
  change ((Machine.closeEval ((execMachine (fkem sampleKey).toProtocol S κ ∅).runFrom
      (queryParty i x >>= k₁) st₁)).map p₁) true ≤
    ((Machine.closeEval ((execMachine (kemHiddenFunctionality sampleKey).toProtocol
      (maskAdversary S) κ ∅).runFrom (queryParty i x >>= k₂) st₂)).map p₂) true
  rw [queryParty, Machine.closeEval_runFrom_query_bind,
    queryParty, Machine.closeEval_runFrom_query_bind]
  have h1 : ((execMachine (fkem sampleKey).toProtocol S κ ∅).handle (.inl (i, x))).run
      st₁ = pure ((s.onInput i x).1, (stS, (s.onInput i x).2)) := rfl
  have h2 : ((execMachine (kemHiddenFunctionality sampleKey).toProtocol
      (maskAdversary S) κ ∅).handle (.inl (i, x))).run st₂ =
      pure ((s.onInput i x).1.map KEMOutput.mask, (stS, (s.onInput i x).2)) := rfl
  rw [h1, h2]
  uc_norm
  exact hk

private theorem runFrom_execMachine_inr_le
    (sampleKey : ℕ → ProbComp (List Bool)) {AdvQ AdvR α β : Type}
    (S : ExecAdversary 2 KEMInput KEMOutput KEMBackQ KEMBackR AdvQ AdvR)
    (κ : ℕ) (aq : AdvQ) (stS : (S κ ∅).State) (s : KEMState)
    (P : KEMState → Prop) (hs : P s)
    (hBack : ∀ bq s', P s' → ∀ r ∈ (s'.onBackdoor sampleKey bq).eval.support, P r.2)
    (k₁ : AdvR → ProbOracleComp (execSpec 2 KEMInput KEMOutput AdvQ AdvR) α)
    (k₂ : AdvR → ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) β)
    (p₁ : α × (execMachine (fkem sampleKey).toProtocol S κ ∅).State → Bool)
    (p₂ : β × (execMachine (kemHiddenFunctionality sampleKey).toProtocol
      (maskAdversary S) κ ∅).State → Bool)
    (hk : ∀ (stS' : (S κ ∅).State) (s' : KEMState), P s' → ∀ r : AdvR,
      ((Machine.closeEval ((execMachine (fkem sampleKey).toProtocol S κ ∅).runFrom
        (k₁ r) (stS', s'))).map p₁) true ≤
      ((Machine.closeEval ((execMachine (kemHiddenFunctionality sampleKey).toProtocol
        (maskAdversary S) κ ∅).runFrom (k₂ r) (stS', s'))).map p₂) true) :
    ((Machine.closeEval ((execMachine (fkem sampleKey).toProtocol S κ ∅).runFrom
        (queryAdv aq >>= k₁) (stS, s))).map p₁) true ≤
      ((Machine.closeEval ((execMachine (kemHiddenFunctionality sampleKey).toProtocol
        (maskAdversary S) κ ∅).runFrom (queryAdv aq >>= k₂) (stS, s))).map p₂) true := by
  let st₁ : (execMachine (fkem sampleKey).toProtocol S κ ∅).State := (stS, s)
  let st₂ : (execMachine (kemHiddenFunctionality sampleKey).toProtocol
    (maskAdversary S) κ ∅).State := (stS, s)
  change ((Machine.closeEval ((execMachine (fkem sampleKey).toProtocol S κ ∅).runFrom
      (queryAdv aq >>= k₁) st₁)).map p₁) true ≤
    ((Machine.closeEval ((execMachine (kemHiddenFunctionality sampleKey).toProtocol
      (maskAdversary S) κ ∅).runFrom (queryAdv aq >>= k₂) st₂)).map p₂) true
  rw [queryAdv, Machine.closeEval_runFrom_query_bind,
    queryAdv, Machine.closeEval_runFrom_query_bind]
  dsimp only [st₁, st₂]
  rw [closeEval_execMachine_maskAdversary, PMF.map_bind]
  have hR := PMF.map_bind
    (Machine.closeEval (((execMachine (fkem sampleKey).toProtocol S κ ∅).handle
      (.inr aq)).run (stS, s)))
    (fun x => Machine.closeEval ((execMachine (kemHiddenFunctionality sampleKey).toProtocol
      (maskAdversary S) κ ∅).runFrom (k₂ x.1) x.2)) p₂
  refine (Probability.PMF.bind_apply_mono_on_support _ true fun ⟨r, stS', s'⟩ hy => ?_).trans_eq
    (congrArg (· true) hR.symm)
  exact hk stS' s' (execMachine_fkem_inr_inv sampleKey S κ P hBack aq stS hs hy) r

private def kemHiddenGuessEnv {AdvQ AdvR stZ : Type}
    (setup : ℕ → List Bool → ProbComp stZ)
    (adv1 : stZ → AdvQ) (adv2 : stZ → List Bool → AdvQ)
    (guess : ℕ → stZ → List Bool → List Bool → ProbComp (Option (List Bool))) :
    ℕ → List Bool →
      ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) (List Bool × List Bool) :=
  fun κ z => do
    let st ← ProbOracleComp.sample (setup κ z)
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (adv1 st)
    let out0 ← queryParty 0 .poll
    match out0 with
    | some (.publicKey pkOut) =>
      let _ ← queryParty 1 (.encap pkOut)
      let _ ← queryAdv (adv2 st pkOut)
      let out1 ← queryParty 1 .poll
      match out1 with
      | some (.encapped c) =>
        let k? ← ProbOracleComp.sample (guess κ st pkOut c)
        pure (c, k?.getD [])
      | _ => pure ([], [])
    | _ => pure ([], [])

private theorem exec_fkem_sessionGuess_init_le
    (sampleKey : ℕ → ProbComp (List Bool)) {AdvQ AdvR stZ : Type}
    (S : ExecAdversary 2 KEMInput KEMOutput KEMBackQ KEMBackR AdvQ AdvR)
    (setup : ℕ → List Bool → ProbComp stZ)
    (adv1 : stZ → AdvQ) (adv2 : stZ → List Bool → AdvQ)
    (guess : ℕ → stZ → List Bool → List Bool → ProbComp (Option (List Bool)))
    (κ : ℕ) (z : List Bool)
    (hstep : ∀ (stS0 : (S κ ∅).State) (stZ0 : stZ),
      let s₀ : KEMState := { secParam := κ, receiverCorrupt := false }
      ((Machine.closeEval ((execMachine (fkem sampleKey).toProtocol S κ ∅).runFrom
        (queryParty 0 .keyGen >>= fun _ => queryAdv (adv1 stZ0) >>= fun _ =>
          queryParty 0 .poll >>= fun out0 => match out0 with
          | some (.publicKey pkOut) =>
            queryParty 1 (.encap pkOut) >>= fun _ => queryAdv (adv2 stZ0 pkOut) >>= fun _ =>
              queryParty 1 .poll >>= fun out1 => match out1 with
              | some (.encapped c k) =>
                ProbOracleComp.sample (guess κ stZ0 pkOut c) >>= fun k? =>
                  pure (decide (k? = some k))
              | _ => pure false
          | _ => pure false) (stS0, s₀))).map Prod.fst) true ≤
      ((Machine.closeEval ((execMachine (kemHiddenFunctionality sampleKey).toProtocol
        (maskAdversary S) κ ∅).runFrom
        (queryParty 0 .keyGen >>= fun _ => queryAdv (adv1 stZ0) >>= fun _ =>
          queryParty 0 .poll >>= fun out0 => match out0 with
          | some (.publicKey pkOut) =>
            queryParty 1 (.encap pkOut) >>= fun _ => queryAdv (adv2 stZ0 pkOut) >>= fun _ =>
              queryParty 1 .poll >>= fun out1 => match out1 with
              | some (.encapped c) =>
                ProbOracleComp.sample (guess κ stZ0 pkOut c) >>= fun k? =>
                  pure (c, k?.getD [])
              | _ => pure ([], [])
          | _ => pure ([], [])) (stS0, s₀))).map
        fun ((c, kg), (_, s₁)) => decide (s₁.table.lookup c = some kg)) true) :
    (exec (fkem sampleKey).toProtocol S ∅
        (kemSessionGuessEnv setup adv1 adv2 guess) κ z).eval true ≤
      (kemGuessGame sampleKey (maskAdversary S) z
        (kemHiddenGuessEnv setup adv1 adv2 guess) κ) true := by
  dsimp only [kemGuessGame]
  rw [exec, Machine.eval_run_eq_bind_closeEval, execMachine_ideal_init_of_pure (fkem sampleKey) S κ
      ∅ (sF := { secParam := κ, receiverCorrupt := false }) rfl,
    execMachine_ideal_init_of_pure (kemHiddenFunctionality sampleKey) (maskAdversary S) κ ∅
      (sF := { secParam := κ, receiverCorrupt := false }) (by simp [kemHiddenFunctionality, fkem])]
  uc_norm [PMF.bind_map, Function.comp_def]
  dsimp only [maskAdversary]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun stS0 _ => ?_
  let s₀ : KEMState := { secParam := κ, receiverCorrupt := false }
  let st₀₁ : (execMachine (fkem sampleKey).toProtocol S κ ∅).State := (stS0, s₀)
  let st₀₂ : (execMachine (kemHiddenFunctionality sampleKey).toProtocol
      (maskAdversary S) κ ∅).State := (stS0, s₀)
  change (PMF.map Prod.fst (Machine.closeEval (Machine.runFrom _ _ st₀₁))) true ≤
    (PMF.map _ (Machine.closeEval (Machine.runFrom _ _ st₀₂))) true
  dsimp only [kemSessionGuessEnv, kemHiddenGuessEnv]
  rw [Machine.closeEval_runFrom_sample_bind, Machine.closeEval_runFrom_sample_bind,
    PMF.map_bind, PMF.map_bind]
  exact Probability.PMF.bind_apply_mono_on_support _ true fun stZ0 _ => hstep stS0 stZ0

end Internal

/-- Every `n`-bit string has probability at most `2^(-n)` under `BitString.uniformBits n`. -/
theorem uniformBits_atom_le (n : ℕ) (k : List Bool) :
    ((BitString.uniformBits n).eval k).toNNReal ≤ ((2 : ℝ≥0) ^ n)⁻¹ := by
  rw [BitString.eval_uniformBits]
  exact ENNReal.coe_le_coe.mp (ENNReal.coe_toNNReal_le_self.trans
    ((BitString.uniformList_apply_le n k).trans_eq (by
      rw [one_div, ENNReal.coe_inv (by positivity), ENNReal.coe_pow, ENNReal.coe_ofNat])))

/-- **Ideal-world upper bound for `kemSessionGuessEnv` at `C = empty`:** for every key sampler
`sampleKey`, every simulator `S` (without any budget restriction), and every `eps : NNReal`
bounding every key atom `((sampleKey kappa).eval k).toNNReal <= eps`, `kemSessionGuessEnv` succeeds
against `fkem sampleKey` with probability at most `eps`. -/
theorem succProbability_exec_fkem_sessionGuess_le
    (sampleKey : ℕ → ProbComp (List Bool)) {AdvQ AdvR stZ : Type}
    (S : ExecAdversary 2 KEMInput KEMOutput KEMBackQ KEMBackR AdvQ AdvR)
    (setup : ℕ → List Bool → ProbComp stZ)
    (adv1 : stZ → AdvQ) (adv2 : stZ → List Bool → AdvQ)
    (guess : ℕ → stZ → List Bool → List Bool → ProbComp (Option (List Bool)))
    (κ : ℕ) (z : List Bool) {ε : ℝ≥0}
    (hBound : ∀ k, ((sampleKey κ).eval k).toNNReal ≤ ε) :
    Game.succProbability
      (exec (fkem sampleKey).toProtocol S ∅
        (kemSessionGuessEnv setup adv1 adv2 guess) κ z).eval ≤ ε := by
  refine (Game.succProbability_mono ?_).trans (succProbability_kemGuessGame_le sampleKey
    (Internal.maskAdversary S) z (Internal.kemHiddenGuessEnv setup adv1 adv2 guess) κ fun k =>
      (ENNReal.coe_toNNReal (PMF.apply_ne_top _ k)).symm.trans_le
        (ENNReal.coe_le_coe.mpr (hBound k)))
  refine Internal.exec_fkem_sessionGuess_init_le sampleKey S setup adv1 adv2 guess κ z
    fun stS0 stZ0 => ?_
  refine Internal.runFrom_execMachine_inl_le sampleKey S κ 0 .keyGen stS0
    { secParam := κ, receiverCorrupt := false } _ _ _ _ ?_
  refine Internal.runFrom_execMachine_inr_le sampleKey S κ (adv1 stZ0) stS0 _
    Internal.kemPreEncapInv ⟨rfl, rfl, rfl, fun _ h => by cases h⟩
    (Internal.kemPreEncapInv_onBackdoor sampleKey) _ _ _ _ fun stS1 s1 hPre1 _ => ?_
  refine Internal.runFrom_execMachine_inl_le sampleKey S κ 0 .poll stS1 s1 _ _ _ _ ?_
  rcases hr0 : s1.ready0 with _ | r0
  · uc_norm [KEMState.onInput, ↓reduceIte, hr0]
    simp
  · cases r0 with
    | publicKey pkOut =>
      simp only [KEMState.onInput, ↓reduceIte, hr0, KEMReady0.resolve, Option.map_some,
        KEMOutput.mask]
      refine Internal.runFrom_execMachine_inl_le sampleKey S κ 1 (.encap pkOut) stS1 _ _ _ _ _ ?_
      have henc : ({ s1 with ready0 := none }.onInput 1 (.encap pkOut)).2 =
          { s1 with ready0 := none, pending1 := some pkOut } := by
        simp [KEMState.onInput, hPre1.2.1, hPre1.2.2.1]
      rw [henc]
      refine Internal.runFrom_execMachine_inr_le sampleKey S κ (adv2 stZ0 pkOut) stS1
        { s1 with ready0 := none, pending1 := some pkOut } (Internal.kemPostEncapInv pkOut)
        ⟨hPre1.1, hPre1.2.2.2 pkOut hr0, Or.inl ⟨rfl, hPre1.2.2.1⟩⟩
        (Internal.kemPostEncapInv_onBackdoor sampleKey) _ _ _ _ fun stS2 s3 hPost3 _ => ?_
      refine Internal.runFrom_execMachine_inl_le sampleKey S κ 1 .poll stS2 s3 _ _ _ _ ?_
      rcases hr1 : s3.ready1 with _ | ⟨c, k⟩ <;> simp only [KEMState.onInput,
        show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte, hr1, Option.map_some,
        KEMOutput.mask] <;> uc_norm
      · simp
      · have htbl : s3.table.lookup c = some k := by
          rcases hPost3.2.2 with ⟨_, hnone⟩ | ⟨_, c', k', hr1', htbl'⟩
          · cases hr1.symm.trans hnone
          · cases hr1.symm.trans hr1'; exact htbl'
        refine Probability.PMF.bind_apply_mono_on_support _ true fun k? _ => ?_
        cases k? <;> simp [htbl, eq_comm]
    | decapTable _ | key _ =>
      uc_norm [KEMState.onInput, ↓reduceIte, hr0, KEMReady0.resolve]
      simp

/-- Uniform specialization of `succProbability_exec_fkem_sessionGuess_le` against
`fkemUniform keyLen`. -/
theorem succProbability_exec_fkemUniform_sessionGuess_le (keyLen : ℕ → ℕ)
    {AdvQ AdvR stZ : Type}
    (S : ExecAdversary 2 KEMInput KEMOutput KEMBackQ KEMBackR AdvQ AdvR)
    (setup : ℕ → List Bool → ProbComp stZ)
    (adv1 : stZ → AdvQ) (adv2 : stZ → List Bool → AdvQ)
    (guess : ℕ → stZ → List Bool → List Bool → ProbComp (Option (List Bool)))
    (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (exec (fkemUniform keyLen).toProtocol S ∅
        (kemSessionGuessEnv setup adv1 adv2 guess) κ z).eval ≤
      ((2 : ℝ≥0) ^ keyLen κ)⁻¹ :=
  succProbability_exec_fkem_sessionGuess_le _ S setup adv1 adv2 guess κ z
    (uniformBits_atom_le (keyLen κ))

/-! ### Statistical MAP prediction against `PlainKEMScheme.toProtocol` -/

/-- Constant-call-budget (`6` queries, `0` private samples) key-prediction environment against
`PlainKEMScheme.toProtocol` using deterministic predictor `guess pk c`. -/
@[expose] def keyPredictEnv (guess : List Bool → List Bool → List Bool) :
    Environment 2 KEMInput KEMOutput
      (RoutedNetQ 2 KEMInput PlainKEMNetQ) (RoutedNetR KEMOutput PlainKEMNetR) :=
  kemSessionGuessEnv
    (fun _ _ => pure ())
    (fun _ => (.inr (.deliverKeyGen []) : RoutedNetQ 2 KEMInput PlainKEMNetQ))
    (fun _ _ => (.inr .deliverEncap : RoutedNetQ 2 KEMInput PlainKEMNetQ))
    (fun _ _ pk c => pure (some (guess pk c)))

/-- `keyPredictEnv guess` has constant total call budget `6`. -/
theorem isQueryBounded_keyPredictEnv (guess : List Bool → List Bool → List Bool)
    (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (keyPredictEnv guess κ z) 6 := by
  have h := isQueryBounded_kemSessionGuessEnv
    (AdvQ := RoutedNetQ 2 KEMInput PlainKEMNetQ)
    (AdvR := RoutedNetR KEMOutput PlainKEMNetR)
    (setup := fun _ _ => pure ())
    (adv1 := fun _ => (.inr (.deliverKeyGen []) : RoutedNetQ 2 KEMInput PlainKEMNetQ))
    (adv2 := fun _ _ => (.inr .deliverEncap : RoutedNetQ 2 KEMInput PlainKEMNetQ))
    (guess := fun _ _ pk c => pure (some (guess pk c))) (κ := κ) z (.pure _ 0)
    (fun _ _ _ => .pure _ 0)
  simpa only [keyPredictEnv, zero_add] using h

/-- Exact real-world execution law of `keyPredictEnv guess` against `scheme.toProtocol`. -/
theorem eval_exec_real_keyPredictEnv {SK : Type} (scheme : PlainKEMScheme SK)
    (guess : List Bool → List Bool → List Bool) (κ : ℕ) (z : List Bool) :
    (exec scheme.toProtocol (dummyAdversary 2 _ _) ∅ (keyPredictEnv guess) κ z).eval =
      (do
        let (pk, _) ← scheme.keyGen κ
        let (c, k) ← scheme.encap κ pk
        pure (decide (some (guess pk c) = some k))).eval := by
  rw [eval_exec_dummy_toProtocol]
  dsimp only [keyPredictEnv, kemSessionGuessEnv]
  rw [Machine.closeEval_runFrom_sample_bind, ProbComp.eval_pure, PMF.pure_bind,
    plainRouter_closeEval_inl_bind]
  simp only [plainKEMOnInput, ↓reduceIte, Option.isNone_none, Bool.and_self, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨pk, sk⟩ => ?_)
  rw [plainRouter_closeEval_inr_bind]
  simp only [plainKEMOnNet, Option.isNone_none, ↓reduceIte]
  rw [plainRouter_closeEval_inl_bind]
  simp only [plainKEMOnInput, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
  rw [plainRouter_closeEval_inl_bind]
  simp only [plainKEMOnInput, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte,
    Option.isNone_none, Bool.and_self, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨c, k⟩ => ?_)
  rw [plainRouter_closeEval_inr_bind]
  dsimp only [plainKEMOnNet]
  rw [plainRouter_closeEval_inl_bind]
  simp only [plainKEMOnInput, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte,
    ProbComp.eval_pure, PMF.pure_bind, Machine.closeEval_runFrom_sample_bind, ProbComp.eval_pure,
    PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

/-- **Existence of a MAP predictor:** for every (possibly randomized) `PlainKEMScheme`, there
exists a deterministic predictor `guess pk c` whose real-world success probability under
`keyPredictEnv guess` is at least `scheme.correctProb kappa`. -/
theorem exists_mapPredictor {SK : Type} (scheme : PlainKEMScheme SK) (κ : ℕ) (z : List Bool) :
    ∃ guess : List Bool → List Bool → List Bool,
      scheme.correctProb κ ≤
        Game.succProbability
          (exec scheme.toProtocol (dummyAdversary 2 _ _) ∅ (keyPredictEnv guess) κ z).eval := by
  have hmax : ∀ pk c, ∃ kg : List Bool, ∀ k,
      (scheme.encap κ pk).eval (c, k) ≤ (scheme.encap κ pk).eval (c, kg) := fun pk c => by
    let K := (scheme.encap κ pk).eval.support.image Prod.snd
    obtain ⟨kg, _, hkg⟩ := K.exists_max_image (fun k => (scheme.encap κ pk).eval (c, k))
      ((ProbComp.eval_support_finite _).image Prod.snd)
      ((scheme.encap κ pk).eval.support_nonempty.image Prod.snd)
    refine ⟨kg, fun k => ?_⟩
    by_cases hk : (c, k) ∈ (scheme.encap κ pk).eval.support
    · exact hkg k (Set.mem_image_of_mem Prod.snd hk)
    · rw [((scheme.encap κ pk).eval.apply_eq_zero_iff _).mpr hk]; exact zero_le
  choose guess hguess using hmax
  refine ⟨guess, ?_⟩
  rw [eval_exec_real_keyPredictEnv, PlainKEMScheme.correctProb]
  refine Game.succProbability_mono ?_
  uc_norm [ProbComp.eval_bind, ProbComp.eval_pure]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨pk, sk⟩ _ => ?_
  have hlhs :
      ((scheme.encap κ pk).eval.bind fun (c, k) =>
        (scheme.decap κ sk c).eval.bind fun k' => PMF.pure (decide (k' = some k))) true =
      ∑' p : List Bool × List Bool,
        (scheme.encap κ pk).eval p * (scheme.decap κ sk p.1).eval (some p.2) := by
    rw [PMF.bind_apply]
    refine tsum_congr fun ⟨c, k⟩ => by
      change (scheme.encap κ pk).eval (c, k) *
        ((scheme.decap κ sk c).eval.map fun k' => decide (k' = some k)) true = _
      rw [Probability.PMF.map_decide_eq_apply_true]
  have hrhs :
      ((scheme.encap κ pk).eval.bind fun (c, k) =>
        PMF.pure (decide (some (guess pk c) = some k))) true =
      ∑' p : List Bool × List Bool,
        if p.2 = guess pk p.1 then (scheme.encap κ pk).eval p else 0 := by
    change ((scheme.encap κ pk).eval.map fun (c, k) =>
        decide (some (guess pk c) = some k)) true = _
    rw [PMF.map_apply]
    refine tsum_congr fun ⟨c, k⟩ => by
      by_cases h : k = guess pk c <;> simp [h, eq_comm]
  rw [hlhs, hrhs, tsum_prod', tsum_prod']
  refine tsum_le_tsum fun c => ?_
  have hsingle : (∑' k, if k = guess pk c then (scheme.encap κ pk).eval (c, k) else 0) =
      (scheme.encap κ pk).eval (c, guess pk c) := by
    rw [tsum_eq_single (guess pk c) fun k hk => by simp [hk]]
    simp
  rw [hsingle]
  calc ∑' k, (scheme.encap κ pk).eval (c, k) * (scheme.decap κ sk c).eval (some k)
      ≤ ∑' k, (scheme.encap κ pk).eval (c, guess pk c) * (scheme.decap κ sk c).eval (some k) :=
        tsum_le_tsum fun k => mul_le_mul_left (hguess pk c k) _
    _ = (scheme.encap κ pk).eval (c, guess pk c) *
          ∑' k, (scheme.decap κ sk c).eval (some k) := ENNReal.tsum_mul_left
    _ ≤ (scheme.encap κ pk).eval (c, guess pk c) * 1 := by
        gcongr
        calc ∑' k, (scheme.decap κ sk c).eval (some k)
            ≤ ∑' o : Option (List Bool), (scheme.decap κ sk c).eval o :=
              tsum_comp_le_tsum_of_injective (Option.some_injective (List Bool)) _
          _ = 1 := (scheme.decap κ sk c).eval.tsum_coe
    _ = (scheme.encap κ pk).eval (c, guess pk c) := mul_one _

/-- **Quantitative statistical trade-off for `toProtocol`:** for every `scheme`, every simulator
`S`, and every `(kappa, z)`, there exists a deterministic predictor `guess` (with constant call
budget `6`) such that
`scheme.correctProb kappa <= eps + advantage scheme.toProtocol (fkem sampleKey).toProtocol
  (dummyAdversary) S empty (keyPredictEnv guess) kappa z`. -/
theorem correctProb_le_maxAtom_add_advantage {SK : Type} (scheme : PlainKEMScheme SK)
    (sampleKey : ℕ → ProbComp (List Bool))
    (S : ExecAdversary 2 KEMInput KEMOutput KEMBackQ KEMBackR
      (RoutedNetQ 2 KEMInput PlainKEMNetQ) (RoutedNetR KEMOutput PlainKEMNetR))
    (κ : ℕ) (z : List Bool) {ε : ℝ≥0}
    (hBound : ∀ k, ((sampleKey κ).eval k).toNNReal ≤ ε) :
    ∃ guess : List Bool → List Bool → List Bool,
      scheme.correctProb κ ≤ ε +
        advantage scheme.toProtocol (fkem sampleKey).toProtocol
          (dummyAdversary 2 _ _) S ∅ (keyPredictEnv guess) κ z := by
  obtain ⟨guess, hmap⟩ := exists_mapPredictor scheme κ z
  refine ⟨guess, hmap.trans ?_⟩
  have htri := Game.succProbability_le_add_of_advantage_le
    (g₀ := (exec scheme.toProtocol (dummyAdversary 2 _ _) ∅ (keyPredictEnv guess) κ z).eval)
    (g₁ := (exec (fkem sampleKey).toProtocol S ∅ (keyPredictEnv guess) κ z).eval) le_rfl
  exact htri.trans (add_le_add
    (succProbability_exec_fkem_sessionGuess_le sampleKey S _ _ _ _ κ z hBound) le_rfl)

/-- Concrete impossibility against the dummy adversary for `scheme.toProtocol`. -/
theorem not_emulatesDummyWithin_fkem {SK : Type} (scheme : PlainKEMScheme SK)
    (sampleKey : ℕ → ProbComp (List Bool))
    (pD : Polynomial ℕ) (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {maxAtom : ℝ≥0}
    (hBound : ∀ k, ((sampleKey κ).eval k).toNNReal ≤ maxAtom)
    (hgap : maxAtom + err 6 κ < scheme.correctProb κ) :
    ¬ EmulatesDummyWithin scheme.toProtocol (fkem sampleKey).toProtocol pD err := by
  rintro ⟨S, _, hadv⟩
  obtain ⟨guess, hle⟩ := correctProb_le_maxAtom_add_advantage scheme sampleKey S κ [] hBound
  have hZ : (keyPredictEnv guess).PolyBounded 6 := fun κ' z' => by
    simpa only [Polynomial.eval_ofNat] using isQueryBounded_keyPredictEnv guess κ' z'
  have hbd := hadv ∅ (keyPredictEnv guess) 6 hZ κ []
  exact not_lt_of_ge (hle.trans (add_le_add le_rfl hbd)) hgap

/-- Concrete statistical UC impossibility (`RealizesWithin`) for `scheme.toProtocol`. -/
theorem not_realizesWithin_fkem {SK : Type} (scheme : PlainKEMScheme SK)
    (sampleKey : ℕ → ProbComp (List Bool))
    (g : Polynomial ℕ) (err : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {maxAtom : ℝ≥0}
    (hBound : ∀ k, ((sampleKey κ).eval k).toNNReal ≤ maxAtom)
    (hgap : maxAtom + err 1 6 κ < scheme.correctProb κ) :
    ¬ RealizesWithin scheme.toProtocol (fkem sampleKey) g err :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_emulatesDummyWithin_fkem scheme sampleKey pD (err 1) κ hBound hgap hd

/-- Asymptotic statistical UC impossibility (`Realizes`) for `scheme.toProtocol`: no plain-model
KEM whose correctness eventually exceeds `maxAtom kappa + c` (for constant `c > 0`) statistically
UC-realizes `fkem sampleKey`. -/
theorem not_realizes_fkem {SK : Type} (scheme : PlainKEMScheme SK)
    (sampleKey : ℕ → ProbComp (List Bool)) (maxAtom : ℕ → ℝ≥0)
    (hBound : ∀ κ k, ((sampleKey κ).eval k).toNNReal ≤ maxAtom κ)
    {c : ℝ≥0} (hc : 0 < c)
    (hcorr : ∀ᶠ κ in Filter.atTop, maxAtom κ + c ≤ scheme.correctProb κ) :
    ¬ Realizes scheme.toProtocol (fkem sampleKey) := by
  intro hreal
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ν, hν_neg, hν⟩ := hsim 6
  have ht : ∀ᶠ κ in Filter.atTop, ν κ < c := by
    simpa only [pow_zero, one_mul] using (hν_neg 0).eventually_lt_const hc
  obtain ⟨κ, hκ_corr, hκ_lt⟩ := (hcorr.and ht).exists
  obtain ⟨guess, hle⟩ :=
    correctProb_le_maxAtom_add_advantage scheme sampleKey S κ [] (hBound κ)
  have hZ : (keyPredictEnv guess).PolyBounded 6 := fun κ' z' => by
    simpa only [Polynomial.eval_ofNat] using isQueryBounded_keyPredictEnv guess κ' z'
  have hbd := hν ∅ (keyPredictEnv guess) hZ κ []
  exact not_lt_of_ge (hκ_corr.trans (hle.trans (add_le_add le_rfl hbd)))
    (add_lt_add_right hκ_lt (maxAtom κ))

/-- Uniform asymptotic statistical impossibility for `scheme.toProtocol` against
`fkemUniform keyLen`. -/
theorem not_realizes_fkemUniform {SK : Type} (scheme : PlainKEMScheme SK)
    (keyLen : ℕ → ℕ) {c : ℝ≥0} (hc : 0 < c)
    (hcorr : ∀ᶠ κ in Filter.atTop, ((2 : ℝ≥0) ^ keyLen κ)⁻¹ + c ≤ scheme.correctProb κ) :
    ¬ Realizes scheme.toProtocol (fkemUniform keyLen) :=
  not_realizes_fkem scheme _ (fun κ => ((2 : ℝ≥0) ^ keyLen κ)⁻¹)
    (fun κ => uniformBits_atom_le (keyLen κ)) hc hcorr

/-! ### Closed pull-model witnesses -/

/-- Closed perfectly-correct witness scheme echoing a uniform 2-bit key as ciphertext. -/
@[expose] def echoKEMScheme : PlainKEMScheme Unit where
  keyGen _ := pure ([true], ())
  encap _ _ := do
    let k ← BitString.uniformBits 2
    pure (k, k)
  decap _ _ c := pure (some c)

/-- Closed threshold-boundary witness scheme returning an independent uniform 2-bit key on
decapsulation (`correctProb = 1/4 = maxAtom` against `fkemUniform (fun _ => 2)`). -/
private def randKEMScheme : PlainKEMScheme Unit where
  keyGen _ := pure ([], ())
  encap _ _ := do
    let k ← BitString.uniformBits 2
    pure ([], k)
  decap _ _ _ := do
    let k ← BitString.uniformBits 2
    pure (some k)

/-- `echoKEMScheme` has honest correctness probability `1` at every `kappa`. -/
theorem echoKEMScheme_correctProb (κ : ℕ) : echoKEMScheme.correctProb κ = 1 := by
  simp only [PlainKEMScheme.correctProb, echoKEMScheme, Game.succProbability]
  uc_norm [PMF.bind_const, PMF.map_const]
  simp

/-- `randKEMScheme` has honest correctness probability `1/4` at every `kappa`. -/
private theorem randKEMScheme_correctProb (κ : ℕ) :
    randKEMScheme.correctProb κ = ((2 : ℝ≥0) ^ 2)⁻¹ := by
  simp only [PlainKEMScheme.correctProb, randKEMScheme, Game.succProbability]
  uc_norm [BitString.eval_uniformBits]
  have hpt : ∀ k : List Bool,
      ((BitString.uniformList 2).bind fun k' => PMF.pure (decide (some k' = some k))) true =
        BitString.uniformList 2 k := fun k => by
    simpa only [Option.some.injEq] using
      Probability.PMF.bind_pure_decide_eq_apply_true' (BitString.uniformList 2) k
  rw [PMF.bind_apply]
  simp only [hpt]
  have hsum : ∑' k, BitString.uniformList 2 k * BitString.uniformList 2 k =
      (((2 : ℝ≥0) ^ 2)⁻¹ : ENNReal) := by
    calc ∑' k, BitString.uniformList 2 k * BitString.uniformList 2 k
        = ∑' k, BitString.uniformList 2 k * (((2 : ℝ≥0) ^ 2)⁻¹ : ENNReal) :=
          tsum_congr fun k => by rw [BitString.uniformList_apply]; split_ifs <;> simp
      _ = (∑' k, BitString.uniformList 2 k) * (((2 : ℝ≥0) ^ 2)⁻¹ : ENNReal) :=
          ENNReal.tsum_mul_right
      _ = (((2 : ℝ≥0) ^ 2)⁻¹ : ENNReal) := by rw [(BitString.uniformList 2).tsum_coe, one_mul]
  rw [hsum]
  norm_num [ENNReal.toNNReal_inv, ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat]

/-- Non-vacuous pull-model witness: `echoKEMScheme.toProtocol` (`correctProb = 1`) does not
statistically UC-realize `fkemUniform (fun _ => 2)` (`maxAtom = 1/4`). -/
private example : ¬ Realizes echoKEMScheme.toProtocol (fkemUniform (fun _ => 2)) := by
  refine not_realizes_fkemUniform echoKEMScheme (fun _ => 2) (c := (3 / 4 : ℝ≥0))
    (by norm_num) (Filter.Eventually.of_forall fun κ => ?_)
  rw [echoKEMScheme_correctProb]
  norm_num

/-- Threshold-boundary pull-model witness: `randKEMScheme` achieves `correctProb = 1/4 = maxAtom`,
matching the additive baseline of `correctProb_le_maxAtom_add_advantage` against
`fkemUniform (fun _ => 2)` (does not claim `Game.advantage = 0` or realization of
`fkemUniform`). -/
private example (κ : ℕ) : randKEMScheme.correctProb κ = ((2 : ℝ≥0) ^ 2)⁻¹ :=
  randKEMScheme_correctProb κ

end Cslib.Crypto.Protocols.UC
