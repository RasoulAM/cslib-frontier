/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.ConverseEnv
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Tactic.RealizePPT

/-!
# Query-Preservation and Corrupt-Signer Bounds for UC Signatures (`sigProtocol` ↔ `EUFCMA`)

Original library infrastructure (no cited theorem) establishing query-preservation bounds for the
bidirectional `sigProtocol S` / `fsig` reductions and the unconditional corrupt-signer UC security
bound in this library's static-corruption, single-session, pull-based word-port UC model
(`#11047`, `#4088`), built additively on `UCSignature` and `UCSignature.ConverseEnv`:

* `isQueryBounded_ucForger`: `1:1` signing-query upper bound (`q ↦ q`) from any UC
  environment to `ucForger`.
* `isQueryBounded_ucForger_absorbAdversary`: `max tA 1 * bZ` signing-query upper bound for
  `ucForger` run on the absorbed environment `absorbAdversary C A Z`.
* `sigForgerEnv_isQueryBounded`: `3 * q + 6` UC-query upper bound for `sigForgerEnv forger` from a
  `q`-signing-query `Forger` (`3` queries for key generation, `3` per signing query through
  `sigForgerSignHandler`, and `3` for verification).
* `exists_uniformQueryBounded_forger`: replaces an oracle-PPT forger by one with a
  `pk`-independent signing-query bound that agrees with it on all generated keys.
* `sigProtocol_isBounded`: sampling-call bound `max qK qS` for `sigProtocol S`.
* `sig_corrupt_indistinguishableWithin`: unconditional `0`-advantage `Game.IndistinguishableWithin`
  bound whenever signer `0 ∈ C` over an arbitrary resource predicate `Within`.

## Main results

* `Cslib.Crypto.Protocols.UC.isQueryBounded_ucForger`: `1:1` query upper bound for `ucForger`.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_ucForger_absorbAdversary`: `max tA 1 * bZ` query upper
  bound for `ucForger` on an absorbed adversary.
* `Cslib.Crypto.Protocols.UC.sigForgerEnv_isQueryBounded`: `3 * q + 6` UC-query upper bound for
  `sigForgerEnv`.
* `Cslib.Crypto.Protocols.UC.sig_corrupt_indistinguishableWithin`: unconditional `0`-error
  `Game.IndistinguishableWithin` bound for corrupt signer `0 ∈ C`.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  August 15, 2004 revision, Sections 2.2 and 2.3, Theorem 2.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Sections 3.11 and 13.1 (Attack Game 13.1 and concrete reduction accounting).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Query-bound helpers for `ucForger` (`1:1`) and `sigForgerEnv` (`3 * q + 6`) -/

private theorem sigForgeMachine_isExtQueryBounded_one (S : WordSignatureScheme) (pk : List Bool) :
    (sigForgeMachine S pk).IsExtQueryBounded 1 := by
  intro q f
  cases q with
  | getKey | register | verify _ _ _ =>
    exact OracleComp.IsCostBounded.pure _ 1
  | sign msg =>
    dsimp only [sigForgeMachine, StateT.run]
    split_ifs
    · exact ProbOracleComp.isCostBounded_query_bind
        (cost := fun _ : Unit × List Bool => 1) fun _ => OracleComp.IsCostBounded.pure _ 0
    · exact OracleComp.IsCostBounded.pure _ 1

private theorem sigHybrid_isBounded_one (κ : ℕ) (C : Finset (Fin 2)) :
    (sigHybrid.toMachine κ C).IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q s => ?_⟩
  rcases q with ⟨_, _⟩ | (_ | _ | _)
  · exact (OracleComp.IsCostBounded.query _).bind_pure
  · dsimp only [HybridFunctionality.toMachine, sigHybrid, StateT.run]
    split_ifs
    · exact (OracleComp.IsCostBounded.query _).bind_pure
    · exact OracleComp.IsCostBounded.pure _ 1
  · dsimp only [HybridFunctionality.toMachine, sigHybrid, StateT.run]
    cases s.pendingSign with
    | none => exact OracleComp.IsCostBounded.pure _ 1
    | some _ => exact (OracleComp.IsCostBounded.query _).bind_pure
  · dsimp only [HybridFunctionality.toMachine, sigHybrid, StateT.run]
    cases s.pendingVerify with
    | none => exact OracleComp.IsCostBounded.pure _ 1
    | some _ => exact (OracleComp.IsCostBounded.query _).bind_pure

/-- `1:1` query upper bound for `ucForger`: whenever `Z κ z` makes at most `q` UC queries
for every `z ∈ (draw κ).eval.support`, `ucForger S C Z draw κ pk` makes at most `q` signing
queries. -/
theorem isQueryBounded_ucForger (S : WordSignatureScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit))
    (draw : Computational.Sampler) (κ q : ℕ) (pk : List Bool)
    (hZ : ∀ z ∈ (draw κ).eval.support, (Z κ z).IsQueryBounded q) :
    (ucForger S C Z draw κ pk).IsQueryBounded q := by
  dsimp only [ucForger]
  rw [← Nat.zero_add q]
  refine (ProbOracleComp.IsQueryBounded.sample _).bind_on_support fun z hz => ?_
  rw [ProbOracleComp.support_sample] at hz
  have hlink := Machine.isExtQueryBounded_link
    (isBounded_routeCorrupt C (sigHybrid_isBounded_one κ C)).isExtQueryBounded (hZ z hz)
  have hrun := Machine.isExtQueryBounded_runFrom
    (sigForgeMachine_isExtQueryBounded_one S pk) hlink {}
  simpa only [Nat.one_mul] using hrun.bind_pure

/-- Absorbed-adversary form of `isQueryBounded_ucForger`: if `Z κ z` makes at most `bZ` UC queries
for every `z ∈ (draw κ).eval.support` and each activation of `A κ C` makes at most `tA` external
queries, then `ucForger S C (absorbAdversary C A Z) draw κ pk` makes at most `max tA 1 * bZ`
signing queries. -/
theorem isQueryBounded_ucForger_absorbAdversary (S : WordSignatureScheme) {Q R : Type}
    (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput Q R) (draw : Computational.Sampler) (κ bZ tA : ℕ)
    (pk : List Bool) (hZ : ∀ z ∈ (draw κ).eval.support, (Z κ z).IsQueryBounded bZ)
    (hA : (A κ C).IsExtQueryBounded tA) :
    (ucForger S C (absorbAdversary C A Z) draw κ pk).IsQueryBounded (max tA 1 * bZ) :=
  isQueryBounded_ucForger S C (absorbAdversary C A Z) draw κ _ pk fun z hz =>
    Machine.isExtQueryBounded_link
      (Machine.isExtQueryBounded_liftRight (partySpec 2 SigInput SigOutput) hA) (hZ z hz)

private theorem isQueryBounded_three_bind {ι α : Type} {spec : ι → Type}
    {q₁ q₂ q₃ : ι} {k : spec q₃ → ProbOracleComp spec α} {n : ℕ}
    (hk : ∀ r, (k r).IsQueryBounded n) :
    (do let _ ← ProbOracleComp.query q₁
        let _ ← ProbOracleComp.query q₂
        let r ← ProbOracleComp.query q₃
        k r).IsQueryBounded (n + 3) :=
  ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
    ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
      ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun r => hk r

private theorem sigForgerSignHandler_isQueryBounded_three (req : Unit × List Bool)
    (log : List (List Bool)) :
    (sigForgerSignHandler req log).IsQueryBounded 3 :=
  isQueryBounded_three_bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- `3 * q + 6` query upper bound for `sigForgerEnv forger`: key generation uses `3` UC
queries, each signing query translates via `sigForgerSignHandler` into `3` UC queries, and final
verification uses `3` UC queries. -/
theorem sigForgerEnv_isQueryBounded (forger : Forger) (κ q : ℕ)
    (hf : ∀ pk, (forger κ pk).IsQueryBounded q) (z : List Bool) :
    (sigForgerEnv forger κ z).IsQueryBounded (3 * q + 6) := by
  dsimp only [sigForgerEnv]
  refine isQueryBounded_three_bind (n := 3 * q + 3) fun keyReply => ?_
  rcases keyReply with _ | (pk | _ | _) <;> try exact OracleComp.IsCostBounded.pure _ _
  have hmul : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 3))
      (forger κ pk) (3 * q) := by
    rw [Nat.mul_comm]
    exact (hf pk).mul_of_le (cost' := Sum.elim (fun _ => 0) (fun _ => 3)) fun x => by
      cases x <;> simp
  have hloop : ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        sigForgerSignHandler) (forger κ pk)).run []).IsQueryBounded (3 * q) :=
    ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 3) (cost' := fun _ => 1)
      sigForgerSignHandler_isQueryBounded_three hmul []
  refine hloop.bind (m := 3) fun out => ?_
  split_ifs
  · exact OracleComp.IsCostBounded.pure _ 3
  · exact isQueryBounded_three_bind fun _ => OracleComp.IsCostBounded.pure _ 0

open Turing.MultiTapeTM

private def truncForger (K : ℕ → ℕ) (forger : Forger) : Forger :=
  fun κ pk => if pk.length ≤ K κ then forger κ pk else pure ([], [])

private theorem isOraclePPT_truncForger {K : ℕ → ℕ}
    (hK : ComputableInPolyTime K encUnary encUnary) {forger : Forger}
    (hforger : IsOraclePPT (encProd encBits encBits) forger) :
    IsOraclePPT (encProd encBits encBits) (truncForger K forger) := by
  have hcond : ComputableInPolyTime (fun p : ℕ × List Bool => decide (p.2.length ≤ K p.1))
      (encProd encUnary encBits) encBool := by realize_ppt
  have hite := IsOraclePPTOn.ite hcond hforger
    (ComputableInPolyTime.const ([], [])).isPPTOn.isOraclePPTOn
  rwa [show (fun p : ℕ × List Bool => if p.2.length ≤ K p.1 then forger p.1 p.2
      else ProbOracleComp.sample (pure ([], []))) = fun p => truncForger K forger p.1 p.2 from
    funext fun _ => by simp only [truncForger, ProbOracleComp.sample_pure]] at hite

/-- Every oracle-PPT `forger` agrees on all keys in the support of `S.keyGen κ` with an oracle-PPT
forger whose signing-query count is bounded by a function of `κ` alone (it outputs `([], [])` on
keys above `S.keyGen`'s length bound). -/
theorem exists_uniformQueryBounded_forger (S : WordSignatureScheme) {forger : Forger}
    (hforger : IsOraclePPT (encProd encBits encBits) forger) :
    ∃ (forger' : Forger) (qF : ℕ → ℕ), IsOraclePPT (encProd encBits encBits) forger' ∧
      (∀ κ pk, ProbOracleComp.IsQueryBounded (forger' κ pk) (qF κ)) ∧
      ∀ κ, ∀ keys ∈ (S.keyGen κ).eval.support, forger' κ keys.1 = forger κ keys.1 := by
  obtain ⟨ck, dk, hkeyLen⟩ := S.keyGen_ppt.length_le
  let K : ℕ → ℕ := fun κ => ck * (κ + 1) ^ dk
  have hK : ComputableInPolyTime K encUnary encUnary := by
    dsimp only [K]
    fun_prop
  obtain ⟨cq, dq, hqBound⟩ := hforger.query_bounds
  refine ⟨truncForger K forger, fun κ => cq * (κ + K κ + 2) ^ dq,
    isOraclePPT_truncForger hK hforger, fun κ pk => ?_, fun κ keys hkeys => ?_⟩
  · dsimp only [truncForger]
    split_ifs with hlen
    · have hb : (forger κ pk).IsQueryBounded (cq * (κ + pk.length + 2) ^ dq) := by
        simpa only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply] using
          (hqBound κ pk).1
      exact (hb.of_le fun q => by cases q <;> simp).mono
        (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq))
    · exact OracleComp.IsCostBounded.pure _ _
  · have hk := hkeyLen κ keys hkeys
    simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply] at hk
    have hpk : keys.1.length ≤ K κ := by
      dsimp only [K]
      omega
    simp only [truncForger, hpk, ↓reduceIte]

/-! ### Sampling budget of the real protocol -/

/-- `sigProtocol S` makes at most `max qK qS` sampling calls at init and per activation, given
per-call bounds `qK` on `S.keyGen κ` and `qS` on `S.sign`. -/
theorem sigProtocol_isBounded (S : WordSignatureScheme) (κ qK qS : ℕ) (C : Finset (Fin 2))
    (hK : (S.keyGen κ).IsQueryBounded qK) (hS : ∀ sk msg, (S.sign sk msg).IsQueryBounded qS) :
    (sigProtocol S κ C).IsBounded (max qK qS) := by
  refine ⟨?_, fun q ⟨slots, ⟨pk, sk⟩, reg⟩ => ?_⟩
  · have hinit : OracleComp.IsQueryBounded
        ((fun keys => (({} : SigSlots), keys, false)) <$> S.keyGen κ) qK :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr hK
    exact ((show (sigProtocol S κ C).init =
        (fun keys => (({} : SigSlots), keys, false)) <$> S.keyGen κ by
      simp only [sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
        sigHybrid, sigResource, Machine.comp, map_eq_bind_pure_comp, bind_assoc, pure_bind]
      rfl) ▸ hinit).mono (le_max_left qK qS)
  · rcases q with ⟨i, x⟩ | (_ | _ | _)
    · exact OracleComp.IsCostBounded.pure _ _
    · dsimp only [sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
        sigHybrid, sigResource, Machine.comp, StateT.run]
      split_ifs <;> exact OracleComp.IsCostBounded.pure _ _
    · cases hps : slots.pendingSign <;> cases reg <;>
        simp only [sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
          sigHybrid, sigResource, Machine.comp, StateT.run, hps, ↓reduceIte,
          Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
          map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Bool.false_eq_true]
      · exact OracleComp.IsCostBounded.pure _ _
      · exact OracleComp.IsCostBounded.pure _ _
      · exact OracleComp.IsCostBounded.pure _ _
      · exact ((Machine.isQueryBounded_sample (hS sk _)).bind
          fun _ => OracleComp.IsCostBounded.pure _ 0).mono (le_max_right qK qS)
    · dsimp only [sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
        sigHybrid, sigResource, Machine.comp, StateT.run]
      cases slots.pendingVerify <;> exact OracleComp.IsCostBounded.pure _ _

/-! ### Unconditional corrupt-signer UC security -/

/-- Unconditional concrete `Game.IndistinguishableWithin` bound whenever signer `0 ∈ C` over
an arbitrary resource predicate `Within`: the real and ideal executions coincide identically (`0`
advantage) because the key pair remains sealed inside `sigResource S`. -/
theorem sig_corrupt_indistinguishableWithin (S : WordSignatureScheme)
    {Q R : Type} (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) {Res : Type*}
    (Within : ℕ → Res → Environment 2 SigInput SigOutput Q R × Computational.Sampler → Prop) :
    Game.IndistinguishableWithin
      (fun tester κ => Computational.sampled (exec (sigProtocol S) A C tester.1) tester.2 κ)
      (fun tester κ =>
        Computational.sampled (exec fsig.toProtocol (compSim (sigSim S) A) C tester.1)
          tester.2 κ)
      Within (fun _ _ => 0) := by
  intro κ _ tester _
  dsimp only
  have heq : Computational.sampled (exec (sigProtocol S) A C tester.1) tester.2 κ =
      Computational.sampled (exec fsig.toProtocol (compSim (sigSim S) A) C tester.1)
        tester.2 κ :=
    congrArg ((tester.2 κ).eval.bind ·) (funext fun z =>
      eval_exec_sigProtocol_of_mem S A h0 tester.1 κ z)
  rw [heq, Game.advantage_self]

end Cslib.Crypto.Protocols.UC
