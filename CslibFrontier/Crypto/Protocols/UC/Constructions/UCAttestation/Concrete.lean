/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAttestation.Realize
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.WordInterfaceConcrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Support
import CslibFrontier.Languages.Probabilistic.QueryCount.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Query Budgets, Security Bounds, and Separations for `UCAttestation`

The computational bounds in this module are conditional transfer steps, not self-contained concrete
reductions: `piPlatQuote_indistinguishableWithin_of_transfer` and
`quoteForge_succWithin_of_eufCma_collision_of_transfer` assume caller-supplied reduction
admissibility (`#5285`), that is, that the explicit signature forger and collision finder built from
an admissible attacker satisfy the caller's own signature and collision admissibility predicates.

Proved without such assumptions are concrete call/query budgets, the exact advantage bound by the
two reduction games, the corrupt-platform and rollback `0`-error bounds, and sharp separations for
`piPlatQuote S H`, `attestSim S H`, the quote-forger reductions, and the idealized storage rollback
game (`#10521`, `#5293`, `#8377`). Quote-signing and `(pk, hk)` verification are realized
cryptographically; `sealState`/`unsealState` remain an idealized ledger.

## Main definitions

* `acceptAllSig`: trivial `WordSignatureScheme` whose verifier unconditionally returns `true`.
* `forgeQuoteEnv`: `6`-query UC environment probing acceptance of an unquoted `(claim, quote)`.

## Main results

* **Budgets & lower bounds:** `attestHybrid_isBounded_one`, `attestForgeMachine_isBounded_one`,
  `attestForgeResource_isBounded_one`, `attestForgeFamily_isBounded_one`,
  `attestSim_isExtQueryBounded_two`, `isExtQueryBounded_compSim_attestSim`,
  `attestSim_isBounded_of_bounded`, `isQueryBounded_attestCutForger`,
  `isQueryBounded_quoteSigForger`, `fixedQuoteCollisionForger_isQueryBounded_one`,
  `attestHonestEnv_withinCalls`, `rollbackEnv_withinCalls`, `rollbackAdversary_isQueryBounded_four`,
  `forgeQuoteEnv_withinCalls`, and matching `not_isExtQueryBounded_*` / `not_isQueryBounded_zero_*`.
* **Unconditional bounds:** `advantage_piPlatQuote_le_eufCma_add_collision`,
  `piPlatQuote_corrupt_indistinguishableWithin`, `rollbackGame_fplatQuote_succWithin_zero`.
* **Conditional transfers:** `piPlatQuote_indistinguishableWithin_of_transfer`,
  `quoteForge_succWithin_of_eufCma_collision_of_transfer`.
* **Separations:** `acceptAllSig` / `forgeQuoteEnv`, collision, and rollback refutations.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  §§3.11, 8.1, and 13.1.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Attestation

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

/-! ### Exact query/call budgets for protocol, simulator, and reductions -/

/-- `attestHybrid.toMachine κ C` makes at most `1` call (and `1` resource query) per activation. -/
theorem attestHybrid_isBounded_one (κ : ℕ) (C : Finset (Fin 2)) :
    (attestHybrid.toMachine κ C).IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q s => ?_⟩
  rcases q with ⟨_, _⟩ | nq
  · exact (OracleComp.IsCostBounded.query _).bind_pure
  · cases nq <;> dsimp only [HybridFunctionality.toMachine, attestHybrid, StateT.run]
    · split_ifs
      · exact (OracleComp.IsCostBounded.query _).bind_pure
      · exact OracleComp.IsCostBounded.pure _ 1
    · exact (OracleComp.IsCostBounded.query _).bind_pure
    · exact OracleComp.IsCostBounded.pure _ 1
    · cases s.pendingAttest
      · exact OracleComp.IsCostBounded.pure _ 1
      · exact (OracleComp.IsCostBounded.query _).bind_pure
    · cases s.pendingVerify
      · exact OracleComp.IsCostBounded.pure _ 1
      · exact (OracleComp.IsCostBounded.query _).bind_pure

/-- `attestForgeMachine S H pk hk` makes at most `1` call (and `1` quote query) per activation. -/
theorem attestForgeMachine_isBounded_one (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (pk hk : List Bool) :
    (attestForgeMachine S H pk hk).IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q _ => ?_⟩
  cases q with
  | getParams | register | getSecretKey => exact OracleComp.IsCostBounded.pure _ 1
  | verify _ =>
    dsimp only [attestForgeMachine, StateT.run]
    split_ifs <;> exact OracleComp.IsCostBounded.pure _ 1
  | sign _ =>
    dsimp only [attestForgeMachine, StateT.run]
    split_ifs
    · exact (OracleComp.IsCostBounded.query (Sum.inr _)).bind_pure
    · exact OracleComp.IsCostBounded.pure _ 1

/-- `attestForgeResource S H` makes at most `1` call (and `1` quote query) per activation. -/
theorem attestForgeResource_isBounded_one (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) :
    (attestForgeResource S H).IsBounded 1 :=
  ⟨OracleComp.IsCostBounded.pure _ 1, fun q ⟨⟨pk, hk⟩, f⟩ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((attestForgeMachine_isBounded_one S H pk hk).2 q f)⟩

/-- `attestForgeFamily S H κ C` makes at most `1` call (and `1` quote query) per activation. -/
theorem attestForgeFamily_isBounded_one (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (C : Finset (Fin 2)) :
    (attestForgeFamily S H κ C).IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q ⟨sH, sR⟩ => ?_⟩
  have hp {x} (hx : ((attestHybrid.toMachine κ C).handle q).run sH = pure x) :
      OracleComp.IsQueryBounded (((attestForgeFamily S H κ C).handle q).run (sH, sR)) 1 := by
    dsimp only [attestForgeFamily]
    rw [Machine.comp_handle_of_pure _ _ hx sR]
    exact OracleComp.IsCostBounded.pure _ 1
  have hq {rq : AttestResQ} {f : attestResSpec rq → _}
      (hx : ((attestHybrid.toMachine κ C).handle q).run sH =
        ProbOracleComp.query rq >>= fun r => pure (f r)) :
      OracleComp.IsQueryBounded (((attestForgeFamily S H κ C).handle q).run (sH, sR)) 1 := by
    dsimp only [attestForgeFamily]
    rw [Machine.comp_handle_of_query _ _ hx sR]
    exact ((attestForgeResource_isBounded_one S H).2 rq sR).bind_pure
  rcases q with ⟨i, x⟩ | nq
  · exact hq (rq := .getParams) (f := fun pub => sH.onInput true pub i x)
      (by simp [HybridFunctionality.toMachine, attestHybrid, StateT.run, map_eq_bind_pure_comp])
  · cases nq with
    | tickKeyGen =>
      cases hkp : sH.keyGenPending
      · exact hp (x := (AttestNetR.ack, sH))
          (by simp [HybridFunctionality.toMachine, attestHybrid, StateT.run, hkp])
      · exact hq (rq := .register)
          (f := fun ok =>
            (AttestNetR.ack, if ok then { sH with keyGenPending := false } else sH))
          (by simp [HybridFunctionality.toMachine, attestHybrid, StateT.run, hkp,
            map_eq_bind_pure_comp])
    | getSecretKey =>
      exact hq (rq := .getSecretKey) (f := fun sk? => (AttestNetR.secretKey sk?, sH))
        (by simp [HybridFunctionality.toMachine, attestHybrid, StateT.run, map_eq_bind_pure_comp])
    | listEnclaves => exact hp rfl
    | tickAttest =>
      cases hpa : sH.pendingAttest
      · exact hp (x := (AttestNetR.ack, sH))
          (by simp [HybridFunctionality.toMachine, attestHybrid, StateT.run, hpa])
      · rename_i stmt
        exact hq (rq := .sign stmt) (f := fun r => (AttestNetR.ack, match r with
          | some sig => { sH with pendingAttest := none, quoteOut := some sig }
          | none => sH)) (by
          simp only [HybridFunctionality.toMachine, attestHybrid, StateT.run, hpa]
          exact congrArg (ProbOracleComp.query _ >>= ·) (funext fun r => by cases r <;> rfl))
    | tickVerify =>
      cases hpv : sH.pendingVerify
      · exact hp (x := (AttestNetR.ack, sH))
          (by simp [HybridFunctionality.toMachine, attestHybrid, StateT.run, hpv])
      · rename_i req
        exact hq (rq := .verify req)
          (f := fun ok =>
            (AttestNetR.ack, { sH with pendingVerify := none, verifyOut := some ok }))
          (by simp [HybridFunctionality.toMachine, attestHybrid, StateT.run, hpv,
            map_eq_bind_pure_comp])

/-- `attestSim S H κ C` makes at most `2` external queries to `fplatQuote` per activation. -/
theorem attestSim_isExtQueryBounded_two (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (C : Finset (Fin 2)) :
    (attestSim S H κ C).IsExtQueryBounded 2 := by
  intro q _
  rcases q with _ | nq
  · exact (ProbOracleComp.isCostBounded_query_bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by decide)
  · cases nq
    · refine ProbOracleComp.isCostBounded_query_bind fun r => ?_
      rcases r with _ | ((_ | _) | _ | _ | _ | _) <;>
        first | exact OracleComp.IsCostBounded.pure _ 1
              | exact ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0
    · exact OracleComp.IsCostBounded.pure _ 2
    · exact (ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0).mono (by decide)
    · refine ProbOracleComp.isCostBounded_query_bind fun r => ?_
      rcases r with _ | (_ | _ | (_ | _) | _ | _) <;>
        first | exact OracleComp.IsCostBounded.pure _ 1
              | exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
                  ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0
    · refine ProbOracleComp.isCostBounded_query_bind fun r => ?_
      rcases r with _ | (_ | _ | _ | (_ | _) | _) <;>
        first | exact OracleComp.IsCostBounded.pure _ 1
              | exact ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0

/-- Composing `attestSim S H` with a `qA`-external-query adversary yields budget `2 * qA`. -/
theorem isExtQueryBounded_compSim_attestSim (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AttestInput AttestOutput AttestNetQ AttestNetR AdvQ AdvR)
    (κ qA : ℕ) (C : Finset (Fin 2)) (hA : (A κ C).IsExtQueryBounded qA) :
    ((compSim (attestSim S H) A) κ C).IsExtQueryBounded (2 * qA) := by
  simpa only [compSim, Nat.mul_comm] using hA.comp (attestSim_isExtQueryBounded_two S H κ C)

/-- Call budget for `attestSim S H κ C` given `qKG` on `S.keyGen κ` and `qSign` on `S.sign`. -/
theorem attestSim_isBounded_of_bounded (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {κ qKG qSign : ℕ} (C : Finset (Fin 2))
    (hKG : (S.keyGen κ).IsQueryBounded qKG)
    (hSign : ∀ sk msg, (S.sign sk msg).IsQueryBounded qSign) :
    (attestSim S H κ C).IsBounded (max (qKG + κ) (qSign + 2)) := by
  have hbits : (BitString.sampleList κ).IsQueryBounded κ := by
    simpa only [Nat.mul_one] using BitString.isCostBounded_sampleList (fun _ => 1) κ
  refine ⟨(hKG.bind fun _ => hbits.bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (le_max_left _ _), fun q keys => ?_⟩
  have h2 : 2 ≤ max (qKG + κ) (qSign + 2) := le_trans (by omega) (le_max_right _ _)
  rcases q with _ | nq
  · exact (OracleComp.IsCostBounded.query _).bind_pure.mono (le_trans (by decide) h2)
  · cases nq
    · refine (OracleComp.IsCostBounded.liftBind (Sum.inr _) _ 1 fun r => ?_).mono h2
      rcases r with _ | ((_ | _) | _ | _ | _ | _) <;>
        first | exact OracleComp.IsCostBounded.pure _ 1
              | exact .liftBind (Sum.inr _) _ _ fun _ => OracleComp.IsCostBounded.pure _ 0
    · exact OracleComp.IsCostBounded.pure _ _
    · exact (OracleComp.IsCostBounded.query _).bind_pure.mono (le_trans (by decide) h2)
    · refine (OracleComp.IsCostBounded.liftBind (Sum.inr _) _ (qSign + 1) fun r => ?_).mono
        (le_max_right _ _)
      rcases r with _ | (_ | _ | (_ | _) | _ | _) <;>
        first | exact OracleComp.IsCostBounded.pure _ (qSign + 1)
              | exact (Machine.isQueryBounded_sample (hSign keys.sk _)).bind fun _ =>
                  .liftBind (Sum.inr _) _ _ fun _ => OracleComp.IsCostBounded.pure _ 0
    · refine (OracleComp.IsCostBounded.liftBind (Sum.inr _) _ 1 fun r => ?_).mono h2
      rcases r with _ | (_ | _ | _ | (_ | _) | _) <;>
        first | exact OracleComp.IsCostBounded.pure _ 1
              | exact .liftBind (Sum.inr _) _ _ fun _ => OracleComp.IsCostBounded.pure _ 0

/-- `1:1` external-query preservation for `attestCutForger`. -/
theorem isQueryBounded_attestCutForger (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (C : Finset (Fin 2))
    (Z : Environment 2 AttestInput AttestOutput (RoutedNetQ 2 AttestInput AttestNetQ)
      (RoutedNetR AttestOutput AttestNetR))
    (draw : Computational.Sampler) (cut cap : EnvParam → ℕ) (κ q : ℕ) (pub : List Bool)
    (hZ : ∀ z ∈ (draw κ).eval.support, (Z κ z).IsQueryBounded q) :
    (attestCutForger S H C Z draw cut cap κ pub).IsQueryBounded q := by
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr <|
    ProbOracleComp.isQueryBounded_sample_bind_on_support fun z hz => ?_
  simpa only [Nat.one_mul] using
    isQueryBounded_wordRunFrom (fun κ C => routeCorrupt C (attestForgeFamily S H κ C))
      WordInterface.unitBits attestPartyPort attestRealNetPort (fun _ _ => attestForgeCodec)
      Z (fun e => ⟨e.secParam, cut e, C⟩) (fun e => ⟨e.secParam, cap e, e.aux⟩) ⟨κ, 0, z⟩
      (isBounded_routeCorrupt C (attestForgeFamily_isBounded_one S H κ C)).isExtQueryBounded
      (hZ z hz) _

/-- `1:1` external-query preservation for `quoteSigForger`. -/
theorem isQueryBounded_quoteSigForger (H : List Bool → List Bool → List Bool)
    (bound : ℕ → ℕ → ℕ) (adversary : QuoteForger) (n q : ℕ) (pk : List Bool)
    (hadv : ∀ hk : List Bool, hk.length = n →
      (adversary n (encAttestPubKey (pk, hk))).IsQueryBounded q) :
    (quoteSigForger H bound adversary n pk).IsQueryBounded q := by
  refine ProbOracleComp.isQueryBounded_sample_bind_on_support fun hk hhk => ?_
  have hlen : hk.length = n := by
    rw [BitString.eval_sampleList] at hhk
    exact BitString.length_of_mem_support_uniformList hhk
  have hhand : ∀ (req : Unit × List Bool) (u : Unit),
      ProbOracleComp.IsQueryBounded ((quoteSigHandler H hk bound n req).run u) 1 := fun _ _ =>
    ProbOracleComp.isCostBounded_query_map_bind fun _ => OracleComp.IsCostBounded.pure _ 0
  exact (ProbOracleComp.IsCostBounded.run_interpret hhand (hadv hk hlen) ()).bind_pure

/-- `fixedQuoteCollisionForger` makes at most `1` quote-oracle query. -/
theorem fixedQuoteCollisionForger_isQueryBounded_one (bound : ℕ → ℕ)
    (stmt₀ stmt₁ : QuoteClaim) (n : ℕ) (pub : List Bool) :
    (fixedQuoteCollisionForger bound stmt₀ stmt₁ n pub).IsQueryBounded 1 :=
  ProbOracleComp.isCostBounded_query_map_bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- `attestHonestEnv` satisfies `ucWithinCalls κ 15`. -/
theorem attestHonestEnv_withinCalls (C : Finset (Fin 2))
    (eid prog inp out payload₁ payload₂ : List Bool) (κ : ℕ) (z : List Bool) :
    ucWithinCalls κ 15 ⟨C, attestHonestEnv eid prog inp out payload₁ payload₂, z⟩ := by
  dsimp only [ucWithinCalls, attestHonestEnv, queryParty, queryAdv]
  refine .liftBind (Sum.inr _) _ _ fun _ => .liftBind (Sum.inr _) _ _ fun _ =>
    .liftBind (Sum.inr _) _ _ fun rParams => ?_
  rcases rParams with _ | (_ | _ | _ | _ | _ | ⟨_, _⟩)
  all_goals try exact OracleComp.IsCostBounded.pure _ 12
  refine .liftBind (Sum.inr _) _ _ fun _ => .liftBind (Sum.inr _) _ _ fun _ =>
    .liftBind (Sum.inr _) _ _ fun _ => .liftBind (Sum.inr _) _ _ fun rQuote => ?_
  rcases rQuote with _ | (_ | _ | _ | _ | _ | _)
  all_goals try exact OracleComp.IsCostBounded.pure _ 8
  refine .liftBind (Sum.inr _) _ _ fun _ => .liftBind (Sum.inr _) _ _ fun _ =>
    .liftBind (Sum.inr _) _ _ fun _ => .liftBind (Sum.inr _) _ _ fun rSeal1 => ?_
  rcases rSeal1 with _ | (_ | _ | (_ | _) | _ | _ | _)
  all_goals try exact OracleComp.IsCostBounded.pure _ 4
  refine .liftBind (Sum.inr _) _ _ fun _ => .liftBind (Sum.inr _) _ _ fun rSeal2 => ?_
  rcases rSeal2 with _ | (_ | _ | (_ | _) | _ | _ | _)
  all_goals try exact OracleComp.IsCostBounded.pure _ 2
  exact .liftBind (Sum.inr _) _ _ fun _ => (OracleComp.IsCostBounded.query _).bind_pure

/-- `rollbackEnv` satisfies `ucWithinCalls κ 4`. -/
theorem rollbackEnv_withinCalls {AdvQ AdvR : Type} (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
    ucWithinCalls κ 4 ⟨C, rollbackEnv (AdvQ := AdvQ) (AdvR := AdvR), z⟩ := by
  dsimp only [ucWithinCalls, rollbackEnv, queryParty]
  refine .liftBind (Sum.inr _) _ _ fun _ => .liftBind (Sum.inr _) _ _ fun r0 => ?_
  rcases r0 with _ | (_ | _ | (_ | _) | _ | _ | _)
  all_goals try exact OracleComp.IsCostBounded.pure _ 2
  exact .liftBind (Sum.inr _) _ _ fun _ => (OracleComp.IsCostBounded.query _).bind_pure

/-- `rollbackAdversary` makes at most `4` storage-oracle queries. -/
theorem rollbackAdversary_isQueryBounded_four (n : ℕ) (aux : List Bool) :
    (rollbackAdversary n aux).IsQueryBounded 4 :=
  ProbOracleComp.isCostBounded_query_map_bind (n := 3) fun _ =>
    ProbOracleComp.isCostBounded_query_map_bind (n := 2) fun _ =>
      ProbOracleComp.isCostBounded_query_map_bind (n := 1) fun _ =>
        ProbOracleComp.isCostBounded_query_map_bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-! ### Concrete reduction and `IndistinguishableWithin` / `SuccWithin` bounds -/

/-- UC advantage bound for `piPlatQuote S H` in terms of `EUF-CMA` and CRHF collision games
(for any corruption set `C`; when `0 ∈ C` the advantage is `0`, so `hfit` and `hbound` are only
required when `0 ∉ C`). -/
theorem advantage_piPlatQuote_le_eufCma_add_collision (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AttestInput AttestOutput AttestNetQ AttestNetR AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 AttestInput AttestOutput AdvQ AdvR)
    (draw : Computational.Sampler) (cap : EnvParam → ℕ) {bound : ℕ → ℕ → ℕ}
    (hfit : (0 : Fin 2) ∉ C → ∀ (e : EnvParam) (State : Type)
      (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
      (sO : State) (s0 : (corruptRouter C (piPlatQuote S H e.secParam C)).State),
      s0 ∈ (corruptRouter C (piPlatQuote S H e.secParam C)).init.eval.support →
      RepliesFitOn (corruptRouter C (piPlatQuote S H e.secParam C)) WordInterface.empty
        (WordInterface.exec attestPartyPort attestRealNetPort) e.replyBound (cap e) oracle
        (absorbAdversary C A Z e.secParam e.aux) s0 sO)
    (κ : ℕ)
    (hbound : (0 : Fin 2) ∉ C → ∀ keys ∈ (ProbComp.eval (S.keyGen κ)).support,
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support →
        sig.length ≤ bound κ msg.length) :
    let forger := attestCutForger S H C (absorbAdversary C A Z) draw cap cap
    Game.advantage (Computational.sampled (exec (piPlatQuote S H) A C Z) draw κ)
        (Computational.sampled
          (exec fplatQuote.toProtocol (compSim (attestSim S H) A) C Z) draw κ) ≤
      Game.succProbability (ProbComp.eval (S.eufCmaGame (quoteSigForger H bound forger) κ)) +
        Game.succProbability (ProbComp.eval (collisionGame H (fun _ _ => true)
          (quoteCollisionFinder S H forger) κ)) := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · dsimp only [Computational.sampled]
    rw [congrArg ((draw κ).eval.bind ·) (funext fun z =>
      eval_exec_piPlatQuote_of_mem S H A h0 Z κ z), Game.advantage_self]
    exact zero_le
  · exact (advantage_piPlatQuote_le_quoteForge S H A h0 Z draw cap (hfit h0) κ).trans
      (succProbability_quoteForgeGame_le S H _ κ (hbound h0))

/-- Unconditional `Game.IndistinguishableWithin` bound (`0` error) when `0 ∈ C`. -/
theorem piPlatQuote_corrupt_indistinguishableWithin (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AttestInput AttestOutput AttestNetQ AttestNetR AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) {Resource : Type*}
    (Within : ℕ → Resource → Environment 2 AttestInput AttestOutput AdvQ AdvR ×
      Computational.Sampler → Prop) :
    Game.IndistinguishableWithin
      (fun t κ => Computational.sampled (exec (piPlatQuote S H) A C t.1) t.2 κ)
      (fun t κ => Computational.sampled
        (exec fplatQuote.toProtocol (compSim (attestSim S H) A) C t.1) t.2 κ)
      Within (fun _ _ => 0) := fun κ _ t _ => by
  dsimp only [Computational.sampled]
  rw [congrArg ((t.2 κ).eval.bind ·) (funext fun z =>
    eval_exec_piPlatQuote_of_mem S H A h0 t.1 κ z), Game.advantage_self]

/-- **Conditional transfer step, assuming caller-supplied reduction admissibility (`#5285`).** The
hypotheses `htransferSig` and `htransferCR` assume that the explicit reductions built from each
admissible tester (`quoteSigForger` and `quoteCollisionFinder` of its `attestCutForger`) satisfy the
caller's `WithinSig` and `WithinCR`; no resource bound on those reductions is proved here. Under
these hypotheses, `EUF-CMA` and collision bounds `εSig` and `εCR` bound the advantage between
`piPlatQuote S H` and `fplatQuote` by `εSig + εCR`, and by `0` when `0 ∈ C`. -/
theorem piPlatQuote_indistinguishableWithin_of_transfer (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AttestInput AttestOutput AttestNetQ AttestNetR AdvQ AdvR)
    (C : Finset (Fin 2)) (cap : EnvParam → ℕ) {bound : ℕ → ℕ → ℕ} {Resource ResSig ResCR : Type*}
    (Within : ℕ → Resource → Environment 2 AttestInput AttestOutput AdvQ AdvR ×
      Computational.Sampler → Prop)
    (WithinSig : ℕ → ResSig → Forger → Prop) (WithinCR : ℕ → ResCR → CollisionFinder → Prop)
    (mapSig : ℕ → Resource → ResSig) (mapCR : ℕ → Resource → ResCR)
    (εSig : ℕ → ResSig → ℝ≥0) (εCR : ℕ → ResCR → ℝ≥0)
    (hSig : Game.SuccWithin (fun F κ => (S.eufCmaGame F κ).eval) WithinSig εSig)
    (hCR : Game.SuccWithin (fun B κ => (collisionGame H (fun _ _ => true) B κ).eval)
      WithinCR εCR)
    (hbound : ∀ κ keys, keys ∈ (ProbComp.eval (S.keyGen κ)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support →
        sig.length ≤ bound κ msg.length)
    (hfit : ∀ κ r tester, (0 : Fin 2) ∉ C → Within κ r tester →
      ∀ (e : EnvParam) (State : Type)
        (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
        (sO : State) (s0 : (corruptRouter C (piPlatQuote S H e.secParam C)).State),
        s0 ∈ (corruptRouter C (piPlatQuote S H e.secParam C)).init.eval.support →
        RepliesFitOn (corruptRouter C (piPlatQuote S H e.secParam C)) WordInterface.empty
          (WordInterface.exec attestPartyPort attestRealNetPort) e.replyBound (cap e) oracle
          (absorbAdversary C A tester.1 e.secParam e.aux) s0 sO)
    (htransferSig : ∀ κ r tester, (0 : Fin 2) ∉ C → Within κ r tester →
      WithinSig κ (mapSig κ r)
        (quoteSigForger H bound (attestCutForger S H C (absorbAdversary C A tester.1)
          tester.2 cap cap)))
    (htransferCR : ∀ κ r tester, (0 : Fin 2) ∉ C → Within κ r tester →
      WithinCR κ (mapCR κ r)
        (quoteCollisionFinder S H (attestCutForger S H C (absorbAdversary C A tester.1)
          tester.2 cap cap))) :
    Game.IndistinguishableWithin
      (fun t κ => Computational.sampled (exec (piPlatQuote S H) A C t.1) t.2 κ)
      (fun t κ => Computational.sampled
        (exec fplatQuote.toProtocol (compSim (attestSim S H) A) C t.1) t.2 κ)
      Within
      (fun κ r => if (0 : Fin 2) ∈ C then 0 else εSig κ (mapSig κ r) + εCR κ (mapCR κ r)) := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · simpa only [h0, ↓reduceIte] using
      piPlatQuote_corrupt_indistinguishableWithin S H A h0 Within
  · intro κ r tester ht
    simp only [h0, ↓reduceIte]
    exact (advantage_piPlatQuote_le_eufCma_add_collision S H A C tester.1 tester.2 cap
      (fun h => hfit κ r tester h ht) κ (fun _ => hbound κ)).trans
      (add_le_add (hSig κ _ _ (htransferSig κ r tester h0 ht))
        (hCR κ _ _ (htransferCR κ r tester h0 ht)))

/-- **Conditional transfer step, assuming caller-supplied reduction admissibility (`#5285`).** The
hypotheses `htransferSig` and `htransferCR` assume that, for each admissible `F`,
`quoteSigForger H bound F` and `quoteCollisionFinder S H F` satisfy the caller's `WithinSig` and
`WithinCR`; no resource bound on those reductions is proved here. Under these hypotheses, `EUF-CMA`
and collision bounds `εSig` and `εCR` bound the success probability in `quoteForgeGame` by
`εSig + εCR`. -/
theorem quoteForge_succWithin_of_eufCma_collision_of_transfer (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {bound : ℕ → ℕ → ℕ} {Resource ResSig ResCR : Type*}
    (Within : ℕ → Resource → QuoteForger → Prop)
    (WithinSig : ℕ → ResSig → Forger → Prop) (WithinCR : ℕ → ResCR → CollisionFinder → Prop)
    (mapSig : ℕ → Resource → ResSig) (mapCR : ℕ → Resource → ResCR)
    (εSig : ℕ → ResSig → ℝ≥0) (εCR : ℕ → ResCR → ℝ≥0)
    (hSig : Game.SuccWithin (fun F κ => (S.eufCmaGame F κ).eval) WithinSig εSig)
    (hCR : Game.SuccWithin (fun B κ => (collisionGame H (fun _ _ => true) B κ).eval)
      WithinCR εCR)
    (hbound : ∀ κ keys, keys ∈ (ProbComp.eval (S.keyGen κ)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support →
        sig.length ≤ bound κ msg.length)
    (htransferSig : ∀ κ r F, Within κ r F → WithinSig κ (mapSig κ r) (quoteSigForger H bound F))
    (htransferCR : ∀ κ r F, Within κ r F → WithinCR κ (mapCR κ r) (quoteCollisionFinder S H F)) :
    Game.SuccWithin (fun F κ => (quoteForgeGame S H F κ).eval) Within
      (fun κ r => εSig κ (mapSig κ r) + εCR κ (mapCR κ r)) := fun κ r F hF =>
  (succProbability_quoteForgeGame_le S H F κ (hbound κ)).trans
    (add_le_add (hSig κ _ _ (htransferSig κ r F hF)) (hCR κ _ _ (htransferCR κ r F hF)))

/-- Unconditional `Game.SuccWithin` bound (`0` error) for `rollbackGame true`. -/
theorem rollbackGame_fplatQuote_succWithin_zero {Resource : Type*}
    (Within : ℕ → Resource → RollbackAdversary → Prop) :
    Game.SuccWithin (fun A n => (rollbackGame true A n).eval) Within (fun _ _ => 0) :=
  fun n _ A _ => by simp [eval_rollbackGame_fplatQuote, Game.succProbability]

/-! ### Sharp concrete separations: tight budgets, unverified quotes, collisions, and rollback -/

/-- `attestHybrid.toMachine κ C` is not `0`-external-query bounded (budget `1` is tight). -/
theorem not_isExtQueryBounded_zero_attestHybrid (κ : ℕ) (C : Finset (Fin 2)) :
    ¬ (attestHybrid.toMachine κ C).IsExtQueryBounded 0 := fun h =>
  ProbOracleComp.not_isQueryBounded_zero_of_query_bind (h (.inl (0, .keyGen)) {})

/-- `attestSim S H κ C` is not `1`-external-query bounded (budget `2` is tight). -/
theorem not_isExtQueryBounded_one_attestSim (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (C : Finset (Fin 2)) :
    ¬ (attestSim S H κ C).IsExtQueryBounded 1 := fun h => by
  have h2 := (OracleComp.IsCostBounded.liftBind_iff.mp
    (h (.inr .tickKeyGen) { pk := [], hk := [], sk := [] })).2 (.inr (.keyGenPending true))
  simp only [queryNet] at h2
  have h0 := (OracleComp.IsCostBounded.liftBind_iff.mp h2).1
  simp at h0

/-- `attestForgeMachine S H pk hk` is not `0`-external-query bounded (budget `1` is tight). -/
theorem not_isExtQueryBounded_zero_attestForgeMachine (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (pk hk : List Bool) :
    ¬ (attestForgeMachine S H pk hk).IsExtQueryBounded 0 := fun h =>
  ProbOracleComp.not_isQueryBounded_zero_of_query_bind
    (h (.sign { eid := [], prog := [], inp := [], out := [] }) { reg := true })

/-- `attestForgeFamily S H κ C` is not `0`-external-query bounded (budget `1` is tight). -/
theorem not_isExtQueryBounded_zero_attestForgeFamily (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (C : Finset (Fin 2)) :
    ¬ (attestForgeFamily S H κ C).IsExtQueryBounded 0 := fun h =>
  ProbOracleComp.not_isQueryBounded_zero_of_query_bind (h (.inr .tickAttest)
    ({ pendingAttest := some { eid := [], prog := [], inp := [], out := [] } },
      (([], []), { reg := true })))

/-- `fixedQuoteCollisionForger` is not `0`-query bounded (budget `1` is tight). -/
theorem not_isQueryBounded_zero_fixedQuoteCollisionForger (bound : ℕ → ℕ)
    (stmt₀ stmt₁ : QuoteClaim) (n : ℕ) (pub : List Bool) :
    ¬ (fixedQuoteCollisionForger bound stmt₀ stmt₁ n pub).IsQueryBounded 0 :=
  ProbOracleComp.not_isQueryBounded_zero_of_query_bind

/-- Broken `WordSignatureScheme` whose verifier unconditionally returns `true` for every input. -/
@[expose] def acceptAllSig : WordSignatureScheme where
  keyGen _ := pure ([], [])
  sign _ _ := pure []
  verify _ _ _ := true
  keyGen_ppt := by realize_ppt
  sign_ppt := by realize_ppt
  verify_polyTime := by realize_ppt
  verify_sign _ _ _ _ _ _ _ := rfl

/-- Explicit `6`-query UC environment probing unquoted `(claim, quote)` acceptance after honest
parameter provisioning (`keyGen → tickKeyGen → pollParams → verify → tickVerify → pollVerify`). -/
@[expose] def forgeQuoteEnv (claim : QuoteClaim) (quote : List Bool) :
    Environment 2 AttestInput AttestOutput (RoutedNetQ 2 AttestInput AttestNetQ)
      (RoutedNetR AttestOutput AttestNetR) := fun _ _ => do
  let _ ← queryParty (0 : Fin 2) .keyGen
  let _ ← queryAdv (.inr .tickKeyGen)
  let rParams ← queryParty (0 : Fin 2) .pollParams
  match rParams with
  | some (.params pk hk) =>
    let _ ← queryParty (1 : Fin 2) (.verify pk hk claim quote)
    let _ ← queryAdv (.inr .tickVerify)
    let rVer ← queryParty (1 : Fin 2) .pollVerify
    return rVer == some (.verified true)
  | _ => return false

/-- `forgeQuoteEnv` satisfies `ucWithinCalls κ 6` (at most `6` total calls / UC queries). -/
theorem forgeQuoteEnv_withinCalls (C : Finset (Fin 2)) (claim : QuoteClaim) (quote : List Bool)
    (κ : ℕ) (z : List Bool) :
    ucWithinCalls κ 6 ⟨C, forgeQuoteEnv claim quote, z⟩ := by
  dsimp only [ucWithinCalls, forgeQuoteEnv, queryParty, queryAdv]
  refine .liftBind (Sum.inr _) _ _ fun _ => .liftBind (Sum.inr _) _ _ fun _ =>
    .liftBind (Sum.inr _) _ _ fun rParams => ?_
  rcases rParams with _ | (_ | _ | _ | _ | _ | ⟨_, _⟩)
  all_goals try exact OracleComp.IsCostBounded.pure _ 3
  exact .liftBind (Sum.inr _) _ _ fun _ => .liftBind (Sum.inr _) _ _ fun _ =>
    (OracleComp.IsCostBounded.query _).bind_pure

/-- Even a `0`-query forger wins `quoteForgeGame acceptAllSig H` with exact probability `1`. -/
theorem succProbability_quoteForgeGame_acceptAllSig_eq_one
    (H : List Bool → List Bool → List Bool) (claim : QuoteClaim) (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (quoteForgeGame acceptAllSig H (fun _ _ => pure (claim, [])) n)) = 1 := by
  have heval : ProbComp.eval
      (quoteForgeGame acceptAllSig H (fun _ _ => pure (claim, [])) n) = PMF.pure true := by
    simp only [quoteForgeGame, attestKeyGen, runAttestQuoteOracle, acceptAllSig, attestVerify,
      ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      OracleComp.interpret_pure, StateT.run_pure, PMF.pure_bind, List.any_nil, Bool.not_false,
      Bool.and_self, PMF.bind_const]
  simp [heval, Game.succProbability]

/-- Against `piPlatQuote acceptAllSig H` with honest parties (`0 ∉ C`, `1 ∉ C`), `forgeQuoteEnv`
succeeds with exact probability `1`. -/
theorem succProbability_piPlatQuote_acceptAllSig_eq_one
    (H : List Bool → List Bool → List Bool) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (claim : QuoteClaim) (quote : List Bool) (κ : ℕ) (z : List Bool) :
    Game.succProbability
      ((ucDummyGame (piPlatQuote acceptAllSig H)) ⟨C, forgeQuoteEnv claim quote, z⟩ κ) = 1 := by
  have heval : (exec (piPlatQuote acceptAllSig H) (dummyAdversary 2 _ _) C
      (forgeQuoteEnv claim quote) κ z).eval = PMF.pure true := by
    rw [piPlatQuote, HybridFunctionality.exec_close, absorbAdversary_dummy,
      Machine.eval_run_eq_bind_closeEval]
    simp only [attestResource, attestKeyGen, acceptAllSig, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind]
    refine (PMF.bind_congr_on_support _ _ _ fun hk _ => ?_).trans (PMF.bind_const _ _)
    rw [Machine.closeEval_runFrom]
    let step := fun q (t : (attestResource acceptAllSig H κ C).State) =>
      Machine.closeEval (((attestResource acceptAllSig H κ C).handle q).run t)
    change (ProbOracleComp.runWith step
      ((routeCorrupt C (attestHybrid.toMachine κ C)).link (forgeQuoteEnv claim quote κ z))
      ({ pk := [], hk := hk, sk := [] }, false)).map Prod.fst = PMF.pure true
    uc_norm [Machine.link, forgeQuoteEnv, routeCorrupt, routeNet, HybridFunctionality.toMachine,
      attestHybrid, queryParty, queryAdv, StateT.run, StateT.lift, AttestSlots.onInput_zero,
      AttestSlots.onInput_one, AttestSlots.onHost, AttestSlots.onVerifier, acceptAllSig,
      attestVerify, h0, h1, ↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.not_true,
      Option.isNone, Option.map_some, Bool.and_true, Bool.true_and, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, step, attestResource,
      Machine.closeEval_pure, PMF.pure_bind, PMF.pure_map]
  rw [ucDummyGame, ucGame, heval]
  simp [Game.succProbability]

private def unquotedInv (s : AttestState) : Prop :=
  s.platformCorrupt = false ∧ s.pendingAttest = none ∧ s.quoteLog = [] ∧
    (∀ req, s.pendingVerify = some req → s.params = some (req.pk, req.hk)) ∧
    s.verifyOut ≠ some true

private theorem fplatQuote_backdoor_preserves (q : AttestBackQ) (s : AttestState)
    (h : unquotedInv s) : unquotedInv (fplatQuoteOnBackdoor q s).2 := by
  have ⟨hc, hpa, hql, hpv, hvo⟩ := h
  cases q with
  | pollKeyGen | listEnclaves | pollAttest | pollVerify => exact h
  | deliverQuote _ => simpa only [fplatQuoteOnBackdoor, hpa] using h
  | deliverKeyGen pk' hk' =>
    dsimp only [fplatQuoteOnBackdoor]
    split_ifs with hacc
    · exact ⟨hc, hpa, hql, fun req hr => by simp_all, hvo⟩
    · exact h
  | deliverVerify ok =>
    cases hcur : s.pendingVerify with
    | none => simpa only [fplatQuoteOnBackdoor, hcur] using h
    | some req =>
      simp [unquotedInv, fplatQuoteOnBackdoor, hcur, hc, hpa, hql,
        AttestState.verdict_of_unquoted (hpv req hcur) hc (by simp [hql]) ok]

/-- Against `fplatQuote` with any (even unbounded) simulator `S` and any corruption set `C`,
`forgeQuoteEnv` succeeds with probability `0`. -/
theorem succProbability_fplatQuote_forgeQuoteEnv_eq_zero
    (S : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR
      (RoutedNetQ 2 AttestInput AttestNetQ) (RoutedNetR AttestOutput AttestNetR))
    (C : Finset (Fin 2)) (claim : QuoteClaim) (quote : List Bool) (κ : ℕ) (z : List Bool) :
    Game.succProbability
      ((ucGame fplatQuote.toProtocol S) ⟨C, forgeQuoteEnv claim quote, z⟩ κ) = 0 := by
  refine Game.succProbability_eq_zero_of_support fun b hb => ?_
  obtain ⟨st₀, st', hst₀, -, hrun⟩ :=
    mem_support_execMachine_run_ideal_of_init_pure (F := fplatQuote) rfl hb
  supp_cases hrun [forgeQuoteEnv, Machine.closeEval_runFrom_bind] with
    ⟨⟨_, st₁⟩, hkg, ⟨_, st₂⟩, htk, ⟨rP, st₃⟩, hpp, htail⟩
  rcases rP with _ | (_ | _ | _ | _ | _ | ⟨pk, hk⟩)
  all_goals try exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp
    (by simpa only [Machine.runFrom_pure] using htail))).1
  by_cases h0 : (0 : Fin 2) ∈ C
  · exact absurd (mem_support_execMachine_queryParty_of_mem h0 hpp).1 (by simp)
  supp_cases htail [Machine.closeEval_runFrom_bind, Machine.runFrom_pure,
    Machine.closeEval_pure] with ⟨⟨_, st₄⟩, hvr, ⟨_, st₅⟩, htv, ⟨rV, _⟩, hpv, rfl, -⟩
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp [(mem_support_execMachine_queryParty_of_mem h1 hpv).1]
  obtain ⟨-, -, hst₁⟩ := mem_support_execMachine_ideal_queryParty_of_pure h0 rfl hkg
  obtain ⟨hrP, -, hst₃⟩ := mem_support_execMachine_ideal_queryParty_of_pure h0 rfl hpp
  obtain ⟨-, -, hst₄⟩ := mem_support_execMachine_ideal_queryParty_of_pure h1 rfl hvr
  obtain ⟨hrV, -, -⟩ := mem_support_execMachine_ideal_queryParty_of_pure h1 rfl hpv
  have hadv {q r} {st st' : (execMachine fplatQuote.toProtocol S κ C).State}
      (hinv : unquotedInv st.2) (hmem : (r, st') ∈ (Machine.closeEval
        ((execMachine fplatQuote.toProtocol S κ C).runFrom (queryAdv q) st)).support) :
      unquotedInv st'.2 :=
    execMachine_ideal_invariant_of_mem_support_runFrom fplatQuote S κ C
      (Sum.elim (fun _ => False) (fun _ => True)) unquotedInv (fun _ _ _ h => h.elim)
      (fun i _ _ hi => by fin_cases i <;> contradiction)
      (fun bq s hs r hr => by
        have hr' : r = fplatQuoteOnBackdoor bq s := (PMF.mem_support_pure_iff _ _).mp
          (ProbComp.eval_pure (fplatQuoteOnBackdoor bq s) ▸ hr)
        exact hr' ▸ fplatQuote_backdoor_preserves bq s hs)
      (queryAdv q) (ProbOracleComp.QueriesSatisfy.query trivial) hinv hmem
  obtain ⟨hc, hpa, hql, hpv₂, hvo₂⟩ := hadv
    (by simp [unquotedInv, hst₁, hst₀, AttestSlots.onInput_zero, AttestSlots.onHost, h0]) htk
  have hpar : st₂.2.params = some (pk, hk) := by
    cases hpr : st₂.2.params <;> simp_all [AttestSlots.onInput_zero, AttestSlots.onHost]
  obtain ⟨-, -, -, -, hvo₅⟩ := hadv (st := st₄) (by
    simp only [unquotedInv, hst₄, hst₃, AttestSlots.onInput_zero, AttestSlots.onHost,
      AttestSlots.onInput_one, AttestSlots.onVerifier]
    split_ifs <;> simp_all) htv
  simp [hrV, AttestSlots.onInput_one, AttestSlots.onVerifier, hvo₅]

/-- Broken-verifier separation (`advantage = 1`) for `piPlatQuote acceptAllSig H`. -/
theorem advantage_piPlatQuote_acceptAllSig_eq_one
    (H : List Bool → List Bool → List Bool) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (S : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR
      (RoutedNetQ 2 AttestInput AttestNetQ) (RoutedNetR AttestOutput AttestNetR))
    (claim : QuoteClaim) (quote : List Bool) (κ : ℕ) (z : List Bool) :
    UC.advantage (piPlatQuote acceptAllSig H) fplatQuote.toProtocol
      (dummyAdversary 2 _ _) S C (forgeQuoteEnv claim quote) κ z = 1 := by
  rw [UC.advantage]
  change Game.advantage
    ((ucDummyGame (piPlatQuote acceptAllSig H)) ⟨C, forgeQuoteEnv claim quote, z⟩ κ)
    ((ucGame fplatQuote.toProtocol S) ⟨C, forgeQuoteEnv claim quote, z⟩ κ) = 1
  rw [Game.succProbability_eq_one_iff.mp
      (succProbability_piPlatQuote_acceptAllSig_eq_one H h0 h1 claim quote κ z),
    Game.succProbability_eq_zero_iff.mp
      (succProbability_fplatQuote_forgeQuoteEnv_eq_zero S C claim quote κ z)]
  exact Game.advantage_pure_of_ne (by decide : true ≠ false)

/-- Refutes `Game.IndistinguishableWithin` for `piPlatQuote acceptAllSig H` at `q ≥ 6`, `ε < 1`. -/
theorem not_indistinguishableWithin_piPlatQuote_acceptAllSig
    (H : List Bool → List Bool → List Bool)
    (S : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR
      (RoutedNetQ 2 AttestInput AttestNetQ) (RoutedNetR AttestOutput AttestNetR))
    (ε : ℕ → ℕ → ℝ≥0) {κ q : ℕ} (hq : 6 ≤ q) (hε : ε κ q < 1) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (piPlatQuote acceptAllSig H)) (ucGame fplatQuote.toProtocol S)
      ucWithinCalls ε := by
  let claim : QuoteClaim := { eid := [], prog := [], inp := [], out := [] }
  refine Game.IndistinguishableWithin.not_of_lt κ q ⟨∅, forgeQuoteEnv claim [], []⟩
    ((forgeQuoteEnv_withinCalls ∅ claim [] κ []).mono hq) ?_
  rw [show Game.advantage
      (ucDummyGame (piPlatQuote acceptAllSig H) ⟨∅, forgeQuoteEnv claim [], []⟩ κ)
      (ucGame fplatQuote.toProtocol S ⟨∅, forgeQuoteEnv claim [], []⟩ κ) = 1 from
    advantage_piPlatQuote_acceptAllSig_eq_one H (Finset.notMem_empty 0) (Finset.notMem_empty 1)
      S claim [] κ []]
  exact hε

/-- Key-independent `quoteMsg` collision refutes `Game.SuccWithin` at `q ≥ 1`, `ε n q < 1`. -/
theorem not_succWithin_quoteForgeGame_of_collision (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {n q : ℕ}
    {stmt₀ stmt₁ : QuoteClaim} (hne : stmt₀ ≠ stmt₁) (hq : 1 ≤ q)
    (hcoll : ∀ hk : List Bool, hk.length = n → quoteMsg H hk stmt₀ = quoteMsg H hk stmt₁)
    (ε : ℕ → ℕ → ℝ≥0) (hε : ε n q < 1) :
    ¬ Game.SuccWithin (fun F k => (quoteForgeGame S H F k).eval)
      Game.WithinAllQueries ε := by
  obtain ⟨b, -, hb⟩ := S.toSignatureScheme.exists_sign_length_bound
  let f : (Fin n → Bool) → ℕ := fun v => b n (quoteMsg H (List.ofFn v) stmt₀).length
  let M : ℕ := Finset.univ.sup f
  have hbound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ hk : List Bool, hk.length = n →
      ∀ sig ∈ (ProbComp.eval (S.sign keys.2 (quoteMsg H hk stmt₀))).support,
        sig.length ≤ M := fun keys hkeys hk hhk sig hsig => by
    let v : Fin n → Bool := fun i => hk[i.val]'(i.isLt.trans_eq hhk.symm)
    have hof : List.ofFn v = hk :=
      List.ext_getElem (by simp [hhk]) fun i _ _ => by simp [v]
    refine (hb n keys hkeys (quoteMsg H hk stmt₀) sig hsig).trans ?_
    simpa only [f, hof] using Finset.le_sup (f := f) (Finset.mem_univ v)
  refine Game.SuccWithin.not_of_lt n q (fixedQuoteCollisionForger (fun _ => M) stmt₀ stmt₁)
    (fun pub => (fixedQuoteCollisionForger_isQueryBounded_one _ stmt₀ stmt₁ n pub).mono hq) ?_
  simpa only [succProbability_quoteForgeGame_fixedCollisionForger S H (bound := fun _ => M)
    hne hcoll hbound] using hε

/-- Refutes `Game.IndistinguishableWithin` for `fplatQuoteNoCounter` at `q ≥ 4`, `ε < 1`. -/
theorem not_indistinguishableWithin_fplatQuoteNoCounter_fplatQuote {AdvQ AdvR : Type}
    (A S : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR)
    (ε : ℕ → ℕ → ℝ≥0) {κ q : ℕ} (hq : 4 ≤ q) (hε : ε κ q < 1) :
    ¬ Game.IndistinguishableWithin
      (ucGame fplatQuoteNoCounter.toProtocol A) (ucGame fplatQuote.toProtocol S)
      ucWithinCalls ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ q ⟨∅, rollbackEnv, []⟩
    ((rollbackEnv_withinCalls ∅ κ []).mono hq) ?_
  rw [show Game.advantage
      (ucGame fplatQuoteNoCounter.toProtocol A ⟨∅, rollbackEnv, []⟩ κ)
      (ucGame fplatQuote.toProtocol S ⟨∅, rollbackEnv, []⟩ κ) = 1 from
    advantage_fplatQuoteNoCounter_fplatQuote_rollbackEnv A S (Finset.notMem_empty 0) κ []]
  exact hε

/-- Refutation of `Game.SuccWithin` for `rollbackGame false` at `q ≥ 4`, `ε n q < 1`. -/
theorem not_succWithin_rollbackGame_noCounter (ε : ℕ → ℕ → ℝ≥0) {n q : ℕ}
    (hq : 4 ≤ q) (hε : ε n q < 1) :
    ¬ Game.SuccWithin (fun A k => (rollbackGame false A k).eval)
      Game.WithinAllQueries ε := by
  refine Game.SuccWithin.not_of_lt n q rollbackAdversary
    (fun aux => (rollbackAdversary_isQueryBounded_four n aux).mono hq) ?_
  simpa [eval_rollbackGame_noCounter, Game.succProbability] using hε

/-! ### Inline boundary and separation witnesses -/

/-- Broken-verifier separation (`acceptAllSig`, constant hash) against `attestSim`. -/
private example (κ : ℕ) (z : List Bool) :
    let H : List Bool → List Bool → List Bool := fun _ _ => []
    let claim : QuoteClaim := { eid := [false], prog := [], inp := [], out := [] }
    let sim := attestSim acceptAllSig H
    Game.succProbability
      (ProbComp.eval (quoteForgeGame acceptAllSig H (fun _ _ => pure (claim, [])) κ)) = 1 ∧
      UC.advantage (piPlatQuote acceptAllSig H) fplatQuote.toProtocol
        (dummyAdversary 2 _ _) sim ∅ (forgeQuoteEnv claim []) κ z = 1 ∧
      ¬ Game.IndistinguishableWithin (ucDummyGame (piPlatQuote acceptAllSig H))
        (ucGame fplatQuote.toProtocol sim) ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨succProbability_quoteForgeGame_acceptAllSig_eq_one _ _ κ,
   advantage_piPlatQuote_acceptAllSig_eq_one _ (C := ∅) (by decide) (by decide) _ _ [] κ z,
   not_indistinguishableWithin_piPlatQuote_acceptAllSig _ _
     (fun _ _ => 1 / 2) (κ := κ) (q := 6) le_rfl (by norm_num)⟩

private def markerSig : WordSignatureScheme where
  keyGen _ := pure ([], [])
  sign _ _ := pure [true]
  verify _ _ sig := !sig.isEmpty
  keyGen_ppt := by realize_ppt
  sign_ppt := by realize_ppt
  verify_polyTime := by realize_ppt
  verify_sign _ _ _ _ _ sig hsig := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    simp [hsig]

private def emptyQuoteForger : QuoteForger := fun _ _ =>
  pure ({ eid := [], prog := [], inp := [], out := [] }, [])

private theorem attestCutForger_idle (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (C : Finset (Fin 2)) (cut cap : EnvParam → ℕ) :
    attestCutForger S H C (fun _ _ => pure false) (fun _ => pure []) cut cap =
      emptyQuoteForger := by
  funext κ pub
  simp [attestCutForger, wordRunFrom, emptyQuoteForger, WordCodec.decode_enc]

private theorem succWithin_eufCma_markerSig (H : List Bool → List Bool → List Bool)
    (bound : ℕ → ℕ → ℕ) :
    Game.SuccWithin (fun F κ => (markerSig.eufCmaGame F κ).eval)
      (fun _ (_ : Unit) F => F = quoteSigForger H bound emptyQuoteForger) (fun _ _ => 0) := by
  rintro κ - F rfl
  refine (Game.succProbability_eq_zero_of_support fun b hb => ?_).le
  supp_cases hb [WordSignatureScheme.eufCmaGame, quoteSigForger, runQuoteSigHandler,
    emptyQuoteForger, markerSig] with ⟨out, hout, rfl⟩
  have hsig : out.1.2 = [] := by
    simp only [OracleComp.interpret_pure, StateT.run_pure, bind_pure_comp, map_pure,
      OracleComp.interpret_map, ProbOracleComp.interpret_sample, StateT.run_map, ProbComp.eval_map,
      PMF.support_map, Set.mem_image, Prod.exists] at hout
    obtain ⟨_, _, -, rfl⟩ := hout
    rfl
  simp [hsig]

private theorem succWithin_collisionGame_id :
    Game.SuccWithin
      (fun B κ => (collisionGame (fun _ m => m) (fun _ _ => true) B κ).eval)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  intro κ _ B _
  refine (Game.succProbability_eq_zero_of_support fun b hb => ?_).le
  supp_cases hb [collisionGame] with ⟨k, _, ⟨m₁, m₂⟩, _, rfl⟩
  simp [isCollision]

/-- Closed instantiation of both conditional transfers: every hypothesis, including reduction
admissibility, is discharged for a scheme rejecting the empty signature and an injective hash, with
error `0`. The admissible attackers are the forger submitting an empty signature (which wins with
probability `1` against `acceptAllSig`) and the idle environment, whose extracted forger it is. -/
private example :
    let H : List Bool → List Bool → List Bool := fun _ m => m
    let idle : Environment 2 AttestInput AttestOutput (RoutedNetQ 2 AttestInput AttestNetQ)
      (RoutedNetR AttestOutput AttestNetR) × Computational.Sampler :=
      (fun _ _ => pure false, fun _ => pure [])
    Game.SuccWithin (fun F κ => (quoteForgeGame markerSig H F κ).eval)
        (fun _ (_ : Unit) F => F = emptyQuoteForger) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (fun t κ => Computational.sampled
          (exec (piPlatQuote markerSig H) (dummyAdversary 2 _ _) ∅ t.1) t.2 κ)
        (fun t κ => Computational.sampled (exec fplatQuote.toProtocol
          (compSim (attestSim markerSig H) (dummyAdversary 2 _ _)) ∅ t.1) t.2 κ)
        (fun _ (_ : Unit) t => t = idle) (fun _ _ => 0) := by
  intro H idle
  have hbound : ∀ κ keys, keys ∈ (ProbComp.eval (markerSig.keyGen κ)).support →
      ∀ msg sig, sig ∈ (ProbComp.eval (markerSig.sign keys.2 msg)).support → sig.length ≤ 1 := by
    intro _ _ _ _ sig hsig
    simp only [markerSig, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    simp [hsig]
  constructor
  · simpa using quoteForge_succWithin_of_eufCma_collision_of_transfer markerSig H
      (bound := fun _ _ => 1) (fun _ (_ : Unit) F => F = emptyQuoteForger) _ _
      (fun _ r => r) (fun _ r => r) _ _ (succWithin_eufCma_markerSig H _)
      succWithin_collisionGame_id hbound (fun _ _ _ hF => by rw [hF]) (fun _ _ _ _ => trivial)
  · simpa using piPlatQuote_indistinguishableWithin_of_transfer markerSig H
      (dummyAdversary 2 _ _) ∅ (fun _ => 0) (bound := fun _ _ => 1)
      (fun _ (_ : Unit) t => t = idle) _ _ (fun _ r => r) (fun _ r => r) _ _
      (succWithin_eufCma_markerSig H _) succWithin_collisionGame_id hbound
      (fun _ _ _ _ ht _ _ _ _ _ _ => by
        rw [ht, absorbAdversary_dummy]
        exact .pure _ _ _)
      (fun _ _ _ _ ht => by rw [ht, absorbAdversary_dummy, attestCutForger_idle])
      (fun _ _ _ _ _ => trivial)

/-- Key-independent CRHF collision and no-counter rollback refutations. -/
private example :
    let H : List Bool → List Bool → List Bool := fun _ _ => []
    let sim := attestSim acceptAllSig H
    ¬ Game.SuccWithin (fun F k => (quoteForgeGame acceptAllSig H F k).eval)
        Game.WithinAllQueries (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin (ucGame fplatQuoteNoCounter.toProtocol sim)
        (ucGame fplatQuote.toProtocol sim) ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin (fun A k => (rollbackGame false A k).eval)
        Game.WithinAllQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨not_succWithin_quoteForgeGame_of_collision acceptAllSig _ (n := 0) (q := 1)
     (stmt₀ := { eid := [false], prog := [], inp := [], out := [] })
     (stmt₁ := { eid := [true], prog := [], inp := [], out := [] })
     (by decide) le_rfl (fun _ _ => rfl) (fun _ _ => 1 / 2) (by norm_num),
   not_indistinguishableWithin_fplatQuoteNoCounter_fplatQuote _ _
     (fun _ _ => 1 / 2) (κ := 0) (q := 4) le_rfl (by norm_num),
   not_succWithin_rollbackGame_noCounter (fun _ _ => 1 / 2) (n := 0) (q := 4) le_rfl (by norm_num)⟩

/-- Tight lower/upper budget witnesses on `acceptAllSig` and the constant hash. -/
private example (κ : ℕ) (C : Finset (Fin 2)) :
    let H : List Bool → List Bool → List Bool := fun _ _ => []
    ((attestSim acceptAllSig H κ C).IsExtQueryBounded 2 ∧
      ¬ (attestSim acceptAllSig H κ C).IsExtQueryBounded 1) ∧
    ((attestForgeFamily acceptAllSig H κ C).IsBounded 1 ∧
      ¬ (attestForgeFamily acceptAllSig H κ C).IsExtQueryBounded 0) ∧
    ((fixedQuoteCollisionForger (fun _ => 0)
        { eid := [false], prog := [], inp := [], out := [] }
        { eid := [true], prog := [], inp := [], out := [] } κ []).IsQueryBounded 1 ∧
      ¬ (fixedQuoteCollisionForger (fun _ => 0)
        { eid := [false], prog := [], inp := [], out := [] }
        { eid := [true], prog := [], inp := [], out := [] } κ []).IsQueryBounded 0) :=
  ⟨⟨attestSim_isExtQueryBounded_two _ _ κ C, not_isExtQueryBounded_one_attestSim _ _ κ C⟩,
   ⟨attestForgeFamily_isBounded_one _ _ κ C, not_isExtQueryBounded_zero_attestForgeFamily _ _ κ C⟩,
   ⟨fixedQuoteCollisionForger_isQueryBounded_one _ _ _ κ [],
    not_isQueryBounded_zero_fixedQuoteCollisionForger _ _ _ κ []⟩⟩

end Cslib.Crypto.Protocols.UC.Attestation
