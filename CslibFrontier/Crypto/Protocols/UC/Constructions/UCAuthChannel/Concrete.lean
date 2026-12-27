/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Security
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Handlers
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Concrete UC security and boundary separations for `UCAuthChannel`

This module gives call-bounded concrete UC security, modular composition, honest completeness,
and sharp domain and corruption boundary separations for `authChannelProtocol` and
`authChannelSim`, building directly on `eval_exec_authChannel_eq` and `authChannelSim_polyBounded`
from `CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/Security.lean` and
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/Handlers.lean`.

All bounds hold in the statistical, unbounded-local-computation, `2`-party, static-corruption,
pull-only UC port model (#11047) with ideal `fsig` and `fauth`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authHonestDeliverEnv`: explicit `10`-query environment driving an
  honest authenticated transmission through `fauth` and `fsig`.
* `Cslib.Crypto.Protocols.UC.authForgeEnv`: explicit `9`-query environment attempting delivery of an
  unsigned message under adversarial `deliverVerify true`.

## Main results

* `Cslib.Crypto.Protocols.UC.isBounded_authChannelProtocol`: concrete per-activation call budget `2`
  for `authChannelProtocol`.
* `Cslib.Crypto.Protocols.UC.authChannel_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.authChannel_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.authChannel_realizesWithin`,
  `Cslib.Crypto.Protocols.UC.authChannel_compose_indistinguishableWithin`: concrete UC
  indistinguishability (`0` advantage over arbitrary `{Resource : Type*}` and `Within`),
  `RealizesWithin` with simulator overhead `X * 4 + 3`, and modular composition replacing `fsig`
  with any `εSig`-realizing signature protocol.
* `Cslib.Crypto.Protocols.UC.authHonestDeliverEnv_withinCalls`,
  `Cslib.Crypto.Protocols.UC.succProbability_authChannel_honestDeliver_eq_one`,
  `Cslib.Crypto.Protocols.UC.succProbability_authChannel_honestDeliver_invalidKey_eq_zero`,
  `Cslib.Crypto.Protocols.UC.succProbability_fauth_honestDeliver_eq_zero`: real honest
  completeness (`= 1`), concrete `D.key` boundary (`= 0` unconditionally when `D.key κ pk = false`),
  and ideal-side domain-mismatch zero bound (for arbitrary corruption `C`).
* `Cslib.Crypto.Protocols.UC.advantage_authChannel_domainMismatch_eq_one`: sharp unconditional
  separation (`advantage = 1`) against all simulators when `D.msg κ m = true` and
  `dom' κ m = false`.
* `Cslib.Crypto.Protocols.UC.authForgeEnv_withinCalls`,
  `Cslib.Crypto.Protocols.UC.succProbability_authChannel_forge_honestSender_eq_zero`,
  `Cslib.Crypto.Protocols.UC.succProbability_authChannel_forge_corruptSender_eq_one`: sharp
  corruption boundary (`0` when `0 ∉ C` vs `1` when `0 ∈ C`) on the same forging environment.
-/

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open scoped NNReal

section PrivateBudgets

private theorem isQueryBounded_sigScript_done {σ : Type} (i : Fin 2) (a : σ) (n : ℕ) :
    OracleComp.IsQueryBounded (SigScript.program i (SigScript.done a)) n :=
  OracleComp.IsCostBounded.pure a n

private theorem isQueryBounded_sigScript_call {σ : Type} (i : Fin 2) (q : SigInput)
    (k : Option SigOutput → SigScript σ) (m n : ℕ) (hle : 1 + m ≤ n)
    (hk : ∀ r, OracleComp.IsQueryBounded (SigScript.program i (k r)) m) :
    OracleComp.IsQueryBounded (SigScript.program i (SigScript.call q k)) n := by
  change OracleComp.IsQueryBounded
    (ProbOracleComp.query (i, q) >>= fun r => SigScript.program i (k r)) n
  exact (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) hk).mono hle

private theorem isQueryBounded_sigScript_step {σ : Type} (i : Fin 2) (q : SigInput)
    (k : Option SigOutput → SigScript σ)
    (hk : ∀ r, OracleComp.IsQueryBounded (SigScript.program i (k r)) 1) :
    OracleComp.IsQueryBounded (SigScript.program i (SigScript.call q k)) 2 :=
  isQueryBounded_sigScript_call i q k 1 2 (by decide) hk

private theorem isQueryBounded_onWire (D : AuthChanDomains) (κ : ℕ) (w : AuthWireQ)
    (s : AuthChanState) :
    OracleComp.IsQueryBounded (SigScript.program w.party
      (AuthChanState.onWire D κ w (AuthChanState.clean D κ s))) 2 := by
  cases w with
  | read => exact isQueryBounded_sigScript_done _ _ 2
  | deliver m σ =>
    dsimp only [AuthChanState.onWire, AuthChanState.onDeliver]
    cases (AuthChanState.clean D κ s).reg.slot.read with
    | none => exact isQueryBounded_sigScript_done _ _ 2
    | some _ =>
      split_ifs
      · exact isQueryBounded_sigScript_step _ _ _ fun _ => isQueryBounded_sigScript_done _ _ 1
      · exact isQueryBounded_sigScript_done _ _ 2
  | tickSender =>
    dsimp only [AuthChanState.onWire, AuthChanState.senderTick]
    cases (AuthChanState.clean D κ s).pending with
    | none => exact isQueryBounded_sigScript_done _ _ 2
    | some _ =>
      split_ifs
      · exact isQueryBounded_sigScript_step _ _ _ fun r => by
          rcases r with _ | (_ | _ | _) <;> exact isQueryBounded_sigScript_done _ _ 1
      · exact isQueryBounded_sigScript_done _ _ 2
      · exact isQueryBounded_sigScript_step _ _ _ fun r => by
          rcases r with _ | (pk | _ | _) <;> first
            | exact isQueryBounded_sigScript_call _ _ _ 0 1 (by decide) fun _ =>
                isQueryBounded_sigScript_done _ _ 0
            | exact isQueryBounded_sigScript_done _ _ 1
  | tickReceiver =>
    dsimp only [AuthChanState.onWire, AuthChanState.receiverTick]
    cases (AuthChanState.clean D κ s).candidate with
    | none => exact isQueryBounded_sigScript_done _ _ 2
    | some _ =>
      split_ifs
      · exact isQueryBounded_sigScript_step _ _ _ fun r => by
          rcases r with _ | (_ | _ | (_ | _)) <;> exact isQueryBounded_sigScript_done _ _ 1
      · exact isQueryBounded_sigScript_done _ _ 2

end PrivateBudgets

public section

/-! ### Per-activation call budget and concrete UC security -/

/-- Every party or network activation of `authChannelProtocol` makes at most `2` calls. -/
theorem isBounded_authChannelProtocol (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2)) :
    (authChannelProtocol D κ C).IsBounded 2 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 2, fun q s => ?_⟩
  dsimp only [authChannelProtocol]
  rcases q with ⟨i, x⟩ | q | w
  · by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ 2
    · rcases eq_or_ne i 0 with rfl | hi0
      · simp only [hi, ↓reduceIte]
        refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
        dsimp only [AuthChanState.onSend]
        cases AuthChanState.fresh D κ x (AuthChanState.clean D κ s) with
        | none => exact isQueryBounded_sigScript_done 0 _ 2
        | some _ =>
          exact isQueryBounded_sigScript_step 0 _ _ fun _ => isQueryBounded_sigScript_done 0 _ 1
      · simp only [hi, hi0, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ 2
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    let s' : AuthChanState := s
    change OracleComp.IsCostBounded (fun _ => 1)
      (ProbOracleComp.sample (((fauth D.key).routedStep C q).run (s'.clean D κ).reg)) 2
    rw [fauth_routedStep_run]
    change OracleComp.IsCostBounded (fun _ => 1)
      (ProbOracleComp.sample (pure (authRouted D.key C q (s'.clean D κ).reg))) 2
    rw [ProbOracleComp.sample_pure]
    exact OracleComp.IsCostBounded.pure _ 2
  · by_cases hw : w.party ∈ C
    · simp only [hw, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ 2
    · simp only [hw, ↓reduceIte]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (isQueryBounded_onWire D κ w s)

/-- Exact (`0`-error) concrete UC indistinguishability of
`compose (authChannelProtocol D) fsig.toProtocol` against `dummyAdversary` from `fauth D.msg` with
`authChannelSim D`, uniformly over arbitrary `{Resource : Type*}` and `Within`. -/
theorem authChannel_dummy_indistinguishableWithin (D : AuthChanDomains) {Resource : Type*}
    (Within : ℕ → Resource →
      UCTest 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR → Prop) :
    Game.IndistinguishableWithin
      (ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol))
      (ucGame (fauth D.msg).toProtocol (authChannelSim D))
      Within (fun _ _ => 0) := by
  intro κ _ test _
  change Game.advantage
    (exec (compose (authChannelProtocol D) fsig.toProtocol)
      (dummyAdversary 2 AuthChanRealQ AuthChanRealR)
      test.corrupted test.env κ test.aux).eval
    (exec (fauth D.msg).toProtocol (authChannelSim D)
      test.corrupted test.env κ test.aux).eval ≤ 0
  rw [eval_exec_authChannel_eq D test.corrupted test.env κ test.aux, Game.advantage_self]

/-- Unconditional concrete UC indistinguishability (`0` error) for any adversary `A` via black-box
simulator `compSim (authChannelSim D) A`, uniformly over `{Resource : Type*}` and `Within`. -/
theorem authChannel_indistinguishableWithin (D : AuthChanDomains)
    {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary 2 AuthInput (List Bool)
      (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
      (AuthChanNetR ⊕ RoutedNetR SigOutput SigBackR) AdvQ AdvR)
    (Within : ℕ → Resource → UCTest 2 AuthInput (List Bool) AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (ucGame (compose (authChannelProtocol D) fsig.toProtocol) A)
      (ucGame (fauth D.msg).toProtocol (compSim (authChannelSim D) A))
      Within (fun _ _ => 0) := by
  intro κ _ test _
  change Game.advantage
    (exec (compose (authChannelProtocol D) fsig.toProtocol) A
      test.corrupted test.env κ test.aux).eval
    (exec (fauth D.msg).toProtocol (compSim (authChannelSim D) A)
      test.corrupted test.env κ test.aux).eval ≤ 0
  rw [congrArg ProbComp.eval (exec_eq_exec_dummy _ A test.corrupted test.env κ test.aux),
    eval_exec_authChannel_eq D test.corrupted (absorbAdversary test.corrupted A test.env) κ
      test.aux,
    ← congrArg ProbComp.eval
      (exec_compSim _ (authChannelSim D) A test.corrupted test.env κ test.aux),
    Game.advantage_self]

/-- Concrete UC realization of `fauth D.msg` by `compose (authChannelProtocol D) fsig.toProtocol`
with simulator polynomial call overhead `X * 4 + 3` and `0` distinguishing error. -/
theorem authChannel_realizesWithin (D : AuthChanDomains) :
    RealizesWithin (compose (authChannelProtocol D) fsig.toProtocol) (fauth D.msg)
      (Polynomial.X * 4 + 3) (fun _ _ _ => 0) := by
  rw [show (Polynomial.X * 4 + 3 : Polynomial ℕ) = compSimPoly 3 by
    simp only [compSimPoly]
    rw [show (3 : Polynomial ℕ) + 1 = 4 from by norm_cast]]
  exact (emulatesDummyWithin_of_game (authChannelSim_polyBounded D)
    (authChannel_dummy_indistinguishableWithin D ucWithinCalls)).emulatesWithin

/-- Modular concrete composition: replacing `fsig` in `authChannelProtocol D` with any signature
protocol `πSig` that concretely realizes `fsig` within `εSig` via simulator `S_Sig` (budget `qSig`)
yields the composed simulator `compSim (authChannelSim D) (hybridSim S_Sig)` with per-activation
call bound `ucCompSimBound 3 (qSig κ + 1)` and error `εSig κ (ucAbsorbBound (qZ κ r) 2)` over
arbitrary `{Resource : Type*}` and `Within`. -/
theorem authChannel_compose_indistinguishableWithin (D : AuthChanDomains)
    {NSigQ NSigR : Type} {Resource : Type*}
    (πSig : Protocol 2 SigInput SigOutput NSigQ NSigR)
    (S_Sig : Adversary 2 (RoutedNetQ 2 SigInput NSigQ) (RoutedNetR SigOutput NSigR)
      (RoutedNetQ 2 SigInput SigBackQ) (RoutedNetR SigOutput SigBackR))
    {qSig : ℕ → ℕ} {εSig : ℕ → ℕ → ℝ≥0}
    (hSSig : ∀ κ C, (S_Sig κ C).IsBounded (qSig κ))
    (hSig : Game.IndistinguishableWithin
      (ucDummyGame πSig) (ucGame fsig.toProtocol S_Sig) ucWithinCalls εSig)
    (Within : ℕ → Resource → UCTest 2 AuthInput (List Bool)
      (RoutedNetQ 2 AuthInput (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput NSigQ))
      (RoutedNetR (List Bool) (AuthChanNetR ⊕ RoutedNetR SigOutput NSigR)) → Prop)
    (qZ : ℕ → Resource → ℕ)
    (hW : ∀ κ r test, Within κ r test → ucWithinCalls κ (qZ κ r) test) :
    (∀ κ C, ((compSim (authChannelSim D) (hybridSim S_Sig)) κ C).IsBounded
      (ucCompSimBound 3 (qSig κ + 1))) ∧
      Game.IndistinguishableWithin
        (ucDummyGame (compose (authChannelProtocol D) πSig))
        (ucGame (fauth D.msg).toProtocol (compSim (authChannelSim D) (hybridSim S_Sig)))
        Within (fun κ r => εSig κ (ucAbsorbBound (qZ κ r) 2)) := by
  refine ⟨fun κ C => (hybridSim_isBounded_at (hSSig κ C)).comp
    (by simpa using authChannelSim_polyBounded D κ C), ?_⟩
  have h1 :=
    (compose_dummy_indistinguishableWithin (isBounded_authChannelProtocol D) hSig).of_within qZ hW
  have h2 := authChannel_indistinguishableWithin D (hybridSim S_Sig) Within
  simpa only [add_zero] using h1.trans h2

/-! ### Explicit separation environments -/

/-- Explicit `10`-query environment driving an honest authenticated transmission from sender `0` to
receiver `1`, testing message submission, key generation and registration, signature generation,
wire delivery, verification with simulator hint `ok`, and receiver polling. -/
@[expose] def authHonestDeliverEnv (m pk σ : List Bool) (ok : Bool) :
    Environment 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR := fun _ _ =>
  ProbOracleComp.query (.inl ((0 : Fin 2), .send m)) >>= fun _ =>
  ProbOracleComp.query (.inr (.inr (.inr (.inr (.deliverKeyGen pk))))) >>= fun _ =>
  ProbOracleComp.query (.inr (.inr (.inl (.inr .tickSender)))) >>= fun _ =>
  ProbOracleComp.query (.inr (.inr (.inr (.inr (.deliverSign σ))))) >>= fun _ =>
  ProbOracleComp.query (.inr (.inr (.inl (.inr .tickSender)))) >>= fun _ =>
  ProbOracleComp.query (.inr (.inr (.inl (.inl (.inr .release))))) >>= fun _ =>
  ProbOracleComp.query (.inr (.inr (.inl (.inr (.deliver m σ))))) >>= fun _ =>
  ProbOracleComp.query (.inr (.inr (.inr (.inr (.deliverVerify ok))))) >>= fun _ =>
  ProbOracleComp.query (.inr (.inr (.inl (.inr .tickReceiver)))) >>= fun _ =>
  ProbOracleComp.query (.inl ((1 : Fin 2), .recv)) >>= fun r =>
  pure (r == some m)

/-- Explicit `9`-query environment probing the sender-corruption unforgeability boundary: sender `0`
submits `m₀` (if honest), key `pk` is registered and released, and the adversary delivers unsigned
`(m, σ)` with `deliverVerify true` and polls receiver `1` for `m`. -/
@[expose] def authForgeEnv (m₀ m pk σ : List Bool) :
    Environment 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR := fun _ _ =>
  ProbOracleComp.query (.inl ((0 : Fin 2), .send m₀)) >>= fun _ =>
  ProbOracleComp.query (.inr (.inr (.inr (.inr (.deliverKeyGen pk))))) >>= fun _ =>
  ProbOracleComp.query (.inr (.inr (.inl (.inr .tickSender)))) >>= fun _ =>
  ProbOracleComp.query (.inr (.inr (.inl (.inl (.inl ((0 : Fin 2), .send pk)))))) >>= fun _ =>
  ProbOracleComp.query (.inr (.inr (.inl (.inl (.inr .release))))) >>= fun _ =>
  ProbOracleComp.query (.inr (.inr (.inl (.inr (.deliver m σ))))) >>= fun _ =>
  ProbOracleComp.query (.inr (.inr (.inr (.inr (.deliverVerify true))))) >>= fun _ =>
  ProbOracleComp.query (.inr (.inr (.inl (.inr .tickReceiver)))) >>= fun _ =>
  ProbOracleComp.query (.inl ((1 : Fin 2), .recv)) >>= fun r =>
  pure (r == some m)

end

section PrivateEnvHelpers

private def authExec :
    Game.AttackExec (Fin 2 × AuthInput ⊕ AuthChanRealQ)
      (execSpec 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR) Unit :=
  Game.AttackExec.ofQuery id

private def authSym (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2)) :
    Game.SymMachine (Fin 2 × AuthInput ⊕ AuthChanRealQ) (AuthChanState × SigState) where
  init := ({ reg := { secParam := κ } }, { signerCorrupt := decide ((0 : Fin 2) ∈ C) })
  step
    | .inl (0, x), s => some (if (0 : Fin 2) ∈ C then s else authChanSend D κ x s)
    | .inr (.inr q), s => some (authChanStep D κ C q s).2
    | _, _ => none

private theorem authSym_sound (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2)) :
    Game.SymbolicSound (authSym D κ C) authExec
      (fun q t => Machine.closeEval (((authRealMachine D κ C).handle q).run t))
      (fun sym _ s => s = sym) :=
  Game.SymbolicSound.ofQuery fun c sym sym' s hst hrel _ _ hq => by
    let s₁ : (authRealMachine D κ C).State := sym'
    have hpure : ∃ r₀ : execSpec 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR c,
        ((authRealMachine D κ C).handle c).run s = pure (r₀, s₁) := by
      rcases sym with ⟨p, e⟩
      subst hrel
      rcases c with ⟨i, x⟩ | (_ | q)
      · fin_cases i
        · cases hst
          dsimp only [s₁]
          by_cases h0 : (0 : Fin 2) ∈ C
          · rw [ite_eq_left h0]
            exact ⟨none, authRealMachine_handle_inl_of_mem D κ C h0 x (p, e)⟩
          · rw [ite_eq_right h0]
            exact ⟨none, authRealMachine_handle_sender D κ C h0 x p e⟩
        · simp [authSym] at hst
      · simp [authSym] at hst
      · cases hst
        exact ⟨_, authRealMachine_handle_net D κ C q p e⟩
    obtain ⟨r₀, hh⟩ := hpure
    dsimp only [id_eq] at hq
    rw [hh, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hq
    exact congrArg Prod.snd hq

private theorem succProbability_ucDummyGame_script (D : AuthChanDomains) (κ : ℕ)
    (C : Finset (Fin 2)) (env : Environment 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR)
    (cmds : List (Fin 2 × AuthInput ⊕ AuthChanRealQ)) (m z : List Bool)
    (sEnd : AuthChanState × SigState)
    (henv : env κ z = authExec.compile cmds >>= fun _ =>
      ProbOracleComp.query (.inl ((1 : Fin 2), .recv)) >>= fun r => pure (r == some m))
    (heval : (authSym D κ C).eval cmds = some sEnd) :
    Game.succProbability
      ((ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol)) ⟨C, env, z⟩ κ) =
      if (if (1 : Fin 2) ∈ C then none else (sEnd.1.clean D κ).output .recv) == some m
      then 1 else 0 := by
  have hsupp : ∀ b ∈ ((ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol))
      ⟨C, env, z⟩ κ).support,
      b = ((if (1 : Fin 2) ∈ C then none else (sEnd.1.clean D κ).output .recv) == some m) := by
    intro b hb
    let s₀ : (authRealMachine D κ C).State := (authSym D κ C).init
    have hinit : (authRealMachine D κ C).init.eval = PMF.pure s₀ := authRealMachine_init D κ C
    dsimp only [ucDummyGame, ucGame] at hb
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval, hinit,
      PMF.pure_bind, henv, Machine.closeEval_runFrom, ProbOracleComp.runWith_bind,
      PMF.map_bind, PMF.mem_support_bind_iff] at hb
    obtain ⟨⟨_, s₁⟩, hpre, htail⟩ := hb
    have hs₁ : s₁ = sEnd := (authSym_sound D κ C).evalFrom_sound cmds heval rfl hpre
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at htail
    rcases sEnd with ⟨p, e⟩
    by_cases h1 : (1 : Fin 2) ∈ C
    · have hh : ((authRealMachine D κ C).handle (.inl (1, .recv))).run s₁ =
          pure ((none : Option (List Bool)), s₁) :=
        authRealMachine_handle_inl_of_mem D κ C h1 .recv s₁
      rw [hh] at htail
      simpa [h1] using htail
    · let s₂ : (authRealMachine D κ C).State := (p.clean D κ, e)
      let r₂ : protocolSpec 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR (.inl (1, .recv)) :=
        (p.clean D κ).output .recv
      have hh : ((authRealMachine D κ C).handle (.inl (1, .recv))).run s₁ = pure (r₂, s₂) :=
        hs₁ ▸ authRealMachine_handle_receiver D κ C h1 .recv p e
      rw [hh, Machine.closeEval_pure, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map,
        PMF.mem_support_pure_iff] at htail
      simpa [h1, r₂] using htail
  cases hwin : (if (1 : Fin 2) ∈ C then none else (sEnd.1.clean D κ).output .recv) == some m
  · exact Game.succProbability_eq_zero_of_support fun b hb => (hsupp b hb).trans hwin
  · exact Game.succProbability_eq_one_of_support fun b hb => (hsupp b hb).trans hwin

private def honestDeliverPrefix (m pk σ : List Bool) (ok : Bool) :
    List (Fin 2 × AuthInput ⊕ AuthChanRealQ) :=
  [ .inl ((0 : Fin 2), .send m),
    .inr (.inr (.inr (.inr (.deliverKeyGen pk)))),
    .inr (.inr (.inl (.inr .tickSender))),
    .inr (.inr (.inr (.inr (.deliverSign σ)))),
    .inr (.inr (.inl (.inr .tickSender))),
    .inr (.inr (.inl (.inl (.inr .release)))),
    .inr (.inr (.inl (.inr (.deliver m σ)))),
    .inr (.inr (.inr (.inr (.deliverVerify ok)))),
    .inr (.inr (.inl (.inr .tickReceiver))) ]

private def forgePrefix (m₀ m pk σ : List Bool) :
    List (Fin 2 × AuthInput ⊕ AuthChanRealQ) :=
  [ .inl ((0 : Fin 2), .send m₀),
    .inr (.inr (.inr (.inr (.deliverKeyGen pk)))),
    .inr (.inr (.inl (.inr .tickSender))),
    .inr (.inr (.inl (.inl (.inl ((0 : Fin 2), .send pk))))),
    .inr (.inr (.inl (.inl (.inr .release)))),
    .inr (.inr (.inl (.inr (.deliver m σ)))),
    .inr (.inr (.inr (.inr (.deliverVerify true)))),
    .inr (.inr (.inl (.inr .tickReceiver))) ]

private theorem authChanStep_idle_inv (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2))
    (e' : SigState) (m σ : List Bool) :
    let p₀ : AuthChanState := { reg := { secParam := κ } }
    p₀.clean D κ = p₀ ∧
    (authChanStep D κ C (.inl (.inr .tickSender)) (p₀, e')).2 = (p₀, e') ∧
    (authChanStep D κ C (.inl (.inl (.inr .release))) (p₀, e')).2 = (p₀, e') ∧
    (authChanStep D κ C (.inl (.inr (.deliver m σ))) (p₀, e')).2 = (p₀, e') ∧
    (authChanStep D κ C (.inl (.inr .tickReceiver)) (p₀, e')).2 = (p₀, e') := by
  refine ⟨by simp [AuthChanState.clean], ?_, ?_, ?_, ?_⟩
  · by_cases h0 : (0 : Fin 2) ∈ C <;>
      simp [authChanStep, authWireStep, AuthWireQ.party, h0, AuthChanState.clean,
        AuthChanState.onWire, AuthChanState.senderTick, SigScript.run]
  · simp [authChanStep, AuthChanState.clean, authRouted, routedPure_inr, AuthState.backdoor,
      AuthSlot.release]
  · by_cases h1 : (1 : Fin 2) ∈ C <;>
      simp [authChanStep, authWireStep, AuthWireQ.party, h1, AuthChanState.clean,
        AuthChanState.onWire, AuthChanState.onDeliver, AuthSlot.read, SigScript.run]
  · by_cases h1 : (1 : Fin 2) ∈ C <;>
      simp [authChanStep, authWireStep, AuthWireQ.party, h1, AuthChanState.clean,
        AuthChanState.onWire, AuthChanState.receiverTick, SigScript.run]

private theorem authChanStep_honestSetup (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2))
    (h0 : (0 : Fin 2) ∉ C) (m pk : List Bool) (hm : D.msg κ m = true) :
    let s₀ : AuthChanState × SigState := ({ reg := { secParam := κ } }, { signerCorrupt := false })
    let qs : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) :=
      [.inr (.inr (.deliverKeyGen pk)), .inl (.inr .tickSender)]
    let slot₃ : AuthSlot := if D.key κ pk then { msg := some pk } else {}
    let p₃ : AuthChanState :=
      { reg := { secParam := κ, slot := slot₃ }, pending := some m, keyed := true }
    let e₃ : SigState := { signerCorrupt := false, vk := some pk, pendingSign := some m }
    qs.foldl (fun s a => (authChanStep D κ C a s).2) (authChanSend D κ (.send m) s₀) =
        (p₃, e₃) ∧
      p₃.clean D κ = p₃ := by
  let p₁ : AuthChanState := { reg := { secParam := κ }, pending := some m }
  let e₁ : SigState := { signerCorrupt := false, keyGenPending := true }
  let e₂ : SigState := { signerCorrupt := false, vk := some pk }
  let slot₃ : AuthSlot := if D.key κ pk then { msg := some pk } else {}
  let p₃ : AuthChanState :=
    { reg := { secParam := κ, slot := slot₃ }, pending := some m, keyed := true }
  let e₃ : SigState := { e₂ with pendingSign := some m }
  have hs₁ : authChanSend D κ (.send m)
      ({ reg := { secParam := κ } }, { signerCorrupt := false }) = (p₁, e₁) := by
    simp [authChanSend, AuthChanState.clean, AuthChanState.fresh, AuthChanState.onSend, hm,
      SigScript.run, fsigOnInput_zero, SigSlots.onSigner, p₁, e₁]
  have hs₂ : (authChanStep D κ C (.inr (.inr (.deliverKeyGen pk))) (p₁, e₁)).2 = (p₁, e₂) := by
    dsimp only [authChanStep]; rw [sigRoutedNet_inr]; rfl
  have hs₃ : (authChanStep D κ C (.inl (.inr .tickSender)) (p₁, e₂)).2 = (p₃, e₃) := by
    by_cases hk : D.key κ pk = true <;>
      simp [authChanStep, authWireStep, AuthWireQ.party, h0, p₁, slot₃, AuthChanState.clean,
        Option.filter_some, hm, AuthChanState.onWire, AuthChanState.senderTick, SigScript.run,
        fsigOnInput_zero, SigSlots.onSigner, e₂, AuthChanState.register, AuthState.input,
        AuthSlot.submit, hk, p₃, e₃]
  have hclean3 : p₃.clean D κ = p₃ := by
    by_cases hk : D.key κ pk = true <;>
      simp [p₃, slot₃, AuthChanState.clean, Option.filter_some, hm, hk]
  refine ⟨?_, hclean3⟩
  dsimp only [List.foldl_cons, List.foldl_nil]
  rw [hs₁, hs₂, hs₃]

private theorem authChanStep_honestSign (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2))
    (h0 : (0 : Fin 2) ∉ C) (m pk σ : List Bool) (hm : D.msg κ m = true) :
    let slot₃ : AuthSlot := if D.key κ pk then { msg := some pk } else {}
    let p₃ : AuthChanState :=
      { reg := { secParam := κ, slot := slot₃ }, pending := some m, keyed := true }
    let e₃ : SigState := { signerCorrupt := false, vk := some pk, pendingSign := some m }
    let qs : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) :=
      [.inr (.inr (.deliverSign σ)), .inl (.inr .tickSender), .inl (.inl (.inr .release))]
    let slot₆ : AuthSlot := if D.key κ pk then { msg := some pk, released := true } else {}
    let w : Option (List Bool × List Bool) := if D.sig κ σ then some (m, σ) else none
    let p₆ : AuthChanState :=
      { reg := { secParam := κ, slot := slot₆ }, pending := some m, keyed := true, wire := w }
    let e₄ : SigState :=
      { signerCorrupt := false, vk := some pk, sigOut := some σ, signedPairs := [(σ, m)] }
    qs.foldl (fun s a => (authChanStep D κ C a s).2) (p₃, e₃) = (p₆, e₄) ∧
      p₆.clean D κ = p₆ := by
  let slot₃ : AuthSlot := if D.key κ pk then { msg := some pk } else {}
  let p₃ : AuthChanState :=
    { reg := { secParam := κ, slot := slot₃ }, pending := some m, keyed := true }
  let e₃ : SigState := { signerCorrupt := false, vk := some pk, pendingSign := some m }
  let e₄ : SigState :=
    { signerCorrupt := false, vk := some pk, sigOut := some σ, signedPairs := [(σ, m)] }
  let w : Option (List Bool × List Bool) := if D.sig κ σ then some (m, σ) else none
  let p₅ : AuthChanState := { p₃ with wire := w }
  let slot₆ : AuthSlot := if D.key κ pk then { msg := some pk, released := true } else {}
  let p₆ : AuthChanState :=
    { reg := { secParam := κ, slot := slot₆ }, pending := some m, keyed := true, wire := w }
  have hclean3 : p₃.clean D κ = p₃ := by
    by_cases hk : D.key κ pk = true <;>
      simp [p₃, slot₃, AuthChanState.clean, Option.filter_some, hm, hk]
  have hs₄ : (authChanStep D κ C (.inr (.inr (.deliverSign σ))) (p₃, e₃)).2 = (p₃, e₄) := by
    dsimp only [authChanStep]; rw [sigRoutedNet_inr]; rfl
  have hs₅ : (authChanStep D κ C (.inl (.inr .tickSender)) (p₃, e₄)).2 = (p₅, e₄) := by
    dsimp only [authChanStep, authWireStep, AuthWireQ.party]
    simp only [h0, ↓reduceIte, hclean3]
    by_cases hk : D.key κ pk = true <;> by_cases hsig : D.sig κ σ = true <;>
      simp [p₅, w, p₃, slot₃, AuthChanState.onWire, AuthChanState.senderTick, SigScript.run,
        fsigOnInput_zero, SigSlots.onSigner, e₄, hk, hsig]
  have hclean5 : p₅.clean D κ = p₅ := by
    by_cases hk : D.key κ pk = true <;> by_cases hsig : D.sig κ σ = true <;>
      simp [p₅, w, p₃, slot₃, AuthChanState.clean, Option.filter_some, hm, hk, hsig]
  have hs₆ : (authChanStep D κ C (.inl (.inl (.inr .release))) (p₅, e₄)).2 = (p₆, e₄) := by
    dsimp only [authChanStep]; rw [hclean5]
    by_cases hk : D.key κ pk = true <;>
      simp [p₅, p₆, p₃, slot₃, slot₆, authRouted, routedPure_inr, AuthState.backdoor,
        AuthSlot.release, hk]
  have hclean6 : p₆.clean D κ = p₆ := by
    by_cases hk : D.key κ pk = true <;> by_cases hsig : D.sig κ σ = true <;>
      simp [p₆, slot₆, w, AuthChanState.clean, Option.filter_some, hm, hk, hsig]
  refine ⟨?_, hclean6⟩
  dsimp only [List.foldl_cons, List.foldl_nil]
  rw [hs₄, hs₅, hs₆]

private theorem authChanStep_deliverNoop (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2))
    (p : AuthChanState) (e : SigState) (m σ : List Bool) (ok : Bool)
    (hclean : p.clean D κ = p) (hcand : p.candidate = none)
    (hnoop : p.reg.slot.read = none ∨ D.msg κ m = false) :
    [.inl (.inr (.deliver m σ)), .inr (.inr (.deliverVerify ok)), .inl (.inr .tickReceiver)].foldl
      (fun s a => (authChanStep D κ C a s).2) (p, e) =
    (p, (sigRoutedNet C (.inr (.deliverVerify ok)) e).2) := by
  have hs₇ : (authChanStep D κ C (.inl (.inr (.deliver m σ))) (p, e)).2 = (p, e) := by
    by_cases h1c : (1 : Fin 2) ∈ C
    · simp [authChanStep, authWireStep, AuthWireQ.party, h1c, hclean]
    · dsimp only [authChanStep, authWireStep, AuthWireQ.party]
      simp only [h1c, ↓reduceIte, hclean]
      rcases hnoop with hread | hm
      · simp [AuthChanState.onWire, AuthChanState.onDeliver, hread, SigScript.run]
      · simp only [AuthChanState.onWire, AuthChanState.onDeliver]
        cases p.reg.slot.read <;> simp [hm, SigScript.run]
  have hs₈ : (authChanStep D κ C (.inr (.inr (.deliverVerify ok))) (p, e)).2 =
      (p, (sigRoutedNet C (.inr (.deliverVerify ok)) e).2) := rfl
  have hs₉ : (authChanStep D κ C (.inl (.inr .tickReceiver))
      (p, (sigRoutedNet C (.inr (.deliverVerify ok)) e).2)).2 =
      (p, (sigRoutedNet C (.inr (.deliverVerify ok)) e).2) := by
    by_cases h1c : (1 : Fin 2) ∈ C
    · simp [authChanStep, authWireStep, AuthWireQ.party, h1c, hclean]
    · dsimp only [authChanStep, authWireStep, AuthWireQ.party]
      simp only [h1c, ↓reduceIte, hclean]
      simp [AuthChanState.onWire, AuthChanState.receiverTick, hcand, SigScript.run]
  dsimp only [List.foldl_cons, List.foldl_nil]
  rw [hs₇, hs₈, hs₉]

private theorem authChanStep_idle_deliver8 (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2))
    (e₀ : SigState) (m pk σ : List Bool) (ok : Bool) :
    let p₀ : AuthChanState := { reg := { secParam := κ } }
    let e₁ : SigState := (sigRoutedNet C (.inr (.deliverKeyGen pk)) e₀).2
    let e₂ : SigState := (sigRoutedNet C (.inr (.deliverSign σ)) e₁).2
    let e₃ : SigState := (sigRoutedNet C (.inr (.deliverVerify ok)) e₂).2
    [.inr (.inr (.deliverKeyGen pk)), .inl (.inr .tickSender),
     .inr (.inr (.deliverSign σ)), .inl (.inr .tickSender),
     .inl (.inl (.inr .release)), .inl (.inr (.deliver m σ)),
     .inr (.inr (.deliverVerify ok)), .inl (.inr .tickReceiver)].foldl
      (fun s a => (authChanStep D κ C a s).2) (p₀, e₀) = (p₀, e₃) := by
  intro p₀ e₁ e₂ e₃
  dsimp only [List.foldl_cons, List.foldl_nil]
  rw [show (authChanStep D κ C (.inr (.inr (.deliverKeyGen pk))) (p₀, e₀)).2 = (p₀, e₁) from rfl,
    (authChanStep_idle_inv D κ C e₁ m σ).2.1,
    show (authChanStep D κ C (.inr (.inr (.deliverSign σ))) (p₀, e₁)).2 = (p₀, e₂) from rfl,
    (authChanStep_idle_inv D κ C e₂ m σ).2.1, (authChanStep_idle_inv D κ C e₂ m σ).2.2.1,
    (authChanStep_idle_inv D κ C e₂ m σ).2.2.2.1,
    show (authChanStep D κ C (.inr (.inr (.deliverVerify ok))) (p₀, e₂)).2 = (p₀, e₃) from rfl,
    (authChanStep_idle_inv D κ C e₃ m σ).2.2.2.2]

private theorem authChanStep_invalidKey_none (D : AuthChanDomains) (κ : ℕ)
    (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C) (m pk σ : List Bool) (ok : Bool)
    (hk : D.key κ pk = false) :
    let s₀ : AuthChanState × SigState := ({ reg := { secParam := κ } }, { signerCorrupt := false })
    let qs : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) :=
      [.inr (.inr (.deliverKeyGen pk)), .inl (.inr .tickSender),
       .inr (.inr (.deliverSign σ)), .inl (.inr .tickSender),
       .inl (.inl (.inr .release)), .inl (.inr (.deliver m σ)),
       .inr (.inr (.deliverVerify ok)), .inl (.inr .tickReceiver)]
    (qs.foldl (fun s a => (authChanStep D κ C a s).2) (authChanSend D κ (.send m) s₀)).1.latched =
      none := by
  by_cases hm : D.msg κ m = true
  · obtain ⟨hsetup, _⟩ := authChanStep_honestSetup D κ C h0 m pk hm
    obtain ⟨hsign, hclean6⟩ := authChanStep_honestSign D κ C h0 m pk σ hm
    simp only [hk, Bool.false_eq_true, ↓reduceIte] at hsetup hsign hclean6
    let e₄ : SigState :=
      { signerCorrupt := false, vk := some pk, sigOut := some σ, signedPairs := [(σ, m)] }
    have hnoop := authChanStep_deliverNoop D κ C _ e₄ m σ ok hclean6 rfl (.inl rfl)
    dsimp only [List.foldl_cons, List.foldl_nil] at hsetup hsign hnoop ⊢
    rw [hsetup, hsign, hnoop]
  · have hs₁ : authChanSend D κ (.send m)
        ({ reg := { secParam := κ } }, { signerCorrupt := false }) =
        ({ reg := { secParam := κ } }, { signerCorrupt := false }) := by
      simp [authChanSend, AuthChanState.clean, AuthChanState.fresh, AuthChanState.onSend, hm,
        SigScript.run]
    have hfold := authChanStep_idle_deliver8 D κ C { signerCorrupt := false } m pk σ ok
    dsimp only [List.foldl_cons, List.foldl_nil] at hfold ⊢
    rw [hs₁, hfold]

private theorem fauth_exec_runFrom_slot_ne {α : Type} (dom' : ℕ → List Bool → Bool) (κ : ℕ)
    (C : Finset (Fin 2))
    (S : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor
      (Option (List Bool)) AuthChanRealQ AuthChanRealR)
    (m : List Bool) (hdm' : dom' κ m = false)
    (prog : ProbOracleComp (execSpec 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR) α)
    {st₀ st₁ : (execMachine (fauth dom').toProtocol S κ C).State}
    (hst₀ : st₀ ∈ (execMachine (fauth dom').toProtocol S κ C).init.eval.support)
    {a : α}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fauth dom').toProtocol S κ C).runFrom prog st₀)).support) :
    st₁.2.secParam = κ ∧ st₁.2.slot.msg ≠ some m := by
  have hinit2 : st₀.2 = { secParam := κ } :=
    (PMF.mem_support_pure_iff _ _).mp (mem_support_execMachine_init hst₀).2
  refine (execMachine_invariant_of_mem_support_runFrom (fauth dom').toProtocol S κ C
    (fun s₀ s₁ => (s₀.secParam = κ ∧ s₀.slot.msg ≠ some m) →
      s₁.secParam = κ ∧ s₁.slot.msg ≠ some m)
    (fun _ h => h) (fun h1 h2 hs => h2 (h1 hs)) (fun q₀ s r hr => ?_) prog st₀ hx)
    (hinit2 ▸ ⟨rfl, by simp⟩)
  intro hinv
  rcases q₀ with ⟨i, x⟩ | q
  · let r' : Option (List Bool) × AuthState := r
    let s' : AuthState := s
    change r' ∈ (Machine.closeEval
      (ProbOracleComp.sample (pure (AuthState.input dom' i x s')))).support at hr
    rw [ProbOracleComp.sample_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hr
    obtain ⟨f1, _, _, f4⟩ := AuthState.input_facts dom' i x s'
    change r'.2.secParam = κ ∧ r'.2.slot.msg ≠ some m
    rw [hr]
    refine ⟨f1.trans hinv.1, fun hsome => ?_⟩
    rcases f4 m hsome with hprev | ⟨_, _, hdom⟩
    · exact hinv.2 hprev
    · rw [hinv.1, hdm'] at hdom
      exact Bool.false_ne_true hdom
  · let r' : Option (List Bool) × AuthState := r
    let s' : AuthState := s
    change r' ∈ (Machine.closeEval
      (ProbOracleComp.sample (pure (AuthState.backdoor q s')))).support at hr
    rw [ProbOracleComp.sample_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hr
    change r'.2.secParam = κ ∧ r'.2.slot.msg ≠ some m
    rw [hr]
    cases q with
    | leak => exact hinv
    | release => exact ⟨hinv.1, by simpa [AuthState.backdoor, AuthSlot.release_msg] using hinv.2⟩

end PrivateEnvHelpers

public section

/-! ### Honest completeness and boundary separations -/

/-- `authHonestDeliverEnv` satisfies `ucWithinCalls κ 10` at every security parameter. -/
theorem authHonestDeliverEnv_withinCalls (C : Finset (Fin 2)) (m pk σ : List Bool) (ok : Bool)
    (κ : ℕ) (z : List Bool) :
    ucWithinCalls κ 10 ⟨C, authHonestDeliverEnv m pk σ ok, z⟩ := by
  exact (Game.AttackExec.ofQuery_compileFrom_isCostBounded
      (spec := execSpec 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR) id (fun _ => 1)
      (honestDeliverPrefix m pk σ ok)).bind fun _ =>
    .liftBind (Sum.inr (.inl (1, .recv))) (fun r => pure (r == some m)) 0 fun _ => .pure _ 0

/-- Honest completeness end-to-end: with honest parties (`0 ∉ C`, `1 ∉ C`), valid message `m`,
and valid key `pk`, `authHonestDeliverEnv` succeeds with probability `1` against
`authChannelProtocol D` (even when `ok = false` or `D.sig κ σ = false`, since adversarial
`deliver m σ` delivers `(m, σ)` directly and `deliverSign σ` records `(σ, m)` in `fsig`). -/
theorem succProbability_authChannel_honestDeliver_eq_one (D : AuthChanDomains) (κ : ℕ)
    (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (m pk σ : List Bool) (ok : Bool)
    (hm : D.msg κ m = true) (hk : D.key κ pk = true) (z : List Bool) :
    Game.succProbability
      ((ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol))
        ⟨C, authHonestDeliverEnv m pk σ ok, z⟩ κ) = 1 := by
  obtain ⟨hsetup, _⟩ := authChanStep_honestSetup D κ C h0 m pk hm
  obtain ⟨hsign, hclean6⟩ := authChanStep_honestSign D κ C h0 m pk σ hm
  simp only [hk, ↓reduceIte] at hsetup hsign hclean6
  let w : Option (List Bool × List Bool) := if D.sig κ σ then some (m, σ) else none
  let p₆ : AuthChanState :=
    { reg := { secParam := κ, slot := { msg := some pk, released := true } },
      pending := some m, keyed := true, wire := w }
  let e₄ : SigState :=
    { signerCorrupt := false, vk := some pk, sigOut := some σ, signedPairs := [(σ, m)] }
  let p₇ : AuthChanState := { p₆ with candidate := some m }
  let e₇ : SigState := { e₄ with pendingVerify := some (pk, m, σ) }
  let e₈ : SigState := { e₄ with verifyOut := some true }
  let p₉ : AuthChanState := { p₆ with latched := some m }
  change p₆.clean D κ = p₆ at hclean6
  have hs₇ : (authChanStep D κ C (.inl (.inr (.deliver m σ))) (p₆, e₄)).2 = (p₇, e₇) := by
    dsimp only [authChanStep, authWireStep, AuthWireQ.party]
    simp only [h1, ↓reduceIte, hclean6]
    simp [p₇, p₆, AuthChanState.onWire, AuthChanState.onDeliver, AuthSlot.read, hm, SigScript.run,
      fsigOnInput_one, SigSlots.onVerifier, e₄, e₇]
  have hclean7 : p₇.clean D κ = p₇ := by
    by_cases hsig : D.sig κ σ = true <;>
      simp [p₇, p₆, w, AuthChanState.clean, Option.filter_some, hm, hk, hsig]
  have hs₈ : (authChanStep D κ C (.inr (.inr (.deliverVerify ok))) (p₇, e₇)).2 = (p₇, e₈) := by
    dsimp only [authChanStep]; rw [sigRoutedNet_inr]
    simp [fsigOnBackdoor, e₇, SigState.verdict, hasSignedPair, e₈, e₄]
  have hs₉ : (authChanStep D κ C (.inl (.inr .tickReceiver)) (p₇, e₈)).2 = (p₉, e₈) := by
    dsimp only [authChanStep, authWireStep, AuthWireQ.party]
    simp only [h1, ↓reduceIte, hclean7]
    simp [p₉, p₇, p₆, AuthChanState.onWire, AuthChanState.receiverTick, SigScript.run,
      fsigOnInput_one, SigSlots.onVerifier, e₈]
  have hclean9 : p₉.clean D κ = p₉ := by
    by_cases hsig : D.sig κ σ = true <;>
      simp [p₉, p₆, w, AuthChanState.clean, Option.filter_some, hm, hk, hsig]
  refine (succProbability_ucDummyGame_script D κ C _ (honestDeliverPrefix m pk σ ok) m z
    (p₉, e₈) rfl ?_).trans (by simp [h1, hclean9, AuthChanState.output, p₉])
  dsimp only [List.foldl_cons, List.foldl_nil] at hsetup hsign
  simp only [Game.SymMachine.eval, honestDeliverPrefix, Game.SymMachine.evalFrom_cons,
    Game.SymMachine.evalFrom_nil, authSym, h0, decide_false, ↓reduceIte, Option.bind_some,
    hsetup, hsign]
  rw [hs₇, hs₈, hs₉]

/-- Key-domain boundary separation: when `D.key κ pk = false`, key registration rejects `pk` and
`authHonestDeliverEnv` succeeds with probability `0` for every corruption set `C`, message `m`,
and signature `σ`. -/
theorem succProbability_authChannel_honestDeliver_invalidKey_eq_zero (D : AuthChanDomains) (κ : ℕ)
    (C : Finset (Fin 2)) (m pk σ : List Bool) (ok : Bool)
    (hk : D.key κ pk = false) (z : List Bool) :
    Game.succProbability
      ((ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol))
        ⟨C, authHonestDeliverEnv m pk σ ok, z⟩ κ) = 0 := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · have hfold := authChanStep_idle_deliver8 D κ C { signerCorrupt := true } m pk σ ok
    dsimp only [List.foldl_cons, List.foldl_nil] at hfold
    refine (succProbability_ucDummyGame_script D κ C _ (honestDeliverPrefix m pk σ ok) m z _ rfl
      (by
        simp only [Game.SymMachine.eval, honestDeliverPrefix, Game.SymMachine.evalFrom_cons,
          Game.SymMachine.evalFrom_nil, authSym, h0, decide_true, ↓reduceIte, Option.bind_some,
          hfold]
        rfl)).trans ?_
    by_cases h1 : (1 : Fin 2) ∈ C <;> simp [h1, AuthChanState.output, AuthChanState.clean]
  · have hlat := authChanStep_invalidKey_none D κ C h0 m pk σ ok hk
    dsimp only [List.foldl_cons, List.foldl_nil] at hlat
    refine (succProbability_ucDummyGame_script D κ C _ (honestDeliverPrefix m pk σ ok) m z _ rfl
      (by
        simp only [Game.SymMachine.eval, honestDeliverPrefix, Game.SymMachine.evalFrom_cons,
          Game.SymMachine.evalFrom_nil, authSym, h0, decide_false, ↓reduceIte, Option.bind_some]
        rfl)).trans ?_
    by_cases h1 : (1 : Fin 2) ∈ C <;>
      simp [h1, AuthChanState.output, AuthChanState.clean, hlat]

/-- Ideal domain-mismatch failure: whenever `dom' κ m = false`, `authHonestDeliverEnv` succeeds
with probability `0` against `fauth dom'` for *every* corruption set `C` and *every* unbounded
simulator `S`. -/
theorem succProbability_fauth_honestDeliver_eq_zero (dom' : ℕ → List Bool → Bool) (κ : ℕ)
    (C : Finset (Fin 2))
    (S : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor
      (Option (List Bool)) AuthChanRealQ AuthChanRealR)
    (m pk σ : List Bool) (ok : Bool) (hdm' : dom' κ m = false) (z : List Bool) :
    Game.succProbability
      ((ucGame (fauth dom').toProtocol S) ⟨C, authHonestDeliverEnv m pk σ ok, z⟩ κ) = 0 := by
  let M := execMachine (fauth dom').toProtocol S κ C
  have henv : authHonestDeliverEnv m pk σ ok κ z =
      authExec.compile (honestDeliverPrefix m pk σ ok) >>= fun _ =>
        ProbOracleComp.query (.inl ((1 : Fin 2), .recv)) >>= fun r => pure (r == some m) := rfl
  refine Game.succProbability_eq_zero_of_support fun b hb => ?_
  dsimp only [ucGame] at hb
  rw [exec, Machine.eval_run_eq_bind_closeEval, PMF.mem_support_bind_iff] at hb
  obtain ⟨st₀, hst₀, hb⟩ := hb
  rw [henv, Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind,
    PMF.mem_support_bind_iff] at hb
  obtain ⟨⟨⟨⟩, st₉⟩, hx, htail⟩ := hb
  have hne := (fauth_exec_runFrom_slot_ne dom' κ C S m hdm' _ hst₀ hx).2
  by_cases h1 : (1 : Fin 2) ∈ C
  · rw [Machine.runFrom_bind, Machine.runFrom_query, execMachine_handle_inl_of_mem _ _ κ C h1,
      StateT.run_pure, pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map,
      PMF.mem_support_pure_iff] at htail
    exact htail
  · rw [Machine.runFrom_bind, Machine.runFrom_query,
      execMachine_handle_inl_of_notMem _ _ κ C h1] at htail
    let st' : M.State := (st₉.1, (AuthState.input dom' 1 .recv st₉.2).2)
    have hread : st₉.2.slot.read ≠ some m := fun hr =>
      hne (congrArg AuthSlot.msg (AuthSlot.eq_of_read hr))
    have hpure : (Machine.closeEval (M.runFrom
        (pure ((AuthState.input dom' 1 .recv st₉.2).1 == some m)) st')).map Prod.fst =
        PMF.pure false := by
      rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      simp [AuthState.input, beq_false_of_ne hread]
    exact (PMF.mem_support_pure_iff _ _).mp (hpure ▸ htail)

/-- Sharp domain-mismatch separation: if `D.msg κ m = true`, `D.key κ pk = true`, and
`dom' κ m = false` (even with honest parties), then `authHonestDeliverEnv` achieves advantage `1`
against *every* computationally unbounded simulator `S` for `fauth dom'`. -/
theorem advantage_authChannel_domainMismatch_eq_one (D : AuthChanDomains)
    (dom' : ℕ → List Bool → Bool) (κ : ℕ) (C : Finset (Fin 2))
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (S : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor
      (Option (List Bool)) AuthChanRealQ AuthChanRealR)
    (m pk σ : List Bool) (ok : Bool)
    (hm : D.msg κ m = true) (hk : D.key κ pk = true) (hdm' : dom' κ m = false) (z : List Bool) :
    Game.advantage
      ((ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol))
        ⟨C, authHonestDeliverEnv m pk σ ok, z⟩ κ)
      ((ucGame (fauth dom').toProtocol S) ⟨C, authHonestDeliverEnv m pk σ ok, z⟩ κ) = 1 := by
  have hreal := Game.succProbability_eq_one_iff.mp
    (succProbability_authChannel_honestDeliver_eq_one D κ C h0 h1 m pk σ ok hm hk z)
  have hideal := Game.succProbability_eq_zero_iff.mp
    (succProbability_fauth_honestDeliver_eq_zero dom' κ C S m pk σ ok hdm' z)
  rw [hreal, hideal]
  exact Game.advantage_pure_of_ne (by decide : true ≠ false)

/-- `authForgeEnv` satisfies `ucWithinCalls κ 9` at every security parameter. -/
theorem authForgeEnv_withinCalls (C : Finset (Fin 2)) (m₀ m pk σ : List Bool) (κ : ℕ)
    (z : List Bool) :
    ucWithinCalls κ 9 ⟨C, authForgeEnv m₀ m pk σ, z⟩ := by
  exact (Game.AttackExec.ofQuery_compileFrom_isCostBounded
      (spec := execSpec 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR) id (fun _ => 1)
      (forgePrefix m₀ m pk σ)).bind fun _ =>
    .liftBind (Sum.inr (.inl (1, .recv))) (fun r => pure (r == some m)) 0 fun _ => .pure _ 0

/-- Honest-sender unforgeability under `authForgeEnv`: when `0 ∉ C` and `1 ∉ C`, even adversarial
`deliverVerify true` is rejected by `fsig` and receiver `1` outputs `some m` with probability `0`,
for arbitrary `(m₀, m, pk, σ)`. -/
theorem succProbability_authChannel_forge_honestSender_eq_zero (D : AuthChanDomains) (κ : ℕ)
    (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (m₀ m pk σ : List Bool) (z : List Bool) :
    Game.succProbability
      ((ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol))
        ⟨C, authForgeEnv m₀ m pk σ, z⟩ κ) = 0 := by
  let s₀ : AuthChanState × SigState := ({ reg := { secParam := κ } }, { signerCorrupt := false })
  refine (succProbability_ucDummyGame_script D κ C _ (forgePrefix m₀ m pk σ) m z _ rfl
    (by
      simp only [Game.SymMachine.eval, forgePrefix, Game.SymMachine.evalFrom_cons,
        Game.SymMachine.evalFrom_nil, authSym, h0, decide_false, ↓reduceIte, Option.bind_some]
      rfl)).trans ?_
  simp only [h1, ↓reduceIte, beq_iff_eq, ite_eq_right_iff, one_ne_zero, imp_false]
  refine fun hsome => Option.some_ne_none m (hsome.symm.trans ?_)
  by_cases hm₀ : D.msg κ m₀ = true
  · obtain ⟨hsetup, hclean3⟩ := authChanStep_honestSetup D κ C h0 m₀ pk hm₀
    dsimp only [List.foldl_cons, List.foldl_nil] at hsetup
    rw [hsetup]
    let p₃ : AuthChanState := {
      pending := some m₀, keyed := true,
      reg := { secParam := κ, slot := if D.key κ pk then { msg := some pk } else {} } }
    let e₃ : SigState := { signerCorrupt := false, vk := some pk, pendingSign := some m₀ }
    let slot₅ : AuthSlot := if D.key κ pk then { msg := some pk, released := true } else {}
    let p₅ : AuthChanState := { p₃ with reg := { secParam := κ, slot := slot₅ } }
    change p₃.clean D κ = p₃ at hclean3
    have h45 : (authChanStep D κ C (.inl (.inl (.inr .release)))
        (authChanStep D κ C (.inl (.inl (.inl (0, .send pk)))) (p₃, e₃)).2).2 = (p₅, e₃) ∧
        p₅.clean D κ = p₅ := by
      dsimp only [authChanStep]
      rw [hclean3]
      simp only [authRouted, routedPure_inl, h0, ↓reduceIte]
      rw [hclean3]
      by_cases hk : D.key κ pk = true <;> simp [p₃, p₅, slot₅, routedPure_inr,
        AuthState.backdoor, AuthSlot.release, AuthChanState.clean, Option.filter_some, hm₀, hk]
    rw [h45.1]
    by_cases hkm : D.key κ pk = true ∧ D.msg κ m = true
    · have hrej := (authChanStep_rejects_unsigned D κ C h1 p₅ e₃ pk m σ true
        (by simp [p₅, p₃, slot₅, AuthChanState.clean, hkm.1, AuthSlot.read]) rfl rfl rfl rfl rfl
        (by simp [e₃]) hkm.2).2.2.1
      dsimp only [List.foldl_cons, List.foldl_nil] at hrej
      exact hrej
    · have hstep := authChanStep_deliverNoop D κ C p₅ e₃ m σ true h45.2 rfl
        ((not_and_or.mp hkm).elim (fun hk => .inl (by simp [p₅, slot₅, hk, AuthSlot.read]))
          (fun hm => .inr (Bool.eq_false_iff.mpr hm)))
      dsimp only [List.foldl_cons, List.foldl_nil] at hstep
      rw [hstep, h45.2]
      rfl
  · let p₀ : AuthChanState := { reg := { secParam := κ } }
    let e₁ := (sigRoutedNet C (.inr (.deliverKeyGen pk)) { signerCorrupt := false }).2
    have hi1 := authChanStep_idle_inv D κ C e₁ m σ
    have hnoop := authChanStep_deliverNoop D κ C p₀ e₁ m σ true hi1.1 rfl (.inl rfl)
    dsimp only [List.foldl_cons, List.foldl_nil] at hnoop
    rw [show authChanSend D κ (.send m₀) s₀ = (p₀, { signerCorrupt := false }) by simp
        [authChanSend, s₀, p₀, AuthChanState.clean, AuthChanState.fresh, AuthChanState.onSend, hm₀,
          SigScript.run],
      show (authChanStep D κ C (.inr (.inr (.deliverKeyGen pk)))
        (p₀, { signerCorrupt := false })).2 = (p₀, e₁) from rfl, hi1.2.1,
      show (authChanStep D κ C (.inl (.inl (.inl (0, .send pk)))) (p₀, e₁)).2 = (p₀, e₁) by simp
        [authChanStep, p₀, AuthChanState.clean, authRouted, routedPure_inl, h0],
      hi1.2.2.1, hnoop, hi1.1]
    rfl

/-- Corrupted-sender acceptance on the same `authForgeEnv`: when `0 ∈ C` and `1 ∉ C` with valid
`m` and `pk`, receiver `1` outputs `some m` with probability `1`. -/
theorem succProbability_authChannel_forge_corruptSender_eq_one (D : AuthChanDomains) (κ : ℕ)
    (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (m₀ m pk σ : List Bool) (hm : D.msg κ m = true) (hk : D.key κ pk = true) (z : List Bool) :
    Game.succProbability
      ((ucDummyGame (compose (authChannelProtocol D) fsig.toProtocol))
        ⟨C, authForgeEnv m₀ m pk σ, z⟩ κ) = 1 := by
  let p₀ : AuthChanState := { reg := { secParam := κ } }
  let e₀ : SigState := { signerCorrupt := true }
  let p₄ : AuthChanState := { reg := { secParam := κ, slot := { msg := some pk } } }
  let p₅ : AuthChanState :=
    { reg := { secParam := κ, slot := { msg := some pk, released := true } } }
  let p₆ : AuthChanState := { p₅ with candidate := some m }
  let e₆ : SigState := { signerCorrupt := true, pendingVerify := some (pk, m, σ) }
  let e₇ : SigState :=
    { signerCorrupt := true, verifyOut := some true, verifyTable := [(true, pk, m, σ)] }
  let p₈ : AuthChanState := { p₅ with latched := some m }
  have hs₂ : (authChanStep D κ C (.inr (.inr (.deliverKeyGen pk))) (p₀, e₀)).2 = (p₀, e₀) := by
    dsimp only [authChanStep]; rw [sigRoutedNet_inr]; rfl
  have hs₃ : (authChanStep D κ C (.inl (.inr .tickSender)) (p₀, e₀)).2 = (p₀, e₀) := by
    simp [authChanStep, authWireStep, AuthWireQ.party, h0, p₀, AuthChanState.clean]
  have hs₄ : (authChanStep D κ C (.inl (.inl (.inl (0, .send pk)))) (p₀, e₀)).2 = (p₄, e₀) := by
    simp [authChanStep, p₀, AuthChanState.clean, authRouted, routedPure_inl, h0, AuthState.input,
      AuthSlot.submit, hk, p₄]
  have hs₅ : (authChanStep D κ C (.inl (.inl (.inr .release))) (p₄, e₀)).2 = (p₅, e₀) := by
    simp [authChanStep, p₄, AuthChanState.clean, hk, authRouted, routedPure_inr, AuthState.backdoor,
      AuthSlot.release, p₅]
  have hs₆ : (authChanStep D κ C (.inl (.inr (.deliver m σ))) (p₅, e₀)).2 = (p₆, e₆) := by
    simp [authChanStep, authWireStep, AuthWireQ.party, h1, p₅, AuthChanState.clean, hk,
      AuthChanState.onWire, AuthChanState.onDeliver, AuthSlot.read, hm, SigScript.run,
      fsigOnInput_one, SigSlots.onVerifier, e₀, p₆, e₆]
  have hs₇ : (authChanStep D κ C (.inr (.inr (.deliverVerify true))) (p₆, e₆)).2 = (p₆, e₇) := by
    dsimp only [authChanStep]; rw [sigRoutedNet_inr]
    simp [fsigOnBackdoor, e₆, e₇, SigState.verdict, lookupVerify]
  have hs₈ : (authChanStep D κ C (.inl (.inr .tickReceiver)) (p₆, e₇)).2 = (p₈, e₇) := by
    simp [authChanStep, authWireStep, AuthWireQ.party, h1, p₆, p₅, AuthChanState.clean, hk,
      Option.filter_some, hm, AuthChanState.onWire, AuthChanState.receiverTick, SigScript.run,
      fsigOnInput_one, SigSlots.onVerifier, e₇, p₈]
  have hclean8 : p₈.clean D κ = p₈ := by
    simp [p₈, p₅, AuthChanState.clean, hk, hm, Option.filter_some]
  refine (succProbability_ucDummyGame_script D κ C _ (forgePrefix m₀ m pk σ) m z
    (p₈, e₇) rfl ?_).trans (by simp [h1, hclean8, AuthChanState.output, p₈])
  simp only [Game.SymMachine.eval, forgePrefix, Game.SymMachine.evalFrom_cons,
    Game.SymMachine.evalFrom_nil, authSym, h0, decide_true, ↓reduceIte, Option.bind_some]
  dsimp only [p₀, e₀] at hs₂
  rw [hs₂, hs₃, hs₄, hs₅, hs₆, hs₇, hs₈]

end

end Cslib.Crypto.Protocols.UC
