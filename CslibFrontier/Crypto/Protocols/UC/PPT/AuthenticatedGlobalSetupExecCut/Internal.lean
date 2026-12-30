/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.AuthenticatedGlobalSetupExecCut.Views
public import CslibFrontier.Crypto.Protocols.UC.PPT.GlobalSetupExecCut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.ExecCutShared
import CslibFrontier.Crypto.Protocols.UC.RuntimeRunFits
import CslibFrontier.Crypto.Protocols.UC.WordInterface.Finite
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen

/-!
# Internal helpers for `AuthenticatedGlobalSetupExecCut`

Proof-only `GlobalExecCap` absorption helpers, call-bounded environment extraction for
`GlobalWitness.of_authWithinCalls`, echo-doubling refutation helpers, and `tagFlagSetup`
boundary-witness certificates. Privately imported by
`CslibFrontier.Crypto.Protocols.UC.PPT.AuthenticatedGlobalSetupExecCut` and never re-exported on
its public surface.

## Main results

* `absorb_adv_execCap`, `absorb_hybrid_execCap`:
  shared `GlobalExecCap` transport lemmas for asymptotic and concrete transfers.
* `close_of_queryBounded_advantage`: call-bounded `Inside P B` extraction yielding `Close`.
* `not_globalSetupCap_ignoreStamp_echo`, `not_close_of_advantage_one`, `tagWrite_indist_zero`,
  `gAdvantage_tagForge_eq_one`: separation proof helpers.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGlobalExecCut.Internal

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM GlobalPort Computational
open ProbOracleComp (simulate_bind simulate_query simulate_pure simulate_map simulate_sample
  simulate_simulate lowerWith_bind lowerWith_pure lowerWith_sample runWith_bind runWith_map
  runWith_query runWith_sample)
open scoped NNReal

/-! ### 1. Shared `GlobalExecCap` absorption and carry helpers -/

section CapTransport

variable {n : ℕ} {In Out NQ NR X Y N₁ R₁ AQ AR ιG : Type} {GSpec : ιG → Type}
  {party : WordPort (Fin n × In) (Option Out)} {raw : WordPort NQ NR}
  {sub : WordPort (Fin n × X) (Option Y)} {net₁ : WordPort N₁ R₁}
  {control : WordPort AQ AR} {iG : WordInterface GSpec} {G : GlobalSetup GSpec} {C : Finset (Fin n)}

/-- Push `GlobalExecCap` across absorbing `A` into `Z` against `gDummyAdversary`. -/
theorem absorb_adv_execCap {π : GlobalProtocol n In Out N₁ R₁ GSpec}
    {A : GlobalExecAdversary n In Out N₁ R₁ AQ AR GSpec}
    {Z : GlobalEnvironment n In Out AQ AR GSpec}
    (hc : GlobalExecCap party net₁ control iG G π A C Z) :
    GlobalExecCap party net₁ (party.sum net₁) iG G π (gDummyAdversary n _ _ _) C
      (gAbsorbAdversary C A Z) :=
  ⟨globalAdversaryCap_dummy party (party.sum net₁) iG C _,
    by simpa only [GlobalProtocolCap, gAbsorbAdversary_dummy] using hc.protocol,
    by simpa only [GlobalSetupCap, gAbsorbAdversary_dummy] using hc.setup⟩

/-- Push dummy-adversary `gCompose` cuts and `Z.IsPPT` into `gAbsorbHybrid C ρ Z`. -/
theorem absorb_hybrid_execCap {ρ : GlobalHybridProtocol n In Out NQ NR X Y GSpec}
    {π : GlobalProtocol n X Y N₁ R₁ GSpec}
    {Z : GlobalEnvironment n In Out (RoutedNetQ n In (NQ ⊕ RoutedNetQ n X N₁))
      (RoutedNetR Out (NR ⊕ RoutedNetR Y R₁)) GSpec}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT party raw sub iG) (hZ : Z.IsPPT party (outerNetPort party raw sub net₁) iG)
    (hρZ : GlobalParentCap ρ party raw sub net₁ iG (gDummyAdversary n _ _ _) C Z)
    (hπZ : GlobalProtocolCap sub net₁ iG π (gDummyAdversary n _ _ _) C (gAbsorbHybrid C ρ Z))
    (hGZ : GlobalSetupCap iG G (gCompose ρ π) (gDummyAdversary n _ _ _) C Z) :
    (gAbsorbHybrid C ρ Z).IsPPT sub (sub.sum net₁) iG ∧
      GlobalExecCap sub net₁ (sub.sum net₁) iG G π (gDummyAdversary n _ _ _) C
        (gAbsorbHybrid C ρ Z) := by
  rw [GlobalParentCap, gAbsorbAdversary_dummy] at hρZ
  have hG' := (globalSetupCap_gCompose_iff iG G ρ π _ C Z).mp hGZ
  rw [gInnerTester, gAbsorbAdversary_dummy] at hG'
  exact ⟨hZ.gAbsorbHybrid_of_reachable hparty hρ C hρZ,
    ⟨globalAdversaryCap_dummy sub (sub.sum net₁) iG C _, hπZ, hG'⟩⟩

end CapTransport

/-! ### 2. Call-bounded environment extraction for `GlobalWitness.of_authWithinCalls` -/

section CallExtraction

variable {I Q ιL : Type} {B : Q → Type} {L : ιL → Type} {P : Set (Caller I)}

/-- Two word oracles agreeing on every encoded `Sum.map id (install P)` query give identical
`runWith` distributions on `lowerWith (rename (install P) prog)`. -/
theorem runWith_lowerWith_rename_eq {α σ : Type}
    (iL : WordInterface L) (iG : WordInterface (Stamped I B)) (rc : ℕ)
    (o₁ o₂ : (iL.sum iG).Channel × List Bool → StateT σ PMF (List Bool))
    (heq : ∀ q : ιL ⊕ (↥P × Q), o₁ ((iL.sum iG).channel (Sum.map id (install P) q),
          (iL.sum iG).request (Sum.map id (install P) q)) =
        o₂ ((iL.sum iG).channel (Sum.map id (install P) q),
            (iL.sum iG).request (Sum.map id (install P) q)))
    (prog : ProbOracleComp (L ⊕ₒ fun x => Stamped I B (install P x)) α) (s : σ) :
    ProbOracleComp.runWith o₁
        (ProbOracleComp.lowerWith (iL.sum iG) rc (rename (B := Stamped I B) L (install P) prog)) s =
      ProbOracleComp.runWith o₂ (ProbOracleComp.lowerWith (iL.sum iG) rc
          (rename (B := Stamped I B) L (install P) prog)) s := by
  have hq (r : ιL ⊕ (Caller I × Q)) (st : σ)
      (hr : o₁ ((iL.sum iG).channel r, (iL.sum iG).request r) =
        o₂ ((iL.sum iG).channel r, (iL.sum iG).request r)) :
      ProbOracleComp.runWith o₁ (ProbOracleComp.lowerWith (iL.sum iG) rc
          (ProbOracleComp.query r)) st =
        ProbOracleComp.runWith o₂ (ProbOracleComp.lowerWith (iL.sum iG) rc
          (ProbOracleComp.query r)) st := by
    simp only [ProbOracleComp.lowerWith, simulate_query, WordInterface.lowerQuery, runWith_map,
      runWith_query, hr]
  induction prog using ProbOracleComp.induction generalizing s with
  | pure _ => rfl
  | sample_bind _ _ ih =>
    simp only [rename, simulate_bind, simulate_sample, lowerWith_bind, lowerWith_sample,
      runWith_bind, runWith_sample]
    exact congrArg (PMF.bind _) (funext fun x => ih x.1 x.2)
  | query_bind q _ ih =>
    rcases q with l | r
    · simp only [rename, simulate_bind, simulate_query, onRight_inl,
        lowerWith_bind, runWith_bind, hq (.inl l) s (heq (.inl l))]
      exact congrArg (PMF.bind _) (funext fun x => ih x.1 x.2)
    · simp only [rename, simulate_bind, simulate_query, onRight_inr, lowerWith_bind, runWith_bind,
        hq (.inr (install P r)) s (heq (.inr r))]
      exact congrArg (PMF.bind _) (funext fun x => ih x.1 x.2)

/-- Uniform polynomial call-count schedule dominating `2 * t ⟨κ, max (c₁ _) (c₂ _), z⟩` across the
support of a strict-PPT auxiliary-input sampler `draw`. -/
theorem exists_poly_call_schedule {c₁ c₂ t : EnvParam → ℕ} {draw : Sampler}
    (hc₁ : ComputableInPolyTime c₁ encEnvParam encUnary)
    (hc₂ : ComputableInPolyTime c₂ encEnvParam encUnary)
    (ht : PolyBounded (fun e => (encEnvParam e).length) t) (hdraw : IsPPTOn encUnary encBits draw) :
    ∃ q : ℕ → ℕ, PolynomiallyBounded q ∧ ∀ κ z, z ∈ (draw κ).eval.support →
      2 * t ⟨κ, max (c₁ ⟨κ, 0, z⟩) (c₂ ⟨κ, 0, z⟩), z⟩ ≤ q κ := by
  have hlen (κ b : ℕ) (z : List Bool) :
      (encEnvParam ⟨κ, b, z⟩).length ≤ 2 * κ + 2 * b + z.length + 2 := by
    enc_len [encEnvParam_apply, encEnvParamFields]
  obtain ⟨aZ, dZ, hZ⟩ := hdraw.length_le
  obtain ⟨a₁, d₁, h₁⟩ := hc₁.polyBounded_length.exists_le
  obtain ⟨a₂, d₂, h₂⟩ := hc₂.polyBounded_length.exists_le
  obtain ⟨aT, dT, hT⟩ := ht.exists_le
  let pZ (κ : ℕ) := aZ * (κ + 1) ^ dZ
  let pR (κ : ℕ) := a₁ * (2 * κ + pZ κ + 3) ^ d₁ + a₂ * (2 * κ + pZ κ + 3) ^ d₂
  let q (κ : ℕ) := 2 * (aT * (2 * κ + 2 * pR κ + pZ κ + 3) ^ dT)
  refine ⟨q, by growth_poly [q, pR, pZ], fun κ z hz => ?_⟩
  have hz' : z.length ≤ pZ κ := by
    simpa only [encUnary_apply, encBits_apply, List.length_replicate] using hZ κ z hz
  have he0 : (encEnvParam ⟨κ, 0, z⟩).length + 1 ≤ 2 * κ + pZ κ + 3 := by
    have := hlen κ 0 z
    omega
  have hc {c : EnvParam → ℕ} {a d : ℕ}
      (h : ∀ e, (encUnary (c e)).length ≤ a * ((encEnvParam e).length + 1) ^ d) :
      c ⟨κ, 0, z⟩ ≤ a * (2 * κ + pZ κ + 3) ^ d :=
    (by simpa only [encUnary_apply, List.length_replicate] using h ⟨κ, 0, z⟩ : _ ≤ _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he0 _))
  have he1 : (encEnvParam ⟨κ, max (c₁ ⟨κ, 0, z⟩) (c₂ ⟨κ, 0, z⟩), z⟩).length + 1 ≤
      2 * κ + 2 * pR κ + pZ κ + 3 := by
    have := hlen κ (max (c₁ ⟨κ, 0, z⟩) (c₂ ⟨κ, 0, z⟩)) z
    have := hc h₁
    have := hc h₂
    dsimp only [pR]
    omega
  exact Nat.mul_le_mul_left 2 ((hT _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he1 _)))

private def installDec [DecidablePred (· ∈ P)] (c₀ : P) (iL : WordInterface L)
    (iG : WordInterface (Stamped I B)) : (iL.sum iG).Channel × List Bool → ιL ⊕ (↥P × Q)
  | (.inl ch, w) => .inl (iL.decodeQuery ch w)
  | (.inr ch, w) =>
    let r := iG.decodeQuery ch w
    .inr (if h : r.1 ∈ P then (⟨r.1, h⟩, r.2) else (c₀, r.2))

private def installLift [DecidablePred (· ∈ P)] (c₀ : P) (iL : WordInterface L)
    (iG : WordInterface (Stamped I B)) (cw : (iL.sum iG).Channel × List Bool) :
    ProbOracleComp (L ⊕ₒ fun x => Stamped I B (install P x)) (List Bool) :=
  match installDec c₀ iL iG cw with
  | .inl l => iL.reply l <$>
      ProbOracleComp.query (spec := L ⊕ₒ fun x => Stamped I B (install P x)) (Sum.inl l)
  | .inr r => iG.reply (install P r) <$>
      ProbOracleComp.query (spec := L ⊕ₒ fun x => Stamped I B (install P x)) (Sum.inr r)

private theorem rename_installLift [DecidablePred (· ∈ P)] (c₀ : P) (iL : WordInterface L)
    (iG : WordInterface (Stamped I B)) (cw : (iL.sum iG).Channel × List Bool) :
    rename (B := Stamped I B) L (install P) (installLift c₀ iL iG cw) =
      (iL.sum iG).reply (Sum.map id (install P) (installDec c₀ iL iG cw)) <$>
        ProbOracleComp.query (Sum.map id (install P) (installDec c₀ iL iG cw)) := by
  dsimp only [installLift, rename]
  cases installDec c₀ iL iG cw <;>
    simp only [simulate_map, simulate_query, onRight_inl, onRight_inr, Sum.map_inl, Sum.map_inr,
      id_eq, WordInterface.sum] <;> rfl

/-- Extract a `2 * t e`-call-bounded `Inside P B` program reproducing `(M_cl.run (bindEnv
(install P) Z κ z)).eval` on every closed machine whose replies fit in `rc`. -/
theorem exists_queryBounded_install_equiv {I Q : Type} {B : Q → Type} {n : ℕ} {X Y AQ AR : Type}
    {P : Set (Caller I)} (c₀ : P) {party : WordPort (Fin n × X) (Option Y)}
    {control : WordPort AQ AR} {iG : WordInterface (Stamped I B)}
    {Z : GlobalEnvironment n X Y AQ AR (Inside P B)}
    (hZ : (bindEnv (B := Stamped I B) (install P) Z).IsPPT party control iG) :
    ∃ t : EnvParam → ℕ, PolyBounded (fun e => (encEnvParam e).length) t ∧
      ∀ (κ rc : ℕ) (z : List Bool), ∃ Zq : ProbOracleComp (execSpec n X Y AQ AR ⊕ₒ Inside P B) Bool,
          OracleComp.IsQueryBounded Zq (2 * t ⟨κ, rc, z⟩) ∧
          ∀ M_cl : Machine OracleSpec.empty (execSpec n X Y AQ AR ⊕ₒ Stamped I B),
            (∀ s ∈ M_cl.init.eval.support,
              RepliesFitOn M_cl WordInterface.empty ((WordInterface.exec party control).sum iG)
                0 rc (fun cw => cw.1.elim) (bindEnv (B := Stamped I B) (install P) Z κ z) s ()) →
            (M_cl.run (bindEnv (B := Stamped I B) (install P) Z κ z)).eval =
              (M_cl.run (rename (B := Stamped I B) _ (install P) Zq)).eval := by
  classical
  let iL := WordInterface.exec party control
  let iE := iL.sum iG
  let emb := Sum.map (id : (Fin n × X) ⊕ AQ → _) (install (Q := Q) P)
  obtain ⟨t, ht, _, _, _, _, M, hM⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hZ
  refine ⟨t, ht, fun κ rc z => ?_⟩
  let run := M.runOracle (t ⟨κ, rc, z⟩) (encEnvParam ⟨κ, rc, z⟩)
  let Zq := Decoder.bool.decode <$> ProbOracleComp.simulate (installLift c₀ iL iG) run
  have hlift (cw : iE.Channel × List Bool) :
      OracleComp.IsQueryBounded (installLift c₀ iL iG cw) 1 := by
    dsimp only [installLift]
    cases installDec c₀ iL iG cw <;>
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  refine ⟨Zq, (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isQueryBounded_simulate_withSamples hlift
        (Turing.MultiTapePTM.isQueryBounded_ptm_runFrom M _ _)), fun M_cl hfits => ?_⟩
  rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  refine PMF.bind_congr_on_support _ _ _ fun s hs => ?_
  let o_cl q st := Machine.closeEval ((M_cl.handle q).run st)
  let o_w (cw : iE.Channel × List Bool) (st : M_cl.State) :=
    (o_cl (emb (installDec c₀ iL iG cw)) st).map fun x =>
      (iE.reply (emb (installDec c₀ iL iG cw)) x.1, x.2)
  have hagree (q : ((Fin n × X) ⊕ AQ) ⊕ (↥P × Q)) :
      o_w (iE.channel (emb q), iE.request (emb q)) =
        iE.encodeOracle o_cl (iE.channel (emb q), iE.request (emb q)) := by
    funext st
    have hdec : emb (installDec c₀ iL iG (iE.channel (emb q), iE.request (emb q))) =
        iE.decodeQuery (iE.channel (emb q)) (iE.request (emb q)) := by
      rcases q with l | ⟨⟨c, hc⟩, u⟩
      · simp [emb, installDec, iE, WordInterface.sum]
      · simp [emb, installDec, iE, WordInterface.sum, install, iG.decodeQuery_request, hc]
    rw [iE.encodeOracle_apply, ← hdec]
  have hlow := runWith_lowerWith_rename_eq iL iG rc o_w (iE.encodeOracle o_cl) hagree (Z κ z) s
  have hfit := (RunFits.of_repliesFitOn_empty (hfits s hs)).runWith_lowerWith
  rw [Machine.closeEval_runFrom, Machine.closeEval_runFrom]
  change PMF.map Prod.fst (ProbOracleComp.runWith o_cl (bindEnv (install P) Z κ z) s) =
    PMF.map Prod.fst (ProbOracleComp.runWith o_cl (rename _ (install P) Zq) s)
  have hL : PMF.map (Decoder.bool.decode ∘ Prod.fst) (ProbOracleComp.runWith o_w
        (encBool <$> ProbOracleComp.lowerWith iE rc (bindEnv (install P) Z κ z)) s) =
      PMF.map Prod.fst (ProbOracleComp.runWith o_cl (bindEnv (install P) Z κ z) s) := by
    uc_norm [runWith_map, Decoder.decode_enc]
    exact congrArg (PMF.map Prod.fst) (hlow.trans hfit)
  have hR : PMF.map Prod.fst (ProbOracleComp.runWith o_cl (rename _ (install P) Zq) s) =
      PMF.map (Decoder.bool.decode ∘ Prod.fst) (ProbOracleComp.runWith o_w run s) := by
    have hren : rename (B := Stamped I B) (execSpec n X Y AQ AR) (install P) Zq =
        Decoder.bool.decode <$> ProbOracleComp.simulate
          (fun cw => iE.reply (emb (installDec c₀ iL iG cw)) <$>
            ProbOracleComp.query (emb (installDec c₀ iL iG cw))) run := by
      simp only [Zq, rename, simulate_map, simulate_simulate]
      exact congrArg (Decoder.bool.decode <$> ·)
        (congrArg (ProbOracleComp.simulate · run) (funext (rename_installLift c₀ iL iG)))
    rw [hren]
    uc_norm [runWith_map, runWith_norm]
  rw [← hL, (hM ⟨κ, rc, z⟩ M_cl.State o_w s).1, ← hR]

/-- Deduce `Computational.Close` between two closed machine families on `bindEnv (install P) Z`
from `ReplyCapOn` on both sides and a call-bounded advantage bound with negligible error on every
polynomially bounded schedule. -/
theorem close_of_queryBounded_advantage {I Q : Type} {B : Q → Type} {n : ℕ} {X Y AQ AR : Type}
    {P : Set (Caller I)} (c₀ : P) {party : WordPort (Fin n × X) (Option Y)}
    {control : WordPort AQ AR} {iG : WordInterface (Stamped I B)}
    {M₁ M₂ : ℕ → Finset (Fin n) → Machine OracleSpec.empty (execSpec n X Y AQ AR ⊕ₒ Stamped I B)}
    {C : Finset (Fin n)} {Z : GlobalEnvironment n X Y AQ AR (Inside P B)} {ε : ℕ → ℕ → ℝ≥0}
    (hZ : (bindEnv (B := Stamped I B) (install P) Z).IsPPT party control iG)
    (hcap₁ : ReplyCapOn M₁ WordInterface.empty ((WordInterface.exec party control).sum iG) C
      (bindEnv (B := Stamped I B) (install P) Z))
    (hcap₂ : ReplyCapOn M₂ WordInterface.empty ((WordInterface.exec party control).sum iG) C
      (bindEnv (B := Stamped I B) (install P) Z))
    (hbound : ∀ (κ q : ℕ) (Zq : ProbOracleComp (execSpec n X Y AQ AR ⊕ₒ Inside P B) Bool),
      OracleComp.IsQueryBounded Zq q →
      Game.advantage ((M₁ κ C).run (rename (B := Stamped I B) _ (install P) Zq)).eval
        ((M₂ κ C).run (rename (B := Stamped I B) _ (install P) Zq)).eval ≤ ε κ q)
    (hneg : ∀ q : ℕ → ℕ, PolynomiallyBounded q → Negligible (fun κ => ε κ (q κ))) :
    Close (fun κ z => (M₁ κ C).run (bindEnv (B := Stamped I B) (install P) Z κ z))
      (fun κ z => (M₂ κ C).run (bindEnv (B := Stamped I B) (install P) Z κ z)) := by
  intro draw hdraw
  obtain ⟨c₁, hc₁, hf₁⟩ := hcap₁
  obtain ⟨c₂, hc₂, hf₂⟩ := hcap₂
  obtain ⟨t, ht, hex⟩ := exists_queryBounded_install_equiv c₀ hZ
  obtain ⟨q, hq, hqle⟩ := exists_poly_call_schedule hc₁ hc₂ ht hdraw
  refine negligible_of_le (hneg q hq) fun κ =>
    Game.advantage_bind_le_of_support _ _ _ fun z hz => ?_
  obtain ⟨Zq, hZq, heq⟩ := hex κ (max (c₁ ⟨κ, 0, z⟩) (c₂ ⟨κ, 0, z⟩)) z
  rw [heq (M₁ κ C) fun s hs =>
        (hf₁ ⟨κ, 0, z⟩ Unit (fun cw => cw.1.elim) () s hs).mono_cap (le_max_left _ _),
      heq (M₂ κ C) fun s hs =>
        (hf₂ ⟨κ, 0, z⟩ Unit (fun cw => cw.1.elim) () s hs).mono_cap (le_max_right _ _)]
  exact hbound κ (q κ) Zq (hZq.mono (hqle κ z hz))

end CallExtraction

/-! ### 3. Echo-doubling and `Close` refutation helpers -/

section EchoHelpers

/-- `bindEnv f` fixes `gEchoFeedbackEnv` because it never queries the global setup. -/
theorem bindEnv_gEchoFeedbackEnv {Q₁ Q₂ : Type} {B : Q₂ → Type} (f : Q₁ → Q₂)
    (n : ℕ) (In Out : Type) : bindEnv (B := B) f (gEchoFeedbackEnv n In Out (fun x => B (f x))) =
      gEchoFeedbackEnv n In Out B := by
  have hiter (k : ℕ) : ∀ w : List Bool,
      rename (B := B) (execSpec n In Out (List Bool) (List Bool)) f
        (OracleComp.iterate k (fun u => ProbOracleComp.query
          (spec := execSpec n In Out (List Bool) (List Bool) ⊕ₒ fun x => B (f x))
          (.inl (.inr u))) w >>= fun _ => pure true) =
      OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec n In Out (List Bool) (List Bool) ⊕ₒ B)
        (.inl (.inr u))) w >>= fun _ => pure true := by
    induction k with
    | zero =>
      intro _
      simp only [OracleComp.iterate_zero, pure_bind, rename, simulate_pure]
    | succ k ih =>
      intro w
      rw [OracleComp.iterate_succ_bind, bind_assoc, rename, simulate_bind,
        simulate_query, onRight_inl, OracleComp.iterate_succ_bind, bind_assoc]
      exact bind_congr fun r => ih r
  exact funext fun κ => funext fun _ => hiter (κ + 1) [true]

/-- `routeAccess` fixes the setup-free `gEchoDoubleAdv`. -/
theorem routeAccess_gEchoDoubleAdv {I Q : Type} {B : Q → Type} {n : ℕ} (D : Set I)
    (owner : I → Option (Fin n)) (U V : Type) :
    routeAccess (fun κ C' => gEchoDoubleAdv n U V (Inside (access D owner C') B) κ C') =
      gEchoDoubleAdv n U V (Stamped I B) :=
  funext fun _ => funext fun _ => congrArg (Machine.mk _ _) (funext fun _ => funext fun _ =>
    simulate_pure _ _)

/-- `ignoreStamp I gEchoDoubleSetup` violates `GlobalSetupCap` on `.environment`-stamped
`gSetupEchoFeedbackEnv` whenever `iG` preserves reply bit lengths at `.environment`. -/
theorem not_globalSetupCap_ignoreStamp_echo {I : Type} {n : ℕ} {In Out NQ NR : Type}
    (iG : WordInterface (Stamped I (netSpec (List Bool) (List Bool))))
    (hlen : ∀ u r, (iG.reply (.environment, u) r).length = r.length)
    (π : GlobalProtocol n In Out NQ NR (Stamped I (netSpec (List Bool) (List Bool))))
    (C : Finset (Fin n)) :
    ¬ GlobalSetupCap iG (ignoreStamp I gEchoDoubleSetup) π (gDummyAdversary n _ _ _) C
        (bindEnv (B := Stamped I (netSpec (List Bool) (List Bool))) (Prod.mk .environment)
          (gSetupEchoFeedbackEnv n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR))) := by
  let S := Stamped I (netSpec (List Bool) (List Bool))
  have hfwd {ιE : Type} {E : ιE → Type} (M : Machine S E) (k : ℕ) :
      ∀ (w : List Bool) (s : (shareRight M).State),
      Prod.fst <$> (shareRight M).runFrom (rename (B := S) E (Prod.mk .environment)
        (OracleComp.iterate k (fun u => ProbOracleComp.query
          (spec := E ⊕ₒ netSpec (List Bool) (List Bool)) (.inr u)) w >>= fun _ => pure true)) s =
        OracleComp.iterate k (fun u => ProbOracleComp.query (spec := S)
          (Caller.environment, u)) w >>= fun _ => pure true := by
    induction k with
    | zero =>
      intro _ _
      simp only [OracleComp.iterate_zero, pure_bind, rename, simulate_pure]
      rfl
    | succ k ih =>
      intro w s
      rw [OracleComp.iterate_succ_bind, bind_assoc, rename, simulate_bind,
        simulate_query, onRight_inr, Machine.runFrom_bind, Machine.runFrom_query]
      change Prod.fst <$> ((StateT.lift (ProbOracleComp.query (spec := S)
        (Caller.environment, w))).run s >>= _) = _
      rw [StateT.run_lift, bind_assoc, map_bind, OracleComp.iterate_succ_bind, bind_assoc]
      exact bind_congr fun r => by simpa only [pure_bind, rename] using ih r s
  intro hcap
  refine not_replyCapOn_of_echo
    (fun cw : WordInterface.empty.Channel × List Bool => cw.1.elim) (fun κ L s hfit => ?_) hcap
  obtain ⟨sπ, hsπ⟩ := (shareRight (routeCorrupt C (π κ C))).init.eval.support_nonempty
  rw [gAbsorbAdversary_dummy] at hfit
  have hfit' := (RepliesFitOn.bind_sample_iff.mp hfit) sπ hsπ
  dsimp only [bindEnv, gSetupEchoFeedbackEnv] at hfit'
  rw [hfwd] at hfit'
  have hiff := repliesFitOn_echo_iff (M := ignoreStamp I gEchoDoubleSetup κ)
    (iI := WordInterface.empty) (iE := iG) (b := 0) (L := L) (c := 0)
    (o := fun cw : WordInterface.empty.Channel × List Bool => cw.1.elim)
    (fun u => (.environment, u)) (fun _ r => r) (fun _ r => r) (fun _ _ => rfl)
    (fun u r => (hlen u r).trans (Nat.add_zero _).symm)
    (fun _ ⟨⟩ => ⟨.unit, rfl⟩) (κ + 1) κ.succ_pos [true] s ()
  simpa only [List.length_singleton, mul_one, add_zero] using
    hiff.mp (by simpa only [id_map'] using hfit')

/-- Constant distinguishing advantage `1` on empty auxiliary input refutes `Computational.Close`. -/
theorem not_close_of_advantage_one {x y : Run}
    (h : ∀ κ, Game.advantage (x κ []).eval (y κ []).eval = 1) : ¬ Close x y := by
  intro hcl
  have hneg := hcl (fun _ => pure []) (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  have heq : (fun κ => Game.advantage (sampled x (fun _ => pure []) κ)
      (sampled y (fun _ => pure []) κ)) = fun _ => (1 : ℝ≥0) := funext fun κ => by
    simp only [sampled, ProbComp.eval_pure, PMF.pure_bind, h κ]
  exact not_negligible_const one_ne_zero (heq ▸ hneg)

end EchoHelpers

/-! ### 4. `tagFlagSetup` fixtures, certificates, and advantage laws -/

section TagFixtures

/-- Raw Boolean-query/Boolean-reply spec used by `tagFlagSetup`. -/
abbrev tagBoolSpec : Bool → Type := fun _ => Bool

/-- Unit word port for `tagFlagSetup` fixtures. -/
abbrev tagUnitPort : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit

/-- Single-party `Unit → Option Bool` word port for `tagFlagSetup` fixtures. -/
abbrev tagPartyPort : WordPort (Fin 1 × Unit) (Option Bool) :=
  WordPort.party (WordPort.ofDecoder Decoder.unit Decoder.bool)

/-- Raw Boolean word interface for `tagBoolSpec`. -/
abbrev tagBoolI : WordInterface tagBoolSpec :=
  WordInterface.net (WordPort.ofDecoder Decoder.bool Decoder.bool)

/-- Routed inner network port for `tagFlagSetup` fixtures. -/
abbrev tagRoutedPort := tagPartyPort.sum tagUnitPort

/-- Composed outer raw network port for `tagFlagSetup` fixtures. -/
abbrev tagOuterNet := tagUnitPort.sum tagRoutedPort

/-- Composed outer control port for `tagFlagSetup` fixtures. -/
abbrev tagOuterPort := outerNetPort tagPartyPort tagUnitPort tagPartyPort tagUnitPort

/-- Scoped dummy adversary over `tagBoolSpec` with unowned positions. -/
abbrev tagDummyScoped (D : Set Bool) (U V : Type) :
    ScopedAdv D (fun _ => (none : Option (Fin 1))) U V U V tagBoolSpec :=
  fun κ C => gDummyAdversary 1 U V _ κ C

/-- `routeAccess (tagDummyScoped {false} ...)` is reachably reply-bounded. -/
theorem tagDummyScoped_isReachable (iG : WordInterface (Stamped Bool tagBoolSpec)) :
    Machine.IsReachableReplyBounded
      (routeAccess (tagDummyScoped {false} (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)))
      ((WordInterface.net tagRoutedPort).sum iG) (WordInterface.net tagRoutedPort) :=
  (routeAccess_gDummyAdversary (B := tagBoolSpec) (U := RoutedNetQ 1 Unit Unit)
    (V := RoutedNetR Bool Unit) ({false} : Set Bool) (fun _ => none)).symm ▸
    (Machine.isReplyBounded_gDummyAdversary 1 tagRoutedPort iG).isReachableReplyBounded

private theorem isPPTFamily_unit {n : ℕ} {ιJ ιE : Type} {J : ιJ → Type} {E : ιE → Type}
    {iJ : WordInterface J} {iE : WordInterface E}
    (h : ∀ q : ιE, StateT Unit (ProbOracleComp J) (E q))
    (hh : IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (n := n) (fun _ _ => ⟨Unit, pure (), h⟩) iJ iE
        (fun _ _ => punitWordCodec) x.1 (Prod.fst x.2) (Prod.snd x.2))) :
    Machine.IsPPTFamily (n := n) (fun _ _ => ⟨Unit, pure (), h⟩) iJ iE :=
  ⟨{ codec := fun _ _ => punitWordCodec
     init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => by
       simp only [map_pure]
       rfl
     handle := hh, normalize := .const [], growth := fun _ _ => 0, growth_poly := .const 0
     preserve := fun _ _ _ _ hr => by
       obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
       exact Nat.zero_le _ }⟩

private theorem computable_call_replyBound (n : ℕ) (Ch : Type) [Finite Ch] :
    ComputableInPolyTime (fun x : PPTParam n × (Ch × List Bool) × List Bool => x.1.replyBound)
      (encHandlerCall (encPPTParam n) (encFinite Ch) encBits) encUnary := by
  unfold encHandlerCall
  exact (by fun_prop : ComputableInPolyTime PPTParam.replyBound (encPPTParam n) encUnary).comp
    (.fst _ _)

private theorem computable_call_channel (n : ℕ) (Ch : Type) [Finite Ch] :
    ComputableInPolyTime (fun x : PPTParam n × (Ch × List Bool) × List Bool =>
        Prod.fst (Prod.fst x.2))
      (encHandlerCall (encPPTParam n) (encFinite Ch) encBits) (encFinite Ch) := by
  unfold encHandlerCall
  exact (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.snd _ _))

/-- `tagFlagSetup` is strict PPT over every `WordInterface (Stamped Bool tagBoolSpec)`. -/
theorem tagFlagSetup_isPPT (iG : WordInterface (Stamped Bool tagBoolSpec)) :
    tagFlagSetup.IsPPT iG := by
  have : Finite (Caller Bool) := Finite.of_equiv _ (callerEquiv Bool).symm
  let step : (Caller Bool × Bool) × Bool → List Bool × List Bool := fun ((c, isW), s) =>
    if c = .component false then
      if isW then (iG.reply (c, isW) true, encBool true) else (iG.reply (c, isW) s, encBool s)
    else (iG.reply (c, isW) false, encBool s)
  have harg : ComputableInPolyTime (fun x : PPTParam 0 × (iG.Channel × List Bool) × List Bool =>
        (iG.decodeQuery (Prod.fst (Prod.fst x.2)) (Prod.snd (Prod.fst x.2)),
          Decoder.bool.decode (Prod.snd x.2)))
      (encHandlerCall (encPPTParam 0) (encFinite iG.Channel) encBits)
      (encProd (encFinite (Caller Bool × Bool)) encBool) := by
    unfold encHandlerCall
    exact (iG.computable_fixedDecodeQuery.comp
      ((ComputableInPolyTime.fst _ _).comp (.snd _ _))).prod
      (Decoder.bool.computableInPolyTime.comp ((ComputableInPolyTime.snd _ _).comp (.snd _ _)))
  have hstep : ComputableInPolyTime step
      (encProd (encFinite (Caller Bool × Bool)) encBool) (encProd encBits encBits) := .of_finite _
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder Decoder.bool
    init := (ComputableInPolyTime.const (encBool false)).isPPTOn.congr fun _ => by
      simp only [tagFlagSetup, map_pure]
      rfl
    handle := (hstep.comp harg).isOraclePPTOn.congr fun ⟨_, ⟨ch, w⟩, st⟩ _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        dsimp only [Function.comp_apply, wordHandle, tagFlagSetup, step, StateT.run,
          WordCodec.ofDecoder]
        cases iG.decodeQuery ch w with
        | mk c isW => split_ifs <;> simp only [lowerWith_pure, map_pure])
    normalize := WordCodec.computable_normalize_ofDecoder Decoder.bool
    growth := fun _ _ => 0, growth_poly := .const 0
    preserve := fun _ _ s _ hr => by
      obtain ⟨⟨_, s'⟩, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      change (encBool s').length ≤ (encBool s).length + 0
      cases s <;> cases s' <;> decide }⟩

/-- `tagFlagSetup` is reachably reply-bounded over every stamped interface. -/
theorem tagFlagSetup_isReachable (iG : WordInterface (Stamped Bool tagBoolSpec)) :
    Machine.IsReachableReplyBounded (n := 0) (fun κ _ => tagFlagSetup κ)
      WordInterface.empty iG := by
  let f : (Bool ⊕ Bool) × Bool × Bool → ℕ :=
    fun (c, isW, r) => (iG.reply ((callerEquiv Bool).symm c, isW) r).length
  refine Machine.IsReplyBounded.isReachableReplyBounded
    ⟨fun _ => ∑ x, f x, .const _, fun _ ⟨c, isW⟩ _ ⟨r, _⟩ _ => ?_⟩
  have hle := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ (callerEquiv Bool c, isW, r))
  cases c <;> exact hle

/-- Every single-party `Unit → Option Bool` / `Unit → Unit` machine is reachably reply-bounded. -/
theorem tagProto_isReachable {ιJ : Type} {J : ιJ → Type} (iJ : WordInterface J)
    (M : ℕ → Finset (Fin 1) → Machine J (protocolSpec 1 Unit Bool Unit Unit)) :
    Machine.IsReachableReplyBounded M iJ (WordInterface.protocol tagPartyPort tagUnitPort) :=
  Machine.IsReplyBounded.isReachableReplyBounded ⟨fun _ => 2, .const 2, fun _ q _ ⟨r, _⟩ _ => by
    rcases q with _ | ⟨⟩
    · change (tagPartyPort.reply r).length ≤ 2
      rcases r with _ | (_ | _) <;> decide
    · exact Nat.zero_le 2⟩

/-- `bindTarget (inside {false}) tagIdleProto` is strict PPT over every stamped interface. -/
theorem tagIdleProto_isPPT (iG : WordInterface (Stamped Bool tagBoolSpec)) :
    (bindTarget (B := Stamped Bool tagBoolSpec) (inside ({false} : Set Bool))
      tagIdleProto).IsPPT tagPartyPort tagUnitPort iG := by
  let h : ∀ q : (Fin 1 × Unit) ⊕ Unit, protocolSpec 1 Unit Bool Unit Unit q
    | .inl _ => some false | .inr _ => ()
  have heq : bindTarget (B := Stamped Bool tagBoolSpec) (inside ({false} : Set Bool)) tagIdleProto =
      fun _ _ => ⟨PUnit, pure PUnit.unit, fun q => pure (h q)⟩ :=
    funext fun _ => funext fun _ => congrArg (Machine.mk _ _) (funext fun q => funext fun _ => by
      rcases q with ⟨_, _⟩ | _ <;> exact simulate_pure _ _)
  rw [heq]
  exact Machine.isPPTFamily_punit_pure iG (WordInterface.protocol tagPartyPort tagUnitPort) h
    (fun ch _ => if ch.isLeft then tagPartyPort.reply (some false) else [])
    (fun _ => .const _) fun ch _ => by rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl

/-- `bindTarget (inside {false}) tagWriteProto` is strict PPT over every stamped interface. -/
theorem tagWriteProto_isPPT (iG : WordInterface (Stamped Bool tagBoolSpec)) :
    (bindTarget (B := Stamped Bool tagBoolSpec) (inside ({false} : Set Bool))
      tagWriteProto).IsPPT tagPartyPort tagUnitPort iG := by
  let iOut := WordInterface.protocol tagPartyPort tagUnitPort
  let qW : Caller Bool × Bool := (.component false, true)
  have hq := iG.isOraclePPTOn_lowerWith_query (query := fun _ => qW) (.const _) (.const _)
    (computable_call_replyBound 1 iOut.Channel)
  refine isPPTFamily_unit (h := (bindTarget (B := Stamped Bool tagBoolSpec)
      (inside ({false} : Set Bool)) tagWriteProto 0 ∅).handle) ?_
  refine (IsOraclePPTOn.finite_cases (tagEncoding := encFinite iOut.Channel)
    (branch := fun ch x => match ch with
      | .inl () => (fun _ => (tagPartyPort.reply (some false), ([] : List Bool))) <$>
          (iG.reply qW <$> ProbOracleComp.lowerWith iG x.1.replyBound (ProbOracleComp.query qW))
      | .inr () => pure ([], []))
    (computable_call_channel 1 iOut.Channel) fun ch => ?_).congr
      fun ⟨p, ⟨ch, w⟩, _⟩ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  · rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · exact hq.map (.const _)
    · exact (ComputableInPolyTime.const _).isOraclePPTOn
  · rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · simp only [wordHandle, bindTarget, tagWriteProto, inside, qW, StateT.run,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, punitWordCodec]
      rfl
    · simp only [wordHandle, bindTarget, tagWriteProto, StateT.run, punitWordCodec]
      rfl

/-- `bindOuter (inside E) (tagReadHybrid E i)` is strict PPT over every stamped interface. -/
theorem tagReadHybrid_isPPT (iG : WordInterface (Stamped Bool tagBoolSpec))
    (E : Set Bool) (i : E) :
    (bindOuter (B := Stamped Bool tagBoolSpec) (inside E) (tagReadHybrid E i)).IsPPT
      tagPartyPort tagUnitPort tagPartyPort iG := by
  let iIn := (WordInterface.net tagPartyPort).sum iG
  let iOut := WordInterface.protocol tagPartyPort tagUnitPort
  let qP : (Fin 1 × Unit) ⊕ (Caller Bool × Bool) := .inl (0, ())
  let qG : (Fin 1 × Unit) ⊕ (Caller Bool × Bool) := .inr (.component i.val, false)
  let hlim := computable_call_replyBound 1 iOut.Channel
  have hqP := iIn.isOraclePPTOn_lowerWith_query (query := fun _ => qP) (.const _) (.const _) hlim
  have hqG := iIn.isOraclePPTOn_lowerWith_query (query := fun _ => qG) (.const _) (.const _) hlim
  let mkOut (wG : List Bool) : List Bool × List Bool :=
    (tagPartyPort.reply (some (iG.decodeReply (.component i.val, false) wG)), [])
  have hmk : ComputableInPolyTime mkOut encBits (encProd encBits encBits) :=
    (ComputableInPolyTime.of_finite (encIn := encFinite Bool) (encOut := encProd encBits encBits)
      fun b => (tagPartyPort.reply (some b), [])).comp
      (iG.computable_fixedDecodeReply (.component i.val, false))
  have hdecG (b : Bool) : iG.decodeReply (.component i.val, false) (iIn.reply qG b) = b :=
    iG.decodeReply_reply _ b
  refine isPPTFamily_unit (h := (bindOuter (B := Stamped Bool tagBoolSpec)
      (inside E) (tagReadHybrid E i) 0 ∅).handle) ?_
  refine (IsOraclePPTOn.finite_cases (tagEncoding := encFinite iOut.Channel)
    (branch := fun ch x => match ch with
      | .inl () =>
          (iIn.reply qP <$> ProbOracleComp.lowerWith iIn x.1.replyBound (ProbOracleComp.query qP))
            >>= fun _ => mkOut <$> (iIn.reply qG <$>
              ProbOracleComp.lowerWith iIn x.1.replyBound (ProbOracleComp.query qG))
      | .inr () => pure ([], []))
    (computable_call_channel 1 iOut.Channel) fun ch => ?_).congr
      fun ⟨p, ⟨ch, w⟩, _⟩ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  · rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · exact hqP.bind_with ((hqG.map hmk).preprocess (.fst _ encBits))
    · exact (ComputableInPolyTime.const _).isOraclePPTOn
  · rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · simp only [mkOut, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, hdecG]
      dsimp only [wordHandle, bindOuter, tagReadHybrid, rename, inside, iIn, qP, qG, StateT.run,
        StateT.lift, punitWordCodec, WordInterface.protocol, WordInterface.sum, WordInterface.net]
      simp only [simulate_bind, simulate_query, simulate_pure, onRight_inl, onRight_inr,
        lowerWith_bind, lowerWith_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_apply]
      exact congrArg₂ (· >>= ·) (congrArg (fun j : Fin 1 =>
        ProbOracleComp.lowerWith ((WordInterface.net tagPartyPort).sum iG) p.replyBound
          (ProbOracleComp.query
            (spec := netSpec (Fin 1 × Unit) (Option Bool) ⊕ₒ Stamped Bool tagBoolSpec)
            (Sum.inl (j, ()))))
        (Subsingleton.elim 0 (tagPartyPort.queryDecoder.decode w).1)) rfl
    · simp only [wordHandle, bindOuter, tagReadHybrid, rename, StateT.run, punitWordCodec]
      rfl

/-- One-query environment polling party `0` once and returning `out.getD false`. -/
@[expose] def tagPollEnv (AQ AR : Type) : GlobalEnvironment 1 Unit Bool AQ AR tagBoolSpec :=
  fun _ _ => do
    let out ← ProbOracleComp.query (spec := execSpec 1 Unit Bool AQ AR ⊕ₒ tagBoolSpec)
      (.inl (.inl (0, ())))
    return out.getD false

/-- `.environment`-stamped `tagPollEnv` is strict PPT over every stamped interface. -/
theorem tagPollEnv_bound_isPPT {AQ AR : Type} (adv : WordPort AQ AR)
    (iG : WordInterface (Stamped Bool tagBoolSpec)) :
    (bindEnv (B := Stamped Bool tagBoolSpec) (Prod.mk .environment) (tagPollEnv AQ AR)).IsPPT
      tagPartyPort adv iG := by
  let iE := (WordInterface.exec tagPartyPort adv).sum iG
  let qP : ((Fin 1 × Unit) ⊕ AQ) ⊕ (Caller Bool × Bool) := .inl (.inl (0, ()))
  have hq := iE.isOraclePPTOn_lowerWith_query (query := fun _ => qP) (.const _) (.const _)
    (by fun_prop : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary)
  let dec (w : List Bool) : Bool := (tagPartyPort.replyDecoder.decode w).getD false
  have hdec : ComputableInPolyTime dec encBits encBool :=
    (ComputableInPolyTime.of_finite (encIn := tagPartyPort.reply) (encOut := encBool)
      fun o => o.getD false).comp tagPartyPort.replyDecoder.computableInPolyTime
  have hdecP (r : Option Bool) : tagPartyPort.replyDecoder.decode (iE.reply qP r) = r :=
    tagPartyPort.replyDecoder.decode_enc r
  refine (hq.map hdec).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  simp only [dec, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, hdecP]
  simp only [bindEnv, tagPollEnv, rename, iE, qP, simulate_bind, simulate_query, simulate_pure,
    onRight_inl, lowerWith_bind, lowerWith_pure]

/-- Unscoped two-query environment activating party `0` and reading `(.component false, false)`. -/
@[expose] def tagForgeEnv (AQ AR : Type) :
    GlobalEnvironment 1 Unit Bool AQ AR (Stamped Bool tagBoolSpec) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query
      (spec := execSpec 1 Unit Bool AQ AR ⊕ₒ Stamped Bool tagBoolSpec) (.inl (.inl (0, ())))
    ProbOracleComp.query (spec := execSpec 1 Unit Bool AQ AR ⊕ₒ Stamped Bool tagBoolSpec)
      (.inr (.component false, false))

/-- `tagForgeEnv` is strict PPT over every stamped interface. -/
theorem tagForgeEnv_isPPT {AQ AR : Type} (adv : WordPort AQ AR)
    (iG : WordInterface (Stamped Bool tagBoolSpec)) :
    (tagForgeEnv AQ AR).IsPPT tagPartyPort adv iG := by
  let iE := (WordInterface.exec tagPartyPort adv).sum iG
  let qP : ((Fin 1 × Unit) ⊕ AQ) ⊕ (Caller Bool × Bool) := .inl (.inl (0, ()))
  let qG : ((Fin 1 × Unit) ⊕ AQ) ⊕ (Caller Bool × Bool) := .inr (.component false, false)
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hqP := iE.isOraclePPTOn_lowerWith_query (query := fun _ => qP) (.const _) (.const _) hlim
  have hqG := iE.isOraclePPTOn_lowerWith_query (query := fun _ => qG) (.const _) (.const _) hlim
  have hdec : ComputableInPolyTime (iG.decodeReply (.component false, false)) encBits encBool :=
    (ComputableInPolyTime.of_finite (encIn := encFinite Bool) (encOut := encBool) id).comp
      (iG.computable_fixedDecodeReply (.component false, false))
  have hdecG (b : Bool) : iG.decodeReply (.component false, false) (iE.reply qG b) = b :=
    iG.decodeReply_reply _ b
  refine (hqP.bind_with (second := fun e _ => iG.decodeReply (.component false, false) <$>
      (iE.reply qG <$> ProbOracleComp.lowerWith iE e.replyBound (ProbOracleComp.query qG)))
    ((hqG.map hdec).preprocess (.fst encEnvParam encBits))).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, hdecG, bind_pure]
  simp only [tagForgeEnv, iE, qP, qG, lowerWith_bind]

/-- Stateless adversary issuing one fixed direct setup query `q` and returning `()`. -/
@[expose] def oneQueryAdv {ιG : Type} (GSpec : ιG → Type) (U V : Type) (q : ιG) :
    GlobalAdversary 1 Unit Unit U V GSpec :=
  fun _ _ => ⟨Unit, pure (), fun _ => StateT.lift (do
    let _ ← ProbOracleComp.query (spec := netSpec U V ⊕ₒ GSpec) (.inr q)
    return ())⟩

/-- `oneQueryAdv` is strict PPT over every word interface. -/
theorem oneQueryAdv_isPPT {ιG U V : Type} {GSpec : ιG → Type} (net : WordPort U V)
    (iG : WordInterface GSpec) (q : ιG) : (oneQueryAdv GSpec U V q).IsPPT net tagUnitPort iG := by
  let iIn := (WordInterface.net net).sum iG
  have hq := iIn.isOraclePPTOn_lowerWith_query (query := fun _ => Sum.inr q) (.const _) (.const _)
    (computable_call_replyBound 1 Unit)
  refine isPPTFamily_unit (h := (oneQueryAdv GSpec U V q 0 ∅).handle) ?_
  refine (hq.map (.const (([] : List Bool), ([] : List Bool)))).congr fun ⟨p, ⟨⟨⟩, _⟩, _⟩ _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  simp only [wordHandle, oneQueryAdv, iIn, StateT.run, StateT.lift, lowerWith_bind, lowerWith_pure,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, punitWordCodec]
  rfl

/-- Corruption-gated `ScopedAdv` querying `.component false` iff `0 ∈ C`, else `.adversary`. -/
@[expose] def tagDelegatedAdv (U V : Type) :
    ScopedAdv ({false} : Set Bool) (fun _ => some (0 : Fin 1)) Unit Unit U V tagBoolSpec :=
  fun κ C => oneQueryAdv (Inside (access {false} (fun _ => some 0) C) tagBoolSpec) U V
    (if h : (0 : Fin 1) ∈ C then (⟨.component false, rfl, 0, h, rfl⟩, true)
      else (⟨.adversary, trivial⟩, true)) κ C

/-- `oneQueryAdv` on `(.component false, true)` violates `access {false} owner C` when `.component
false` is not permitted. -/
theorem not_queriesSatisfy_oneQueryAdv {U V : Type} (owner : Bool → Option (Fin 1))
    (C : Finset (Fin 1)) (hnot : Caller.component false ∉ access ({false} : Set Bool) owner C) :
    ¬ ProbOracleComp.QueriesSatisfy
        (Sum.elim (fun _ => True) (fun r => r.1 ∈ access ({false} : Set Bool) owner C))
        (((oneQueryAdv (Stamped Bool tagBoolSpec) U V (.component false, true) 0 C).handle ()).run
          ()) := by
  intro h
  dsimp only [oneQueryAdv, StateT.run, StateT.lift] at h
  rw [bind_assoc] at h
  exact hnot (OracleComp.QueriesSatisfy.liftBind_iff.mp h).1

/-- At `C = {0}`, `routeAccess (tagDelegatedAdv U V)` fails `access {false} (fun _ => none) {0}`. -/
theorem not_queriesSatisfy_tagDelegatedAdv_unowned (U V : Type) :
    ¬ ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => True)
          (fun r => r.1 ∈ access ({false} : Set Bool) (fun _ => none) {(0 : Fin 1)}))
        (((routeAccess (tagDelegatedAdv U V) 0 {(0 : Fin 1)}).handle ()).run ()) := by
  intro h
  dsimp only [routeAccess, routeAccess.atSet, bindAdv, tagDelegatedAdv, oneQueryAdv, StateT.run,
    StateT.lift] at h
  simp only [bind_assoc, rename, simulate_bind, simulate_query, onRight_inr, install] at h
  have hm := (OracleComp.QueriesSatisfy.liftBind_iff.mp h).1
  simp [access] at hm

/-- Silent single-party protocol over `netSpec (List Bool) (List Bool)` for echo examples. -/
@[expose] def tagSilentBitsProto :
    GlobalProtocol 1 Unit Bool Unit Unit (netSpec (List Bool) (List Bool)) :=
  fun _ _ => ⟨PUnit, pure PUnit.unit, fun q => pure (match q with | .inl _ => none | .inr _ => ())⟩

/-- `tagSilentBitsProto` is strict PPT. -/
theorem tagSilentBitsProto_isPPT :
    tagSilentBitsProto.IsPPT tagPartyPort tagUnitPort
      (WordInterface.net (WordPort.ofDecoder Decoder.bits Decoder.bits)) :=
  Machine.isPPTFamily_punit_pure _ (WordInterface.protocol tagPartyPort tagUnitPort)
    (fun q => match q with | .inl _ => none | .inr _ => ())
    (fun ch _ => if ch.isLeft then tagPartyPort.reply none else [])
    (fun _ => .const _) fun ch _ => by rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl

/-- Zero-error `authWithinCalls` indistinguishability of `tagWriteProto` and `tagIdleProto` against
the scoped dummy simulator. -/
theorem tagWrite_indist_zero
    (P : ℕ → ℕ → AuthTest 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
      tagBoolSpec ({false} : Set Bool) (fun _ => none) → Prop) :
    Game.IndistinguishableWithin (authDummyGame (fun _ => none) tagFlagSetup tagWriteProto)
      (authGame (fun _ => none) tagFlagSetup tagIdleProto
        (gDummyAdversary 1 _ _ (Stamped Bool tagBoolSpec))) P (fun _ _ => 0) := by
  intro κ _ test _
  dsimp only [authDummyGame, authGame, gGame]
  rw [gExec_tagWrite_eq_tagIdle, Game.advantage_self]

/-- Unscoped `tagForgeEnv` distinguishes `tagWriteProto` from `tagIdleProto` with advantage `1`
against every simulator `S` at `C = ∅`. -/
theorem gAdvantage_tagForge_eq_one
    (S : GlobalExecAdversary 1 Unit Bool Unit Unit (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
      (Stamped Bool tagBoolSpec)) (κ : ℕ) :
    let Z := tagForgeEnv (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
    Game.advantage
      (GlobalExec tagFlagSetup
        (bindTarget (B := Stamped Bool tagBoolSpec) (inside ({false} : Set Bool)) tagWriteProto)
        (gDummyAdversary 1 _ _ _) ∅ Z κ []).eval
      (GlobalExec tagFlagSetup
        (bindTarget (B := Stamped Bool tagBoolSpec) (inside ({false} : Set Bool)) tagIdleProto)
        S ∅ Z κ []).eval = 1 := by
  intro Z
  have hp : ∀ {m : Type → Type} [Monad m] {α : Type} (x : α),
      (pure x : StateT Unit m α) () = pure (x, ()) := fun _ => rfl
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm ?_ ?_ <;>
  · dsimp only [GlobalExec, Z]
    rw [Machine.eval_run_eq_bind_closeEval]
    uc_norm [tagForgeEnv, gExecMachine, Machine.comp, gLiftAdversary, shareRight, routeCorrupt,
      bindTarget, tagWriteProto, tagIdleProto, tagFlagSetup, inside, StateT.run, StateT.lift, hp,
      simulate_bind, simulate_query, simulate_pure, Equiv.prodAssoc_apply, Finset.notMem_empty,
      ↓reduceIte, Bool.false_eq_true, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    rintro _ ⟨_, ⟨_, _, rfl⟩, rfl⟩
    rfl

end TagFixtures

end Cslib.Crypto.Protocols.UC.AuthGlobalExecCut.Internal
