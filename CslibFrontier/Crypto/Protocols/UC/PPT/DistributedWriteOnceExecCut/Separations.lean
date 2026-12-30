/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.DistributedWriteOnceExecCut
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.DistributedWriteOnceComposition
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCut.Separations
import CslibFrontier.Crypto.Protocols.UC.PPT.EchoSeparation
import CslibFrontier.Crypto.Protocols.UC.PPT.ExecCutShared
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Separations and non-vacuity witnesses for `DistributedWriteOnceExecCut`

Original library results (no cited theorem) in this library's
fixed-`n`-party (`n ≥ 1`), single-session, pull-only, snapshot adaptive-corruption, uniform
strict-PPT word-port UC model. Reuses `EchoSeparation`, `ExecCutShared`,
`AdaptiveExecCut.Separations`, and `DistWriteOnceSepInternal` directly.

## Main results

* `not_isPPT_toWriteOnceAdaptiveHybrid_nonErasing`, `not_isPPT_toWriteOnceAdaptive_nonErasing`.
* `exists_distWriteOnce_outer_echoDouble_separation`.
* `exists_distWriteOnce_erasing_vs_nonErasing_execCut_separation`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Computational

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM AdaptiveProfile
open scoped NNReal

/-! ### 1. `.nonErasing` unconditionally refutes `IsPPT` -/

private theorem not_view_le_nonErasing {n : ℕ} {In Out PS NS : Type}
    (i₀ : Fin n) (x₀ : In) (ps₀ : PS) (ns₀ : NS)
    (eI : In ↪ List Bool) (eO : Out ↪ List Bool) (eP : PS ↪ List Bool) (B : ℕ)
    (hle : ∀ s : DistWriteOnceState n In Out PS NS,
      (encDistributedWriteOnceView In Out PS eI eO eP
        ⟨(s.inner.parties i₀).state, some (s.inner.parties i₀).initRecord,
          some (s.tapes i₀)⟩).length ≤ B) : False := by
  let eR := encPartyActivationRecord In Out PS eI eO eP
  have hlist (l : List (PartyActivationRecord In Out PS)) : l.length ≤ (encList eR l).length := by
    induction l with
    | nil => exact le_rfl
    | cons _ _ ih => enc_len
  let tp := List.replicate (B + 1) (PartyActivationRecord.mk x₀ (none : Option Out) [] ps₀)
  have h := hle ⟨⟨fun _ => ⟨ps₀, ⟨ps₀, []⟩⟩, ns₀⟩, fun _ => tp⟩
  have ht : B + 1 ≤ (encList eR tp).length := (List.length_replicate ..).symm.trans_le (hlist tp)
  change (encProd eP (encProd (encSilentOption (encPartyInitRecord PS eP))
    (encSilentOption (encList eR))) (ps₀, some ⟨ps₀, []⟩, some tp)).length ≤ B at h
  have hs : (encList eR tp).length ≤ (encSilentOption (encList eR) (some tp)).length :=
    Nat.le_succ _
  simp only [length_encProd] at h
  omega

/-- `ρ.toWriteOnceAdaptiveHybrid .nonErasing` never satisfies `AdaptiveHybridProtocol.IsPPT`: its
unbounded per-party activation tape violates the state-independent `view_le` bound. -/
theorem not_isPPT_toWriteOnceAdaptiveHybrid_nonErasing
    {n : ℕ} {In Out NetQ NetR SubIn SubOut : Type}
    (ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    {eI : In ↪ List Bool} (dI : Decoder eI) {eO : Out ↪ List Bool} (dO : Decoder eO)
    {eP : ρ.PartyState ↪ List Bool} (dP : Decoder eP) :
    ¬ (ρ.toWriteOnceAdaptiveHybrid .nonErasing).IsPPT party net subParty
      (distributedWriteOnceViewDecoder dI dO dP) := fun ⟨c⟩ =>
  let ⟨ns₀, _⟩ := (ρ.initNet 0).eval.support_nonempty
  not_view_le_nonErasing (party.queryDecoder.decode []).1 (dI.decode []) (dP.decode []) ns₀
    eI eO eP (c.viewBound 0) fun s => c.view_le 0 _ s

/-- `P.toWriteOnceAdaptive .nonErasing` never satisfies `AdaptiveProtocol.IsPPT`: its unbounded
per-party activation tape violates the state-independent `view_le` bound. -/
theorem not_isPPT_toWriteOnceAdaptive_nonErasing {n : ℕ} {In Out NetQ NetR : Type}
    (P : DistributedProtocol n In Out NetQ NetR)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    {eI : In ↪ List Bool} (dI : Decoder eI) {eO : Out ↪ List Bool} (dO : Decoder eO)
    {eP : P.PartyState ↪ List Bool} (dP : Decoder eP) :
    ¬ (P.toWriteOnceAdaptive .nonErasing).IsPPT party net
      (distributedWriteOnceViewDecoder dI dO dP) := fun ⟨c⟩ =>
  let ⟨ns₀, _⟩ := (P.initNet 0).eval.support_nonempty
  not_view_le_nonErasing (party.queryDecoder.decode []).1 (dI.decode []) (dP.decode []) ns₀
    eI eO eP (c.viewBound 0) fun s => c.view_le 0 _ s

/-! ### 2. Outer-network echo-doubling separation -/

private abbrev uPort : WordPort Unit Unit := WordPort.ofDecoder .unit .unit
private abbrev ubPort : WordPort Unit Bool := WordPort.ofDecoder .unit .bool
private abbrev dUnitWO := distributedWriteOnceViewDecoder Decoder.unit Decoder.unit Decoder.unit
private abbrev dUBWO := distributedWriteOnceViewDecoder Decoder.unit Decoder.bool Decoder.unit

private def pureUnitHybrid (n : ℕ) {NQ NR : Type} (f : NQ → NR) :
    DistributedHybridProtocol n Unit Unit NQ NR Unit Unit :=
  { PartyState := Unit, NetState := Unit, initParty := fun _ _ => pure ()
    initNet := fun _ => pure (), onInput := fun _ _ _ s => pure (none, s)
    onNet := fun _ q _ => pure (f q, ()) }

private theorem pureUnitHybrid_isWriteOncePPT (n : ℕ) {NQ NR : Type} (net : WordPort NQ NR)
    (f : NQ → NR) (hf : ComputableInPolyTime f net.query net.reply) :
    (pureUnitHybrid n f).IsWriteOncePPT uPort net uPort .unit := ⟨{
  encNS := encUnit, netDecoder := .unit
  initParty_ppt := fun _ => (ComputableInPolyTime.const ((), [])).isPPTOn
  initNet_ppt := (ComputableInPolyTime.const ()).isPPTOn
  onInput_ppt := (ComputableInPolyTime.const (DistInputOut.mk none () () [])).isOraclePPTOn.of_eq
    fun _ => rfl
  onNet_ppt := ((hf.comp (by realize_ppt : ComputableInPolyTime DistNetArg.query
    (encDistNetArg NQ Unit net.query encUnit) net.query)).prod (.const ())).isPPTOn
  onCorrupt_poly := .const (), inBound := fun _ _ => 0, inBound_poly := by growth_poly
  onInput_le := fun _ _ _ _ _ _ hr =>
    OracleComp.eq_of_mem_supportWith_pure hr ▸ ⟨le_rfl, le_rfl⟩
  netGrowth := fun _ _ => 0, netGrowth_poly := by growth_poly, onNet_le := fun _ _ _ _ _ => le_rfl
  corruptGrowth := fun _ => 0, corruptGrowth_poly := by growth_poly
  onCorrupt_le := fun _ _ _ => le_rfl }⟩

/-- Outer-network echo-doubling separation (both `PartyMemory` and `CorruptionMode` values, any
subroutine `σ`): a stateless `IsWriteOncePPT` outer hybrid doubling `.net (.inl w)` has exact
reply-cap threshold `2 ^ (κ + 1) + 3 ≤ L`, refuting `AdaptiveParentCap`, `AdaptiveProtocolCap`,
`AdaptiveHasPolyRequestCost`, and `execCut.Tests` while `(all oN).withAdversaryCap` accepts. -/
theorem exists_distWriteOnce_outer_echoDouble_separation
    {n : ℕ} [NeZero n] {NQ NR V₁ : Type} (mode : CorruptionMode) (mem : PartyMemory)
    (σ : AdaptiveProtocol n Unit Unit NQ NR V₁) (nq : WordPort NQ NR)
    {eV₁ : V₁ ↪ List Bool} (dV₁ : Decoder eV₁) {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n)))) :
    let uP := WordPort.ofDecoder Decoder.unit Decoder.unit
    let bits := WordPort.ofDecoder Decoder.bits Decoder.bits
    let pP : WordPort (Fin n × Unit) (Option Unit) := uP.party
    ∃ (ρ : DistributedHybridProtocol n Unit Unit (List Bool) (List Bool) Unit Unit)
      (eP : ρ.PartyState ↪ List Bool) (dP : Decoder eP)
      (Z : AdaptiveEnvironment n Unit Unit (AdaptiveNetQ n Unit (List Bool ⊕ RoutedNetQ n Unit NQ))
        (AdaptiveNetR Unit (List Bool ⊕ RoutedNetR Unit NR)
          (AdaptiveHybridView (DistributedWriteOnceView Unit Unit ρ.PartyState) V₁))),
      let dV := distributedWriteOnceViewDecoder Decoder.unit Decoder.unit dP
      let oN := adaptiveOuterNetPort pP bits pP nq dV dV₁
      let ρWO := ρ.toWriteOnceAdaptiveHybrid mem
      let D := adaptiveDummyAdversary (In := Unit) (Out := Unit)
        (View := AdaptiveHybridView (DistributedWriteOnceView Unit Unit ρ.PartyState) V₁)
        C₀ (List Bool ⊕ RoutedNetQ n Unit NQ) (List Bool ⊕ RoutedNetR Unit NR)
      ρ.IsWriteOncePPT uP bits uP dP ∧ ρ.SubRequestCostBounded uP uP ∧
      (steadyExecCut mode pP (bits.sum (pP.sum nq)) (adaptiveHybridViewDecoder dV dV₁) oN
        (composeAdaptive ρWO σ)).Eligible oN D ∧
      ((all oN).withAdversaryCap pP oN).Tests pP oN D Z ∧
      (∀ (κ b L : ℕ) (z : List Bool) (St : Type)
        (o : WordInterface.empty.Channel × List Bool → StateT St PMF (List Bool)) (sO : St)
        (s₀ : (adaptiveRouter mode (composeAdaptive ρWO σ) κ (C₀ κ)).State),
        RepliesFitOn (adaptiveRouter mode (composeAdaptive ρWO σ) κ (C₀ κ)) .empty
          (WordInterface.adaptiveExec pP oN) b L o (Z κ z) s₀ sO ↔ 2 ^ (κ + 1) + 3 ≤ L) ∧
      ¬ AdaptiveParentCap mode C₀ ρWO pP bits pP nq dV dV₁ Z ∧
      ¬ AdaptiveHasPolyRequestCost pP oN Z ∧
      ¬ AdaptiveProtocolCap mode pP (bits.sum (pP.sum nq)) (adaptiveHybridViewDecoder dV dV₁)
        (composeAdaptive ρWO σ) D Z ∧
      ¬ (execCut mode pP (bits.sum (pP.sum nq)) (adaptiveHybridViewDecoder dV dV₁) oN
        (composeAdaptive ρWO σ)).Tests pP oN D Z := by
  intro uP bits pP
  let oNet := adaptiveOuterNetPort pP bits pP nq dUnitWO dV₁
  let ρ := pureUnitHybrid n (fun w : List Bool => w ++ w)
  let ρWO := ρ.toWriteOnceAdaptiveHybrid mem
  have hρ := pureUnitHybrid_isWriteOncePPT n bits (fun w => w ++ w) (by realize_ppt)
  let toB : AdaptiveNetR Unit (List Bool ⊕ RoutedNetR Unit NR)
      (AdaptiveHybridView (DistributedWriteOnceView Unit Unit Unit) V₁) → List Bool :=
    fun | .net (.inl u) => u | _ => []
  let step (w : List Bool) := toB <$> ProbOracleComp.query
    (spec := adaptiveProtocolSpec n Unit Unit (List Bool ⊕ RoutedNetQ n Unit NQ)
      (List Bool ⊕ RoutedNetR Unit NR)
      (AdaptiveHybridView (DistributedWriteOnceView Unit Unit Unit) V₁)) (.inr (.net (.inl w)))
  let Z : AdaptiveEnvironment n Unit Unit _ _ := fun κ _ =>
    OracleComp.iterate (κ + 1) step [true] >>= fun _ => pure true
  have hZ : Z.IsPPT pP oNet := isOraclePPTOn_echoLoop (WordInterface.adaptiveExec pP oNet) (.inr ())
    (fun w => true :: true :: false :: w)
    (fun u => if u.headD false && u.tail.headD false && !u.tail.tail.headD false then
      u.tail.tail.tail else []) (by realize_ppt) (by realize_ppt)
    (fun u => by split_ifs <;> simp only [List.length_tail, List.length_nil] <;> omega)
    step fun b w => by
      simp only [step, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
        ProbOracleComp.simulate_query, WordInterface.lowerQuery, Functor.map_map]
      refine congrArg (· <$> _) (funext fun r => ?_)
      rcases r.take b with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩ <;> rfl
  have hiff {ιI : Type} {I' : ιI → Type} (iI : WordInterface I')
      (M : Machine I' (adaptiveProtocolSpec n Unit Unit _ _ _))
      (hM : ∀ w s, ∃ s', (M.handle (.inr (.net (.inl w)))).run s = pure (.net (.inl (w ++ w)), s'))
      (κ b L : ℕ) (St : Type) (o : iI.Channel × List Bool → StateT St PMF (List Bool))
      (sO : St) (s₀ : M.State) :
      RepliesFitOn M iI (WordInterface.adaptiveExec pP oNet) b L o (Z κ []) s₀ sO ↔
        2 ^ (κ + 1) + 3 ≤ L := by
    simpa only [List.length_singleton, mul_one] using repliesFitOn_echo_iff (M := M) (iI := iI)
      (iE := WordInterface.adaptiveExec pP oNet) (b := b) (L := L) (c := 3) (o := o)
      (fun w => .inr (.net (.inl w))) (fun _ => toB) (fun _ u => .net (.inl u))
      (fun _ _ => rfl) (fun _ _ => rfl) hM (κ + 1) (Nat.succ_pos κ) [true] s₀ sO
  have hiffR (κ b L : ℕ) (_ : List Bool) := hiff .empty
    (adaptiveRouter mode (composeAdaptive ρWO σ) κ (C₀ κ)) (fun _ _ => ⟨_, rfl⟩) κ b L
  have hnotPar : ¬ AdaptiveParentCap mode C₀ ρWO pP bits pP nq dUnitWO dV₁ Z :=
    not_replyCapOn_of_echo (fun _ _ => PMF.pure ([], ())) fun κ L s₀ hf =>
      Nat.le_of_add_right_le ((hiff (WordInterface.adaptiveExec pP (pP.adaptiveNet nq dV₁))
        (absorbAdaptiveMachine mode (C₀ κ) ρWO κ) (fun _ _ => ⟨_, rfl⟩) κ 0 L Unit _ () s₀).mp hf)
  have hnotP : ¬ AdaptiveProtocolCap mode pP (bits.sum (pP.sum nq))
      (adaptiveHybridViewDecoder dUnitWO dV₁) (composeAdaptive ρWO σ)
      (adaptiveDummyAdversary C₀ _ _) Z :=
    not_replyCapOn_of_echo (fun q => q.1.elim) fun κ L s₀ hf => by
      rw [absorbAdaptiveAdversary_dummy] at hf
      exact Nat.le_of_add_right_le ((hiffR κ 0 L [] Unit _ () s₀).mp hf)
  exact ⟨ρ, encUnit, .unit, Z, hρ, ⟨fun _ _ => 0, .const 0, fun _ _ _ _ _ => .pure _ 0⟩,
    ⟨Machine.isPPTFamily_id (WordInterface.net oNet), hC₀, steadyAdversaryAdmissible_dummy 0 oNet⟩,
    ⟨hZ, trivial, adaptiveAdversaryCap_dummy pP oNet C₀ Z⟩, hiffR, hnotPar,
    fun hrc => hnotPar (adaptiveParentCap_of_requestCost mode hC₀ dUnitWO dV₁
      (WordPort.computable_partyIndex uP) (hρ.toWriteOnceAdaptiveHybrid mem) hrc),
    hnotP, fun ⟨_, _, h⟩ => hnotP h⟩

/-! ### 3. Sharp `.erasing` vs. `.nonErasing` `execCut` separation -/

section ErasingVsNonErasing

open DistWriteOnceSepInternal

private noncomputable abbrev sepONet :=
  adaptiveOuterNetPort (ubPort.party (n := 2)) uPort uPort.party uPort dUBWO dUnitWO

private theorem isPPTOn_unifFin_one {α : Type} (e : α ↪ List Bool) :
    IsPPTOn e (encFinBinary 1) (fun _ => ProbComp.unifFin 1) :=
  ((isPPTOn_uniform_bool e).map (ComputableInPolyTime.of_finite
    (fun b : Bool => if b then (0 : Fin 2) else 1))).congr fun _ => by
      ext k
      rw [ProbComp.eval_map, PMF.map_apply, ProbComp.eval_uniform, ProbComp.eval_unifFin,
        tsum_fintype]
      fin_cases k <;> simp [PMF.uniformOfFintype_apply]

open ProbOracleComp in
private theorem finiteNet_ppt_and_rc {NS : Type} [Finite NS] {eNS : NS ↪ List Bool}
    (dNS : Decoder eNS) (ns₀ : NS)
    (step : Fin 2 → NS → ProbOracleComp (ownPartySpec Unit Unit) (Option Bool × Unit × NS))
    (hbr : ∀ i ns, (∃ o ns', step i ns = pure (o, (), ns')) ∨
      ∃ g : Fin 2 → Option Bool × NS, step i ns =
        sample (ProbComp.unifFin 1) >>= fun k => pure ((g k).1, (), (g k).2))
    (hNS : ∀ ns, (eNS ns).length ≤ 2) :
    let ρ : DistributedHybridProtocol 2 Unit Bool Unit Unit Unit Unit :=
      { PartyState := Unit, NetState := NS, initParty := fun _ _ => pure ()
        initNet := fun _ => pure ns₀, onNet := fun _ _ s => pure ((), s)
        onInput := fun _ i _ (_, ns) => step i ns }
    ρ.IsWriteOncePPT ubPort uPort uPort .unit ∧ ρ.SubRequestCostBounded ubPort uPort := by
  let eA := encDistInputArg 2 Unit Unit NS encUnit encUnit eNS
  let eO := encDistInputOut Bool Unit NS encBool encUnit eNS
  have hoL (o : Option Bool) : (encSilentOption encBool o).length ≤ 2 := by
    rcases o with _ | (_ | _) <;> decide
  have hcL (k : Fin 2) : (encUnifTranscript [⟨1, k⟩]).length ≤ 10 := by fin_cases k <;> decide
  have hns' (ns' ns : NS) : (eNS ns').length ≤ (eNS ns).length + 12 :=
    (hNS ns').trans ((by decide : 2 ≤ 12).trans (Nat.le_add_left _ _))
  refine ⟨⟨{
    encNS := eNS, netDecoder := dNS, initNet_ppt := (ComputableInPolyTime.const ns₀).isPPTOn
    initParty_ppt := fun _ => (ComputableInPolyTime.const ((), [])).isPPTOn
    onInput_ppt := by
      classical
      let _ := Fintype.ofFinite NS
      have htag : ComputableInPolyTime (fun a : DistInputArg 2 Unit Unit NS =>
          (a.party, a.netState)) eA (encProd (encFinEnum (Fin 2)) eNS) := by realize_ppt
      refine (IsOraclePPTOn.finite_cases (tagEncoding := encProd (encFinEnum (Fin 2)) eNS)
        (branch := fun t (a : DistInputArg 2 Unit Unit NS) => DistInputOut.ofTuple <$>
          lowerWith (WordInterface.net (ownPartyPort uPort)) a.param.replyBound
            (recordOracleCoins (step t.1 t.2))) htag fun ⟨i, ns⟩ => ?_).of_eq fun _ => rfl
      rcases hbr i ns with ⟨o, ns', heq⟩ | ⟨g, heq⟩
      · exact (ComputableInPolyTime.const (DistInputOut.mk o () ns' [])).isOraclePPTOn.of_eq
          fun _ => heq ▸ rfl
      · exact (((isPPTOn_unifFin_one eA).map (ComputableInPolyTime.of_finite (encOut := eO)
          fun k => ⟨(g k).1, (), (g k).2, [⟨1, k⟩]⟩)).isOraclePPTOn).of_eq fun _ => by
            simp only [heq, recordOracleCoins, recordOracleCoinsFrom_bind,
              recordOracleCoinsFrom_sample_unifFin, recordOracleCoinsFrom_pure, lowerWith_bind,
              lowerWith_sample, lowerWith_pure, sample_bind, sample_pure, map_eq_pure_bind,
              bind_assoc, pure_bind, List.nil_append, DistInputOut.ofTuple]
    onNet_ppt := (by realize_ppt : ComputableInPolyTime (fun a : DistNetArg Unit NS =>
      ((), a.netState)) (encDistNetArg Unit NS encUnit eNS) (encProd encUnit eNS)).isPPTOn
    onCorrupt_poly := .const (), inBound := fun _ _ => 12, inBound_poly := by growth_poly
    onInput_le := fun _ i _ ⟨⟩ ns _ hr => by
      dsimp only [StateT.run] at hr
      rcases hbr i ns with ⟨o, ns', heq⟩ | ⟨g, heq⟩ <;> rw [heq] at hr
      · rw [OracleComp.eq_of_mem_supportWith_pure hr]
        exact ⟨(hoL o).trans (by decide), hns' ns' ns⟩
      · simp only [recordOracleCoins, recordOracleCoinsFrom_bind,
          recordOracleCoinsFrom_sample_unifFin, recordOracleCoinsFrom_pure, bind_map_left,
          lowerWith_bind, lowerWith_sample, lowerWith_pure, List.nil_append] at hr
        supp_cases hr with ⟨k, _, rfl⟩
        exact ⟨Nat.add_le_add (hoL (g k).1) (hcL k), hns' (g k).2 ns⟩
    netGrowth := fun _ _ => 0, netGrowth_poly := by growth_poly
    onNet_le := fun _ _ _ _ hr => by
      simp only [StateT.run, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
      exact hr ▸ le_rfl
    corruptGrowth := fun _ => 0, corruptGrowth_poly := by growth_poly
    onCorrupt_le := fun _ _ _ => le_rfl
  }⟩, fun _ _ => 0, by growth_poly, fun _ i _ ⟨⟩ ns => by
    dsimp only [StateT.run]
    rcases hbr i ns with ⟨_, _, heq⟩ | ⟨_, heq⟩ <;> rw [heq]
    · exact .pure _ 0
    · exact ((isCostBounded_sample _ _).bind fun _ => .pure _ 0).mono le_rfl⟩

private theorem sepReal_ppt_rc :
    sepReal.IsWriteOncePPT ubPort uPort uPort .unit ∧ sepReal.SubRequestCostBounded ubPort uPort :=
  finiteNet_ppt_and_rc (.option .bool) none (fun i ns => (sepReal.onInput 0 i ()).run ((), ns))
    (fun i ns => by
    fin_cases i <;> rcases ns with _ | b
    · exact .inl ⟨none, none, rfl⟩
    · exact .inl ⟨some b, none, rfl⟩
    · exact .inr ⟨fun k => (some true, some (decide (k.val = 0))), rfl⟩
    · exact .inl ⟨none, some b, rfl⟩) (fun ns => by rcases ns with _ | (_ | _) <;> decide)

private theorem sepIdeal_ppt_rc :
    sepIdeal.IsWriteOncePPT ubPort uPort uPort .unit ∧
      sepIdeal.SubRequestCostBounded ubPort uPort :=
  finiteNet_ppt_and_rc .bool false (fun i ns => (sepIdeal.onInput 0 i ()).run ((), ns))
    (fun i ns => by
    fin_cases i <;> cases ns
    · exact .inl ⟨none, false, rfl⟩
    · exact .inr ⟨fun k => (some (decide (k.val = 0)), false), rfl⟩
    · exact .inl ⟨some true, true, rfl⟩
    · exact .inl ⟨none, true, rfl⟩) (fun ns => by cases ns <;> decide)

private theorem unitSub_isWriteOncePPT : unitSub.IsWriteOncePPT uPort uPort .unit :=
  pureUnitHybrid_isWriteOncePPT 2 uPort id .id'

open List (headD_cons tail_cons isEmpty_append) in
private theorem sepEnv_isPPT : sepEnv.IsPPT ubPort.party sepONet := by
  let iE := WordInterface.adaptiveExec (ubPort.party (n := 2)) sepONet
  let check (w₁ w₀ : List Bool) : Bool :=
    let tpO := dropDelimited (dropDelimited (undelimit (undelimit (undelimit w₁.tail.tail.tail))))
    let coinsW := undelimit (dropDelimited (dropDelimited (undelimit tpO.tail)))
    w₀.headD false && w₁.headD false && !w₁.tail.headD false && w₁.tail.tail.headD false &&
      tpO.headD false && !tpO.tail.isEmpty && !coinsW.isEmpty &&
      (dropDelimited (undelimit coinsW) == if w₀.tail.headD false then encNat 0 else encNat 1)
  have hchk : ComputableInPolyTime (fun z : (EnvParam × List Bool) × List Bool =>
      check (Prod.snd z.1) z.2) (encProd (encProd encEnvParam encBits) encBits) encBool := by
    realize_ppt [check]
  have h3 := iE.isOraclePPTOn_lowerWith_queryBind (lim := fun z : EnvParam × _ => z.1.replyBound)
    (q := fun _ => .inl (.party 0 ())) (k := fun z w₀ => pure (check z.2 w₀))
    (.const (Sum.inl false)) (.const (iE.request (.inl (.party 0 ())))) (by fun_prop)
    (iE.isOraclePPTOn_lowerWith_pure hchk)
  have h2 := iE.isOraclePPTOn_lowerWith_queryBind (lim := EnvParam.replyBound)
    (q := fun _ => .inr (.corrupt 1)) (k := fun _ w₁ => ProbOracleComp.query
      (spec := adaptiveExecSpec 2 Unit Bool _ _) (.inl (.party 0 ())) >>= fun o =>
        pure (check w₁ (iE.reply (.inl (.party 0 ())) o)))
    (.const (Sum.inr ())) (.const (iE.request (.inr (.corrupt 1)))) (by fun_prop) h3
  have h1 := iE.isOraclePPTOn_lowerWith_queryIgnore (fun _ : EnvParam => .inl (.party 1 ()))
    (.const (Sum.inl false)) (.const (iE.request (.inl (.party 1 ())))) (by fun_prop) h2
  have hne (l : List Bool) : (delimit l).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos ((length_delimit l).symm ▸ by omega))
  refine h1.of_eq fun _ => congrArg _ (bind_congr fun _ => bind_congr fun r₁ =>
    bind_congr fun o₀ => congrArg pure ?_)
  rcases o₀ with _ | c
  · rfl
  rcases r₁ with _ | (_ | ⟨⟨⟨⟨⟨⟩, ir, tp⟩, oh⟩, sub⟩, h⟩) | _
  · rfl
  · rfl
  · let eT := encPartyTape Unit Bool Unit encUnit encBool encUnit
    change check (true :: false :: true :: (delimit (delimit (delimit (delimit [] ++
      (delimit _ ++ encSilentOption eT tp)) ++ _) ++ _) ++ _)) (true :: encBool c) =
      (firstLoggedCoin tp == some (if c then 0 else 1))
    simp only [check, headD_cons, tail_cons, undelimit_delimit_append, dropDelimited_delimit_append,
      Bool.not_false, Bool.and_self, Bool.true_and]
    rcases tp with _ | (_ | ⟨⟨⟨⟩, ro, coins, ⟨⟩⟩, ts⟩)
    · rfl
    · rfl
    · rw [show encSilentOption eT (some (⟨(), ro, coins, ()⟩ :: ts)) =
          true :: (delimit (delimit [] ++ (delimit (encSilentOption encBool ro) ++
            (delimit (encUnifTranscript coins) ++ []))) ++ eT ts) from rfl]
      simp only [headD_cons, tail_cons, isEmpty_append, hne, undelimit_delimit_append,
        dropDelimited_delimit_append, Bool.false_and, Bool.not_false, Bool.true_and]
      rcases coins with _ | ⟨⟨k, r⟩, cs⟩
      · rfl
      · rw [show encUnifTranscript (⟨k, r⟩ :: cs) =
            delimit (delimit (encNat k) ++ encNat r.val) ++ encUnifTranscript cs from rfl]
        simp only [isEmpty_append, hne, undelimit_delimit_append, dropDelimited_delimit_append,
          Bool.false_and, Bool.not_false, Bool.true_and, firstLoggedCoin]
        have hb (m : ℕ) : (encNat r.val == encNat m) = (some r.val == some m) :=
          Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, Option.some.injEq,
            encNat.injective.eq_iff])
        cases c <;> exact hb _
  · rfl

private theorem sepEnv_rc : AdaptiveHasPolyRequestCost ubPort.party sepONet sepEnv :=
  let iE := WordInterface.adaptiveExec (ubPort.party (n := 2)) sepONet
  ⟨fun _ => iE.requestCost (.inr (.inl (.party 1 ()))) +
      (iE.requestCost (.inr (.inr (.corrupt 1))) +
        (iE.requestCost (.inr (.inl (.party 0 ()))) + 0)),
    .const _, fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

attribute [local irreducible] distributedWriteOnceViewDecoder adaptiveHybridViewDecoder
  corruptionReportDecoder WordPort.adaptiveNet composeAdaptive adaptiveExec adaptiveRouter

/-- Sharp `.erasing` vs. `.nonErasing` `execCut` separation (reusing `DistWriteOnceSepInternal`):
two `IsWriteOncePPT`, `SubRequestCostBounded` two-party hybrids with `Subsingleton` `PartyState`
achieve `execCut` emulation in `.erasing` mode for every `CorruptionMode` and control port, yet in
`.nonErasing` `.adaptive` mode a 3-query strict-PPT, request-cost-bounded environment gets
acceptance `1` vs. `≤ 1 / 2` (advantage `≥ 1 / 2`), refuting `WithinAuxLen` below `1 / 2`,
`steadyExecCut.withRequestCost → all`, and `execCut → execCut`. -/
theorem exists_distWriteOnce_erasing_vs_nonErasing_execCut_separation :
    let uP := WordPort.ofDecoder Decoder.unit Decoder.unit
    let io := WordPort.ofDecoder Decoder.unit Decoder.bool
    let pP : WordPort (Fin 2 × Unit) (Option Bool) := io.party
    let cNet := uP.sum ((uP.party (n := 2)).sum uP)
    ∃ (ρ₁ ρ₂ : DistributedHybridProtocol 2 Unit Bool Unit Unit Unit Unit)
      (P : DistributedProtocol 2 Unit Unit Unit Unit)
      (e₁ : ρ₁.PartyState ↪ List Bool) (d₁ : Decoder e₁)
      (e₂ : ρ₂.PartyState ↪ List Bool) (d₂ : Decoder e₂)
      (eP : P.PartyState ↪ List Bool) (dP : Decoder eP)
      (Z : AdaptiveEnvironment 2 Unit Bool (AdaptiveNetQ 2 Unit (Unit ⊕ RoutedNetQ 2 Unit Unit))
        (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Unit Unit)
          (AdaptiveHybridView (DistributedWriteOnceView Unit Bool ρ₁.PartyState)
            (DistributedWriteOnceView Unit Unit P.PartyState)))),
      let dH₁ := adaptiveHybridViewDecoder (distributedWriteOnceViewDecoder .unit .bool d₁)
        (distributedWriteOnceViewDecoder .unit .unit dP)
      let dH₂ := adaptiveHybridViewDecoder (distributedWriteOnceViewDecoder .unit .bool d₂)
        (distributedWriteOnceViewDecoder .unit .unit dP)
      let oN₁ := pP.adaptiveNet cNet dH₁
      let oN₂ := pP.adaptiveNet cNet dH₂
      let D := adaptiveDummyAdversary (In := Unit) (Out := Bool)
        (View := AdaptiveHybridView (DistributedWriteOnceView Unit Bool ρ₁.PartyState)
          (DistributedWriteOnceView Unit Unit P.PartyState))
        (fun _ => ∅) (Unit ⊕ RoutedNetQ 2 Unit Unit) (Unit ⊕ RoutedNetR Unit Unit)
      let mk (ρ : DistributedHybridProtocol 2 Unit Bool Unit Unit Unit Unit) (m : PartyMemory) :=
        composeAdaptive (ρ.toWriteOnceAdaptiveHybrid m) (P.toWriteOnceAdaptive m)
      Subsingleton ρ₁.PartyState ∧ Subsingleton ρ₂.PartyState ∧ Subsingleton P.PartyState ∧
      ρ₁.IsWriteOncePPT io uP uP d₁ ∧ ρ₁.SubRequestCostBounded io uP ∧
      ρ₂.IsWriteOncePPT io uP uP d₂ ∧ ρ₂.SubRequestCostBounded io uP ∧ P.IsWriteOncePPT uP uP dP ∧
      (∀ (mode : CorruptionMode) (AQ AR : Type) (ctrl : WordPort AQ AR),
        AdaptiveEmulatesOn mode pP ctrl (execCut mode pP cNet dH₁ ctrl (mk ρ₁ .erasing))
          (execCut mode pP cNet dH₂ ctrl (mk ρ₂ .erasing)) (mk ρ₁ .erasing) (mk ρ₂ .erasing)) ∧
      ((steadyExecCut .adaptive pP cNet dH₁ oN₁ (mk ρ₁ .nonErasing)).withRequestCost pP oN₁).Tests
        pP oN₁ D Z ∧
      (∀ κ z, Game.succProbability (adaptiveExec .adaptive (mk ρ₁ .nonErasing) D Z κ z).eval = 1) ∧
      (∀ κ z S,
        Game.succProbability (adaptiveExec .adaptive (mk ρ₂ .nonErasing) S Z κ z).eval ≤ 1 / 2) ∧
      (∀ κ z S, (1 / 2 : ℝ≥0) ≤
        adaptiveAdvantage .adaptive (mk ρ₁ .nonErasing) (mk ρ₂ .nonErasing) D S Z κ z) ∧
      (∀ S (ε : ℕ → ℕ → ℝ≥0) κ, ε κ 0 < 1 / 2 →
        ¬ Game.IndistinguishableWithin (sampled (adaptiveExec .adaptive (mk ρ₁ .nonErasing) D Z))
          (sampled (adaptiveExec .adaptive (mk ρ₂ .nonErasing) S Z)) WithinAuxLen ε) ∧
      ¬ AdaptiveEmulatesOn .adaptive pP oN₁
        ((steadyExecCut .adaptive pP cNet dH₁ oN₁ (mk ρ₁ .nonErasing)).withRequestCost pP oN₁)
        (all oN₂) (mk ρ₁ .nonErasing) (mk ρ₂ .nonErasing) ∧
      ¬ AdaptiveEmulatesOn .adaptive pP oN₁ (execCut .adaptive pP cNet dH₁ oN₁ (mk ρ₁ .nonErasing))
        (execCut .adaptive pP cNet dH₂ oN₁ (mk ρ₂ .nonErasing))
        (mk ρ₁ .nonErasing) (mk ρ₂ .nonErasing) := by
  let pSt := (steadyExecCut .adaptive ubPort.party (uPort.sum (uPort.party.sum uPort))
    (adaptiveHybridViewDecoder dUBWO dUnitWO) sepONet sepRealWO).withRequestCost
    ubPort.party sepONet
  have h0 (κ) : WithinAuxLen κ 0 (fun _ => pure []) := fun _ _ => by simp_all [ProbComp.eval_pure]
  have hZtest : pSt.Tests ubPort.party sepONet (adaptiveDummyAdversary (fun _ => ∅) _ _) sepEnv :=
    ⟨sepEnv_isPPT, adaptiveExecCap_compose_toWriteOnce_of_requestCost .adaptive .nonErasing dUnitWO
      sepReal_ppt_rc.1 sepReal_ppt_rc.2 (unitSub_isWriteOncePPT.toWriteOnceAdaptive .nonErasing)
      (Machine.isPPTFamily_id _) (.const ∅) (adversaryRequestCostBounded_dummyAdversary 0 _)
      sepEnv_rc, sepEnv_rc⟩
  have hnoSt : ¬ AdaptiveEmulatesOn .adaptive ubPort.party sepONet pSt (all sepONet)
      sepRealWO sepIdealWO := fun h => by
    obtain ⟨S, w⟩ := h (adaptiveDummyAdversary (fun _ => ∅) _ _)
      ⟨Machine.isPPTFamily_id _, .const ∅, steadyAdversaryAdmissible_dummy 0 sepONet⟩
    have hneg := w.close sepEnv hZtest (fun _ => pure []) (ComputableInPolyTime.const []).isPPTOn
    obtain ⟨k, hk⟩ := ((hneg 0).eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 2))).exists
    simp only [pow_zero, one_mul, sampled_eq_eval_empty_of_withinAuxLen_zero _ (h0 k)] at hk
    exact (sep_advantage_ge_half k [] S).not_gt hk
  refine ⟨sepReal, sepIdeal, unitSub, encUnit, .unit, encUnit, .unit, encUnit, .unit, sepEnv,
    inferInstance, inferInstance, inferInstance, sepReal_ppt_rc.1, sepReal_ppt_rc.2,
    sepIdeal_ppt_rc.1, sepIdeal_ppt_rc.2, unitSub_isWriteOncePPT, fun mode _ _ _ A hA => ⟨A, hA,
      fun _ ⟨hZ, cA, ⟨cap, hcp, hfit⟩⟩ => ⟨hZ, cA, cap, hcp, fun e St o sO s hs =>
        RepliesFitOn.of_eval_run_eq (fun prog => by
          simpa only [adaptiveExec_dummyAdversary] using (eval_erasing_eq mode
            (adaptiveDummyAdversary A.initial _ _) (fun _ _ => prog) e.secParam []).symm)
          hs (hfit e St o sO)⟩,
      fun Z _ => close_of_eval_congr (eval_erasing_eq mode A Z) (fun _ _ => rfl)
        (fun _ _ => by simp [negligible_zero])⟩,
    hZtest, sep_real_succ_eq_one, sep_ideal_succ_le_half, sep_advantage_ge_half,
    fun S ε κ hε hInd => ?_, hnoSt,
    fun h => hnoSt (h.mono (fun _ ⟨hp, hi, _⟩ => ⟨hp, hi⟩) (fun _ ⟨hp, _⟩ => ⟨hp, trivial⟩)
      (fun _ _ _ ⟨hz, hc, _⟩ => ⟨hz, hc⟩) (fun _ _ _ _ _ _ ⟨hz, _⟩ => ⟨hz, trivial⟩))⟩
  have ha := hInd κ 0 (fun _ => pure []) (h0 κ)
  simp only [sampled_eq_eval_empty_of_withinAuxLen_zero _ (h0 κ)] at ha
  exact (sep_advantage_ge_half κ [] S).not_gt (ha.trans_lt hε)

/-! ### 4. Closed inline non-vacuity and boundary witnesses -/

private theorem sepReal_erasing_reachable :
    (sepReal.toWriteOnceAdaptiveHybrid .erasing).IsReachableReplyBounded ubPort.party uPort
      uPort.party (encDistributedWriteOnceView Unit Bool Unit encUnit encBool encUnit) :=
  ⟨fun _ => 2, fun _ _ => True, .const 2, fun _ _ _ => trivial, fun _ _ _ _ => trivial,
    fun _ _ _ _ => le_rfl, fun _ q _ _ x _ => match q, x.1 with
      | .inl _, none | .inr _, _ => ⟨Nat.zero_le 2, trivial⟩
      | .inl _, some false | .inl _, some true => ⟨le_rfl, trivial⟩⟩

private theorem unitSub_erasing_reachable :
    (unitSub.toWriteOnceAdaptive .erasing).IsReachableReplyBounded uPort.party uPort
      (encDistributedWriteOnceView Unit Unit Unit encUnit encUnit encUnit) :=
  ⟨fun _ => 2, fun _ _ => True, .const 2, fun _ _ _ => trivial, fun _ _ _ _ => trivial,
    fun _ _ _ _ => le_rfl, fun _ q _ _ x _ => match q, x.1 with
      | .inl _, none | .inr _, _ => ⟨Nat.zero_le 2, trivial⟩
      | .inl _, some () => ⟨Nat.le_succ 1, trivial⟩⟩

/-- Asymptotic non-vacuity on randomized `sepReal` + `unitSub` (both `.erasing` and `.nonErasing`)
and `AdaptiveBoundedEmulation` for `unitSub.toWriteOnceAdaptive .erasing`. -/
private example (mode : CorruptionMode) :
    let subE := unitSub.toWriteOnceAdaptive .erasing
    let cE := composeAdaptive (sepReal.toWriteOnceAdaptiveHybrid .erasing) subE
    let cNet := uPort.sum ((uPort.party (n := 2)).sum uPort)
    let dH := adaptiveHybridViewDecoder dUBWO dUnitWO
    AdaptiveEmulatesOn mode ubPort.party uPort (steadyExecCut mode ubPort.party cNet dH uPort cE)
      (execCut mode ubPort.party cNet dH uPort cE) cE cE ∧
    AdaptiveEmulatesOn mode ubPort.party uPort
      ((steadyExecCut mode ubPort.party cNet dH uPort sepRealWO).withRequestCost ubPort.party uPort)
      ((execCut mode ubPort.party cNet dH uPort sepRealWO).withRequestCost ubPort.party uPort)
      sepRealWO sepRealWO ∧
    AdaptiveBoundedEmulation mode uPort.party uPort uPort dUnitWO uPort dUnitWO subE subE := by
  have hSubP := unitSub_isWriteOncePPT.toWriteOnceAdaptive_erasing_isPPT
    (viewBound := 0) (fun _ => le_rfl)
  have hSubNE := unitSub_isWriteOncePPT.toWriteOnceAdaptive .nonErasing
  have hSubR := unitSub_erasing_reachable
  exact ⟨distWriteOnceCompose_steady_execCut_of_erasing mode uPort sepReal_ppt_rc.1 rfl rfl
      sepReal_erasing_reachable hSubR hSubR (tSub := all _) rfl fun C₀ _ =>
        ⟨adaptiveDummyAdversary C₀ Unit Unit, (Machine.isReplyBounded_id _).isReachableReplyBounded,
          corruptSync_adaptiveDummyAdversary mode C₀ _, ⟨Machine.isPPTFamily_id _, trivial⟩,
          fun _ hz => ⟨hz.1, trivial⟩,
          fun _ _ _ _ => by simp [negligible_zero]⟩,
    distWriteOnceCompose_steady_execCut_of_requestCost mode .nonErasing uPort sepReal_ppt_rc.1
      sepReal_ppt_rc.2 hSubNE hSubNE (tSub := all _) rfl fun C₀ _ =>
        ⟨adaptiveDummyAdversary C₀ Unit Unit, adversaryRequestCostBounded_dummyAdversary 0 _,
          corruptSync_adaptiveDummyAdversary mode C₀ _, ⟨Machine.isPPTFamily_id _, trivial⟩,
          fun _ hz => ⟨hz.1, trivial⟩,
          fun _ _ _ _ => by simp [negligible_zero]⟩,
    ⟨WordPort.computable_partyIndex uPort, hSubP, hSubP, fun A hA =>
      ⟨A, hA, fun _ hz => hz, fun _ _ _ _ => by simp [negligible_zero]⟩⟩⟩

private noncomputable abbrev sepSubNet := (uPort.party (n := 2)).adaptiveNet uPort dUnitWO
private noncomputable abbrev sepSubE := unitSub.toWriteOnceAdaptive .erasing
private abbrev sepSubDummy := adaptiveDummyAdversary (n := 2) (In := Unit) (Out := Unit)
  (View := DistributedWriteOnceView Unit Unit Unit) (fun _ => ∅) Unit Unit
private abbrev sepOutDummy := adaptiveDummyAdversary (n := 2) (In := Unit) (Out := Bool)
  (View := SepView) (fun _ => ∅) SepQ SepR

open DistributedHybridProtocol (distAbsorbBound) in
open DistributedProtocol (distMachineBound) in
/-- Instantiates all three concrete composition theorems on `sepReal` + `unitSub` (checking
premise non-vacuity) and records strict `distAbsorbBound` improvement over
`absorbAdaptiveCheckBound`. -/
private example (mode : CorruptionMode) (mem : PartyMemory) :
    distAbsorbBound 3 (fun _ : Fin 2 => 1) 0 2 0 <
      absorbAdaptiveCheckBound 3 (distMachineBound (fun _ : Fin 2 => 1) 0 2 0) := by
  have hB (κ : ℕ) : sepReal.IsBoundedAt κ (fun _ => 0) 0 1 0 :=
    ⟨fun _ => .pure _ 0, .pure _ 0, fun i _ ⟨⟩ ns => by
      fin_cases i <;> rcases ns with _ | _ <;> first | exact .pure _ 1 |
        exact ((Machine.isQueryBounded_sample (.query _)).bind fun _ => .pure _ 0).mono le_rfl,
      fun _ _ => .pure _ 0⟩
  have hDB (κ : ℕ) : (sepOutDummy.machine κ).IsBounded 1 := by
    simpa using adaptiveDummyAdversary_polyBounded (n := 2) (fun _ => ∅) SepQ SepR κ
  have hSR := unitSub_erasing_reachable
  have hρR := sepReal_erasing_reachable
  have hSub := unitSub_isWriteOncePPT.toWriteOnceAdaptive mem
  have hIdP : sepSubDummy.IsPPT sepSubNet sepSubNet := Machine.isPPTFamily_id _
  have hIdR : sepSubDummy.IsReachableReplyBounded sepSubNet sepSubNet :=
    (Machine.isReplyBounded_id (n := 0) _).isReachableReplyBounded
  have hSy := corruptSync_adaptiveDummyAdversary mode (fun _ => ∅) sepSubE
  have _ := distWriteOnceComposeDummy_withinAuxLen_execCut_of_cuts mode .erasing (C₀ := fun _ => ∅)
    (.const ∅) (.of_erasing rfl) (.of_erasing rfl) sepReal_ppt_rc.1 hIdP hSy (δ := fun _ _ _ => 0)
    (fun Z _ => ⟨hρR.replyCapOn_absorb dUBWO uPort dUnitWO rfl mode _ Z,
      hSR.replyCapOn_router dUnitWO rfl mode _ _,
      ((hIdR.adaptiveHybridSim mode _ ubPort.party uPort dUBWO).liftRight _).replyCapOn Z ∅,
      hρR.replyCapOn_absorb dUBWO uPort dUnitWO rfl mode _ _,
      hSR.replyCapOn_router dUnitWO rfl mode _ _⟩) (fun _ _ _ _ _ _ => (Game.advantage_self _).le)
  have _ := distWriteOnceCompose_steady_execCut_indistinguishableWithin_of_erasing mode
    sepReal_ppt_rc.1 hB rfl rfl hρR hSR hSR hIdP hIdR hSy hDB (ε := fun _ _ => 0)
    ⟨Machine.isPPTFamily_id _, .const ∅, steadyAdversaryAdmissible_dummy 0 _⟩
    (fun _ _ _ _ => (Game.advantage_self _).le)
  have _ := distWriteOnceCompose_steady_execCut_indistinguishableWithin_of_requestCost mode mem
    sepReal_ppt_rc.1 sepReal_ppt_rc.2 hB hSub hSub hIdP
    (adversaryRequestCostBounded_dummyAdversary 0 _) (corruptSync_adaptiveDummyAdversary mode _ _)
    hDB (ε := fun _ _ => 0) ⟨Machine.isPPTFamily_id _, .const ∅,
      steadyAdversaryAdmissible_dummy 0 _⟩ (fun _ _ _ _ => (Game.advantage_self _).le)
  decide

/-- Boundary witness: `.erasing` `IsPPT` vs. `.nonErasing` `¬ IsPPT` + `IsErasingRouterPPT`, and
control-port echo-doubling inherited directly from `exists_adaptive_control_echoDouble_separation`.
-/
private example (mode : CorruptionMode) :
    (sepReal.toWriteOnceAdaptiveHybrid .erasing).IsPPT ubPort.party uPort uPort.party dUBWO ∧
    ¬ (sepReal.toWriteOnceAdaptiveHybrid .nonErasing).IsPPT ubPort.party uPort uPort.party dUBWO ∧
    ¬ (unitSub.toWriteOnceAdaptive .nonErasing).IsPPT uPort.party uPort dUnitWO ∧
    (sepReal.toWriteOnceAdaptiveHybrid .nonErasing).IsErasingRouterPPT ubPort.party uPort
      uPort.party (encDistributedWriteOnceView Unit Bool Unit encUnit encBool encUnit) ∧
    ∃ (A : AdaptiveAdversary 2 Unit Bool SepQ SepR SepView (List Bool) (List Bool))
      (Z : AdaptiveEnvironment 2 Unit Bool (List Bool) (List Bool)),
      ¬ AdaptiveAdversaryCap ubPort.party sepONet (WordPort.ofDecoder .bits .bits) A Z ∧
      ¬ (execCut mode ubPort.party (uPort.sum (uPort.party.sum uPort))
        (adaptiveHybridViewDecoder dUBWO dUnitWO) (WordPort.ofDecoder .bits .bits)
        sepRealWO).Tests ubPort.party (WordPort.ofDecoder .bits .bits) A Z := by
  obtain ⟨A, Z, _, _, _, _, _, hnoA, hnoE⟩ := exists_adaptive_control_echoDouble_separation mode
    ubPort.party (uPort.sum (uPort.party.sum uPort)) (adaptiveHybridViewDecoder dUBWO dUnitWO)
    sepRealWO (C₀ := fun _ => ∅) (.const ∅)
  exact ⟨sepReal_ppt_rc.1.toWriteOnceAdaptiveHybrid_erasing_isPPT
      (viewBound := 0) (fun _ => le_rfl),
    not_isPPT_toWriteOnceAdaptiveHybrid_nonErasing sepReal _ _ _ .unit .bool .unit,
    not_isPPT_toWriteOnceAdaptive_nonErasing unitSub _ _ .unit .unit .unit,
    sepReal_ppt_rc.1.toWriteOnceAdaptiveHybrid .nonErasing, A, Z, hnoA, hnoE⟩

end ErasingVsNonErasing

end Cslib.Crypto.Protocols.UC.Computational
