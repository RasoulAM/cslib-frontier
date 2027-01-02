/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCut
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.PPT.EchoSeparation
import CslibFrontier.Crypto.Protocols.UC.PPT.ExecCutShared
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Sharp `#10521` separations and boundary witnesses for `AdaptiveExecCut`

Original library infrastructure (no cited theorem) toward #6043, #8377, and #10521: companion to
`CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCut` showing that both interaction-link reply
caps in `Computational.AdaptiveProfile.execCut`, the `PartyMemory.erasing` restriction in
`AdaptiveProtocol.IsReachableReplyBounded.replyCapOn_router`, and the invariant-based weakening of
`Machine.IsReplyBounded` are all sharp in this library's fixed-party, single-session, pull-based,
snapshot adaptive-corruption UC model. All concrete witness protocols, adversaries, and
environments are `private`; only existential separation theorems are exported, followed by three
concise inline `private example` witnesses (positive non-vacuity, negative falsifiability, and
`onCorrupt` invariant-preservation necessity).

No equivalence is claimed to Canetti's ITM UC model or Section 7.1.1 write-once non-erasing storage
and coin exposure ([Canetti2020]).

## Main results

* `Cslib.Crypto.Protocols.UC.exists_adaptive_dummy_echoDouble_separation`: exact
  `2 ^ (κ + 1) + 2 ≤ L` protocol-link echo-doubling separation under `adaptiveDummyAdversary` and
  `PartyMemory.erasing`.
* `Cslib.Crypto.Protocols.UC.exists_adaptive_control_echoDouble_separation`: exact
  `2 ^ (κ + 1) ≤ L` control-link echo-doubling separation for a stateless
  `AdaptiveAdversary.IsSteady` adversary preserving `Computational.AdaptiveProtocolCap`.
* `Cslib.Crypto.Protocols.UC.exists_adaptive_nonErasing_traceDouble_separation`: adaptive-only
  `PartyMemory.nonErasing` snapshot-history doubling separation for a stateless, globally
  `Machine.IsReplyBounded` protocol over `Unit` ports and `Unit` views.
* `Cslib.Crypto.Protocols.UC.exists_adaptive_reachable_not_replyBounded_separation`: strict
  separation of `AdaptiveProtocol.IsReachableReplyBounded` and `Computational.AdaptiveExecCap` from
  total `Machine.IsReplyBounded`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020,
  Sections 4.3 and 7.1.1: model context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM Computational

/-! ### 1. Shared separation helpers -/

section Helpers

private abbrev sepUnit : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit
private abbrev sepUnitBits : WordPort Unit (List Bool) :=
  WordPort.ofDecoder Decoder.unit Decoder.bits
private abbrev sepParty (n : ℕ) [NeZero n] : WordPort (Fin n × Unit) (Option Unit) :=
  WordPort.party sepUnit

private theorem not_protocolCap_dummy_of_ge {n : ℕ} {In Out NetQ NetR View : Type}
    {mode : CorruptionMode} {party : WordPort (Fin n × In) (Option Out)}
    {net : WordPort NetQ NetR} {encView : View ↪ List Bool} {dView : Decoder encView}
    {P : AdaptiveProtocol n In Out NetQ NetR View} {C₀ : ℕ → Finset (Fin n)}
    {Z : AdaptiveEnvironment n In Out (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View)}
    (hge : ∀ κ L, ∃ s₀ ∈ (adaptiveRouter mode P κ (C₀ κ)).init.eval.support,
      RepliesFitOn (adaptiveRouter mode P κ (C₀ κ)) WordInterface.empty
        (WordInterface.adaptiveExec party (WordPort.adaptiveNet party net dView)) 0 L
        (fun q => q.1.elim) (Z κ []) s₀ () → 2 ^ (κ + 1) ≤ L) :
    ¬ AdaptiveProtocolCap mode party net dView P (adaptiveDummyAdversary C₀ NetQ NetR) Z := by
  rintro ⟨cap, hcap, hfit⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have _ : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  obtain ⟨s₀, hs₀, hgeκ⟩ := hge κ (cap ⟨κ, 0, []⟩)
  have hf := hfit ⟨κ, 0, []⟩ Unit (fun q => q.1.elim) () s₀ hs₀
  rw [absorbAdaptiveAdversary_dummy] at hf
  have h2 := hgeκ hf
  rw [pow_succ] at h2
  omega

private theorem runFrom_iterate_pure {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (step : α → ProbOracleComp E α) (next : α × M.State → α × M.State)
    (hstep : ∀ a s, M.runFrom (step a) s = pure (next (a, s))) (k : ℕ) (a : α) (s : M.State) :
    M.runFrom (OracleComp.iterate k step a) s = pure (next^[k] (a, s)) := by
  induction k generalizing a s with
  | zero => rfl
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, Machine.runFrom_bind, hstep, pure_bind, ih,
      Function.iterate_succ_apply]

private theorem protocolCap_static_empty_of_pure {n : ℕ} {In Out NetQ NetR View : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    {encView : View ↪ List Bool} (dView : Decoder encView)
    (P : AdaptiveProtocol n In Out NetQ NetR View) (B : ℕ)
    (inv : ∀ κ, (P.machine κ).State → Prop)
    (hinit : ∀ κ s, s ∈ (P.machine κ).init.eval.support → inv κ s)
    (hstep : ∀ κ q s, inv κ s → ∃ r s', (P.machine κ).handle q s = pure (r, s') ∧
      ((WordInterface.protocol party net).reply q r).length ≤ B ∧ inv κ s')
    (Z : AdaptiveEnvironment n In Out (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View)) :
    AdaptiveProtocolCap .static party net dView P
      (adaptiveDummyAdversary (fun _ => ∅) NetQ NetR) Z := by
  let c0 := B + (party.reply none).length + Nat.card (Finset (Fin n)) + 2
  refine ⟨fun _ => c0, .const c0, fun e _ o sO s₀ hs₀ =>
    RepliesFitOn.of_inv (adaptiveRouter .static P e.secParam ∅) WordInterface.empty
      (WordInterface.adaptiveExec party (WordPort.adaptiveNet party net dView)) e.replyBound c0
      (fun s => s.corrupted = ∅ ∧ inv e.secParam s.inner) (fun q s x ⟨hc, hi⟩ hx => ?_) o _ s₀
      ?_ sO⟩
  · rcases q with (⟨i, ix⟩ | _) | (⟨_, _⟩ | _ | nq) <;>
      dsimp only [adaptiveRouter, StateT.run] at hx
    · obtain ⟨r, s', hr, hl, hi'⟩ := hstep e.secParam (.inl (i, ix)) s.inner hi
      simp only [hc, Finset.notMem_empty, ↓reduceIte, hr, pure_bind] at hx
      supp_cases hx [ProbOracleComp.lowerWith_pure]
      exact ⟨hl.trans (by omega), rfl, hi'⟩
    · supp_cases hx [ProbOracleComp.lowerWith_pure]
      exact ⟨(length_encFinite_lt s.corrupted).le.trans (by omega), hc, hi⟩
    · simp only [hc, Finset.notMem_empty, ↓reduceIte] at hx
      supp_cases hx [ProbOracleComp.lowerWith_pure]
      exact ⟨show (party.reply none).length + 1 ≤ c0 by omega, hc, hi⟩
    · simp only [hc, Finset.notMem_empty, ↓reduceIte] at hx
      supp_cases hx [ProbOracleComp.lowerWith_pure]
      exact ⟨show 2 ≤ c0 by omega, hc, hi⟩
    · obtain ⟨r, s', hr, hl, hi'⟩ := hstep e.secParam (.inr nq) s.inner hi
      simp only [hr, pure_bind] at hx
      supp_cases hx [ProbOracleComp.lowerWith_pure]
      exact ⟨(Nat.add_le_add_right hl 2).trans (by omega), hc, hi'⟩
  · supp_cases hs₀ [adaptiveRouter, ProbComp.eval_bind, ProbComp.eval_pure] with ⟨s1, hs1, rfl⟩
    refine ⟨rfl, ?_⟩
    have hfold : ∀ (l : List (Fin n)) (a : (P.machine e.secParam).State),
        l.foldl (fun acc _ => acc) a = a := fun l =>
      List.rec (fun _ => rfl) (fun _ _ ih => ih) l
    simpa only [AdaptiveProtocol.applyInitialCorruptions, adaptiveDummyAdversary,
      Finset.notMem_empty, ↓reduceIte, hfold] using hinit e.secParam s1 hs1

private noncomputable def punitPureCert {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (iI : WordInterface I) (iE : WordInterface E) (f : ∀ q, E q)
    (repW : iE.Channel × List Bool → List Bool)
    (hrep : ComputableInPolyTime repW (encProd (encFinite iE.Channel) encBits) encBits)
    (heq : ∀ ch w, repW (ch, w) = iE.reply (iE.decodeQuery ch w) (f (iE.decodeQuery ch w))) :
    PPTCertificate (n := 0)
      (fun _ _ => ({
        State := PUnit, init := pure PUnit.unit
        handle := fun q _ => pure (f q, PUnit.unit) } : Machine I E)) iI iE where
  codec _ _ := punitWordCodec
  init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => rfl
  normalize := by realize_ppt [punitWordCodec]
  growth _ _ := 0
  growth_poly := PolyBounded.const 0
  handle := ((hrep.comp (by realize_ppt [encHandlerCall] : ComputableInPolyTime
      (fun x : PPTParam 0 × (iE.Channel × List Bool) × List Bool => x.2.1)
      (encHandlerCall (encPPTParam 0) (encFinite iE.Channel) encBits) _)).prod
    (.const ([] : List Bool))).isOraclePPTOn.of_eq fun ⟨_, ⟨ch, w⟩, _⟩ => by
      simp only [wordHandle, StateT.run, ProbOracleComp.lowerWith_pure, map_pure,
        Function.comp_apply, heq, punitWordCodec]
      rfl
  preserve _ _ _ _ hx := by
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
    exact le_rfl

private def pureUnitViewProto {n : ℕ} {In Out NetQ NetR : Type}
    (mem : PartyMemory) (pOut : Option Out) (netFn : NetQ → NetR) :
    AdaptiveProtocol n In Out NetQ NetR Unit where
  machine _ := {
    State := PUnit, init := pure PUnit.unit
    handle := fun q _ => pure (match q with | .inl _ => pOut | .inr nq => netFn nq, PUnit.unit) }
  view _ _ _ := ()
  onCorrupt _ _ s := s
  memory := mem

private theorem pureUnitViewProto_isPPT {n : ℕ} {In Out NetQ NetR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (mem : PartyMemory) (pOut : Option Out) (netFn : NetQ → NetR)
    (hnet : ComputableInPolyTime (fun w => net.reply (netFn (net.queryDecoder.decode w)))
      encBits encBits) :
    (pureUnitViewProto (n := n) mem pOut netFn).IsPPT party net Decoder.unit := by
  let repW : (Unit ⊕ Unit) × List Bool → List Bool
    | (.inl (), _) => party.reply pOut
    | (.inr (), w) => net.reply (netFn (net.queryDecoder.decode w))
  have hrep : ComputableInPolyTime repW (encProd (encFinite (Unit ⊕ Unit)) encBits) encBits :=
    ComputableInPolyTime.finite_cases (tagEncoding := encFinite (Unit ⊕ Unit)) (tag := Prod.fst)
      (branch := fun ch p => repW (ch, p.2)) (by realize_ppt) fun
        | .inl () => by realize_ppt [repW]
        | .inr () => hnet.comp (by realize_ppt)
  exact ⟨{
    machine := punitPureCert WordInterface.empty (WordInterface.protocol party net)
      (fun | .inl _ => pOut | .inr nq => netFn nq) repW hrep
      (fun | .inl (), _ => rfl | .inr (), _ => rfl)
    view_poly := .const (), viewBound := fun _ => 0, viewBound_poly := .const 0
    view_le := fun _ _ _ => le_rfl, onCorrupt_poly := .const []
    corruptGrowth := fun _ => 0, corruptGrowth_poly := .const 0
    corrupt_le := fun _ _ _ => le_rfl }⟩

private theorem pureUnitViewProto_isReplyBounded {n : ℕ} {In Out : Type}
    (party : WordPort (Fin n × In) (Option Out)) (mem : PartyMemory) (pOut : Option Out) :
    Machine.IsReplyBounded (n := 0)
      (fun κ _ => (pureUnitViewProto (n := n) mem pOut (fun _ : Unit => ())).machine κ)
      WordInterface.empty (WordInterface.protocol party sepUnit) :=
  ⟨fun _ => (party.reply pOut).length, .const _, fun _ q _ x hx => by
    rcases q with _ | _ <;>
      supp_cases hx [pureUnitViewProto, StateT.run, ProbOracleComp.lowerWith_pure]
    · exact le_rfl
    · exact Nat.zero_le _⟩

private def latchProto (n : ℕ) (onC : ℕ → Fin n → List Bool → List Bool) :
    AdaptiveProtocol n Unit Unit Unit (List Bool) Unit where
  machine _ := {
    State := List Bool, init := pure []
    handle | .inl _ => fun s => pure (none, s) | .inr _ => fun s => pure (s, s) }
  view _ _ _ := ()
  onCorrupt := onC
  memory := .erasing

private theorem latchProto_isPPT (n : ℕ) [NeZero n] :
    (latchProto n fun _ _ s => s).IsPPT (sepParty n) sepUnitBits Decoder.unit := by
  let EIn := encHandlerCall (encPPTParam 0) (encFinite (Unit ⊕ Unit)) encBits
  let br : Unit ⊕ Unit → PPTParam 0 × ((Unit ⊕ Unit) × List Bool) × List Bool →
      List Bool × List Bool
    | .inl (), x => ((sepParty n).reply none, x.2.2)
    | .inr (), x => (x.2.2, x.2.2)
  have hh : ComputableInPolyTime (fun x => br x.2.1.1 x) EIn (encProd encBits encBits) :=
    ComputableInPolyTime.finite_cases (tagEncoding := encFinite (Unit ⊕ Unit))
      (tag := fun x => x.2.1.1) (branch := br) (by realize_ppt [EIn, encHandlerCall]) fun
        | .inl () => by realize_ppt [br, EIn, encHandlerCall]
        | .inr () => by realize_ppt [br, EIn, encHandlerCall]
  exact ⟨{
    machine := {
      codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
      init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => rfl
      normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
      growth := fun _ _ => 0, growth_poly := .const 0
      handle := hh.isOraclePPTOn.of_eq fun ⟨_, ⟨ch, _⟩, _⟩ => by rcases ch with ⟨⟩ | ⟨⟩ <;> rfl
      preserve := fun _ ⟨ch, _⟩ _ _ hx => by
        obtain ⟨⟨_, _⟩, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
        rcases ch with ⟨⟩ | ⟨⟩ <;>
          (cases OracleComp.eq_of_mem_supportWith_pure
            (ProbOracleComp.lowerWith_pure WordInterface.empty _ _ ▸ hy)
           exact le_rfl) }
    view_poly := .const (), viewBound := fun _ => 0, viewBound_poly := .const 0
    view_le := fun _ _ _ => le_rfl
    onCorrupt_poly := by
      change ComputableInPolyTime (fun x : AdaptiveStateArg n => x.stateWord) _ encBits
      realize_ppt
    corruptGrowth := fun _ => 0, corruptGrowth_poly := .const 0
    corrupt_le := fun _ _ _ => le_rfl }⟩

private theorem latchProto_reachable (n : ℕ) [NeZero n] :
    (latchProto n fun _ _ s => s).IsReachableReplyBounded (sepParty n) sepUnitBits encUnit := by
  refine ⟨fun _ => ((sepParty n).reply none).length, fun _ s => s = [], .const _,
    fun _ s hs => (PMF.mem_support_pure_iff _ _).mp hs, fun _ _ _ hs => hs,
    fun _ _ _ _ => Nat.zero_le _, fun _ q s hs x hx => ?_⟩
  subst hs
  rcases q with _ | _ <;> supp_cases hx [latchProto, StateT.run, ProbOracleComp.lowerWith_pure]
  · exact ⟨le_rfl, rfl⟩
  · exact ⟨Nat.zero_le _, rfl⟩

private theorem isPPT_oneQueryEnv {n : ℕ} {In Out Q R : Type}
    (party : WordPort (Fin n × In) (Option Out)) (ctrl : WordPort Q R)
    (q : AdaptivePartyQ n In ⊕ Q) (f : adaptiveExecSpec n In Out Q R q → Bool)
    (fw : List Bool → Bool) (hfw : ComputableInPolyTime fw encBits encBool)
    (heq : ∀ r, fw ((WordInterface.adaptiveExec party ctrl).reply q r) = f r) :
    AdaptiveEnvironment.IsPPT (fun _ _ => f <$> ProbOracleComp.query q) party ctrl := by
  let iE := WordInterface.adaptiveExec party ctrl
  refine ((iE.isOraclePPTOn_lowerWith_query (input := encEnvParam) (query := fun _ => q)
    (limit := EnvParam.replyBound) (.const (iE.channel q)) (.const (iE.request q))
    (by fun_prop)).map hfw).of_eq fun _ => ?_
  simp only [ProbOracleComp.lowerWith_map, Functor.map_map, iE, heq]

end Helpers

/-! ### 2. Sharp `#10521` adaptive echo-doubling and reply-cap separations -/

section Separations

/-- Library theorem (no cited result, `#10521`): even under `adaptiveDummyAdversary` and
`PartyMemory.erasing`, a strict-PPT stateless protocol doubling bitstrings on `.net` triggers an
exact `2 ^ (κ + 1) + 2 ≤ L` reply-cap threshold against a strict-PPT environment. Hence
`AdaptiveProfile.all` and `AdaptiveProfile.withAdversaryCap` both accept the pair while
`AdaptiveProtocolCap` and `AdaptiveProfile.execCut` reject it, in either `CorruptionMode`. -/
theorem exists_adaptive_dummy_echoDouble_separation {n : ℕ} {In Out : Type}
    (mode : CorruptionMode) (party : WordPort (Fin n × In) (Option Out))
    {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n)))) :
    let bits := WordPort.ofDecoder Decoder.bits Decoder.bits
    let aNet := WordPort.adaptiveNet party bits Decoder.unit
    let D : AdaptiveAdversary n In Out (List Bool) (List Bool) Unit _ _ :=
      adaptiveDummyAdversary C₀ (List Bool) (List Bool)
    ∃ (P : AdaptiveProtocol n In Out (List Bool) (List Bool) Unit)
      (Z : AdaptiveEnvironment n In Out (AdaptiveNetQ n In (List Bool))
        (AdaptiveNetR Out (List Bool) Unit)),
      P.IsPPT party bits Decoder.unit ∧ P.memory = .erasing ∧
      (∀ κ, Subsingleton (P.machine κ).State) ∧
      (AdaptiveProfile.steadyExecCut mode party bits Decoder.unit aNet P).Eligible aNet D ∧
      ((AdaptiveProfile.all aNet).withAdversaryCap party aNet).Tests party aNet D Z ∧
      (∀ (κ b L : ℕ) (z : List Bool) (State : Type)
        (o : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
        (sO : State) (s₀ : (adaptiveRouter mode P κ (C₀ κ)).State),
        RepliesFitOn (adaptiveRouter mode P κ (C₀ κ)) WordInterface.empty
          (WordInterface.adaptiveExec party aNet) b L o (Z κ z) s₀ sO ↔ 2 ^ (κ + 1) + 2 ≤ L) ∧
      ¬ AdaptiveProtocolCap mode party bits Decoder.unit P D Z ∧
      ¬ (AdaptiveProfile.execCut mode party bits Decoder.unit aNet P).Tests party aNet D Z := by
  intro bits aNet D
  let P : AdaptiveProtocol n In Out (List Bool) (List Bool) Unit :=
    pureUnitViewProto .erasing none (fun w => w ++ w)
  let toB : AdaptiveNetR Out (List Bool) Unit → List Bool := fun | .net u => u | _ => []
  let step : List Bool → ProbOracleComp (adaptiveProtocolSpec n In Out (List Bool) (List Bool) Unit)
      (List Bool) := fun w => toB <$> ProbOracleComp.query
        (spec := adaptiveProtocolSpec n In Out (List Bool) (List Bool) Unit) (.inr (.net w))
  let Z : AdaptiveEnvironment n In Out _ _ := fun κ _ =>
    OracleComp.iterate (κ + 1) step [true] >>= fun _ => pure true
  have hP := pureUnitViewProto_isPPT party bits .erasing none (fun w => w ++ w)
    (show ComputableInPolyTime (fun w : List Bool => w ++ w) encBits encBits by realize_ppt)
  have hZ : Z.IsPPT party aNet :=
    isOraclePPTOn_echoLoop (WordInterface.adaptiveExec party aNet) (.inr ())
      (fun w => true :: true :: w)
      (fun u => if u.headD false && u.tail.headD false then u.tail.tail else [])
      (by realize_ppt) (by realize_ppt)
      (fun u => by
        split_ifs <;> simp only [List.length_tail, List.length_nil] <;> omega)
      step fun b w => by
        simp only [step, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
          ProbOracleComp.simulate_query, WordInterface.lowerQuery, Functor.map_map]
        refine congrArg (· <$> _) (funext fun r => ?_)
        rcases r.take b with _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> rfl
  have hiff : ∀ (κ b L : ℕ) (z : List Bool) (State : Type)
      (o : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
      (sO : State) (s₀ : (adaptiveRouter mode P κ (C₀ κ)).State),
      RepliesFitOn (adaptiveRouter mode P κ (C₀ κ)) WordInterface.empty
        (WordInterface.adaptiveExec party aNet) b L o (Z κ z) s₀ sO ↔ 2 ^ (κ + 1) + 2 ≤ L :=
    fun κ b L _ _ o sO s₀ => by
      simpa only [List.length_singleton, mul_one] using
        repliesFitOn_echo_iff (M := adaptiveRouter mode P κ (C₀ κ))
          (iI := WordInterface.empty) (iE := WordInterface.adaptiveExec party aNet)
          (b := b) (L := L) (c := 2) (o := o) (fun w => .inr (.net w)) (fun _ => toB)
          (fun _ u => .net u) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ s => ⟨_, rfl⟩)
          (κ + 1) (Nat.succ_pos κ) [true] s₀ sO
  have hnot : ¬ AdaptiveProtocolCap mode party bits Decoder.unit P D Z :=
    not_replyCapOn_of_echo (fun q => q.1.elim) fun κ L s₀ hf => by
      rw [absorbAdaptiveAdversary_dummy] at hf
      exact Nat.le_of_add_right_le ((hiff κ 0 L [] Unit _ () s₀).mp hf)
  exact ⟨P, Z, hP, rfl, fun _ => inferInstanceAs (Subsingleton PUnit),
    ⟨Machine.isPPTFamily_id (WordInterface.net aNet), hC₀, steadyAdversaryAdmissible_dummy 0 aNet⟩,
    ⟨hZ, trivial, adaptiveAdversaryCap_dummy party aNet C₀ Z⟩, hiff, hnot, fun h => hnot h.2.2⟩

/-- Library theorem (no cited result, `#10521`): control-port echo-doubling separation showing
`AdaptiveAdversaryCap` is strictly needed independently of `AdaptiveProtocolCap` and steadiness.
For any adaptive protocol `P`, a stateless `AdaptiveAdversary.IsSteady` adversary doubling
control-port bitstrings has exact threshold `2 ^ (κ + 1) ≤ L`, preserves `AdaptiveProtocolCap`,
and is accepted by `AdaptiveProfile.all` yet rejected by `AdaptiveProfile.execCut`. -/
theorem exists_adaptive_control_echoDouble_separation {n : ℕ} {In Out NetQ NetR View : Type}
    (mode : CorruptionMode) (party : WordPort (Fin n × In) (Option Out))
    (net : WordPort NetQ NetR) {encView : View ↪ List Bool} (dView : Decoder encView)
    (P : AdaptiveProtocol n In Out NetQ NetR View) {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n)))) :
    let bits := WordPort.ofDecoder Decoder.bits Decoder.bits
    let aNet := WordPort.adaptiveNet party net dView
    ∃ (A : AdaptiveAdversary n In Out NetQ NetR View (List Bool) (List Bool))
      (Z : AdaptiveEnvironment n In Out (List Bool) (List Bool)),
      A.initial = C₀ ∧
      (AdaptiveProfile.steadyExecCut mode party net dView bits P).Eligible bits A ∧
      (AdaptiveProfile.all aNet).Tests party bits A Z ∧
      AdaptiveProtocolCap mode party net dView P A Z ∧
      (∀ (κ b L : ℕ) (z : List Bool) (State : Type)
        (o : (WordInterface.adaptiveExec party aNet).Channel × List Bool →
          StateT State PMF (List Bool)) (sO : State) (s₀ : (A.machine κ).State),
        RepliesFitOn (liftAdaptiveAdversary (A.machine κ))
          (WordInterface.adaptiveExec party aNet) (WordInterface.adaptiveExec party bits)
          b L o (Z κ z) s₀ sO ↔ 2 ^ (κ + 1) ≤ L) ∧
      ¬ AdaptiveAdversaryCap party aNet bits A Z ∧
      ¬ (AdaptiveProfile.execCut mode party net dView bits P).Tests party bits A Z := by
  intro bits aNet
  let A : AdaptiveAdversary n In Out NetQ NetR View (List Bool) (List Bool) :=
    ⟨C₀, fun _ => {
      State := PUnit, init := pure PUnit.unit
      handle := fun w _ => pure (w ++ w, PUnit.unit) }⟩
  let step : List Bool → ProbOracleComp (adaptiveExecSpec n In Out (List Bool) (List Bool))
      (List Bool) := fun w => id <$> ProbOracleComp.query
        (spec := adaptiveExecSpec n In Out (List Bool) (List Bool)) (.inr w)
  let Z : AdaptiveEnvironment n In Out (List Bool) (List Bool) := fun κ _ =>
    OracleComp.iterate (κ + 1) step [true] >>= fun _ => pure true
  let certA := punitPureCert (WordInterface.net aNet) (WordInterface.net bits) (fun w => w ++ w)
    (fun p => p.2 ++ p.2) (by realize_ppt) (fun _ _ => rfl)
  have hSteady : A.IsSteady aNet bits :=
    ⟨⟨certA, fun _ _ _ => le_rfl⟩, fun _ _ => 0, .const 0, fun _ _ _ => .pure _ 0⟩
  have hZ : Z.IsPPT party bits :=
    isOraclePPTOn_echoLoop (WordInterface.adaptiveExec party bits) (.inr ()) id id .id' .id'
      (fun _ => le_rfl) step fun _ _ => by
        simp only [step, id_map, ProbOracleComp.lowerWith, ProbOracleComp.simulate_query,
          WordInterface.lowerQuery]
        rfl
  have hcapP : AdaptiveProtocolCap mode party net dView P A Z :=
    ⟨fun _ => 0, .const 0, fun e _ o sO s₀ _ => by
      let mA := liftAdaptiveAdversary (n := n) (In := In) (Out := Out) (A.machine e.secParam)
      have hr := runFrom_iterate_pure mA step (fun p => (p.1 ++ p.1, PUnit.unit))
        (fun w _ => by
          simp only [step, id_map, Machine.runFrom_query]
          rfl) (e.secParam + 1) [true] PUnit.unit
      have hlink : absorbAdaptiveAdversary A Z e.secParam e.aux = pure true := by
        change Prod.fst <$> mA.runFrom (OracleComp.iterate (e.secParam + 1) step [true] >>=
          fun _ => pure true) PUnit.unit = pure true
        exact (congrArg (Prod.fst <$> ·) ((mA.runFrom_bind
          (OracleComp.iterate (e.secParam + 1) step [true]) (fun _ => pure true) PUnit.unit).trans
          ((congrArg (fun c => c >>= fun p => mA.runFrom (pure true) p.2) hr).trans
            ((pure_bind _ _).trans (mA.runFrom_pure true _))))).trans (map_pure _ _)
      rw [hlink]
      exact .pure true s₀ sO⟩
  have hiff : ∀ (κ b L : ℕ) (z : List Bool) (State : Type)
      (o : (WordInterface.adaptiveExec party aNet).Channel × List Bool →
        StateT State PMF (List Bool)) (sO : State) (s₀ : (A.machine κ).State),
      RepliesFitOn (liftAdaptiveAdversary (A.machine κ))
        (WordInterface.adaptiveExec party aNet) (WordInterface.adaptiveExec party bits)
        b L o (Z κ z) s₀ sO ↔ 2 ^ (κ + 1) ≤ L := fun κ b L _ _ o sO s₀ => by
    simpa only [List.length_singleton, mul_one, add_zero] using
      repliesFitOn_echo_iff (M := liftAdaptiveAdversary (A.machine κ))
        (iI := WordInterface.adaptiveExec party aNet) (iE := WordInterface.adaptiveExec party bits)
        (b := b) (L := L) (c := 0) (o := o) (fun w => .inr w) (fun _ => id) (fun _ u => u)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => ⟨PUnit.unit, rfl⟩)
        (κ + 1) (Nat.succ_pos κ) [true] s₀ sO
  have hnot : ¬ AdaptiveAdversaryCap party aNet bits A Z :=
    not_replyCapOn_of_echo (fun _ _ => PMF.pure ([], ())) fun κ L s₀ hf =>
      (hiff κ 0 L [] Unit _ () s₀).mp hf
  exact ⟨A, Z, rfl, ⟨⟨certA⟩, hC₀, hSteady⟩, ⟨hZ, trivial⟩, hcapP, hiff, hnot, fun h => hnot h.2.1⟩

private abbrev tracePing (n : ℕ) (_ : Unit) :
    ProbOracleComp (adaptiveProtocolSpec n Unit Unit Unit Unit Unit) Unit :=
  ProbOracleComp.query (spec := adaptiveProtocolSpec n Unit Unit Unit Unit Unit)
    (.inr (.net ())) >>= fun _ => pure ()

private def traceDoubleStep (n : ℕ) [NeZero n] (_ : Unit) :
    ProbOracleComp (adaptiveProtocolSpec n Unit Unit Unit Unit Unit) Unit :=
  ProbOracleComp.query (spec := adaptiveProtocolSpec n Unit Unit Unit Unit Unit)
    (.inr (.corrupt 0)) >>= fun r : AdaptiveNetR Unit Unit Unit =>
    OracleComp.iterate
      (match r with | .corrupt (some rep) => (rep.history.getD []).length | _ => 0)
      (tracePing n) ()

private abbrev traceDoubleEnv (n : ℕ) [NeZero n] :
    AdaptiveEnvironment n Unit Unit (AdaptiveNetQ n Unit Unit) (AdaptiveNetR Unit Unit Unit) :=
  fun κ _ => OracleComp.iterate (κ + 2) (traceDoubleStep n) () >>= fun _ => pure true

private theorem traceDoubleEnv_isPPT (n : ℕ) [NeZero n] :
    (traceDoubleEnv n).IsPPT (sepParty n) ((sepParty n).adaptiveNet sepUnit .unit) := by
  let iE := WordInterface.adaptiveExec (sepParty n) ((sepParty n).adaptiveNet sepUnit .unit)
  let hL (w : List Bool) : ℕ :=
    if w.headD false && !w.tail.headD false && !w.tail.tail.isEmpty then
      (dropDelimited w.tail.tail.tail).tail.length else 0
  have hping := isOraclePPTOn_lowerWith_iterate iE (encSt := encUnit) (growth := fun _ => 0)
    (encIn := encProd (encProd encEnvParam encUnit) encBits) (lim := fun z => z.1.1.replyBound)
    (count := fun z => hL z.2) (init := fun _ => ()) (step := fun _ => tracePing n)
    (by realize_ppt [hL]) (.const ())
    (iE.isOraclePPTOn_lowerWith_queryIgnore (fun _ => .inr (.net ())) (.const (Sum.inr ()))
      (.const [true, true]) (by fun_prop) (iE.isOraclePPTOn_lowerWith_pure (.const ())))
    (.const 0) (fun _ _ _ _ => Nat.zero_le _)
  have hstep := (iE.isOraclePPTOn_lowerWith_queryBind (lim := fun p : EnvParam × Unit =>
      p.1.replyBound) (q := fun _ => .inr (.corrupt 0))
    (k := fun _ w => OracleComp.iterate (hL w) (tracePing n) ()) (.const (Sum.inr ()))
    (.const (iE.request (.inr (.corrupt 0)))) (by fun_prop) hping).of_eq fun p =>
      show _ = ProbOracleComp.lowerWith iE p.1.replyBound (traceDoubleStep n p.2) from
        congrArg _ (bind_congr fun r => congrArg (OracleComp.iterate · (tracePing n) ()) (by
          rcases r with _ | (_ | ⟨⟨⟩, _ | h⟩) | _ <;> try rfl
          change (dropDelimited (delimit [] ++ (true :: encList encUnit h))).tail.length = h.length
          simp [length_encList_of_forall encUnit h (k := 0) (fun _ _ => rfl)]))
  refine ((isOraclePPTOn_lowerWith_iterate iE (encSt := encUnit) (growth := fun _ => 0)
    (count := fun e : EnvParam => e.secParam + 2) (init := fun _ => ())
    (step := fun _ => traceDoubleStep n) (by fun_prop) (.const ()) hstep (.const 0)
    (fun _ _ _ _ => Nat.zero_le _)).map (.const true)).of_eq fun _ => by
      simp only [traceDoubleEnv, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure,
        map_eq_bind_pure_comp, Function.comp_def, iE]

private theorem traceDouble_not_cap (n : ℕ) [NeZero n] :
    ¬ AdaptiveProtocolCap .adaptive (sepParty n) sepUnit .unit
      (pureUnitViewProto .nonErasing none id) (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
      (traceDoubleEnv n) := not_protocolCap_dummy_of_ge fun κ L => by
  let P : AdaptiveProtocol n Unit Unit Unit Unit Unit := pureUnitViewProto .nonErasing none id
  let mR := adaptiveRouter .adaptive P κ ∅
  let s₀ : mR.State := ⟨PUnit.unit, ∅, fun _ => [()]⟩
  refine ⟨s₀, (PMF.mem_support_pure_iff s₀ s₀).mpr rfl, fun hfit => ?_⟩
  let cor (s : mR.State) : mR.State :=
    if (0 : Fin n) ∈ s.corrupted then s else ⟨s.inner, insert 0 s.corrupted, s.trace⟩
  have hcorT : ∀ s, (cor s).trace 0 = s.trace 0 := fun s => by
    by_cases h : (0 : Fin n) ∈ s.corrupted <;> simp [cor, h]
  let rec1 (p : Unit × mR.State) : Unit × mR.State :=
    ((), P.recordSnapshot κ PUnit.unit p.2.corrupted p.2.trace)
  have hrecL : ∀ m s, ((rec1^[m] ((), s)).2.trace 0).length = (s.trace 0).length + m :=
    Nat.rec (fun _ => rfl) fun m ih s => by
      rw [Function.iterate_succ_apply]
      exact (ih (P.recordSnapshot κ PUnit.unit s.corrupted s.trace)).trans
        (by simp [AdaptiveProtocol.recordSnapshot, Nat.add_right_comm, Nat.add_assoc])
  let dbl (p : Unit × mR.State) := rec1^[((cor p.2).trace 0).length] ((), cor p.2)
  have hrun := runFrom_iterate_pure mR (traceDoubleStep n) dbl (fun _ s => by
    rw [traceDoubleStep, Machine.runFrom_bind, Machine.runFrom_query]
    exact runFrom_iterate_pure mR _ rec1 (fun _ _ => by
      simp only [tracePing, Machine.runFrom_bind, Machine.runFrom_query]
      rfl) _ () (cor s)) (κ + 1) () s₀
  have hdblL : ∀ k s, ((dbl^[k] ((), s)).2.trace 0).length = 2 ^ k * (s.trace 0).length :=
    Nat.rec (fun _ => (one_mul _).symm) fun k ih s => by
      rw [Function.iterate_succ_apply, ih, hrecL, hcorT, ← two_mul, ← mul_assoc, ← pow_succ]
  rw [traceDoubleEnv, OracleComp.iterate_succ, bind_assoc] at hfit
  have hlast := (RepliesFitOn.bind_iff.mp hfit).2 () (dbl^[κ + 1] ((), s₀)).2 () (by
    rw [hrun, ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff])
  rw [traceDoubleStep, bind_assoc, repliesFitOn_query_pure_iff rfl] at hlast
  have hf : (true :: false :: true :: (delimit [] ++
      (true :: encList encUnit ((cor (dbl^[κ + 1] ((), s₀)).2).trace 0)))).length ≤ L := hlast.1
  simp only [List.length_cons, List.length_append,
    length_encList_of_forall encUnit _ (k := 0) (fun _ _ => rfl), hcorT] at hf
  exact ((hdblL (κ + 1) s₀).trans (mul_one _)).symm.le.trans (by omega)

/-- Library theorem (no cited result, `#10521`, `#8377`): adaptive-only `.nonErasing`
snapshot-history doubling separation. Even for a stateless strict-PPT protocol over `Unit` ports
and `Unit` views (globally `Machine.IsReplyBounded` and `IsReachableReplyBounded`) under
`adaptiveDummyAdversary (fun _ => ∅)`, a strict-PPT environment reading party `0`'s
corruption-report history of length `m` and issuing `m` `.net ()` pings doubles the trace and
violates `AdaptiveProtocolCap` in `.adaptive` mode, while passing in `.static` mode (at `C₀ = ∅`)
and when `P.memory` is switched to `.erasing`. -/
theorem exists_adaptive_nonErasing_traceDouble_separation (n : ℕ) [NeZero n] :
    let uP := WordPort.ofDecoder Decoder.unit Decoder.unit
    let pP : WordPort (Fin n × Unit) (Option Unit) := WordPort.party uP
    let aNet := WordPort.adaptiveNet pP uP Decoder.unit
    let D := adaptiveDummyAdversary (In := Unit) (Out := Unit) (View := Unit)
      (fun _ => (∅ : Finset (Fin n))) Unit Unit
    ∃ (P : AdaptiveProtocol n Unit Unit Unit Unit Unit)
      (Z : AdaptiveEnvironment n Unit Unit (AdaptiveNetQ n Unit Unit)
        (AdaptiveNetR Unit Unit Unit)),
      P.IsPPT pP uP .unit ∧ P.memory = .nonErasing ∧
      Machine.IsReplyBounded (n := 0) (fun κ _ => P.machine κ) .empty (.protocol pP uP) ∧
      P.IsReachableReplyBounded pP uP encUnit ∧
      ((AdaptiveProfile.all aNet).withAdversaryCap pP aNet).Tests pP aNet D Z ∧
      ¬ AdaptiveProtocolCap .adaptive pP uP .unit P D Z ∧
      AdaptiveProtocolCap .static pP uP .unit P D Z ∧
      AdaptiveProtocolCap .adaptive pP uP .unit { P with memory := .erasing } D Z := by
  intro uP pP aNet _
  let P : AdaptiveProtocol n Unit Unit Unit Unit Unit := pureUnitViewProto .nonErasing none id
  have hMR := pureUnitViewProto_isReplyBounded pP .nonErasing none
  have hPR : P.IsReachableReplyBounded pP uP encUnit :=
    .of_isReplyBounded P.onCorrupt hMR (.const 0) (fun _ _ _ => le_rfl)
  exact ⟨P, traceDoubleEnv n, pureUnitViewProto_isPPT pP uP .nonErasing none _ (.const []), rfl,
    hMR, hPR, ⟨traceDoubleEnv_isPPT n, trivial, adaptiveAdversaryCap_dummy pP aNet _ _⟩,
    traceDouble_not_cap n, protocolCap_static_empty_of_pure pP uP .unit P (pP.reply none).length
      (fun _ _ => True) (fun _ _ _ => trivial) (fun _ q _ _ => match q with
        | .inl _ => ⟨none, PUnit.unit, rfl, le_rfl, trivial⟩
        | .inr _ => ⟨(), PUnit.unit, rfl, Nat.zero_le _, trivial⟩) _,
    AdaptiveProtocol.IsReachableReplyBounded.replyCapOn_router
      (P := { P with memory := .erasing }) .unit hPR rfl .adaptive _ _⟩

/-- Library theorem (no cited result, `#10521`): strict separation of
`AdaptiveProtocol.IsReachableReplyBounded` (and `AdaptiveExecCap`) from total
`Machine.IsReplyBounded`. A strict-PPT `.erasing` bitstring latch initialized to `[]` satisfies
`IsReachableReplyBounded`—hence `AdaptiveExecCap` and closed `IsPPT` execution under
`adaptiveDummyAdversary` for every strict-PPT environment and computable `C₀`—while both
`P.machine` and `adaptiveRouter` fail `Machine.IsReplyBounded` on unreachable oversized states. -/
theorem exists_adaptive_reachable_not_replyBounded_separation (n : ℕ) [NeZero n] :
    let uP := WordPort.ofDecoder Decoder.unit Decoder.unit
    let pP : WordPort (Fin n × Unit) (Option Unit) := WordPort.party uP
    let nP := WordPort.ofDecoder Decoder.unit Decoder.bits
    let aNet := WordPort.adaptiveNet pP nP Decoder.unit
    ∃ P : AdaptiveProtocol n Unit Unit Unit (List Bool) Unit,
      P.IsPPT pP nP Decoder.unit ∧ P.memory = .erasing ∧
      P.IsReachableReplyBounded pP nP encUnit ∧
      (∀ (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
        (Z : AdaptiveEnvironment n Unit Unit (AdaptiveNetQ n Unit Unit)
          (AdaptiveNetR Unit (List Bool) Unit)),
        AdaptiveExecCap mode pP nP Decoder.unit aNet P (adaptiveDummyAdversary C₀ _ _) Z) ∧
      (∀ (mode : CorruptionMode) {C₀ : ℕ → Finset (Fin n)},
        ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))) →
        ∀ {Z : AdaptiveEnvironment n Unit Unit (AdaptiveNetQ n Unit Unit)
          (AdaptiveNetR Unit (List Bool) Unit)}, Z.IsPPT pP aNet →
          IsPPT encBool (fun κ z => adaptiveExec mode P (adaptiveDummyAdversary C₀ _ _) Z κ z)) ∧
      ¬ Machine.IsReplyBounded (n := 0) (fun κ _ => P.machine κ)
        WordInterface.empty (WordInterface.protocol pP nP) ∧
      ∀ (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n)),
        ¬ Machine.IsReplyBounded (n := 0) (fun κ _ => adaptiveRouter mode P κ (C₀ κ))
          WordInterface.empty (WordInterface.adaptiveExec pP aNet) := by
  intro uP pP nP aNet
  let P := latchProto n fun _ _ s => s
  have hP := latchProto_isPPT n
  have hPR := latchProto_reachable n
  have hcap := fun mode C₀ Z =>
    (⟨adaptiveAdversaryCap_dummy pP aNet C₀ Z,
      hPR.replyCapOn_router Decoder.unit rfl mode C₀ _⟩ :
      AdaptiveExecCap mode pP nP Decoder.unit aNet P (adaptiveDummyAdversary C₀ _ _) Z)
  refine ⟨P, hP, rfl, hPR, hcap, fun mode {C₀} hC₀ {Z} hZ =>
    isPPT_adaptiveExec_of_reachable mode (WordPort.computable_partyIndex uP) hP
      (Machine.isPPTFamily_id (WordInterface.net aNet)) hC₀ hZ (hcap mode C₀ Z), ?_, ?_⟩
  · rintro ⟨b, _, hle⟩
    let big := List.replicate (b ⟨0, 0, ∅⟩ + 1) true
    have h : big.length ≤ b ⟨0, 0, ∅⟩ := hle ⟨0, 0, ∅⟩ (.inr ()) big (big, big) (by
      change (big, big) ∈ OracleComp.support
        (ProbOracleComp.lowerWith WordInterface.empty 0 (pure (big, big)))
      rw [ProbOracleComp.lowerWith_pure, OracleComp.support]
      exact Set.mem_singleton_self _)
    simp only [big, List.length_replicate] at h
    omega
  · intro mode C₀ ⟨b, _, hle⟩
    let big := List.replicate (b ⟨0, 0, ∅⟩ + 1) true
    have h : big.length + 2 ≤ b ⟨0, 0, ∅⟩ := hle ⟨0, 0, ∅⟩ (.inr (.net ())) ⟨big, ∅, fun _ => []⟩
      (.net big, P.recordSnapshot 0 big ∅ (fun _ => [])) (by
        change _ ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0
          (pure (AdaptiveNetR.net big, P.recordSnapshot 0 big ∅ (fun _ => []))))
        rw [ProbOracleComp.lowerWith_pure, OracleComp.support]
        exact Set.mem_singleton_self _)
    simp only [big, List.length_replicate] at h
    omega

/-! ### 3. Inline boundary and non-vacuity witnesses -/

/-- Positive non-vacuity: `AdaptiveBoundedEmulation`, `adaptiveCompose_steady_execCut_of_erasing`,
and `isPPT_adaptiveExec_composeAdaptive_sim_of_cuts` hold on the non-`IsReplyBounded` latch
protocol paired with `P.toHybrid` and an `execCut`-admitted `.status`-querying tester. -/
private example :
    let pP := sepParty 2
    let aNet := WordPort.adaptiveNet pP sepUnitBits Decoder.unit
    let P := latchProto 2 fun _ _ s => s
    let ρ := P.toHybrid Unit Unit
    let oNet := adaptiveOuterNetPort pP sepUnitBits pP sepUnitBits Decoder.unit Decoder.unit
    let oRaw := WordPort.sum sepUnitBits (WordPort.sum pP sepUnitBits)
    let oV := adaptiveHybridViewDecoder Decoder.unit Decoder.unit
    let Z : AdaptiveEnvironment 2 Unit Unit _ _ := fun _ _ =>
      (fun C : Finset (Fin 2) => decide ((0 : Fin 2) ∈ C)) <$>
        ProbOracleComp.query (spec := adaptiveExecSpec 2 Unit Unit _ _) (.inl .status)
    let D₀ := adaptiveDummyAdversary (In := Unit) (Out := Unit) (View := Unit)
      (fun _ => (∅ : Finset (Fin 2))) Unit (List Bool)
    AdaptiveBoundedEmulation .adaptive pP aNet sepUnitBits Decoder.unit sepUnitBits Decoder.unit
      P P ∧
    AdaptiveEmulatesOn .adaptive pP oNet
      (AdaptiveProfile.steadyExecCut .adaptive pP oRaw oV oNet (composeAdaptive ρ P))
      (AdaptiveProfile.execCut .adaptive pP oRaw oV oNet (composeAdaptive ρ P))
      (composeAdaptive ρ P) (composeAdaptive ρ P) ∧
    IsPPT encBool (fun κ z => adaptiveExec .adaptive (composeAdaptive ρ P)
      (compAdaptiveSim (adaptiveHybridSim .adaptive (fun _ => ∅) D₀)
        (adaptiveDummyAdversary (fun _ => ∅) _ _)) Z κ z) := by
  intro pP aNet P ρ oNet _ _ Z D₀
  have hidx := WordPort.computable_partyIndex (n := 2) sepUnit
  have hP := latchProto_isPPT 2
  have hPR := latchProto_reachable 2
  have hZ : Z.IsPPT pP oNet := isPPT_oneQueryEnv pP oNet (.inl .status)
    (fun C : Finset (Fin 2) => decide ((0 : Fin 2) ∈ C))
    (fun w => decide ((0 : Fin 2) ∈ (Decoder.finite (Finset (Fin 2))).decode w)) (by realize_ppt)
    fun C => congrArg (fun t => decide ((0 : Fin 2) ∈ t))
      ((Decoder.finite (Finset (Fin 2))).decode_enc C)
  have hdumR : ∀ C₀ : ℕ → Finset (Fin 2),
      (adaptiveDummyAdversary (In := Unit) (Out := Unit) (View := Unit)
        C₀ Unit (List Bool)).IsReachableReplyBounded aNet aNet := fun _ =>
    (Machine.isReplyBounded_id (WordInterface.net aNet)).isReachableReplyBounded
  refine ⟨⟨hidx, hP, hP, fun A hA => ⟨A, hA, fun _ h => h, fun _ _ => .of_eval_eq fun _ _ => rfl⟩⟩,
    adaptiveCompose_steady_execCut_of_erasing .adaptive oNet hidx (hP.toHybrid pP) rfl rfl rfl
      (hPR.toHybrid pP) hPR hPR fun C₀ hC₀ =>
        ⟨_, hdumR C₀, corruptSync_adaptiveDummyAdversary .adaptive C₀ P,
          ⟨Machine.isPPTFamily_id _, hC₀⟩, fun _ h => h, fun _ _ => .of_eval_eq fun _ _ => rfl⟩,
    isPPT_adaptiveExec_composeAdaptive_sim_of_cuts .adaptive (.of_erasing rfl) (.of_erasing rfl)
      (corruptSync_adaptiveDummyAdversary .adaptive _ P) hidx hidx (hP.toHybrid pP) hP
      (Machine.isPPTFamily_id _) (Machine.isPPTFamily_id _) (.const ∅) hZ
      (adaptiveAdversaryCap_dummy pP oNet _ Z)
      ((hPR.toHybrid pP).replyCapOn_absorb Decoder.unit sepUnitBits Decoder.unit rfl .adaptive _ _)
      (AdaptiveExecCap.of_erasing_reachable .adaptive Decoder.unit hPR rfl (hdumR _) _)⟩

/-- Negative falsifiability: returning `some true` to honest party `0` fails to emulate returning
`some false` under `AdaptiveProfile.steadyExecCut` (and hence fails `AdaptiveBoundedEmulation`),
with distinguishing advantage `1` at `C₀ = ∅`. -/
private example :
    let pP : WordPort (Fin 1 × Unit) (Option Bool) :=
      WordPort.party (WordPort.ofDecoder Decoder.unit Decoder.bool)
    let aNet := WordPort.adaptiveNet pP sepUnit Decoder.unit
    let P : AdaptiveProtocol 1 Unit Bool Unit Unit Unit :=
      pureUnitViewProto .erasing (some true) (fun _ => ())
    let Q : AdaptiveProtocol 1 Unit Bool Unit Unit Unit :=
      pureUnitViewProto .erasing (some false) (fun _ => ())
    ¬ AdaptiveEmulatesOn .adaptive pP aNet
        (AdaptiveProfile.steadyExecCut .adaptive pP sepUnit Decoder.unit aNet P)
        (AdaptiveProfile.execCut .adaptive pP sepUnit Decoder.unit aNet Q) P Q ∧
      ¬ AdaptiveBoundedEmulation .adaptive pP aNet sepUnit Decoder.unit sepUnit Decoder.unit
        P Q := by
  intro pP aNet P Q
  refine (fun hnot => ⟨hnot, fun hb => hnot (hb.emulates.mono (fun _ h => ⟨h.1, h.2.1⟩)
    (fun _ h => h) (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => h))⟩) fun hem => ?_
  let D := adaptiveDummyAdversary (n := 1) (In := Unit) (Out := Bool) (View := Unit)
    (fun _ => ∅) Unit Unit
  obtain ⟨S, w⟩ := hem D ⟨Machine.isPPTFamily_id _, .const ∅, steadyAdversaryAdmissible_dummy 0 _⟩
  let f : Option Bool → Bool := fun o => decide (o = some true)
  let Z : AdaptiveEnvironment 1 Unit Bool (AdaptiveNetQ 1 Unit Unit)
      (AdaptiveNetR Bool Unit Unit) := fun _ _ =>
    f <$> ProbOracleComp.query (spec := adaptiveExecSpec 1 Unit Bool _ _) (.inl (.party 0 ()))
  have hZ : Z.IsPPT pP aNet := isPPT_oneQueryEnv pP aNet (.inl (.party 0 ())) _
    (fun r => decide (r = pP.reply (some true))) (by realize_ppt)
    fun _ => decide_eq_decide.mpr pP.reply.injective.eq_iff
  have hPR : P.IsReachableReplyBounded pP sepUnit encUnit := .of_isReplyBounded P.onCorrupt
    (pureUnitViewProto_isReplyBounded pP .erasing (some true)) (.const 0) (fun _ _ _ => le_rfl)
  have hcl := w.close Z ⟨hZ, adaptiveAdversaryCap_dummy pP aNet _ Z,
    hPR.replyCapOn_router Decoder.unit rfl .adaptive _ _⟩ _ (ComputableInPolyTime.const []).isPPTOn
  refine not_negligible_const one_ne_zero ((congrArg Negligible (funext fun κ => ?_)).mpr hcl)
  let mkR b : AdaptiveProtocol 1 Unit Bool Unit Unit Unit := pureUnitViewProto .erasing (some b) id
  have hstep (b : Bool) (A) (sA) (rs : AdaptiveRouterState PUnit Unit 1) :
      PMF.map Prod.fst (Machine.closeEval ((adaptiveExecMachine .adaptive (mkR b) A κ).runFrom
        (Z κ []) (sA, rs))) = PMF.pure (if (0 : Fin 1) ∈ rs.corrupted then false else b) := by
    let M := adaptiveExecMachine .adaptive (mkR b) A κ
    refine (congrArg (fun c => PMF.map Prod.fst (Machine.closeEval c))
      ((M.runFrom_map f _ (sA, rs)).trans (congrArg (Prod.map f _root_.id <$> ·)
        ((M.runFrom_query (.inl (.party 0 ())) (sA, rs)).trans
          (adaptiveExecMachine_handle_inl_party .adaptive (mkR b) A κ 0 () sA rs))))).trans ?_
    cases b <;> split_ifs <;> exact PMF.pure_map _ _
  have hL : (adaptiveExec .adaptive P D Z κ []).eval = PMF.pure true :=
    (Machine.eval_run_eq_bind_closeEval _ _).trans ((PMF.pure_bind _ _).trans
      ((hstep true D PUnit.unit ⟨PUnit.unit, ∅, fun _ => [()]⟩).trans (by simp)))
  have hR : (adaptiveExec .adaptive Q S Z κ []).eval = PMF.pure false :=
    (Machine.eval_run_eq_bind_closeEval _ _).trans ((congrArg (PMF.bind _) (funext fun ⟨sA, rs⟩ =>
      (hstep false S sA rs).trans (show _ = PMF.pure false by simp))).trans (PMF.bind_const _ _))
  simp [sampled, ProbComp.eval_pure, hL, hR, Game.succProbability_pure_true]

/-- Boundary witness for `onCorrupt` preservation in `AdaptiveMachineReplyBounded`: an `.erasing`
protocol keeping `s = []` in `init`/`handle` while `onCorrupt` writes `2 ^ (κ + 1)` bits passes
`AdaptiveProtocolCap` in `.static` mode at `C₀ = ∅`, yet fails in `.adaptive` mode against a
2-query strict-PPT environment calling `.corrupt 0` then `.net ()`. -/
private example :
    let pP := sepParty 1
    let aNet := WordPort.adaptiveNet pP sepUnitBits Decoder.unit
    let P := latchProto 1 fun κ _ _ => List.replicate (2 ^ (κ + 1)) true
    let D : AdaptiveAdversary 1 Unit Unit Unit (List Bool) Unit _ _ :=
      adaptiveDummyAdversary (fun _ => ∅) Unit (List Bool)
    let Z : AdaptiveEnvironment 1 Unit Unit _ _ := fun _ _ =>
      ProbOracleComp.query (.inr (.corrupt 0)) >>= fun _ =>
        ProbOracleComp.query (.inr (.net ())) >>= fun _ => pure true
    Z.IsPPT pP aNet ∧
    AdaptiveProtocolCap .static pP sepUnitBits Decoder.unit P D Z ∧
    ¬ AdaptiveProtocolCap .adaptive pP sepUnitBits Decoder.unit P D Z := by
  intro pP aNet P D Z
  let iE := WordInterface.adaptiveExec pP aNet
  refine ⟨iE.isOraclePPTOn_lowerWith_queryIgnore (fun _ => .inr (.corrupt 0)) (.const (Sum.inr ()))
      (.const (aNet.query (.corrupt 0))) (by fun_prop)
      (iE.isOraclePPTOn_lowerWith_queryIgnore (fun _ => .inr (.net ())) (.const (Sum.inr ()))
        (.const [true, true]) (by fun_prop) (iE.isOraclePPTOn_lowerWith_pure (.const true))),
    protocolCap_static_empty_of_pure pP sepUnitBits Decoder.unit P (pP.reply none).length
      (fun _ s => s = []) (fun _ _ hs => (PMF.mem_support_pure_iff _ _).mp hs)
      (fun _ q s hs => by
        subst hs
        exact match q with
          | .inl _ => ⟨none, [], rfl, le_rfl, rfl⟩
          | .inr _ => ⟨[], [], rfl, Nat.zero_le _, rfl⟩) Z,
    not_protocolCap_dummy_of_ge fun κ L => ?_⟩
  let s₀ : AdaptiveRouterState (List Bool) Unit 1 := ⟨[], ∅, fun _ => [()]⟩
  let s₁ : AdaptiveRouterState (List Bool) Unit 1 :=
    ⟨List.replicate (2 ^ (κ + 1)) true, insert 0 ∅, fun _ => [()]⟩
  refine ⟨s₀, ?_, fun hf => ?_⟩
  · have hi : (adaptiveRouter .adaptive P κ ∅).init.eval = PMF.pure s₀ := by
      simp [adaptiveRouter, P, latchProto, AdaptiveProtocol.applyInitialCorruptions,
        ProbComp.eval_pure, s₀]
    exact hi ▸ (PMF.mem_support_pure_iff s₀ s₀).mpr rfl
  · have h1 := (repliesFitOn_query_pure_iff (m := adaptiveRouter .adaptive P κ ∅)
      (q := .inr (.corrupt 0)) (r := AdaptiveNetR.corrupt (some (P.corruptionReport κ 0 s₁)))
      (s1 := s₁) rfl).mp hf
    have h2 := (repliesFitOn_query_pure_iff (m := adaptiveRouter .adaptive P κ ∅)
      (q := .inr (.net ())) (r := AdaptiveNetR.net (List.replicate (2 ^ (κ + 1)) true))
      (s1 := P.recordSnapshot κ s₁.inner s₁.corrupted s₁.trace) rfl).mp h1.2
    have hlen : (List.replicate (2 ^ (κ + 1)) true).length + 2 ≤ L := h2.1
    simp only [List.length_replicate] at hlen
    omega

end Separations

end Cslib.Crypto.Protocols.UC
