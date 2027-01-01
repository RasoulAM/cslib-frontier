/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveToStaticExecCut
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveToStaticExecCut.Separations
import CslibFrontier.Crypto.Protocols.UC.PPT.EchoSeparation
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Sharpness of ideal-side `AdaptiveProtocolCap .static` under `clampStatic`

Original library infrastructure (no cited theorem): companion to
`CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveToStaticExecCut` showing that clamping an `.adaptive`
`execCut`-witness simulator `S` to `S.clampStatic` can break ideal-side `AdaptiveProtocolCap
.static` when `F` is not reply-bounded, even when `F` is `1`-party, `.erasing`, and strict PPT.
No equivalence to Canetti's ITM UC model ([Canetti2020]) or ordinary static `UC.exec` is claimed.

## Main results

* `Cslib.Crypto.Protocols.UC.Computational.exists_adaptive_execCut_clampStatic_protocolCap_failure`:
  `1`-party `.erasing` strict-PPT protocol and adaptive `execCut` simulator whose `clampStatic`
  hits a `(κ + 1)`-round echo-doubling branch (`2 ^ (κ + 1) + 2 ≤ L`) on a `1`-query
  static `execCut` environment, violating `AdaptiveProtocolCap .static`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020,
  Sections 4.4 and 7.1: background context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Computational

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

section ClampCapSharpness

private abbrev uP : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit
private abbrev bW : WordPort (List Bool) (List Bool) :=
  WordPort.ofDecoder Decoder.bits Decoder.bits
private abbrev p1E : WordPort (Fin 1 × Unit) (Option Unit) := WordPort.party uP
private noncomputable abbrev aNetE :
    WordPort (AdaptiveNetQ 1 Unit (List Bool)) (AdaptiveNetR Unit (List Bool) Unit) :=
  WordPort.adaptiveNet p1E bW Decoder.unit

private def echoGateProto : AdaptiveProtocol 1 Unit Unit (List Bool) (List Bool) Unit where
  machine _ := {
    State := Bool
    init := pure false
    handle
      | .inl _, dead => pure (none, dead)
      | .inr w, dead => pure (if dead then [] else w ++ w, dead) }
  view _ _ _ := ()
  onCorrupt _ _ _ := true
  memory := .erasing

private noncomputable def allTrueCoins (κ : ℕ) : ProbComp Bool :=
  (fun w => decide (w = encUnary κ)) <$> BitString.sampleList κ

private def echoStep :
    List Bool → ProbOracleComp (netSpec (AdaptiveNetQ 1 Unit (List Bool))
      (AdaptiveNetR Unit (List Bool) Unit)) (List Bool) :=
  fun w => (fun | .net u => u | _ => []) <$> ProbOracleComp.query (.net w)

private noncomputable def echoTrapSim :
    AdaptiveAdversary 1 Unit Unit (List Bool) (List Bool) Unit
      (AdaptiveNetQ 1 Unit (List Bool)) (AdaptiveNetR Unit (List Bool) Unit) where
  initial _ := ∅
  machine κ := {
    State := Bool
    init := allTrueCoins κ
    handle q armed :=
      if armed then do
        let rep ← ProbOracleComp.query (.corrupt 0)
        match rep with
        | .corrupt none =>
          let _ ← OracleComp.iterate (κ + 1) echoStep [true]
          pure (.net [], false)
        | _ => pure (.net [], false)
      else
        match q with
        | .party i x => (·, false) <$> ProbOracleComp.query (.party i x)
        | .corrupt _ => pure (.corrupt none, false)
        | .net w => (·, false) <$> ProbOracleComp.query (.net w) }

private def oneNetEnv :
    AdaptiveEnvironment 1 Unit Unit
      (AdaptiveNetQ 1 Unit (List Bool)) (AdaptiveNetR Unit (List Bool) Unit) :=
  fun _ _ =>
    ProbOracleComp.query (spec := adaptiveExecSpec 1 Unit Unit _ _) (.inr (.net [true])) >>=
      fun _ => pure true

private theorem eval_allTrueCoins_true (κ : ℕ) :
    (allTrueCoins κ).eval true = (2 ^ κ : ℝ≥0∞)⁻¹ := by
  rw [allTrueCoins, ProbComp.eval_map, BitString.eval_sampleList, PMF.map_apply,
    tsum_eq_single (encUnary κ)]
  · simp [BitString.uniformList_apply, encUnary_apply]
  · intro w hw
    simp only [hw, decide_false, Bool.true_eq_false, ↓reduceIte]

private theorem echoGateProto_isPPT : echoGateProto.IsPPT p1E bW Decoder.unit := by
  let EIn := encHandlerCall (encPPTParam 0) (encFinite (Unit ⊕ Unit)) encBits
  let br : Unit ⊕ Unit → PPTParam 0 × ((Unit ⊕ Unit) × List Bool) × List Bool →
      List Bool × List Bool
    | .inl (), ⟨_, _, stW⟩ => (p1E.reply none, [Decoder.bool.decode stW])
    | .inr (), ⟨_, ⟨_, w⟩, stW⟩ =>
        let dead := Decoder.bool.decode stW
        (if dead then [] else w ++ w, [dead])
  have hh : ComputableInPolyTime (fun ⟨p, ⟨ch, w⟩, st⟩ => br ch (p, (ch, w), st)) EIn
      (encProd encBits encBits) :=
    ComputableInPolyTime.finite_cases (tagEncoding := encFinite (Unit ⊕ Unit))
      (tag := fun ⟨_, ⟨ch, _⟩, _⟩ => ch) (branch := br) (by realize_ppt [EIn, encHandlerCall]) fun
        | .inl () => by realize_ppt [br, EIn, encHandlerCall]
        | .inr () => by realize_ppt [br, EIn, encHandlerCall]
  exact ⟨{
    machine := {
      codec := fun _ _ => WordCodec.ofDecoder Decoder.bool
      init := (ComputableInPolyTime.const [false]).isPPTOn.congr fun _ => rfl
      normalize := WordCodec.computable_normalize_ofDecoder Decoder.bool
      growth := fun _ _ => 1, growth_poly := .const 1
      handle := hh.isOraclePPTOn.of_eq fun ⟨_, ⟨ch, w⟩, st⟩ => by
        rcases ch with ⟨⟩ | ⟨⟩
        · rfl
        · dsimp only [wordHandle, echoGateProto, StateT.run, br, WordInterface.protocol,
            WordInterface.sum, WordInterface.net, WordCodec.ofDecoder, bW, WordPort.ofDecoder,
            Decoder.bits]
          cases Decoder.bool.decode st <;> simp [ProbOracleComp.lowerWith_pure]
      preserve := fun _ _ _ _ hx => by
        obtain ⟨⟨_, b⟩, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
        change ([b]).length ≤ _
        simp }
    view_poly := .const (), viewBound := fun _ => 0, viewBound_poly := .const 0
    view_le := fun _ _ _ => le_rfl
    onCorrupt_poly := .const [true]
    corruptGrowth := fun _ => 1, corruptGrowth_poly := .const 1
    corrupt_le := fun _ _ _ => by
      change ([true]).length ≤ _
      simp }⟩

private theorem echoTrapSim_loop_isPPT :
    let iN := WordInterface.net aNetE
    let EIn := encHandlerCall (encPPTParam 0) (encFinite iN.Channel) encBits
    IsOraclePPTOn EIn encBits fun x =>
      ProbOracleComp.lowerWith iN x.1.replyBound
        (OracleComp.iterate (x.1.secParam + 1) echoStep [true]) := by
  intro iN EIn
  let getNet : List Bool → List Bool := fun u =>
    if u.headD false && u.tail.headD false then u.tail.tail else []
  have hstepEq : ∀ (b : ℕ) (w : List Bool), ProbOracleComp.lowerWith iN b (echoStep w) =
      getNet <$> (List.take b <$> ProbOracleComp.query
        (spec := fun _ : Unit × List Bool => List Bool) ((), true :: true :: w)) := fun b w => by
    simp only [echoStep, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery, Functor.map_map]
    exact congrArg (· <$> _) (funext fun r => by
      rcases r.take b with _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> rfl)
  have hstep := ((IsOraclePPTOn.query_take (Operation := Unit) ()
    (show ComputableInPolyTime (fun p : (PPTParam 0 × (Unit × List Bool) × List Bool) × List Bool
      => true :: true :: p.2) (encProd EIn encBits) encBits by realize_ppt [EIn, encHandlerCall])
    (limit := fun p => (Prod.fst p.1).replyBound) (by realize_ppt [EIn, encHandlerCall])).map
    (show ComputableInPolyTime getNet encBits encBits by realize_ppt [getNet])).of_eq
    (g := fun p => ProbOracleComp.lowerWith iN (Prod.fst p.1).replyBound (echoStep p.2))
    fun ⟨⟨p, _⟩, w⟩ => (hstepEq p.replyBound w).symm
  have hr : ComputableInPolyTime (fun x : PPTParam 0 × (iN.Channel × List Bool) × List Bool =>
      x.1.replyBound) EIn encUnary := by realize_ppt [EIn, encHandlerCall]
  exact isOraclePPTOn_lowerWith_iterate iN (encIn := EIn) (encSt := encBits)
    (count := fun x => x.1.secParam + 1) (init := fun _ => [true]) (step := fun _ => echoStep)
    (by realize_ppt [EIn, encHandlerCall]) (.const [true]) hstep
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hr.polyBounded_length)
    fun (x : PPTParam 0 × (Unit × List Bool) × List Bool) _ _ hnext => by
      rw [hstepEq, Functor.map_map] at hnext
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact ((show (getNet (u.take x.1.replyBound)).length ≤ (u.take x.1.replyBound).length by
        dsimp only [getNet]
        split_ifs <;> simp only [List.length_tail, List.length_nil] <;> omega).trans
          (List.length_take_le _ u)).trans (Nat.le_add_left _ _)

private theorem echoTrapSim_armed_isPPT :
    let iN := WordInterface.net aNetE
    let EIn := encHandlerCall (encPPTParam 0) (encFinite iN.Channel) encBits
    IsOraclePPTOn EIn (encProd encBits encBits) fun ⟨p, _, _⟩ =>
      ProbOracleComp.lowerWith iN p.replyBound
        (ProbOracleComp.query (.corrupt 0) >>= fun rep => match rep with
          | .corrupt none => OracleComp.iterate (p.secParam + 1) echoStep [true] >>= fun _ =>
              pure (aNetE.reply (.net []), [false])
          | _ => pure (aNetE.reply (.net []), [false])) := by
  intro iN EIn
  let out0 : List Bool × List Bool := (aNetE.reply (.net []), [false])
  have hq := iN.isOraclePPTOn_lowerWith_query (input := EIn) (query := fun _ => .corrupt 0)
    (limit := fun x => x.1.replyBound) (.const ()) (.const (aNetE.query (.corrupt 0)))
    (by realize_ppt [EIn, encHandlerCall])
  have hbr := IsOraclePPTOn.cond (input := encProd EIn encBits) (output := encProd encBits encBits)
    (show ComputableInPolyTime (fun p : (PPTParam 0 × (Unit × List Bool) × List Bool) × List Bool
      => p.2.headD false && !p.2.tail.headD false && !p.2.tail.tail.headD false)
      (encProd EIn encBits) encBool by realize_ppt [EIn, encHandlerCall])
    ((echoTrapSim_loop_isPPT.preprocess (.fst EIn encBits)).map
      (ComputableInPolyTime.const (encOut := encProd encBits encBits) out0))
    (ComputableInPolyTime.const (encOut := encProd encBits encBits) out0).isOraclePPTOn
  refine (hq.bind_with (second := fun ⟨p, _, _⟩ rw0 =>
      if rw0.headD false && !rw0.tail.headD false && !rw0.tail.tail.headD false then
        (fun _ => out0) <$> ProbOracleComp.lowerWith iN p.replyBound
          (OracleComp.iterate (p.secParam + 1) echoStep [true])
      else pure out0) hbr).of_eq fun _ => ?_
  simp only [ProbOracleComp.lowerWith_bind, bind_map_left, out0]
  refine bind_congr fun rep => ?_
  have hcond : ((iN.reply (.corrupt 0) rep).headD false && !(iN.reply (.corrupt 0) rep).tail.headD
      false && !(iN.reply (.corrupt 0) rep).tail.tail.headD false) =
      match rep with | .corrupt none => true | _ => false := by
    rcases rep with _ | (_ | _) | _ <;> rfl
  rw [hcond]
  rcases rep with _ | (_ | _) | _ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.lowerWith_bind,
      ProbOracleComp.lowerWith_pure, map_eq_pure_bind]

private theorem echoTrapSim_isPPT : echoTrapSim.IsPPT aNetE aNetE := by
  let iN := WordInterface.net aNetE
  let EIn := encHandlerCall (encPPTParam 0) (encFinite iN.Channel) encBits
  have _ := aNetE.queryDecoder.computableInPolyTime.encoding_comp
  have _ := aNetE.replyDecoder.computableInPolyTime.encoding_comp
  have hunarmed : IsOraclePPTOn EIn (encProd encBits encBits) fun ⟨p, ⟨_, w⟩, _⟩ =>
      ProbOracleComp.lowerWith iN p.replyBound (match aNetE.queryDecoder.decode w with
        | .party i u => (fun r => (aNetE.reply r, [false])) <$> ProbOracleComp.query (.party i u)
        | .corrupt _ => pure (aNetE.reply (.corrupt none), [false])
        | .net u => (fun r => (aNetE.reply r, [false])) <$> ProbOracleComp.query (.net u)) := by
    have hq := (IsOraclePPTOn.query_take (Operation := Unit) ()
      (show ComputableInPolyTime (fun x : PPTParam 0 × (Unit × List Bool) × List Bool =>
        aNetE.query (aNetE.queryDecoder.decode (Prod.snd (Prod.fst x.2)))) EIn encBits by
        realize_ppt [EIn, encHandlerCall])
      (limit := fun x => x.1.replyBound) (by realize_ppt [EIn, encHandlerCall])).map
      (show ComputableInPolyTime (fun w : List Bool =>
        (aNetE.reply (aNetE.replyDecoder.decode w), [false])) encBits (encProd encBits encBits) by
        realize_ppt)
    refine (IsOraclePPTOn.cond (show ComputableInPolyTime (fun x : PPTParam 0 ×
        (Unit × List Bool) × List Bool =>
        let w := Prod.snd (Prod.fst x.2)
        w.headD false && !w.tail.headD false) EIn encBool by realize_ppt [EIn, encHandlerCall])
      (ComputableInPolyTime.const (aNetE.reply (.corrupt none), [false])).isOraclePPTOn hq).of_eq
      fun ⟨_, ⟨(), w⟩, _⟩ => by
      rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;>
        simp [aNetE, WordPort.adaptiveNet, WordPort.ofEquiv, WordPort.ofDecoder, Decoder.mapEquiv,
          Decoder.map, Decoder.sum, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
          ProbOracleComp.simulate_query, WordInterface.lowerQuery, Functor.map_map, iN,
          WordInterface.net]
  exact ⟨{
    codec := fun _ _ => WordCodec.ofDecoder Decoder.bool
    init := ((IsPPTOn.of_seeded (show ComputableInPolyTime (fun p : PPTParam 0 => p.secParam)
        (encPPTParam 0) encUnary by realize_ppt)
      (show ComputableInPolyTime (fun p : PPTParam 0 × List Bool =>
        [decide (p.2 = encUnary p.1.secParam)]) (encProd (encPPTParam 0) encBits) encBits by
        realize_ppt))).congr fun _ => by
      simp only [echoTrapSim, allTrueCoins, ProbComp.eval_map, PMF.map_comp]
      rfl
    normalize := WordCodec.computable_normalize_ofDecoder Decoder.bool
    growth := fun _ _ => 1, growth_poly := .const 1
    handle := (IsOraclePPTOn.cond (show ComputableInPolyTime (fun x : PPTParam 0 ×
        (Unit × List Bool) × List Bool => Decoder.bool.decode (Prod.snd x.2)) EIn encBool by
        realize_ppt [EIn, encHandlerCall]) echoTrapSim_armed_isPPT hunarmed).of_eq
      fun ⟨_, ⟨(), w⟩, st⟩ => by
      dsimp only [wordHandle, echoTrapSim, StateT.run, WordCodec.ofDecoder, iN, WordInterface.net]
      cases Decoder.bool.decode st
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases aNetE.queryDecoder.decode w <;>
          simp [ProbOracleComp.lowerWith_map, ProbOracleComp.lowerWith_pure, Functor.map_map]
      · simp only [↓reduceIte, ProbOracleComp.lowerWith_bind, map_bind]
        refine bind_congr fun rep => ?_
        rcases rep with _ | (_ | _) | _ <;>
          simp [ProbOracleComp.lowerWith_map, ProbOracleComp.lowerWith_pure,
            Functor.map_map, map_pure]
    preserve := fun _ _ _ _ hx => by
      obtain ⟨⟨_, b⟩, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact Nat.le_add_left 1 _ }⟩

private theorem echoTrapSim_isReplyBounded :
    Machine.IsReplyBounded (n := 0) (fun κ _ => echoTrapSim.machine κ)
      (WordInterface.net aNetE) (WordInterface.net aNetE) := by
  let c0 := (aNetE.reply (.corrupt none)).length + (aNetE.reply (.net [])).length
  obtain ⟨c, d, hcd⟩ :=
    aNetE.replyDecoder.computableInPolyTime.encoding_comp.polyBounded_length.exists_le
  have hr : ComputableInPolyTime (fun p : PPTParam 0 => p.replyBound) (encPPTParam 0) encUnary :=
    by realize_ppt
  have hpb : PolyBounded (fun p : PPTParam 0 => (encPPTParam 0 p).length) (fun p => p.replyBound) :=
    by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hr.polyBounded_length
  refine ⟨fun p => c * (p.replyBound + 1) ^ d + c0,
    ((((hpb.add (.const 1)).pow d).mul (.const c)).add (.const c0)).mono fun p => by
      simp [mul_comm],
    fun p q armed x hx => ?_⟩
  cases armed
  · cases q with
    | party _ _ | net _ =>
      change x ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net aNetE) p.replyBound
        ((·, false) <$> ProbOracleComp.query _)) at hx
      rw [ProbOracleComp.lowerWith_map, ProbOracleComp.lowerWith, ProbOracleComp.simulate_query,
        WordInterface.lowerQuery, Functor.map_map, Functor.map_map] at hx
      obtain ⟨w', _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact (hcd (w'.take p.replyBound)).trans
        ((Nat.mul_le_mul_left c (Nat.pow_le_pow_left
          (Nat.add_le_add_right (List.length_take_le _ _) 1) d)).trans (Nat.le_add_right _ _))
    | corrupt _ =>
      rcases x with ⟨r, st'⟩
      dsimp only [echoTrapSim, StateT.run] at hx
      simp only [Bool.false_eq_true, ↓reduceIte] at hx
      supp_cases hx [ProbOracleComp.lowerWith_pure]
      dsimp only [WordInterface.net, c0]
      omega
  · change x ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net aNetE) p.replyBound
      (ProbOracleComp.query (.corrupt 0) >>= fun rep => match rep with
        | .corrupt none => OracleComp.iterate (p.secParam + 1) echoStep [true] >>= fun _ =>
            pure (.net [], false)
        | _ => pure (.net [], false))) at hx
    rw [ProbOracleComp.lowerWith_bind] at hx
    obtain ⟨rep, _, hrep⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
    have hnet : ∀ {p0 : ProbOracleComp _ (AdaptiveNetR Unit (List Bool) Unit × Bool)},
        p0 = pure (.net [], false) →
        x ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net aNetE) p.replyBound p0)
        → ((WordInterface.net aNetE).reply q x.1).length ≤ c * (p.replyBound + 1) ^ d + c0 := by
      rintro _ rfl h
      supp_cases h [ProbOracleComp.lowerWith_pure]
      dsimp only [WordInterface.net, c0]
      omega
    rcases rep with _ | (_ | _) | _
    · exact hnet rfl hrep
    · rw [ProbOracleComp.lowerWith_bind] at hrep
      obtain ⟨_, _, hp⟩ := OracleComp.mem_supportWith_bind_iff.mp hrep
      exact hnet rfl hp
    · exact hnet rfl hrep
    · exact hnet rfl hrep

private theorem echoGateProto_dead_repliesFit {St α : Type} (κ b : ℕ)
    (o : WordInterface.empty.Channel × List Bool → StateT St PMF (List Bool))
    (prog : ProbOracleComp (adaptiveProtocolSpec 1 Unit Unit (List Bool) (List Bool) Unit) α)
    (rs : AdaptiveRouterState Bool Unit 1) (hdead : rs.inner = true) (sO : St) :
    let c0 := (p1E.reply none).length + Nat.card (Finset (Fin 1)) +
      (aNetE.reply (.corrupt (some { current := (), history := none }))).length + 4
    RepliesFitOn (adaptiveRouter .adaptive echoGateProto κ ∅) WordInterface.empty
      (WordInterface.adaptiveExec p1E aNetE) b c0 o prog rs sO := by
  intro c0
  refine RepliesFitOn.of_inv (adaptiveRouter .adaptive echoGateProto κ ∅) WordInterface.empty
    (WordInterface.adaptiveExec p1E aNetE) b c0 (fun s => s.inner = true)
    (fun q s x hs hx => ?_) o prog rs hdead sO
  rcases q with (⟨i, _⟩ | _) | (⟨i, _⟩ | i | w) <;>
    dsimp only [adaptiveRouter, echoGateProto, StateT.run] at hx
  · by_cases hi : i ∈ s.corrupted <;> simp only [hi, hs, ↓reduceIte, pure_bind] at hx <;>
      supp_cases hx [ProbOracleComp.lowerWith_pure] <;>
      exact ⟨show (p1E.reply none).length ≤ c0 by omega, by first | exact hs | rfl⟩
  · supp_cases hx [ProbOracleComp.lowerWith_pure]
    exact ⟨(length_encFinite_lt s.corrupted).le.trans (by omega), hs⟩
  · by_cases hi : i ∈ s.corrupted <;> simp only [hi, hs, ↓reduceIte, pure_bind] at hx <;>
      supp_cases hx [ProbOracleComp.lowerWith_pure] <;>
      exact ⟨show (p1E.reply none).length + 1 ≤ c0 by omega, by first | exact hs | rfl⟩
  · by_cases hi : i ∈ s.corrupted <;> simp only [hi, ↓reduceIte] at hx <;>
      supp_cases hx [ProbOracleComp.lowerWith_pure] <;>
      exact ⟨show (aNetE.reply (.corrupt (some { current := (), history := none }))).length ≤ c0
        by omega, by first | exact hs | rfl⟩
  · simp only [hs, ↓reduceIte, pure_bind] at hx
    supp_cases hx [ProbOracleComp.lowerWith_pure]
    exact ⟨show 2 ≤ c0 by omega, rfl⟩

private theorem echoTrapSim_unarmed_runFrom {α : Type} (κ : ℕ)
    (prog : ProbOracleComp (adaptiveExecSpec 1 Unit Unit _ _) α) :
    let D := adaptiveDummyAdversary (In := Unit) (Out := Unit) (View := Unit)
      (fun _ => (∅ : Finset (Fin 1))) (List Bool) (List Bool)
    (liftAdaptiveAdversary (echoTrapSim.machine κ)).runFrom prog false =
      (fun p => (p.1, false)) <$>
        (liftAdaptiveAdversary (D.clampStatic.machine κ)).runFrom prog PUnit.unit := by
  intro D
  let M₁ := liftAdaptiveAdversary (n := 1) (In := Unit) (Out := Unit) (echoTrapSim.machine κ)
  let M₂ := liftAdaptiveAdversary (n := 1) (In := Unit) (Out := Unit) (D.clampStatic.machine κ)
  induction prog with
  | pure a => rfl
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      have hk : PFunctor.FreeM.liftBind (Sum.inl k) cont =
          ProbOracleComp.sample (ProbComp.unifFin k) >>= cont := rfl
      have h1 := Machine.runFrom_bind M₁ (ProbOracleComp.sample (ProbComp.unifFin k)) cont false
      have h2 := Machine.runFrom_bind M₂ (ProbOracleComp.sample (ProbComp.unifFin k)) cont
        PUnit.unit
      have hs1 := Machine.runFrom_sample M₁ (ProbComp.unifFin k) false
      have hs2 := Machine.runFrom_sample M₂ (ProbComp.unifFin k) PUnit.unit
      rw [hk, h1, h2, hs1, hs2, bind_map_left, bind_map_left, map_bind]
      exact bind_congr fun u => ih u
    | inr q =>
      have hq : PFunctor.FreeM.liftBind (Sum.inr q) cont = ProbOracleComp.query q >>= cont := rfl
      have h1 := Machine.runFrom_bind M₁ (ProbOracleComp.query q) cont false
      have h2 := Machine.runFrom_bind M₂ (ProbOracleComp.query q) cont PUnit.unit
      have hq1 := Machine.runFrom_query M₁ q false
      have hq2 := Machine.runFrom_query M₂ q PUnit.unit
      rw [hq, h1, h2, hq1, hq2, map_bind]
      cases q with
      | inl pq =>
        simp only [M₁, M₂, liftAdaptiveAdversary, Machine.liftRight, StateT.run, StateT.lift,
          bind_assoc, pure_bind]
        exact bind_congr fun r => ih r
      | inr aq =>
        cases aq with
        | party _ _ | net _ =>
          simp only [M₁, M₂, liftAdaptiveAdversary, Machine.liftRight, echoTrapSim, D,
            AdaptiveAdversary.clampStatic, adaptiveDummyAdversary, clampNetProgram,
            Bool.false_eq_true, ↓reduceIte, StateT.run, Machine.liftRightProgram_map,
            Machine.liftRightProgram_query, bind_map_left, Machine.id]
          exact bind_congr fun r => ih r
        | corrupt _ =>
          simp only [M₁, M₂, liftAdaptiveAdversary, Machine.liftRight, echoTrapSim, D,
            AdaptiveAdversary.clampStatic, adaptiveDummyAdversary, clampNetProgram,
            Bool.false_eq_true, Finset.notMem_empty, ↓reduceIte, StateT.run,
            Machine.liftRightProgram_pure, pure_bind, Machine.id]
          exact ih (.corrupt none)

private theorem echoTrapSim_armed_repliesFit {St α : Type} (κ b L : ℕ)
    (o : WordInterface.empty.Channel × List Bool → StateT St PMF (List Bool))
    (prog : ProbOracleComp (adaptiveExecSpec 1 Unit Unit _ _) α)
    (rs : AdaptiveRouterState Bool Unit 1) (hrs : rs.corrupted = ∅) (sO : St) :
    let c0 := (p1E.reply none).length + Nat.card (Finset (Fin 1)) +
      (aNetE.reply (.corrupt (some { current := (), history := none }))).length + 4
    RepliesFitOn (adaptiveRouter .adaptive echoGateProto κ ∅) WordInterface.empty
      (WordInterface.adaptiveExec p1E aNetE) b (L + c0) o
      ((liftAdaptiveAdversary (echoTrapSim.machine κ)).runFrom prog true) rs sO := by
  intro c0
  let M₁ := liftAdaptiveAdversary (n := 1) (In := Unit) (Out := Unit) (echoTrapSim.machine κ)
  induction prog generalizing rs sO with
  | pure a =>
    exact RepliesFitOn.pure (m := adaptiveRouter .adaptive echoGateProto κ ∅) (a, true) rs sO
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      rw [show PFunctor.FreeM.liftBind (Sum.inl k) cont =
        ProbOracleComp.sample (ProbComp.unifFin k) >>= cont from rfl,
        Machine.runFrom_bind M₁ _ cont true, Machine.runFrom_sample M₁ _ true, bind_map_left]
      exact RepliesFitOn.bind_sample_iff.mpr fun u _ => ih u rs hrs sO
    | inr q =>
      rw [show PFunctor.FreeM.liftBind (Sum.inr q) cont = ProbOracleComp.query q >>= cont from rfl,
        Machine.runFrom_bind M₁ _ cont true, Machine.runFrom_query M₁ q true]
      cases q with
      | inl pq =>
        simp only [M₁, liftAdaptiveAdversary, Machine.liftRight, StateT.run, StateT.lift,
          bind_assoc, pure_bind]
        refine repliesFitOn_query_iff.mpr fun r rs' t hx => ?_
        rcases pq with ⟨_, _⟩ | _
        · simp only [adaptiveRouter, echoGateProto, StateT.run, hrs, Finset.notMem_empty,
            ↓reduceIte, pure_bind] at hx
          supp_cases hx [ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
          exact ⟨show (p1E.reply none).length ≤ L + c0 by omega, ih none _ rfl t⟩
        · supp_cases hx [adaptiveRouter, StateT.run, ProbOracleComp.lowerWith_pure,
            ProbOracleComp.runWith_pure]
          exact ⟨(length_encFinite_lt rs.corrupted).le.trans (by omega), ih rs.corrupted rs hrs t⟩
      | inr _ =>
        simp only [M₁, liftAdaptiveAdversary, Machine.liftRight, echoTrapSim, StateT.run,
          ↓reduceIte, Machine.liftRightProgram_bind, Machine.liftRightProgram_query, bind_assoc]
        refine repliesFitOn_query_iff.mpr fun _ _ t hx => ?_
        simp only [adaptiveRouter, echoGateProto, StateT.run, hrs, Finset.notMem_empty,
          ↓reduceIte] at hx
        supp_cases hx [ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
        exact ⟨show (aNetE.reply (.corrupt (some { current := (), history := none }))).length ≤
            L + c0 by omega,
          (echoGateProto_dead_repliesFit κ b o _ _ rfl t).mono_cap (Nat.le_add_left _ _)⟩

private theorem echoTrapSim_protocolCap_adaptive
    (Z : AdaptiveEnvironment 1 Unit Unit _ _)
    (hcap : AdaptiveProtocolCap .adaptive p1E bW Decoder.unit echoGateProto
      (adaptiveDummyAdversary (fun _ => ∅) (List Bool) (List Bool)).clampStatic Z) :
    AdaptiveProtocolCap .adaptive p1E bW Decoder.unit echoGateProto echoTrapSim Z := by
  let c0 := (p1E.reply none).length + Nat.card (Finset (Fin 1)) +
    (aNetE.reply (.corrupt (some { current := (), history := none }))).length + 4
  obtain ⟨cap, hcapPoly, hfit⟩ := hcap
  refine ⟨fun e => cap e + c0, by realize_ppt, fun e St o sO s₀ hs₀ => ?_⟩
  rw [absorbAdaptiveAdversary, Machine.link, RepliesFitOn.bind_sample_iff]
  intro armed _
  rw [map_eq_bind_pure_comp]
  refine RepliesFitOn.bind ?_ fun _ s₁ s' _ => .pure _ s₁ s'
  cases armed
  · rw [echoTrapSim_unarmed_runFrom, map_eq_bind_pure_comp]
    have hD' := RepliesFitOn.bind_sample_iff.mp (hfit e St o sO s₀ hs₀) PUnit.unit (by
      simp only [liftAdaptiveAdversary, Machine.liftRight, AdaptiveAdversary.clampStatic,
        adaptiveDummyAdversary, Machine.id, ProbComp.eval_pure, PMF.support_pure]
      rfl)
    rw [map_eq_bind_pure_comp] at hD'
    exact ((RepliesFitOn.bind_iff.mp hD').1.mono_cap (Nat.le_add_right _ _)).bind
      fun _ s₁ s' _ => .pure _ s₁ s'
  · have hC0 : s₀.corrupted = ∅ := by
      supp_cases hs₀ [adaptiveRouter, ProbComp.eval_bind, ProbComp.eval_pure] with ⟨_, _, rfl⟩
      rfl
    exact echoTrapSim_armed_repliesFit e.secParam e.replyBound (cap e) o
      (Z e.secParam e.aux) s₀ hC0 sO

private theorem eval_adaptiveExec_echoTrapSim (Z : AdaptiveEnvironment 1 Unit Unit _ _)
    (κ : ℕ) (z : List Bool) :
    let D := adaptiveDummyAdversary (In := Unit) (Out := Unit) (View := Unit)
      (fun _ => (∅ : Finset (Fin 1))) (List Bool) (List Bool)
    (adaptiveExec .adaptive echoGateProto echoTrapSim Z κ z).eval =
      (allTrueCoins κ).eval.bind fun armed =>
        if armed then ((adaptiveRouter .adaptive echoGateProto κ ∅).run (Prod.fst <$>
          (liftAdaptiveAdversary (echoTrapSim.machine κ)).runFrom (Z κ z) true)).eval
        else (adaptiveExec .adaptive echoGateProto D.clampStatic Z κ z).eval := by
  intro D
  let s₀ : (adaptiveRouter .adaptive echoGateProto κ ∅).State := ⟨false, ∅, fun _ => [()]⟩
  have hinit : (adaptiveRouter .adaptive echoGateProto κ ∅).init.eval = PMF.pure s₀ := by
    simp [adaptiveRouter, echoGateProto, AdaptiveProtocol.applyInitialCorruptions,
      ProbComp.eval_pure, s₀]
  rw [adaptiveExec_eq_adaptiveExec_dummy, adaptiveExec_dummyAdversary, absorbAdaptiveAdversary,
    Machine.link, Machine.eval_run_eq_bind_closeEval]
  change ((adaptiveRouter .adaptive echoGateProto κ ∅).init.eval.bind fun s => PMF.map Prod.fst
    (Machine.closeEval ((adaptiveRouter .adaptive echoGateProto κ ∅).runFrom
      (ProbOracleComp.sample (allTrueCoins κ) >>= fun armed => Prod.fst <$>
        (liftAdaptiveAdversary (echoTrapSim.machine κ)).runFrom (Z κ z) armed) s))) = _
  rw [hinit, PMF.pure_bind, Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left,
    Machine.closeEval_bind, Machine.closeEval_sample, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun armed => ?_)
  cases armed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [adaptiveExec_eq_adaptiveExec_dummy, adaptiveExec_dummyAdversary,
      Machine.eval_run_eq_bind_closeEval, show (adaptiveRouter .adaptive echoGateProto κ
        (D.clampStatic.initial κ)).init.eval = PMF.pure s₀ from hinit]
    refine Eq.trans ?_ (PMF.pure_bind s₀ _).symm
    congr 3
    rw [echoTrapSim_unarmed_runFrom]
    simp only [absorbAdaptiveAdversary, Machine.link, liftAdaptiveAdversary, Machine.liftRight,
      AdaptiveAdversary.clampStatic, adaptiveDummyAdversary, Machine.id, D,
      ProbOracleComp.sample_pure, pure_bind]
    exact Functor.map_map (f := ProbOracleComp (adaptiveProtocolSpec 1 Unit Unit (List Bool)
      (List Bool) Unit)) (fun p : Bool × PUnit => (p.1, false))
      (Prod.fst : Bool × Bool → Bool) _
  · simp only [↓reduceIte, Machine.eval_run_eq_bind_closeEval, hinit, PMF.pure_bind]

private theorem echoTrapSim_close_adaptive (Z : AdaptiveEnvironment 1 Unit Unit _ _) :
    let D := adaptiveDummyAdversary (In := Unit) (Out := Unit) (View := Unit)
      (fun _ => (∅ : Finset (Fin 1))) (List Bool) (List Bool)
    Close (adaptiveExec .adaptive echoGateProto D.clampStatic Z)
      (adaptiveExec .adaptive echoGateProto echoTrapSim Z) := by
  intro D draw _
  refine negligible_of_le (negligible_geometric (ratio := (1 / 2 : ℝ≥0)) (by norm_num)) fun κ => ?_
  let μD := sampled (adaptiveExec .adaptive echoGateProto D.clampStatic Z) draw κ
  let μS := sampled (adaptiveExec .adaptive echoGateProto echoTrapSim Z) draw κ
  let μT : PMF Bool := (draw κ).eval.bind fun z => ((adaptiveRouter .adaptive echoGateProto κ
    ∅).run (Prod.fst <$> (liftAdaptiveAdversary (echoTrapSim.machine κ)).runFrom (Z κ z) true)).eval
  have hS : μS = (allTrueCoins κ).eval.bind fun armed => if armed then μT else μD := by
    simp only [μS, μT, μD, sampled, eval_adaptiveExec_echoTrapSim]
    rw [PMF.bind_comm]
    exact congrArg (PMF.bind _) (funext fun | true => rfl | false => rfl)
  rw [← NNReal.coe_le_coe, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  have hsum : (allTrueCoins κ).eval true + (allTrueCoins κ).eval false = 1 := by
    simpa [Fintype.sum_bool] using (allTrueCoins κ).eval.tsum_coe
  have hSt : (μS true).toReal = ((allTrueCoins κ).eval true).toReal * (μT true).toReal +
      ((allTrueCoins κ).eval false).toReal * (μD true).toReal := by
    rw [hS, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hDt : (μD true).toReal = ((allTrueCoins κ).eval true).toReal * (μD true).toReal +
      ((allTrueCoins κ).eval false).toReal * (μD true).toReal := by
    have h := congrArg ENNReal.toReal (show μD true = (allTrueCoins κ).eval true * μD true +
      (allTrueCoins κ).eval false * μD true by rw [← add_mul, hsum, one_mul])
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul] at h
  have hbd : |(μD true).toReal - (μT true).toReal| ≤ 1 := by
    have h0 : 0 ≤ (μD true).toReal ∧ 0 ≤ (μT true).toReal :=
      ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩
    have h1 : (μD true).toReal ≤ 1 ∧ (μT true).toReal ≤ 1 :=
      ⟨ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one μD true),
       ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one μT true)⟩
    rw [abs_le]
    constructor <;> linarith
  rw [show (μD true).toReal - (μS true).toReal =
      ((allTrueCoins κ).eval true).toReal * ((μD true).toReal - (μT true).toReal) by linarith,
    abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, eval_allTrueCoins_true,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  refine (mul_le_mul_of_nonneg_left hbd (by positivity)).trans ?_
  push_cast
  rw [one_div, inv_pow, mul_one]

private theorem oneNetEnv_tests_static :
    let D := adaptiveDummyAdversary (In := Unit) (Out := Unit) (View := Unit)
      (fun _ => (∅ : Finset (Fin 1))) (List Bool) (List Bool)
    (AdaptiveProfile.execCut .static p1E bW Decoder.unit aNetE echoGateProto).Tests
      p1E aNetE D oneNetEnv := by
  intro D
  let iE := WordInterface.adaptiveExec p1E aNetE
  refine ⟨iE.isOraclePPTOn_lowerWith_queryIgnore (fun _ => .inr (.net [true]))
      (.const (Sum.inr () : iE.Channel)) (.const (aNetE.query (.net [true]))) (by fun_prop)
      (iE.isOraclePPTOn_lowerWith_pure (.const true)),
    adaptiveAdversaryCap_dummy p1E aNetE _ oneNetEnv,
    ⟨fun _ => 4, .const 4, fun e _ o sO s₀ hs₀ => ?_⟩⟩
  rw [absorbAdaptiveAdversary_dummy]
  have hdead : s₀.inner = false := by
    supp_cases hs₀ [adaptiveRouter, echoGateProto, AdaptiveProtocol.applyInitialCorruptions,
      List.finRange_succ, List.finRange_zero, ProbComp.eval_bind, ProbComp.eval_pure]
    rfl
  have hst : ((adaptiveRouter .static echoGateProto e.secParam ∅).handle
      (.inr (.net [true]))).run s₀ = pure (.net [true, true],
        echoGateProto.recordSnapshot e.secParam false s₀.corrupted s₀.trace) := by
    simp [adaptiveRouter, echoGateProto, StateT.run, hdead]
  exact (repliesFitOn_query_pure_iff hst).mpr ⟨le_rfl, .pure true _ sO⟩

private def echoProtoStep (u : List Bool) :
    ProbOracleComp (adaptiveProtocolSpec 1 Unit Unit (List Bool) (List Bool) Unit) (List Bool) :=
  Machine.liftRightProgram (adaptivePartySpec 1 Unit Unit) (echoStep u)

private theorem echo_threshold_of_alive {St α : Type} (κ b L : ℕ)
    (o : WordInterface.empty.Channel × List Bool → StateT St PMF (List Bool))
    (cont : List Bool →
      ProbOracleComp (adaptiveProtocolSpec 1 Unit Unit (List Bool) (List Bool) Unit) α)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (rs : AdaptiveRouterState Bool Unit 1)
    (hdead : rs.inner = false) (sO : St)
    (hf : RepliesFitOn (adaptiveRouter .static echoGateProto κ ∅) WordInterface.empty
      (WordInterface.adaptiveExec p1E aNetE) b L o
      (OracleComp.iterate k echoProtoStep w >>= cont) rs sO) :
    2 ^ k * w.length + 2 ≤ L := by
  induction k generalizing w rs with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hf
    simp only [echoProtoStep, echoStep, Machine.liftRightProgram_map,
      Machine.liftRightProgram_query, bind_map_left] at hf
    have hst : ((adaptiveRouter .static echoGateProto κ ∅).handle (.inr (.net w))).run rs =
        pure (.net (w ++ w), echoGateProto.recordSnapshot κ false rs.corrupted rs.trace) := by
      simp [adaptiveRouter, echoGateProto, StateT.run, hdead]
    obtain ⟨h1, h2⟩ := (repliesFitOn_query_pure_iff hst).mp hf
    cases k with
    | zero =>
      have hlen : ((WordInterface.adaptiveExec p1E aNetE).reply (.inr (.net w))
          (.net (w ++ w))).length = (w ++ w).length + 2 := rfl
      rw [hlen, List.length_append] at h1
      omega
    | succ k' =>
      have hrec := ih (Nat.succ_pos k') (w ++ w)
        (echoGateProto.recordSnapshot κ false rs.corrupted rs.trace) rfl h2
      rw [List.length_append] at hrec
      rw [pow_succ]
      linarith

private theorem clampEchoLoop_eq (κ : ℕ) :
    Prod.fst <$> ((liftAdaptiveAdversary (echoTrapSim.clampStatic.machine κ)).runFrom
      (oneNetEnv κ []) true) =
      OracleComp.iterate (κ + 1) echoProtoStep [true] >>= fun _ => pure true := by
  dsimp only [oneNetEnv]
  let M := liftAdaptiveAdversary (n := 1) (In := Unit) (Out := Unit)
    (echoTrapSim.clampStatic.machine κ)
  let q0 : AdaptivePartyQ 1 Unit ⊕ AdaptiveNetQ 1 Unit (List Bool) := .inr (.net [true])
  rw [Machine.runFrom_bind M (ProbOracleComp.query q0) (fun _ => pure true) true,
    Machine.runFrom_query M q0 true, map_bind]
  simp only [M, q0, liftAdaptiveAdversary, Machine.liftRight, AdaptiveAdversary.clampStatic,
    echoTrapSim, StateT.run, ↓reduceIte, clampNetProgram, ProbOracleComp.query,
    OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
    Finset.notMem_empty, pure_bind, Machine.liftRightProgram_bind, bind_assoc, Machine.runFrom_pure,
    map_pure]
  refine congrArg (fun p : ProbOracleComp (adaptiveProtocolSpec 1 Unit Unit (List Bool)
      (List Bool) Unit) (List Bool) => p >>= fun _ => pure true) ?_
  have hgen : ∀ (m : ℕ) (w : List Bool),
      Machine.liftRightProgram (adaptivePartySpec 1 Unit Unit)
        (clampNetProgram ∅ (OracleComp.iterate m echoStep w)) =
      OracleComp.iterate m echoProtoStep w := fun m => by
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro w
      have hst : clampNetProgram ∅ (echoStep w) = echoStep w := by
        simp [clampNetProgram, echoStep, ProbOracleComp.query, OracleComp.interpret_map]
      rw [OracleComp.iterate_succ_bind, OracleComp.iterate_succ_bind,
        show clampNetProgram ∅ (echoStep w >>= OracleComp.iterate m echoStep) =
          clampNetProgram ∅ (echoStep w) >>= fun u =>
            clampNetProgram ∅ (OracleComp.iterate m echoStep u)
          from OracleComp.interpret_bind _ _ _,
        hst, Machine.liftRightProgram_bind]
      exact bind_congr fun u => ih u
  exact hgen (κ + 1) [true]

private theorem not_protocolCap_static_echoTrapSim_clampStatic :
    ¬ AdaptiveProtocolCap .static p1E bW Decoder.unit echoGateProto
      echoTrapSim.clampStatic oneNetEnv := by
  rintro ⟨cap, hcap, hfit⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have _ : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d
    (by norm_num : (1 : ℝ) < 2)).exists
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_apply, encUnary_apply, List.length_replicate] using hcd κ
  have hlt : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR
  let s₀ : AdaptiveRouterState Bool Unit 1 := ⟨false, ∅, fun _ => [()]⟩
  have hs₀ : s₀ ∈ (adaptiveRouter .static echoGateProto κ ∅).init.eval.support := by
    have hi : (adaptiveRouter .static echoGateProto κ ∅).init.eval = PMF.pure s₀ := by
      simp [adaptiveRouter, echoGateProto, AdaptiveProtocol.applyInitialCorruptions,
        ProbComp.eval_pure, s₀]
    exact hi ▸ (PMF.mem_support_pure_iff s₀ s₀).mpr rfl
  have hf := hfit ⟨κ, 0, []⟩ Unit (fun q => q.1.elim) () s₀ hs₀
  have htrue : true ∈ (allTrueCoins κ).eval.support := by
    rw [PMF.mem_support_iff, eval_allTrueCoins_true]
    simp
  have htr := RepliesFitOn.bind_sample_iff.mp hf true htrue
  rw [clampEchoLoop_eq] at htr
  have hbig := echo_threshold_of_alive κ 0 (cap ⟨κ, 0, []⟩) (fun q => q.1.elim)
    (fun _ => pure true) (κ + 1) (Nat.succ_pos κ) [true] s₀ rfl () htr
  simp only [List.length_singleton, mul_one, pow_succ] at hbig
  omega

/-- Sharpness of ideal-side `AdaptiveProtocolCap .static` under `clampStatic`: there exist a
1-party `.erasing`, strict-PPT protocol `P`, a strict-PPT simulator `S` carrying a full matched
`AdaptiveWitness .adaptive` from `execCut` to `execCut` against `D.clampStatic`, and a 1-query
strict-PPT environment `Z₁` (`∀ κ z, IsQueryBounded (Z₁ κ z) 1`) admitted by `execCut .static`
for `(P, D)`, such that `S.clampStatic` violates `AdaptiveProtocolCap .static` (and hence
`(AdaptiveProfile.execCut .static ... P).Tests`) with exact exponential threshold
`2 ^ (κ + 1) + 2 ≤ L`. -/
theorem exists_adaptive_execCut_clampStatic_protocolCap_failure :
    let uPort : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit
    let bitsP : WordPort (List Bool) (List Bool) := WordPort.ofDecoder Decoder.bits Decoder.bits
    let pP : WordPort (Fin 1 × Unit) (Option Unit) := WordPort.party uPort
    let aNet := WordPort.adaptiveNet pP bitsP Decoder.unit
    let D : AdaptiveAdversary 1 Unit Unit (List Bool) (List Bool) Unit
        (AdaptiveNetQ 1 Unit (List Bool)) (AdaptiveNetR Unit (List Bool) Unit) :=
      adaptiveDummyAdversary (fun _ => ∅) (List Bool) (List Bool)
    ∃ (P : AdaptiveProtocol 1 Unit Unit (List Bool) (List Bool) Unit)
      (S : AdaptiveAdversary 1 Unit Unit (List Bool) (List Bool) Unit
        (AdaptiveNetQ 1 Unit (List Bool)) (AdaptiveNetR Unit (List Bool) Unit))
      (Z₁ : AdaptiveEnvironment 1 Unit Unit
        (AdaptiveNetQ 1 Unit (List Bool)) (AdaptiveNetR Unit (List Bool) Unit)),
      P.memory = .erasing ∧ P.IsPPT pP bitsP Decoder.unit ∧
      (∀ κ z, ProbOracleComp.IsQueryBounded (Z₁ κ z) 1) ∧
      (AdaptiveProfile.execCut .static pP bitsP Decoder.unit aNet P).Tests pP aNet D Z₁ ∧
      AdaptiveWitness .adaptive pP aNet
        (AdaptiveProfile.execCut .adaptive pP bitsP Decoder.unit aNet P)
        (AdaptiveProfile.execCut .adaptive pP bitsP Decoder.unit aNet P)
        P P D.clampStatic S ∧
      ¬ AdaptiveProtocolCap .static pP bitsP Decoder.unit P S.clampStatic Z₁ ∧
      ¬ (AdaptiveProfile.execCut .static pP bitsP Decoder.unit aNet P).Tests
          pP aNet S.clampStatic Z₁ :=
  ⟨echoGateProto, echoTrapSim, oneNetEnv, rfl, echoGateProto_isPPT,
    fun _ _ => (OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0,
    oneNetEnv_tests_static,
    ⟨⟨echoTrapSim_isPPT, .const ∅⟩,
      fun Z ⟨hZ, _, hcapX⟩ => ⟨hZ,
        (echoTrapSim_isReplyBounded.isReachableReplyBounded.liftRight
          (WordInterface.adaptiveParty p1E)).replyCapOn Z ∅,
        echoTrapSim_protocolCap_adaptive Z hcapX⟩,
      fun Z _ => echoTrapSim_close_adaptive Z⟩,
    not_protocolCap_static_echoTrapSim_clampStatic,
    fun ⟨_, _, hcap⟩ => not_protocolCap_static_echoTrapSim_clampStatic hcap⟩

end ClampCapSharpness

/-! ### Inline boundary witness -/

/-- Boundary witness: `staticVsAdaptReal` vs. `staticVsAdaptIdeal` separates `.static` from
`.adaptive` execution-capped emulation, and
`exists_adaptive_execCut_clampStatic_protocolCap_failure` shows an `.adaptive` `execCut` simulator
whose `clampStatic` breaks `AdaptiveProtocolCap .static`. -/
private example :
    let pP := WordPort.party uP
    let aNet := WordPort.adaptiveNet pP uP Decoder.bool
    (AdaptiveEmulatesOn .static pP aNet
        (AdaptiveProfile.steadyExecCut .static pP uP Decoder.bool aNet staticVsAdaptReal)
        (AdaptiveProfile.execCut .static pP uP Decoder.bool aNet staticVsAdaptIdeal)
        staticVsAdaptReal staticVsAdaptIdeal ∧
      ¬ AdaptiveBoundedEmulation .adaptive pP aNet uP Decoder.bool uP Decoder.bool
        staticVsAdaptReal staticVsAdaptIdeal) ∧
    ∃ (P : AdaptiveProtocol 1 Unit Unit (List Bool) (List Bool) Unit)
      (S : AdaptiveAdversary 1 Unit Unit (List Bool) (List Bool) Unit
        (AdaptiveNetQ 1 Unit (List Bool)) (AdaptiveNetR Unit (List Bool) Unit))
      (Z₁ : AdaptiveEnvironment 1 Unit Unit
        (AdaptiveNetQ 1 Unit (List Bool)) (AdaptiveNetR Unit (List Bool) Unit)),
      ¬ AdaptiveProtocolCap .static p1E bW Decoder.unit P S.clampStatic Z₁ :=
  let ⟨P, S, Z₁, _, _, _, _, _, hnot, _⟩ := exists_adaptive_execCut_clampStatic_protocolCap_failure
  ⟨⟨adaptiveEmulatesOn_static_steadyExecCut_sep _, not_adaptiveEmulatesOn_adaptive_sep.2⟩,
    ⟨P, S, Z₁, hnot⟩⟩

end Cslib.Crypto.Protocols.UC.Computational
