/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveToStatic
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCut
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT and execution-cap closure of `AdaptiveAdversary.clampStatic`

Original library infrastructure (no cited theorem) supporting `AdaptiveToStaticExecCut`.

## Main results

* `AdaptiveAdversary.IsPPT.clampStatic`, `IsSteady.clampStatic`,
  `IsReachableReplyBounded.clampStatic`, `Computational.adaptiveAdversaryCap_clampStatic`,
  `adaptiveProtocolCap_adaptive_clampStatic_of_static`,
  `adaptiveProtocolCap_static_of_adaptive_of_noNewCorrupt`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### 1. `clampStatic` strict-PPT, steadiness, and reachable reply-bound closure -/

section ClampPPT

variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}

private theorem clampNetProgram_eq_simulate {α : Type} (C₀ : Finset (Fin n))
    (prog : ProbOracleComp (netSpec (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View)) α) :
    clampNetProgram C₀ prog =
      ProbOracleComp.simulate (fun
        | .party i x => ProbOracleComp.query (.party i x)
        | .corrupt i => if i ∈ C₀ then ProbOracleComp.query (.corrupt i) else pure (.corrupt none)
        | .net nq => ProbOracleComp.query (.net nq)) prog := by
  rw [clampNetProgram, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact congrArg (OracleComp.interpret · prog) (funext fun
    | .inl _ | .inr (.party _ _) | .inr (.corrupt _) | .inr (.net _) => rfl)

private theorem decode_corrupt_none_word (party : WordPort (Fin n × In) (Option Out))
    (net : WordPort NetQ NetR) {encView : View ↪ List Bool} (dView : Decoder encView) (b : ℕ) :
    (WordPort.adaptiveNet party net dView).replyDecoder.decode ([true, false].take (b + 2)) =
      .corrupt none := by
  rw [List.take_of_length_le (show ([true, false] : List Bool).length ≤ b + 2 by simp)]
  exact (WordPort.adaptiveNet party net dView).replyDecoder.decode_enc (.corrupt none)

private theorem support_lowerWith_clampNetProgram {α : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    {encView : View ↪ List Bool} (dView : Decoder encView) (C₀ : Finset (Fin n)) (b : ℕ)
    (prog : ProbOracleComp (netSpec (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View)) α) :
    OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.net (WordPort.adaptiveNet party net dView)) b (clampNetProgram C₀ prog)) ⊆
      OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.net (WordPort.adaptiveNet party net dView)) (b + 2) prog) := by
  let aNet := WordPort.adaptiveNet party net dView
  rw [ProbOracleComp.lowerWith, ProbOracleComp.lowerWith, clampNetProgram_eq_simulate,
    ProbOracleComp.simulate_simulate, ProbOracleComp.simulate, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.substitute_eq_interpret]
  unfold OracleComp.support
  rw [OracleComp.supportWith_interpret, OracleComp.supportWith_interpret]
  refine OracleComp.supportWith_mono (fun | .inl _ => subset_rfl | .inr q => ?_) prog
  intro v hv
  have htake : ∀ {w : List Bool}, aNet.replyDecoder.decode (w.take b) =
      aNet.replyDecoder.decode ((w.take b).take (b + 2)) := fun {w} => by
    rw [List.take_take, Nat.min_eq_right (Nat.le_add_right b 2)]
  have hfwd : ∀ (q' : AdaptiveNetQ n In NetQ),
      v ∈ OracleComp.supportWith (fun _ => Set.univ)
        (ProbOracleComp.simulate ((WordInterface.net aNet).lowerQuery b)
          (ProbOracleComp.query q')) →
      v ∈ OracleComp.supportWith (fun _ => Set.univ)
        ((WordInterface.net aNet).lowerQuery (b + 2) q') := by
    intro q' h
    simp only [ProbOracleComp.simulate_query, WordInterface.lowerQuery, Functor.map_map,
      OracleComp.mem_supportWith_map_iff, ProbOracleComp.supportWith_query, Set.mem_univ,
      true_and] at h ⊢
    obtain ⟨w, rfl⟩ := h
    exact ⟨w.take b, htake.symm⟩
  rcases q with ⟨i, x⟩ | i | nq <;> dsimp only [OracleComp.sumHandler] at hv ⊢
  · exact hfwd _ hv
  · split_ifs at hv
    · exact hfwd _ hv
    · simp only [ProbOracleComp.simulate_pure, WordInterface.lowerQuery, Functor.map_map,
        OracleComp.mem_supportWith_map_iff, ProbOracleComp.supportWith_query, Set.mem_univ,
        true_and] at hv ⊢
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hv
      exact ⟨[true, false], decode_corrupt_none_word party net dView b⟩
  · exact hfwd _ hv

private theorem isOraclePPTOn_lowerWith_clampNetProgram {α β : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    {encView : View ↪ List Bool} (dView : Decoder encView)
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {prog : α → ProbOracleComp (netSpec (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View)) β}
    {C₀ : α → Finset (Fin n)} {r : α → ℕ}
    (hprog : IsOraclePPTOn (Operation := Unit) input output fun a =>
      ProbOracleComp.lowerWith (WordInterface.net (WordPort.adaptiveNet party net dView))
        (r a + 2) (prog a))
    (hC₀ : ComputableInPolyTime C₀ input (encFinite (Finset (Fin n))))
    (hr : ComputableInPolyTime r input encUnary) :
    IsOraclePPTOn (Operation := Unit) input output fun a =>
      ProbOracleComp.lowerWith (WordInterface.net (WordPort.adaptiveNet party net dView))
        (r a) (clampNetProgram (C₀ a) (prog a)) := by
  let _ : Nonempty (Fin n) := ⟨(party.queryDecoder.decode []).1⟩
  let aNet := WordPort.adaptiveNet party net dView
  let skip (a : α) (w : List Bool) : Bool :=
    w.headD false && !w.tail.headD false &&
      !decide ((Decoder.finite (Fin n)).decode w.tail.tail ∈ C₀ a)
  let hdl (a : α) (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
    if skip a req.2 then pure [true, false]
    else List.take (r a) <$> ProbOracleComp.query
      (spec := fun _ : Unit × List Bool => List Bool) ((), req.2)
  let EIn := encProd input (encProd (encFinite Unit) encBits)
  have hhdl : IsOraclePPTOn EIn encBits (fun pair => hdl pair.1 pair.2) :=
    IsOraclePPTOn.cond (by realize_ppt [skip, EIn])
      (ComputableInPolyTime.const [true, false]).isOraclePPTOn
      (IsOraclePPTOn.query_take (Operation := Unit) () (by realize_ppt [EIn])
        (by realize_ppt [EIn]))
  refine (hprog.isOraclePPTOn_simulate (operationEncoding := encFinite Unit) (handler := hdl)
    (prepare := id) .id' hhdl).of_eq fun a => ?_
  dsimp only [id_eq]
  rw [ProbOracleComp.lowerWith, ProbOracleComp.lowerWith, clampNetProgram_eq_simulate,
    ProbOracleComp.simulate_simulate]
  refine (ProbOracleComp.simulate_simulate (handler' := hdl a)
    (handler := (WordInterface.net aNet).lowerQuery (r a + 2)) (program := prog a)).trans ?_
  congr 1 with q : 1
  have hpass : ∀ q', skip a (aNet.query q') = false →
      ProbOracleComp.simulate (hdl a) ((WordInterface.net aNet).lowerQuery (r a + 2) q') =
        ProbOracleComp.simulate ((WordInterface.net aNet).lowerQuery (r a))
          (ProbOracleComp.query q') := fun q' hsk => by
    dsimp only [WordInterface.lowerQuery, WordInterface.net, aNet] at hsk ⊢
    rw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_query]
    simp only [hdl, hsk, Bool.false_eq_true, ↓reduceIte, Functor.map_map]
    refine congrArg (· <$> _) (funext fun w => ?_)
    rw [List.take_take, Nat.min_eq_right (Nat.le_add_right (r a) 2)]
  cases q with
  | party i x | net nq => exact hpass _ rfl
  | corrupt i =>
    have hsk : skip a (aNet.query (.corrupt i)) = !decide (i ∈ C₀ a) := by
      simp [skip, aNet, WordPort.adaptiveNet, WordPort.ofEquiv, WordPort.ofDecoder,
        Decoder.mapEquiv, Decoder.map, Decoder.sum, (Decoder.finite (Fin n)).decode_enc]
    by_cases hi : i ∈ C₀ a
    · simp only [hi, ↓reduceIte]
      exact hpass (.corrupt i) (by simp [hsk, hi])
    · dsimp only [WordInterface.lowerQuery, WordInterface.net, aNet] at hsk ⊢
      rw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
      simp only [hi, ↓reduceIte, ProbOracleComp.simulate_pure, hdl, hsk, decide_false,
        Bool.not_false, map_pure]
      exact congrArg pure (decode_corrupt_none_word party net dView (r a))

private noncomputable def clampPPTCertificate
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {encView : View ↪ List Bool} {dView : Decoder encView} {control : WordPort AdvQ AdvR}
    {A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR}
    (cert : PPTCertificate (n := 0) (fun κ _ => A.machine κ)
      (WordInterface.net (WordPort.adaptiveNet party net dView)) (WordInterface.net control))
    (hinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n)))) :
    PPTCertificate (n := 0) (fun κ _ => A.clampStatic.machine κ)
      (WordInterface.net (WordPort.adaptiveNet party net dView)) (WordInterface.net control) :=
  let aNet := WordPort.adaptiveNet party net dView
  let sh : PPTParam 0 → PPTParam 0 := fun p => ⟨p.secParam, p.replyBound + 2, p.corrupted⟩
  let EIn := encHandlerCall (encPPTParam 0) (encFinite (WordInterface.net control).Channel) encBits
  let liftIn : PPTParam 0 × ((WordInterface.net control).Channel × List Bool) × List Bool →
      PPTParam 0 × ((WordInterface.net control).Channel × List Bool) × List Bool :=
    fun ⟨p, req, st⟩ => (sh p, req, st)
  have hsh : ComputableInPolyTime sh (encPPTParam 0) (encPPTParam 0) := by realize_ppt [sh]
  have hlift : ComputableInPolyTime liftIn EIn EIn := by realize_ppt [liftIn, EIn, encHandlerCall]
  have hhandle : IsOraclePPTOn (Operation := Unit) EIn (encProd encBits encBits) fun ⟨p, req, st⟩ =>
      wordHandle (fun κ _ => A.clampStatic.machine κ) (WordInterface.net aNet)
        (WordInterface.net control) cert.codec p req st := by
    have hpre := cert.handle.preprocess hlift
    have hcl := isOraclePPTOn_lowerWith_clampNetProgram party net dView
      (input := EIn) (output := encProd encBits encBits)
      (C₀ := fun x => A.initial x.1.secParam) (r := fun x => x.1.replyBound)
      (prog := fun ⟨p, ⟨ch, w⟩, st⟩ =>
        (fun y => ((WordInterface.net control).reply
            ((WordInterface.net control).decodeQuery ch w) y.1,
          (cert.codec p.secParam p.corrupted).enc y.2)) <$>
        (((A.machine p.secParam).handle ((WordInterface.net control).decodeQuery ch w)).run
          ((cert.codec p.secParam p.corrupted).decode st)))
      (hpre.of_eq fun ⟨p, ⟨ch, w⟩, st⟩ => by
        simp only [wordHandle, liftIn, sh, ProbOracleComp.lowerWith_map])
      (by realize_ppt [EIn, encHandlerCall]) (by realize_ppt [EIn, encHandlerCall])
    refine hcl.of_eq fun ⟨p, ⟨ch, w⟩, st⟩ => ?_
    dsimp only [wordHandle, AdaptiveAdversary.clampStatic, StateT.run, clampNetProgram]
    rw [OracleComp.interpret_map, ProbOracleComp.lowerWith_map]
  { codec := cert.codec
    init := cert.init
    normalize := cert.normalize
    growth := fun p w => cert.growth (sh p) w
    growth_poly := cert.growth_poly.comp
      ((hsh.comp (.fst (encPPTParam 0) encBits)).prod
        (.snd (encPPTParam 0) encBits)).polyBounded_length
    handle := hhandle
    preserve := fun p req s res hres => by
      dsimp only [wordHandle, AdaptiveAdversary.clampStatic, StateT.run] at hres
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      have hy' := support_lowerWith_clampNetProgram party net dView (A.initial p.secParam)
        p.replyBound _ hy
      exact cert.preserve (sh p) req s _ (OracleComp.mem_supportWith_map_iff.mpr ⟨y, hy', rfl⟩) }

/-- `AdaptiveAdversary.clampStatic` preserves `AdaptiveAdversary.IsPPT` whenever `A.initial` is
polynomial-time computable in unary `κ`. -/
theorem AdaptiveAdversary.IsPPT.clampStatic
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {encView : View ↪ List Bool} {dView : Decoder encView} {control : WordPort AdvQ AdvR}
    {A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR}
    (hA : A.IsPPT (WordPort.adaptiveNet party net dView) control)
    (hinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n)))) :
    A.clampStatic.IsPPT (WordPort.adaptiveNet party net dView) control :=
  let ⟨cert⟩ := hA
  ⟨clampPPTCertificate cert hinit⟩

/-- `AdaptiveAdversary.clampStatic` preserves `AdaptiveAdversary.IsSteady` whenever `A.initial` is
polynomial-time computable in unary `κ`. -/
theorem AdaptiveAdversary.IsSteady.clampStatic
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {encView : View ↪ List Bool} {dView : Decoder encView} {control : WordPort AdvQ AdvR}
    {A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR}
    (hA : A.IsSteady (WordPort.adaptiveNet party net dView) control)
    (hinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n)))) :
    A.clampStatic.IsSteady (WordPort.adaptiveNet party net dView) control := by
  obtain ⟨⟨cert, hsteady⟩, budget, hbudget, hsends⟩ := hA
  refine ⟨⟨clampPPTCertificate cert hinit, fun p b w => hsteady ⟨p.secParam, p.replyBound + 2,
    p.corrupted⟩ (b + 2) w⟩, budget, hbudget, fun p w s => ?_⟩
  refine OracleComp.IsCostBounded.interpret (fun
    | .inl _ => .query _
    | .inr (.party _ _) => .query _
    | .inr (.net _) => .query _
    | .inr (.corrupt i) => by
      dsimp only [OracleComp.sumHandler, Sum.elim_inr]
      split_ifs
      · exact .query _
      · exact .pure _ _) (hsends p w s)

/-- `AdaptiveAdversary.clampStatic` preserves `AdaptiveAdversary.IsReachableReplyBounded` with no
computability assumption on `A.initial`. -/
theorem AdaptiveAdversary.IsReachableReplyBounded.clampStatic
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {encView : View ↪ List Bool} {dView : Decoder encView} {control : WordPort AdvQ AdvR}
    {A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR}
    (hA : A.IsReachableReplyBounded (WordPort.adaptiveNet party net dView) control) :
    A.clampStatic.IsReachableReplyBounded (WordPort.adaptiveNet party net dView) control := by
  obtain ⟨bound, inv, hpoly, hinit, hstep⟩ := hA
  let sh : PPTParam 0 → PPTParam 0 := fun p => ⟨p.secParam, p.replyBound + 2, p.corrupted⟩
  have hsh : ComputableInPolyTime sh (encPPTParam 0) (encPPTParam 0) := by realize_ppt [sh]
  refine ⟨fun p => bound (sh p), fun p s => inv (sh p) s, hpoly.comp hsh.polyBounded_length,
    fun p s hs => hinit (sh p) s hs, fun p q s hs x hx => hstep (sh p) q s hs x
      (support_lowerWith_clampNetProgram party net dView (A.initial p.secParam) p.replyBound _ hx)⟩

end ClampPPT

/-! ### 2. Execution-cap closure and mode transport under `clampStatic` -/

namespace Computational

section CapTransport

variable {n : ℕ} {I O NQ NR View Q R : Type}

private noncomputable def clampOracle {St : Type}
    (party : WordPort (Fin n × I) (Option O)) (net : WordPort NQ NR)
    {encView : View ↪ List Bool} (dView : Decoder encView)
    (C₀ : Finset (Fin n)) (b : ℕ)
    (o : (WordInterface.adaptiveExec party (WordPort.adaptiveNet party net dView)).Channel ×
      List Bool → StateT St PMF (List Bool)) :
    (WordInterface.adaptiveExec party (WordPort.adaptiveNet party net dView)).Channel ×
      List Bool → StateT St PMF (List Bool) :=
  let _ : Nonempty (Fin n) := ⟨(party.queryDecoder.decode []).1⟩
  fun cw s => match cw.1 with
    | .inl _ => (o cw s).map fun p => (p.1.take b, p.2)
    | .inr () =>
        if cw.2.headD false && !cw.2.tail.headD false &&
            !decide ((Decoder.finite (Fin n)).decode cw.2.tail.tail ∈ C₀) then
          PMF.pure ([true, false], s)
        else (o cw s).map fun p => (p.1.take b, p.2)

private theorem clampOracle_adaptiveNet {St : Type}
    (party : WordPort (Fin n × I) (Option O)) (net : WordPort NQ NR)
    {encView : View ↪ List Bool} (dView : Decoder encView)
    (C₀ : Finset (Fin n)) (b : ℕ)
    (o : (WordInterface.adaptiveExec party (WordPort.adaptiveNet party net dView)).Channel ×
      List Bool → StateT St PMF (List Bool))
    (q : AdaptiveNetQ n I NQ) (s : St) :
    clampOracle party net dView C₀ b o
        (.inr (), (WordPort.adaptiveNet party net dView).query q) s =
      match q with
      | .corrupt i =>
          if i ∈ C₀ then
            (o (.inr (), (WordPort.adaptiveNet party net dView).query (.corrupt i)) s).map
              fun p => (p.1.take b, p.2)
          else PMF.pure ([true, false], s)
      | _ =>
          (o (.inr (), (WordPort.adaptiveNet party net dView).query q) s).map
            fun p => (p.1.take b, p.2) := by
  let _ : Nonempty (Fin n) := ⟨(party.queryDecoder.decode []).1⟩
  cases q with
  | party _ _ | net _ =>
    simp [clampOracle, WordPort.adaptiveNet, WordPort.ofEquiv, WordPort.ofDecoder,
      Decoder.mapEquiv, Decoder.map, Decoder.sum]
  | corrupt i =>
    have hdec : (Decoder.finite (Fin n)).decode
        ((WordPort.adaptiveNet party net dView).query (.corrupt i)).tail.tail = i := by
      simp [WordPort.adaptiveNet, WordPort.ofEquiv, WordPort.ofDecoder, Decoder.mapEquiv,
        Decoder.map, Decoder.sum, (Decoder.finite (Fin n)).decode_enc]
    dsimp only [clampOracle]
    change (if true && !false && !decide ((Decoder.finite (Fin n)).decode _ ∈ C₀) then _ else _) = _
    rw [hdec]
    by_cases hi : i ∈ C₀ <;> simp [hi]

private theorem runWith_lowerWith_query_bind {ιI α St : Type} {I' : ιI → Type}
    (iI : WordInterface I') (b : ℕ)
    (o : iI.Channel × List Bool → StateT St PMF (List Bool))
    (q : ιI) (k : I' q → ProbOracleComp I' α) (sO : St) :
    ProbOracleComp.runWith o (ProbOracleComp.lowerWith iI b (ProbOracleComp.query q >>= k)) sO =
      (o (iI.channel q, iI.request q) sO).bind fun p =>
        ProbOracleComp.runWith o (ProbOracleComp.lowerWith iI b
          (k (iI.decodeReply q (p.1.take b)))) p.2 := by
  rw [ProbOracleComp.lowerWith_bind, ProbOracleComp.runWith_bind, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_query]
  dsimp only [WordInterface.lowerQuery]
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    PMF.bind_map, PMF.bind_map]
  rfl

private theorem runWith_lowerWith_clampNetProgram {St α : Type}
    (party : WordPort (Fin n × I) (Option O)) (net : WordPort NQ NR)
    {encView : View ↪ List Bool} (dView : Decoder encView)
    (C₀ : Finset (Fin n)) (b : ℕ)
    (o : (WordInterface.adaptiveExec party (WordPort.adaptiveNet party net dView)).Channel ×
      List Bool → StateT St PMF (List Bool))
    (prog : ProbOracleComp (netSpec (AdaptiveNetQ n I NQ) (AdaptiveNetR O NR View)) α) (sO : St) :
    let iI := WordInterface.adaptiveExec party (WordPort.adaptiveNet party net dView)
    ProbOracleComp.runWith o (ProbOracleComp.lowerWith iI b
        (liftAdaptiveNet (n := n) (In := I) (Out := O) (clampNetProgram C₀ prog))) sO =
      ProbOracleComp.runWith (clampOracle party net dView C₀ b o)
        (ProbOracleComp.lowerWith iI (b + 2)
          (liftAdaptiveNet (n := n) (In := I) (Out := O) prog)) sO := by
  intro iI
  induction prog generalizing sO with
  | pure a =>
    change ProbOracleComp.runWith o (ProbOracleComp.lowerWith iI b
        (liftAdaptiveNet (clampNetProgram C₀ (pure a)))) sO =
      ProbOracleComp.runWith (clampOracle party net dView C₀ b o)
        (ProbOracleComp.lowerWith iI (b + 2) (liftAdaptiveNet (pure a))) sO
    simp only [clampNetProgram_eq_simulate, ProbOracleComp.simulate_pure, liftAdaptiveNet,
      Machine.liftRightProgram_pure, ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      rw [show PFunctor.FreeM.liftBind (Sum.inl k) cont =
        ProbOracleComp.sample (ProbComp.unifFin k) >>= cont from rfl,
        clampNetProgram_eq_simulate, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
      simp only [liftAdaptiveNet, Machine.liftRightProgram_bind, ProbOracleComp.sample,
        ProbComp.unifFin, ProbOracleComp.lowerWith_bind, ProbOracleComp.runWith_bind]
      exact congrArg (PMF.bind _) (funext fun p =>
        clampNetProgram_eq_simulate C₀ (cont p.1) ▸ ih p.1 p.2)
    | inr q =>
      rw [show PFunctor.FreeM.liftBind (Sum.inr q) cont = ProbOracleComp.query q >>= cont from rfl,
        clampNetProgram_eq_simulate, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
      have hco := clampOracle_adaptiveNet party net dView C₀ b o q sO
      have hpass : clampOracle party net dView C₀ b o
          (iI.channel (.inr q), iI.request (.inr q)) sO =
          (o (iI.channel (.inr q), iI.request (.inr q)) sO).map (fun p => (p.1.take b, p.2)) →
          ProbOracleComp.runWith o (ProbOracleComp.lowerWith iI b (liftAdaptiveNet
            (ProbOracleComp.query q >>= fun r => clampNetProgram C₀ (cont r)))) sO =
          ProbOracleComp.runWith (clampOracle party net dView C₀ b o) (ProbOracleComp.lowerWith iI
            (b + 2) (liftAdaptiveNet (ProbOracleComp.query q >>= cont))) sO := fun hmatch => by
        dsimp only [liftAdaptiveNet]
        rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
          Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
          runWith_lowerWith_query_bind, runWith_lowerWith_query_bind, hmatch, PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun p => ?_)
        dsimp only [Function.comp_apply]
        rw [List.take_take, Nat.min_eq_right (Nat.le_add_right b 2)]
        exact ih _ p.2
      cases q with
      | party _ _ | net _ => simpa only [← clampNetProgram_eq_simulate] using hpass hco
      | corrupt i =>
        by_cases hi : i ∈ C₀
        · simp only [hi, ↓reduceIte] at hco ⊢
          simpa only [← clampNetProgram_eq_simulate] using hpass hco
        · simp only [hi, ↓reduceIte, pure_bind] at hco ⊢
          dsimp only [liftAdaptiveNet]
          rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
            runWith_lowerWith_query_bind]
          change _ = (clampOracle party net dView C₀ b o (.inr (),
            (WordPort.adaptiveNet party net dView).query (.corrupt i)) sO).bind _
          rw [hco, PMF.pure_bind]
          change _ = ProbOracleComp.runWith _ (ProbOracleComp.lowerWith iI (b + 2)
            (liftAdaptiveNet (cont ((WordPort.adaptiveNet party net dView).replyDecoder.decode
              ([true, false].take (b + 2)))))) sO
          rw [decode_corrupt_none_word party net dView b]
          exact clampNetProgram_eq_simulate C₀ (cont (.corrupt none)) ▸ ih (.corrupt none) sO

private theorem repliesFitOn_of_step_runWith_eq {ιI ιE α St : Type}
    {I : ιI → Type} {E : ιE → Type} {M₁ M₂ : Machine I E} (e : M₂.State ≃ M₁.State)
    {iI : WordInterface I} {iE : WordInterface E} {b₁ b₂ L : ℕ}
    {o₁ o₂ : iI.Channel × List Bool → StateT St PMF (List Bool)}
    (hstep : ∀ q s t,
      ProbOracleComp.runWith o₁ (ProbOracleComp.lowerWith iI b₁ ((M₁.handle q).run (e s))) t =
        (ProbOracleComp.runWith o₂ (ProbOracleComp.lowerWith iI b₂ ((M₂.handle q).run s)) t).map
          fun ⟨⟨r, s'⟩, t'⟩ => ((r, e s'), t'))
    {prog : ProbOracleComp E α} {s₀ : M₂.State} {sO : St}
    (hfit : RepliesFitOn M₂ iI iE b₂ L o₂ prog s₀ sO) :
    RepliesFitOn M₁ iI iE b₁ L o₁ prog (e s₀) sO := by
  induction hfit with
  | pure a s t => exact .pure a (e s) t
  | coin _ ih => exact .coin ih
  | @query q cont s t fits _ ih =>
    refine .query (fun x hx => ?_) (fun x hx => ?_) <;>
      rw [hstep q s t, PMF.mem_support_map_iff] at hx <;>
      obtain ⟨⟨⟨r, s'⟩, t'⟩, hy, rfl⟩ := hx
    · exact fits _ hy
    · exact ih _ hy

/-- `AdaptiveAdversary.clampStatic` preserves `AdaptiveAdversaryCap` unconditionally (with no PPT
or computability hypothesis on `A`). -/
theorem adaptiveAdversaryCap_clampStatic
    (party : WordPort (Fin n × I) (Option O)) (net : WordPort NQ NR)
    {encView : View ↪ List Bool} (dView : Decoder encView) (control : WordPort Q R)
    (A : AdaptiveAdversary n I O NQ NR View Q R) (Z : AdaptiveEnvironment n I O Q R)
    (hcap : AdaptiveAdversaryCap party (WordPort.adaptiveNet party net dView) control A Z) :
    AdaptiveAdversaryCap party (WordPort.adaptiveNet party net dView) control A.clampStatic Z := by
  obtain ⟨cap, hcapPoly, hfit⟩ := hcap
  let iI := WordInterface.adaptiveExec party (WordPort.adaptiveNet party net dView)
  refine ⟨fun e => cap ⟨e.secParam, e.replyBound + 2, e.aux⟩, by realize_ppt,
    fun e St o sO s₀ hs₀ => repliesFitOn_of_step_runWith_eq
      (M₁ := liftAdaptiveAdversary (A.clampStatic.machine e.secParam))
      (M₂ := liftAdaptiveAdversary (A.machine e.secParam))
      (Equiv.refl (A.machine e.secParam).State) (fun q s t => ?_)
      (hfit ⟨e.secParam, e.replyBound + 2, e.aux⟩ St
        (clampOracle party net dView (A.initial e.secParam) e.replyBound o) sO s₀ hs₀)⟩
  refine Eq.trans ?_ (PMF.map_id _).symm
  cases q with
  | inl pq =>
    change ProbOracleComp.runWith o (ProbOracleComp.lowerWith iI e.replyBound
        (ProbOracleComp.query (.inl pq) >>= fun r => pure (r, s))) t =
      ProbOracleComp.runWith (clampOracle party net dView (A.initial e.secParam) e.replyBound o)
        (ProbOracleComp.lowerWith iI (e.replyBound + 2)
          (ProbOracleComp.query (.inl pq) >>= fun r => pure (r, s))) t
    rw [runWith_lowerWith_query_bind, runWith_lowerWith_query_bind]
    simp only [ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
    change _ = ((o (iI.channel (.inl pq), iI.request (.inl pq)) t).map
      fun p => (p.1.take e.replyBound, p.2)).bind _
    rw [PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun p => ?_)
    dsimp only [Function.comp_apply]
    rw [List.take_take, Nat.min_eq_right (Nat.le_add_right e.replyBound 2)]
  | inr aq =>
    exact runWith_lowerWith_clampNetProgram party net dView (A.initial e.secParam) e.replyBound o
      (((A.machine e.secParam).handle aq).run s) t

private theorem router_handle_eq_and_corrupted {St : Type}
    (X : AdaptiveProtocol n I O NQ NR View) (κ b : ℕ) (C₀ : Finset (Fin n))
    (o : WordInterface.empty.Channel × List Bool → StateT St PMF (List Bool))
    (q : AdaptivePartyQ n I ⊕ AdaptiveNetQ n I NQ)
    (hq : ∀ i, q = .inr (.corrupt i) → i ∈ C₀)
    (rs : AdaptiveRouterState (X.machine κ).State View n) (hrs : rs.corrupted = C₀) (sO : St) :
    ((adaptiveRouter .adaptive X κ C₀).handle q).run rs =
      ((adaptiveRouter .static X κ C₀).handle q).run rs ∧
    ∀ r rs' t, ((r, rs'), t) ∈ (ProbOracleComp.runWith o (ProbOracleComp.lowerWith
      WordInterface.empty b (((adaptiveRouter .static X κ C₀).handle q).run rs)) sO).support →
      rs'.corrupted = C₀ ∧ t = sO := by
  have hunpack : ∀ {α : Type} {c : ProbOracleComp OracleSpec.empty (α × AdaptiveRouterState
      (X.machine κ).State View n)} {r : α} {rs' : AdaptiveRouterState (X.machine κ).State View n}
      {t : St},
      ((r, rs'), t) ∈ (ProbOracleComp.runWith o (ProbOracleComp.lowerWith WordInterface.empty b c)
        sO).support → (r, rs') ∈ (Machine.closeEval c).support ∧ t = sO := fun hx => by
    rw [runWith_lowerWith_empty, PMF.mem_support_map_iff] at hx
    obtain ⟨⟨r', rs''⟩, hy, heq⟩ := hx
    rcases Prod.mk.inj heq with ⟨heq1, rfl⟩
    rcases Prod.mk.inj heq1 with ⟨rfl, rfl⟩
    exact ⟨hy, rfl⟩
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | nq)
  · refine ⟨rfl, fun _ _ _ hx => ?_⟩
    obtain ⟨hy, rfl⟩ := hunpack hx
    by_cases hi : i ∈ rs.corrupted <;>
      simp only [adaptiveRouter, StateT.run, hi, ↓reduceIte] at hy <;>
      supp_cases hy [Machine.closeEval_bind, Machine.closeEval_pure] <;> exact ⟨hrs, rfl⟩
  · refine ⟨rfl, fun _ _ _ hx => ?_⟩
    obtain ⟨hy, rfl⟩ := hunpack hx
    supp_cases hy [adaptiveRouter, StateT.run, Machine.closeEval_pure]
    exact ⟨hrs, rfl⟩
  · refine ⟨rfl, fun _ _ _ hx => ?_⟩
    obtain ⟨hy, rfl⟩ := hunpack hx
    by_cases hi : i ∈ rs.corrupted <;>
      simp only [adaptiveRouter, StateT.run, hi, ↓reduceIte] at hy <;>
      supp_cases hy [Machine.closeEval_bind, Machine.closeEval_pure] <;> exact ⟨hrs, rfl⟩
  · have hi : i ∈ rs.corrupted := hrs ▸ hq i rfl
    refine ⟨by simp [adaptiveRouter, StateT.run, hi], fun _ _ _ hx => ?_⟩
    obtain ⟨hy, rfl⟩ := hunpack hx
    supp_cases hy [adaptiveRouter, StateT.run, hi, ↓reduceIte, Machine.closeEval_pure]
    exact ⟨hrs, rfl⟩
  · refine ⟨rfl, fun _ _ _ hx => ?_⟩
    obtain ⟨hy, rfl⟩ := hunpack hx
    supp_cases hy [adaptiveRouter, StateT.run, Machine.closeEval_bind, Machine.closeEval_pure]
    exact ⟨hrs, rfl⟩

private theorem repliesFitOn_coin_iff {ιI ιE α St : Type} {I' : ιI → Type} {E' : ιE → Type}
    {m : Machine I' E'} {iI : WordInterface I'} {iE : WordInterface E'} {b L : ℕ}
    {o : iI.Channel × List Bool → StateT St PMF (List Bool)}
    {k : ℕ} {cont : probOracleSpec E' (.inl k) → ProbOracleComp E' α} {s0 : m.State} {s : St} :
    RepliesFitOn m iI iE b L o (PFunctor.FreeM.liftBind (Sum.inl k) cont) s0 s ↔
      ∀ u : Fin (k + 1), RepliesFitOn m iI iE b L o (cont u) s0 s :=
  ⟨fun h => by cases h with | coin next => exact next, .coin⟩

private theorem repliesFitOn_router_adaptive_clampNetProgram {St α β : Type}
    (party : WordPort (Fin n × I) (Option O)) (net : WordPort NQ NR)
    {encView : View ↪ List Bool} (dView : Decoder encView)
    (X : AdaptiveProtocol n I O NQ NR View) (κ b L : ℕ) (C₀ : Finset (Fin n))
    (o : WordInterface.empty.Channel × List Bool → StateT St PMF (List Bool))
    (netProg : ProbOracleComp (netSpec (AdaptiveNetQ n I NQ) (AdaptiveNetR O NR View)) α)
    (k₁ k₂ : α → ProbOracleComp (adaptiveProtocolSpec n I O NQ NR View) β)
    (rs : AdaptiveRouterState (X.machine κ).State View n) (hrs : rs.corrupted = C₀) (sO : St)
    (hk : ∀ a rs', rs'.corrupted = C₀ →
      RepliesFitOn (adaptiveRouter .static X κ C₀) WordInterface.empty
        (WordInterface.adaptiveExec party (WordPort.adaptiveNet party net dView)) b L o
        (k₁ a) rs' sO →
      RepliesFitOn (adaptiveRouter .adaptive X κ C₀) WordInterface.empty
        (WordInterface.adaptiveExec party (WordPort.adaptiveNet party net dView)) b L o
        (k₂ a) rs' sO)
    (hfit : RepliesFitOn (adaptiveRouter .static X κ C₀) WordInterface.empty
      (WordInterface.adaptiveExec party (WordPort.adaptiveNet party net dView)) b L o
      (liftAdaptiveNet (n := n) (In := I) (Out := O) netProg >>= k₁) rs sO) :
    RepliesFitOn (adaptiveRouter .adaptive X κ C₀) WordInterface.empty
      (WordInterface.adaptiveExec party (WordPort.adaptiveNet party net dView)) b L o
      (liftAdaptiveNet (n := n) (In := I) (Out := O) (clampNetProgram C₀ netProg) >>= k₂)
      rs sO := by
  induction netProg generalizing rs with
  | pure a =>
    simp only [clampNetProgram, liftAdaptiveNet] at hfit ⊢
    exact hk a rs hrs hfit
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      rw [show PFunctor.FreeM.liftBind (Sum.inl k) cont =
        ProbOracleComp.sample (ProbComp.unifFin k) >>= cont from rfl] at hfit ⊢
      simp only [clampNetProgram, OracleComp.interpret_bind, ProbOracleComp.sample,
        ProbComp.unifFin, liftAdaptiveNet, Machine.liftRightProgram_bind, bind_assoc] at hfit ⊢
      exact repliesFitOn_coin_iff.mpr fun u => ih u rs hrs (repliesFitOn_coin_iff.mp hfit u)
    | inr q =>
      rw [show PFunctor.FreeM.liftBind (Sum.inr q) cont =
        ProbOracleComp.query q >>= cont from rfl] at hfit ⊢
      have hfwd : (∀ i, (Sum.inr q : AdaptivePartyQ n I ⊕ AdaptiveNetQ n I NQ) =
          .inr (.corrupt i) → i ∈ C₀) →
          RepliesFitOn (adaptiveRouter .static X κ C₀) WordInterface.empty
            (WordInterface.adaptiveExec party (WordPort.adaptiveNet party net dView)) b L o
            (ProbOracleComp.query (.inr q) >>= fun r =>
              liftAdaptiveNet (n := n) (In := I) (Out := O) (cont r) >>= k₁) rs sO →
          RepliesFitOn (adaptiveRouter .adaptive X κ C₀) WordInterface.empty
            (WordInterface.adaptiveExec party (WordPort.adaptiveNet party net dView)) b L o
            (ProbOracleComp.query (.inr q) >>= fun r =>
              liftAdaptiveNet (n := n) (In := I) (Out := O)
                (clampNetProgram C₀ (cont r)) >>= k₂) rs sO := fun hq hf => by
        obtain ⟨heqH, hpres⟩ := router_handle_eq_and_corrupted X κ b C₀ o (.inr q) hq rs hrs sO
        refine repliesFitOn_query_iff.mpr fun r rs' t hx => ?_
        rw [heqH] at hx
        obtain ⟨hC', rfl⟩ := hpres r rs' t hx
        have hstep := repliesFitOn_query_iff.mp hf r rs' t hx
        exact ⟨hstep.1, ih r rs' hC' hstep.2⟩
      simp only [clampNetProgram, OracleComp.interpret_bind, ProbOracleComp.query,
        OracleComp.interpret_query, OracleComp.sumHandler, liftAdaptiveNet,
        Machine.liftRightProgram_bind, bind_assoc] at hfit ⊢
      cases q with
      | party _ _ | net _ => exact hfwd (fun _ h => by cases h) hfit
      | corrupt i =>
        by_cases hi : i ∈ C₀
        · simp only [hi, ↓reduceIte] at hfit ⊢
          exact hfwd (fun _ h => by
            cases h
            exact hi) hfit
        · simp only [hi, ↓reduceIte] at hfit ⊢
          have hst : ((adaptiveRouter .static X κ C₀).handle (.inr (.corrupt i))).run rs =
              pure (.corrupt none, rs) := by simp [adaptiveRouter, StateT.run, hrs ▸ hi]
          exact ih (.corrupt none) rs hrs ((repliesFitOn_query_pure_iff hst).mp hfit).2

/-- Real-side `AdaptiveProtocolCap` transports from `.static` on `A` to `.adaptive` on
`A.clampStatic` unconditionally (for arbitrary `X`, `A`, `Z`, including `.nonErasing` or
non-reply-bounded protocols). -/
theorem adaptiveProtocolCap_adaptive_clampStatic_of_static
    (party : WordPort (Fin n × I) (Option O)) (net : WordPort NQ NR)
    {encView : View ↪ List Bool} (dView : Decoder encView)
    (X : AdaptiveProtocol n I O NQ NR View)
    (A : AdaptiveAdversary n I O NQ NR View Q R) (Z : AdaptiveEnvironment n I O Q R)
    (hcap : AdaptiveProtocolCap .static party net dView X A Z) :
    AdaptiveProtocolCap .adaptive party net dView X A.clampStatic Z := by
  obtain ⟨cap, hcapPoly, hfit⟩ := hcap
  refine ⟨cap, hcapPoly, fun e St o sO s₀ hs₀ => ?_⟩
  have hC₀ : s₀.corrupted = A.initial e.secParam := by
    supp_cases hs₀ [adaptiveRouter, ProbComp.eval_bind, ProbComp.eval_pure] with ⟨_, _, rfl⟩
    rfl
  have hrec : ∀ {α : Type} (prog : ProbOracleComp (adaptiveExecSpec n I O Q R) α)
      (sA : (A.machine e.secParam).State)
      (rs : AdaptiveRouterState (X.machine e.secParam).State View n),
      rs.corrupted = A.initial e.secParam →
      RepliesFitOn (adaptiveRouter .static X e.secParam (A.initial e.secParam)) WordInterface.empty
        (WordInterface.adaptiveExec party (WordPort.adaptiveNet party net dView)) e.replyBound
        (cap e) o ((liftAdaptiveAdversary (A.machine e.secParam)).runFrom prog sA) rs sO →
      RepliesFitOn (adaptiveRouter .adaptive X e.secParam (A.initial e.secParam))
        WordInterface.empty
        (WordInterface.adaptiveExec party (WordPort.adaptiveNet party net dView)) e.replyBound
        (cap e) o
        ((liftAdaptiveAdversary (A.clampStatic.machine e.secParam)).runFrom prog sA) rs sO := by
    intro α prog
    induction prog with
    | pure a =>
      intro sA rs _ _
      exact RepliesFitOn.pure (m := adaptiveRouter .adaptive X e.secParam (A.initial e.secParam))
        (a, sA) rs sO
    | liftBind op cont ih =>
      intro sA rs hrs hf
      cases op with
      | inl k =>
        rw [runFrom_liftBind_inl (liftAdaptiveAdversary (A.machine e.secParam)) k cont sA] at hf
        rw [runFrom_liftBind_inl (liftAdaptiveAdversary (A.clampStatic.machine e.secParam))
          k cont sA]
        exact RepliesFitOn.bind_sample_iff.mpr fun u hu =>
          ih u sA rs hrs (RepliesFitOn.bind_sample_iff.mp hf u hu)
      | inr q =>
        rw [runFrom_liftBind_inr (liftAdaptiveAdversary (A.machine e.secParam)) q cont sA] at hf
        rw [runFrom_liftBind_inr (liftAdaptiveAdversary (A.clampStatic.machine e.secParam))
          q cont sA]
        cases q with
        | inl pq =>
          obtain ⟨heqH, hpres⟩ := router_handle_eq_and_corrupted X e.secParam e.replyBound
            (A.initial e.secParam) o (.inl pq) (fun _ h => by cases h) rs hrs sO
          simp only [liftAdaptiveAdversary, Machine.liftRight, StateT.run, StateT.lift,
            bind_assoc, pure_bind] at hf ⊢
          refine repliesFitOn_query_iff.mpr fun r rs' t hx => ?_
          rw [heqH] at hx
          obtain ⟨hC', rfl⟩ := hpres r rs' t hx
          have hstep := repliesFitOn_query_iff.mp hf r rs' t hx
          exact ⟨hstep.1, ih r sA rs' hC' hstep.2⟩
        | inr aq =>
          exact repliesFitOn_router_adaptive_clampNetProgram party net dView X e.secParam
            e.replyBound (cap e) (A.initial e.secParam) o
            (((A.machine e.secParam).handle aq).run sA)
            (fun y => (liftAdaptiveAdversary (A.machine e.secParam)).runFrom (cont y.1) y.2)
            (fun y => (liftAdaptiveAdversary (A.clampStatic.machine e.secParam)).runFrom
              (cont y.1) y.2) rs hrs sO (fun y rs' hC' => ih y.1 y.2 rs' hC') hf
  refine RepliesFitOn.bind_sample_iff.mpr fun sA hsA => ?_
  have h1 := RepliesFitOn.bind_sample_iff.mp (hfit e St o sO s₀ hs₀) sA hsA
  rw [map_eq_bind_pure_comp] at h1 ⊢
  exact (hrec (Z e.secParam e.aux) sA s₀ hC₀ (RepliesFitOn.bind_iff.mp h1).1).bind
    fun _ s₁ s' _ => .pure _ s₁ s'

private theorem clampNetProgram_eq_self_of_noNewCorrupt {α : Type} {C₀ : Finset (Fin n)}
    {prog : ProbOracleComp (netSpec (AdaptiveNetQ n I NQ) (AdaptiveNetR O NR View)) α}
    (hno : NoNewCorruptProgram C₀ prog) :
    clampNetProgram C₀ prog = prog := by
  induction prog using OracleComp.induction with
  | pure _ => rfl
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind] at hno ⊢
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hno
    cases q with
    | inl k => exact bind_congr fun a => ih a (hcont a)
    | inr nq =>
      cases nq with
      | party i x | net q' => exact bind_congr fun a => ih a (hcont a)
      | corrupt i =>
        have hi : i ∈ C₀ := hq
        change (if i ∈ C₀ then ProbOracleComp.query (.corrupt i) else pure (.corrupt none)) >>=
            (fun a => clampNetProgram C₀ (cont a)) =
          ProbOracleComp.query (.corrupt i) >>= cont
        simp only [hi, ↓reduceIte]
        exact bind_congr fun a => ih a (hcont a)

private theorem queriesSatisfy_absorb_noNewCorrupt
    (S : AdaptiveAdversary n I O NQ NR View Q R) (hno : S.NoNewCorrupt)
    (Z : AdaptiveEnvironment n I O Q R) (κ : ℕ) (z : List Bool) :
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) fun q =>
        match q with | .inr (.corrupt i) => i ∈ S.initial κ | _ => True)
      (absorbAdaptiveAdversary S Z κ z) := by
  have hrun : ∀ {α : Type} (prog : ProbOracleComp (adaptiveExecSpec n I O Q R) α)
      (s : (S.machine κ).State),
      OracleComp.QueriesSatisfy
        (Sum.elim (fun _ => True) fun q =>
          match q with | .inr (.corrupt i) => i ∈ S.initial κ | _ => True)
        ((liftAdaptiveAdversary (S.machine κ)).runFrom prog s) := by
    intro α prog
    induction prog with
    | pure _ => exact fun _ => .pure _
    | liftBind q cont ih =>
      intro s
      cases q with
      | inl k =>
        rw [runFrom_liftBind_inl (liftAdaptiveAdversary (S.machine κ)) k cont s]
        exact .bind (ProbOracleComp.QueriesSatisfy.sample _) fun u => ih u s
      | inr q' =>
        rw [runFrom_liftBind_inr (liftAdaptiveAdversary (S.machine κ)) q' cont s]
        cases q' with
        | inl _ =>
          simp only [liftAdaptiveAdversary, Machine.liftRight, StateT.run, StateT.lift,
            bind_assoc, pure_bind]
          exact .bind (.query trivial) fun r => ih r s
        | inr aq =>
          exact .bind (queriesSatisfy_liftAdaptiveNet (hno κ aq s)) fun y => ih y.1 y.2
  dsimp only [absorbAdaptiveAdversary, Machine.link]
  refine .bind (ProbOracleComp.QueriesSatisfy.sample _) fun s => ?_
  rw [map_eq_bind_pure_comp]
  exact .bind (hrun (Z κ z) s) fun _ => .pure _

/-- When `S.NoNewCorrupt`, `AdaptiveProtocolCap` transports from `.adaptive` on `S` to `.static`
on `S.clampStatic` for arbitrary `F` (without `.erasing` or `IsReachableReplyBounded`). -/
theorem adaptiveProtocolCap_static_of_adaptive_of_noNewCorrupt
    (party : WordPort (Fin n × I) (Option O)) (net : WordPort NQ NR)
    {encView : View ↪ List Bool} (dView : Decoder encView)
    (F : AdaptiveProtocol n I O NQ NR View)
    (S : AdaptiveAdversary n I O NQ NR View Q R) (hno : S.NoNewCorrupt)
    (Z : AdaptiveEnvironment n I O Q R)
    (hcap : AdaptiveProtocolCap .adaptive party net dView F S Z) :
    AdaptiveProtocolCap .static party net dView F S.clampStatic Z := by
  have hS : S.clampStatic = S := by
    obtain ⟨initial, machine⟩ := S
    refine congrArg (AdaptiveAdversary.mk initial) (funext fun κ => ?_)
    have hκ := hno κ
    dsimp only [AdaptiveAdversary.clampStatic] at hκ ⊢
    generalize machine κ = M at hκ ⊢
    cases M with
    | mk _ _ _ =>
      simp only [Machine.mk.injEq, heq_eq_eq, true_and]
      exact funext fun q => funext fun s => clampNetProgram_eq_self_of_noNewCorrupt (hκ q s)
  rw [hS]
  obtain ⟨cap, hcapPoly, hfit⟩ := hcap
  refine ⟨cap, hcapPoly, fun e St o sO s₀ hs₀ => ?_⟩
  have hC₀ : s₀.corrupted = S.initial e.secParam := by
    supp_cases hs₀ [adaptiveRouter, ProbComp.eval_bind, ProbComp.eval_pure] with ⟨_, _, rfl⟩
    rfl
  suffices ∀ {α : Type} (prog : ProbOracleComp (adaptiveProtocolSpec n I O NQ NR View) α),
      OracleComp.QueriesSatisfy
        (Sum.elim (fun _ => True) fun q =>
          match q with | .inr (.corrupt i) => i ∈ S.initial e.secParam | _ => True)
        prog →
      ∀ (rs : (adaptiveRouter .static F e.secParam (S.initial e.secParam)).State),
        rs.corrupted = S.initial e.secParam →
        RepliesFitOn (adaptiveRouter .adaptive F e.secParam (S.initial e.secParam))
          WordInterface.empty (WordInterface.adaptiveExec party
            (WordPort.adaptiveNet party net dView)) e.replyBound (cap e) o prog rs sO →
        RepliesFitOn (adaptiveRouter .static F e.secParam (S.initial e.secParam))
          WordInterface.empty (WordInterface.adaptiveExec party
            (WordPort.adaptiveNet party net dView)) e.replyBound (cap e) o prog rs sO from
    this (absorbAdaptiveAdversary S Z e.secParam e.aux)
      (queriesSatisfy_absorb_noNewCorrupt S hno Z e.secParam e.aux) s₀ hC₀ (hfit e St o sO s₀ hs₀)
  intro α prog
  induction prog with
  | pure a => exact fun _ rs _ _ => .pure a rs sO
  | liftBind op cont ih =>
    intro hqs rs hrs hf
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hqs
    cases op with
    | inl k =>
      exact repliesFitOn_coin_iff.mpr fun u =>
        ih u (hcont u) rs hrs (repliesFitOn_coin_iff.mp hf u)
    | inr q =>
      obtain ⟨heqH, hpres⟩ := router_handle_eq_and_corrupted F e.secParam e.replyBound
        (S.initial e.secParam) o q (fun _ hi => by
          subst hi
          exact hq) rs hrs sO
      refine repliesFitOn_query_iff.mpr fun r rs' t hx => ?_
      obtain ⟨hC', rfl⟩ := hpres r rs' t hx
      have hstep := repliesFitOn_query_iff.mp hf r rs' t (heqH.symm ▸ hx)
      exact ⟨hstep.1, ih r (hcont r) rs' hC' hstep.2⟩

end CapTransport

end Computational

end Cslib.Crypto.Protocols.UC
