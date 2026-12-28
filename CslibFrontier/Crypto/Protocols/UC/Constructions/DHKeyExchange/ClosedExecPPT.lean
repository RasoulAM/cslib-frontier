/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Corrupted
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Corrupted
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.SimBounds
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwineConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Closed Strict-PPT Execution Laws for UC Diffie–Hellman Key Exchange

Certifies uniform closed `IsPPT encBool` output laws for untruncated single-session
(`isPPT_real_exec_dh_execCut`, `isPPT_ideal_exec_dh_corrupt_execCut`) and multi-session
(`isPPT_real_exec_dhMulti_execCut`, `isPPT_ideal_exec_dhMulti_corrupt_execCut`) executions
under `AdversaryRequestCostBounded` and `HasPolyRequestCost` (`#10521`, `#5293`, `#11047`),
re-exported by `CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/ExecCut.lean`,
together with the shared generator-bound extractor `exists_genBounds_of_isPPTOn`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-- Extract uniform polynomial-time computable descriptor, element, and order encoding bounds
from an `IsPPTOn encUnary F.encDesc gen` group-description sampler. -/
theorem exists_genBounds_of_isPPTOn (F : DecodablePrimeOrderGroupFamily)
    {gen : ℕ → ProbComp F.Desc} (hgen : IsPPTOn encUnary F.encDesc gen) :
    ∃ descCap elemCap ordCap : ℕ → ℕ,
      ComputableInPolyTime descCap encUnary encUnary ∧
      ComputableInPolyTime elemCap encUnary encUnary ∧
      ComputableInPolyTime ordCap encUnary encUnary ∧
      (∀ κ d, d ∈ (gen κ).eval.support → (F.encDesc d).length ≤ descCap κ) ∧
      (∀ κ d, (F.encDesc d).length ≤ descCap κ →
        ∀ x : F.Carrier d, (F.encode d x).length ≤ elemCap κ) ∧
      (∀ κ d, (F.encDesc d).length ≤ descCap κ →
        (encNat (F.order d)).length ≤ ordCap κ) := by
  obtain ⟨cg, dg, hglen⟩ := hgen.length_le
  obtain ⟨ce, de, helen⟩ := F.toPrimeOrderGroupFamily.exists_length_encode_le
  obtain ⟨co, ko, holen⟩ := F.computableInPolyTime_order.polyBounded_length.exists_le
  let descCap : ℕ → ℕ := fun κ => cg * (κ + 1) ^ dg
  let elemCap : ℕ → ℕ := fun κ => ce * (descCap κ + 1) ^ de
  let ordCap : ℕ → ℕ := fun κ => co * (descCap κ + 1) ^ ko
  refine ⟨descCap, elemCap, ordCap,
    by realize_ppt [descCap], by realize_ppt [elemCap, descCap], by realize_ppt [ordCap, descCap],
    fun κ d hd => ?_, fun κ d hd x => ?_, fun κ d hd => ?_⟩
  · simpa [descCap, encUnary_apply, List.length_replicate] using hglen κ d hd
  · exact (helen d x).trans
      (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (Nat.succ_le_succ hd) de))
  · exact (holen d).trans (Nat.mul_le_mul_left co (Nat.pow_le_pow_left (Nat.succ_le_succ hd) ko))

/-! ### Shared cut-protocol PPT and kernel helpers -/

private theorem length_encDuplexState_routed_le {B : ℕ} (C : Finset (Fin 2))
    (a : RoutedNetQ 2 AuthInput DuplexBackdoor) (ax : DuplexState)
    (ha : ∀ i m, a = .inl (i, .send m) → m.length ≤ B) :
    (encDuplexState (DuplexState.routed (fun _ _ => true) C a ax).2).length ≤
      (encDuplexState ax).length + (6 * B + 6) := by
  let st' := (DuplexState.routed (fun _ _ => true) C a ax).2
  have hro := duplexRouted_step_bounds C B a ha ax
  have hslot (j : Fin 2) : (encAuthSlot (st'.get j)).length ≤
      (encAuthSlot (ax.get j)).length + 2 * (B + 1) := by
    rw [length_encAuthSlot, length_encAuthSlot]
    rcases hro.2.1 j with hc | ⟨m, hm, _⟩
    · rw [hc]
      omega
    · dsimp only [st'] at *
      rw [hm]
      enc_len
  have hm0 : (encAuthSlot st'.slot0).length ≤ (encAuthSlot ax.slot0).length + 2 * (B + 1) := by
    simpa [DuplexState.get] using hslot 0
  have hm1 : (encAuthSlot st'.slot1).length ≤ (encAuthSlot ax.slot1).length + 2 * (B + 1) := by
    simpa [DuplexState.get] using hslot 1
  have hs0 : (encNat st'.secParam).length = (encNat ax.secParam).length :=
    congrArg (fun n => (encNat n).length) hro.1
  dsimp only [st'] at hm0 hm1 hs0
  enc_len [encDuplexState_apply, encDuplexStateFields]

private theorem length_encDuplexState_submit_le (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (i : Fin 2) (e E : ℕ) (started : Bool) (ax : DuplexState)
    (he : (F.encode d ((e : ZMod (F.order d)) • F.generator d)).length ≤ E) :
    (encDuplexState (if !started then ax.set i ((ax.get i).submit (fun _ => true)
      (shareWord F d e)) else ax)).length ≤ (encDuplexState ax).length + (4 * E + 8) := by
  have helemL : (shareWord F d e).length ≤ E := shareWord_eq_encode F d e ▸ he
  split_ifs
  · fin_cases i <;> simp only [DuplexState.set, DuplexState.get, AuthSlot.submit, Fin.ext_iff,
      Fin.val_zero, Nat.one_ne_zero, ↓reduceIte] <;> split_ifs <;>
      enc_len [encDuplexState_apply, encDuplexStateFields, encAuthSlot_apply, encAuthSlotFields]
  · exact Nat.le_add_right _ _

private theorem closeEval_eq_pure {α : Type} {p : ProbOracleComp OracleSpec.empty α} {a : α}
    (h : p = pure a) : Machine.closeEval p = PMF.pure a :=
  h ▸ Machine.closeEval_pure a

private theorem closeEval_pure_map_eq {α β γ : Type} (proj : β → γ) {a : α} {s : β}
    {μ : PMF (α × γ)} (h : μ = PMF.pure (a, proj s)) :
    (Machine.closeEval (pure (a, s))).map (fun y => (y.1, proj y.2)) = μ :=
  (congrArg (PMF.map _) (Machine.closeEval_pure _)).trans ((PMF.pure_map _ _).trans h.symm)

private theorem pmf_eq_pure_of_map {α β γ : Type} {μ : PMF (α × γ)} {f : α → β} {g : β → α}
    (hgf : ∀ a, g (f a) = a) {a : α} {c : γ}
    (h : μ.map (fun p => (f p.1, p.2)) = PMF.pure (f a, c)) :
    μ = PMF.pure (a, c) := by
  have h' := congrArg (PMF.map fun p : β × γ => (g p.1, p.2)) h
  simp only [PMF.map_comp, PMF.pure_map, Function.comp_def, hgf, Prod.mk.eta] at h'
  exact (PMF.map_id μ).symm.trans h'

private theorem closeEval_handle_inl_of_router_mem {n : ℕ} {In Out NetQ NetR : Type}
    (C : Finset (Fin n)) (P : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    {i : Fin n} (hi : i ∈ C) (x : In) (s s' : P.State) {r : Option Out}
    (h : ((corruptRouter C P).handle (.inr (.inl (i, x)))).run s = pure (.inl r, s')) :
    Machine.closeEval ((P.handle (.inl (i, x))).run s) = PMF.pure (r, s') :=
  pmf_eq_pure_of_map (g := Sum.elim id (fun _ => r)) (fun _ => rfl)
    ((closeEval_corruptRouter_inr_inl_mem C P hi x s).symm.trans (closeEval_eq_pure h))

private theorem closeEval_handle_inr_of_router {n : ℕ} {In Out NetQ NetR : Type}
    (C : Finset (Fin n)) (P : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (q : NetQ) (s s' : P.State) {r : NetR}
    (h : Machine.closeEval (((corruptRouter C P).handle (.inr (.inr q))).run s) =
      PMF.pure (.inr r, s')) :
    Machine.closeEval ((P.handle (.inr q)).run s) = PMF.pure (r, s') :=
  pmf_eq_pure_of_map (g := Sum.elim (fun _ => r) id) (fun _ => rfl)
    ((closeEval_corruptRouter_inr_inr C P q s).symm.trans h)

private theorem eval_exec_eq_of_proj {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {π₁ π₂ : Protocol n In Out NetQ NetR}
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (Inv : (π₁ κ C).State → Prop) (proj : (π₁ κ C).State → (π₂ κ C).State)
    (init : (π₁ κ C).init.eval.map proj = (π₂ κ C).init.eval)
    (hinitInv : ∀ s₁ ∈ (π₁ κ C).init.eval.support, Inv s₁)
    (step : ∀ q (s₁ : (π₁ κ C).State), Inv s₁ →
      (Machine.closeEval (((π₁ κ C).handle q).run s₁)).map (fun y => (y.1, proj y.2)) =
        Machine.closeEval (((π₂ κ C).handle q).run (proj s₁)))
    (keep : ∀ q (s₁ : (π₁ κ C).State), Inv s₁ →
      ∀ y ∈ (Machine.closeEval (((π₁ κ C).handle q).run s₁)).support, Inv y.2) :
    (exec π₁ A C Z κ z).eval = (exec π₂ A C Z κ z).eval :=
  eval_exec_eq_of_kernel A C Z κ z Inv (fun s => PMF.pure (proj s))
    ((PMF.bind_pure_comp proj _).trans init) hinitInv
    (fun q s₁ hs => by
      have hL : ((Machine.closeEval (((π₁ κ C).handle q).run s₁)).bind fun y =>
          (PMF.pure (proj y.2)).map (y.1, ·)) =
          (Machine.closeEval (((π₁ κ C).handle q).run s₁)).map (fun y => (y.1, proj y.2)) := by
        simpa only [PMF.pure_map, Function.comp_def] using
          PMF.bind_pure_comp (fun y : _ × (π₁ κ C).State => (y.1, proj y.2))
            (Machine.closeEval (((π₁ κ C).handle q).run s₁))
      exact hL.trans ((step q s₁ hs).trans
        (PMF.pure_bind (proj s₁) (fun s₂ => Machine.closeEval (((π₂ κ C).handle q).run s₂))).symm))
    keep

private lemma protocol_isPPT_of_two_channels {n : ℕ} {In Out NetQ NetR State : Type}
    {party : WordPort (Fin n × In) (Option Out)} {rawNet : WordPort NetQ NetR}
    {init : ℕ → Finset (Fin n) → ProbComp State}
    {handle : ℕ → Finset (Fin n) → (q : (Fin n × In) ⊕ NetQ) →
      StateT State (ProbOracleComp OracleSpec.empty) (protocolSpec n In Out NetQ NetR q)}
    {stateEnc : State ↪ List Bool} (stateDec : Decoder stateEnc)
    (hinit : IsPPTOn (encPPTParam n) encBits (fun p =>
      (WordCodec.ofDecoder stateDec).enc <$> init p.secParam p.corrupted))
    (a : ℕ) (b : PPTParam n → ℕ)
    (hb : ComputableInPolyTime b (encPPTParam n) encUnary)
    (hpartyPres : ∀ (p : PPTParam n) (q : Fin n × In) (s : State) (y : Option Out × State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
        ((handle p.secParam p.corrupted (.inl q)).run s)) →
      (stateEnc y.2).length ≤ (stateEnc s).length + (a * (party.query q).length + b p))
    (hnetPres : ∀ (p : PPTParam n) (q : NetQ) (s : State) (y : NetR × State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
        ((handle p.secParam p.corrupted (.inr q)).run s)) →
      (stateEnc y.2).length ≤ (stateEnc s).length + (a * (rawNet.query q).length + b p))
    (hparty : IsOraclePPTOn (encProd (encProd (encPPTParam n) stateEnc) party.query)
      (encProd party.reply stateEnc)
      (fun x => ProbOracleComp.lowerWith WordInterface.empty x.1.1.replyBound
        ((handle x.1.1.secParam x.1.1.corrupted (.inl x.2)).run x.1.2)))
    (hnet : IsOraclePPTOn (encProd (encProd (encPPTParam n) stateEnc) rawNet.query)
      (encProd rawNet.reply stateEnc)
      (fun x => ProbOracleComp.lowerWith WordInterface.empty x.1.1.replyBound
        ((handle x.1.1.secParam x.1.1.corrupted (.inr x.2)).run x.1.2))) :
    Protocol.IsPPT (fun κ C => { State, init := init κ C, handle := handle κ C }) party rawNet := by
  let iE := WordInterface.protocol party rawNet
  have _ := party.queryDecoder.computableInPolyTime.encoding_comp
  have _ := rawNet.queryDecoder.computableInPolyTime.encoding_comp
  have hgr : ComputableInPolyTime (fun p : PPTParam n × List Bool =>
      a * ((party.query (party.queryDecoder.decode p.2)).length +
        (rawNet.query (rawNet.queryDecoder.decode p.2)).length) + b p.1)
      (encProd (encPPTParam n) encBits) encUnary := by
    realize_ppt
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder stateDec
    init := hinit
    normalize := stateDec.computableInPolyTime.encoding_comp.comp (.snd (encPPTParam n) encBits)
    growth := fun p w => a * ((party.query (party.queryDecoder.decode w)).length +
      (rawNet.query (rawNet.queryDecoder.decode w)).length) + b p
    growth_poly := by
      simpa only [encUnary_apply, List.length_replicate] using hgr.polyBounded_length
    preserve := fun p req s res hres => by
      dsimp only [wordHandle, WordCodec.ofDecoder] at hres
      rw [stateDec.decode_enc s] at hres
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      rcases req with ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, w⟩
      · exact (hpartyPres p _ s y hy).trans (Nat.add_le_add_left
          (Nat.add_le_add_right (Nat.mul_le_mul_left a (Nat.le_add_right _ _)) _) _)
      · exact (hnetPres p _ s y hy).trans (Nat.add_le_add_left
          (Nat.add_le_add_right (Nat.mul_le_mul_left a (Nat.le_add_left _ _)) _) _)
    handle := ?_ }⟩
  refine IsOraclePPTOn.finite_cases (tagEncoding := encFinite iE.Channel)
    (tag := fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => x.2.1.1)
    (branch := fun c x => wordHandle (fun κ C => { State, init := init κ C, handle := handle κ C })
      WordInterface.empty iE (fun _ _ => WordCodec.ofDecoder stateDec) x.1 (c, x.2.1.2) x.2.2)
    (by
      unfold encHandlerCall
      realize_ppt) fun c => ?_
  rcases c with ⟨⟩ | ⟨⟩
  · exact PPTCertificate.ofDecoder_branch stateDec party hparty
  · exact PPTCertificate.ofDecoder_branch stateDec rawNet hnet

private lemma dhCutParty_isOraclePPTOn {F : DecodablePrimeOrderGroupFamily}
    {In State : Type} {stateEnc : State ↪ List Bool}
    (inPort : WordPort In (F.Desc ⊕ List Bool))
    (hpartyR : (WordPort.party (n := 2) inPort).reply = encSilentOption (encSum F.encDesc encBits))
    (isParams : In → Bool)
    (hisParams : ComputableInPolyTime
      (fun x : (PPTParam 2 × State) × (Fin 2 × In) => isParams x.2.2)
      (encProd (encProd (encPPTParam 2) stateEnc) (WordPort.party (n := 2) inPort).query) encBool)
    (guard : PPTParam 2 → State → Bool)
    (hguard : ComputableInPolyTime (fun p : PPTParam 2 × State => guard p.1 p.2)
      (encProd (encPPTParam 2) stateEnc) encBool)
    (getDesc : State → F.Desc)
    (hdesc : ComputableInPolyTime getDesc stateEnc F.encDesc)
    (handle : ℕ → Finset (Fin 2) → Fin 2 × In →
      StateT State (ProbOracleComp OracleSpec.empty) (Option (F.Desc ⊕ List Bool)))
    (hparams : ∀ (x : (PPTParam 2 × State) × (Fin 2 × In)), isParams x.2.2 = true →
      (handle x.1.1.secParam x.1.1.corrupted x.2).run x.1.2 =
        if guard x.1.1 x.1.2 then
          if x.2.1 ∈ x.1.1.corrupted then pure (none, x.1.2)
          else pure (some (.inl (getDesc x.1.2)), x.1.2)
        else pure (none, x.1.2))
    (keyStep : (PPTParam 2 × State) × (Fin 2 × In) →
      ProbOracleComp OracleSpec.empty (Option (F.Desc ⊕ List Bool) × State))
    (hkeyEq : ∀ (x : (PPTParam 2 × State) × (Fin 2 × In)), isParams x.2.2 = false →
      (handle x.1.1.secParam x.1.1.corrupted x.2).run x.1.2 = keyStep x)
    (hkey : IsOraclePPTOn
      (encProd (encProd (encPPTParam 2) stateEnc) (WordPort.party (n := 2) inPort).query)
      (encProd (encSilentOption (encSum F.encDesc encBits)) stateEnc)
      (fun x => ProbOracleComp.lowerWith WordInterface.empty x.1.1.replyBound (keyStep x))) :
    IsOraclePPTOn
      (encProd (encProd (encPPTParam 2) stateEnc) (WordPort.party (n := 2) inPort).query)
      (encProd (WordPort.party (n := 2) inPort).reply stateEnc)
      (fun x => ProbOracleComp.lowerWith WordInterface.empty x.1.1.replyBound
        ((handle x.1.1.secParam x.1.1.corrupted x.2).run x.1.2)) := by
  have _ : ComputableInPolyTime
      (fun x : (PPTParam 2 × State) × (Fin 2 × In) => guard x.1.1 x.1.2)
      (encProd (encProd (encPPTParam 2) stateEnc) (WordPort.party (n := 2) inPort).query)
      encBool := hguard.comp (.fst _ _)
  have _ : ComputableInPolyTime
      (fun x : (PPTParam 2 × State) × (Fin 2 × In) => getDesc x.1.2)
      (encProd (encProd (encPPTParam 2) stateEnc) (WordPort.party (n := 2) inPort).query)
      F.encDesc := hdesc.comp ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
  refine (IsOraclePPTOn.finite_cases (tagEncoding := encBool)
    (tag := fun x : (PPTParam 2 × State) × (Fin 2 × In) => isParams x.2.2)
    (branch := fun b x => ProbOracleComp.lowerWith WordInterface.empty x.1.1.replyBound
      (if b then
        if guard x.1.1 x.1.2 then
          if x.2.1 ∈ x.1.1.corrupted then pure (none, x.1.2)
          else pure (some (.inl (getDesc x.1.2)), x.1.2)
        else pure (none, x.1.2)
      else keyStep x))
    hisParams fun b => by
      rw [hpartyR]
      cases b
      · simpa only [Bool.false_eq_true, ↓reduceIte] using hkey
      · simp only [↓reduceIte, ProbOracleComp.lowerWith_ite, ProbOracleComp.lowerWith_pure]
        realize_ppt).congr fun x _ _ _ => congrArg (fun m => ProbOracleComp.runWith _ m _) (by
    cases hp : isParams x.2.2
    · simp only [Bool.false_eq_true, ↓reduceIte, hkeyEq x hp]
    · simp only [↓reduceIte, hparams x hp])

private lemma dhCutNet_isOraclePPTOn {F : DecodablePrimeOrderGroupFamily}
    {SubQ1 SubQ2 State : Type} {stateEnc : State ↪ List Bool}
    {encSub1 : SubQ1 ↪ List Bool} {encSub2 : SubQ2 ↪ List Bool}
    {rawNet : WordPort (Unit ⊕ (SubQ1 ⊕ SubQ2)) (DhNetR F)}
    (hrawQ : rawNet.query = encSum encUnit (encSum encSub1 encSub2))
    (hrawR : rawNet.reply = encSum (encSilentOption F.encDesc)
      (encSum (encSilentOption encBits) (encSilentOption encBits)))
    (guard : PPTParam 2 → State → Bool)
    (hguard : ComputableInPolyTime (fun p : PPTParam 2 × State => guard p.1 p.2)
      (encProd (encPPTParam 2) stateEnc) encBool)
    (getDesc : State → F.Desc)
    (hdesc : ComputableInPolyTime getDesc stateEnc F.encDesc)
    (duplexStep : PPTParam 2 → State → SubQ1 ⊕ SubQ2 →
      RoutedNetR (List Bool) (Option (List Bool)) × State)
    (hduplex : ComputableInPolyTime
      (fun x : (PPTParam 2 × State) × (SubQ1 ⊕ SubQ2) => duplexStep x.1.1 x.1.2 x.2)
      (encProd (encProd (encPPTParam 2) stateEnc) (encSum encSub1 encSub2))
      (encProd (encSum (encSilentOption encBits) (encSilentOption encBits)) stateEnc))
    (handle : ℕ → Finset (Fin 2) → Unit ⊕ (SubQ1 ⊕ SubQ2) →
      StateT State (ProbOracleComp OracleSpec.empty) (DhNetR F))
    (hEq : ∀ (x : (PPTParam 2 × State) × (Unit ⊕ (SubQ1 ⊕ SubQ2))),
      (handle x.1.1.secParam x.1.1.corrupted x.2).run x.1.2 =
        if guard x.1.1 x.1.2 then
          match x.2 with
          | .inl () => pure (.inl (some (getDesc x.1.2)), x.1.2)
          | .inr a =>
            let st := duplexStep x.1.1 x.1.2 a
            pure (.inr st.1, st.2)
        else
          pure (match x.2 with
            | .inl () => (.inl none, x.1.2)
            | .inr (.inl _) => (.inr (.inl none), x.1.2)
            | .inr (.inr _) => (.inr (.inr none), x.1.2))) :
    IsOraclePPTOn (encProd (encProd (encPPTParam 2) stateEnc) rawNet.query)
      (encProd rawNet.reply stateEnc)
      (fun x => ProbOracleComp.lowerWith WordInterface.empty x.1.1.replyBound
        ((handle x.1.1.secParam x.1.1.corrupted x.2).run x.1.2)) := by
  have hfn : ComputableInPolyTime (fun x : (PPTParam 2 × State) × (Unit ⊕ (SubQ1 ⊕ SubQ2)) =>
      if guard x.1.1 x.1.2 then
        Sum.elim (fun _ => (.inl (some (getDesc x.1.2)), x.1.2))
          (fun a => (.inr (duplexStep x.1.1 x.1.2 a).1, (duplexStep x.1.1 x.1.2 a).2)) x.2
      else
        Sum.elim (fun _ => (.inl none, x.1.2))
          (Sum.elim (fun _ => (.inr (.inl none), x.1.2))
            (fun _ => (.inr (.inr none), x.1.2))) x.2)
      (encProd (encProd (encPPTParam 2) stateEnc) rawNet.query)
      (encProd rawNet.reply stateEnc) := by
    rw [hrawQ, hrawR]
    have _ : ComputableInPolyTime
        (fun x : (PPTParam 2 × State) × (Unit ⊕ (SubQ1 ⊕ SubQ2)) => guard x.1.1 x.1.2)
        (encProd (encProd (encPPTParam 2) stateEnc) (encSum encUnit (encSum encSub1 encSub2)))
        encBool := hguard.comp (.fst _ _)
    have _ : ComputableInPolyTime
        (fun x : (PPTParam 2 × State) × (Unit ⊕ (SubQ1 ⊕ SubQ2)) => getDesc x.1.2)
        (encProd (encProd (encPPTParam 2) stateEnc) (encSum encUnit (encSum encSub1 encSub2)))
        F.encDesc := hdesc.comp ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
    have _ := hduplex
    realize_ppt
  refine hfn.isOraclePPTOn.congr fun x _ _ _ =>
    congrArg (fun m => ProbOracleComp.runWith _ m _) ?_
  rw [hEq x]
  rcases x.2 with ⟨⟩ | (_ | _) <;> split_ifs <;> simp [ProbOracleComp.lowerWith_pure]

private lemma dhCut_isPPT {F : DecodablePrimeOrderGroupFamily}
    {In SubQ1 SubQ2 State : Type} {stateEnc : State ↪ List Bool} (stateDec : Decoder stateEnc)
    {encSub1 : SubQ1 ↪ List Bool} {encSub2 : SubQ2 ↪ List Bool}
    (inPort : WordPort In (F.Desc ⊕ List Bool))
    {rawNet : WordPort (Unit ⊕ (SubQ1 ⊕ SubQ2)) (DhNetR F)}
    {init : ℕ → Finset (Fin 2) → ProbComp State}
    {handle : ℕ → Finset (Fin 2) → (q : (Fin 2 × In) ⊕ (Unit ⊕ (SubQ1 ⊕ SubQ2))) →
      StateT State (ProbOracleComp OracleSpec.empty)
        (protocolSpec 2 In (F.Desc ⊕ List Bool) (Unit ⊕ (SubQ1 ⊕ SubQ2)) (DhNetR F) q)}
    (hpartyR : (WordPort.party (n := 2) inPort).reply = encSilentOption (encSum F.encDesc encBits))
    (hrawQ : rawNet.query = encSum encUnit (encSum encSub1 encSub2))
    (hrawR : rawNet.reply = encSum (encSilentOption F.encDesc)
      (encSum (encSilentOption encBits) (encSilentOption encBits)))
    (hinit : IsPPTOn (encPPTParam 2) encBits (fun p =>
      (WordCodec.ofDecoder stateDec).enc <$> init p.secParam p.corrupted))
    (a : ℕ) (b : PPTParam 2 → ℕ) (hb : ComputableInPolyTime b (encPPTParam 2) encUnary)
    (hpartyPres : ∀ (p : PPTParam 2) (q : Fin 2 × In) (s : State)
      (y : Option (F.Desc ⊕ List Bool) × State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
        ((handle p.secParam p.corrupted (.inl q)).run s)) →
      (stateEnc y.2).length ≤
        (stateEnc s).length + (a * ((WordPort.party (n := 2) inPort).query q).length + b p))
    (hnetPres : ∀ (p : PPTParam 2) (q : Unit ⊕ (SubQ1 ⊕ SubQ2)) (s : State) (y : DhNetR F × State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
        ((handle p.secParam p.corrupted (.inr q)).run s)) →
      (stateEnc y.2).length ≤ (stateEnc s).length + (a * (rawNet.query q).length + b p))
    (isParams : In → Bool)
    (hisParams : ComputableInPolyTime
      (fun x : (PPTParam 2 × State) × (Fin 2 × In) => isParams x.2.2)
      (encProd (encProd (encPPTParam 2) stateEnc) (WordPort.party (n := 2) inPort).query) encBool)
    (guard : PPTParam 2 → State → Bool)
    (hguard : ComputableInPolyTime (fun p : PPTParam 2 × State => guard p.1 p.2)
      (encProd (encPPTParam 2) stateEnc) encBool)
    (getDesc : State → F.Desc) (hdesc : ComputableInPolyTime getDesc stateEnc F.encDesc)
    (hparams : ∀ (x : (PPTParam 2 × State) × (Fin 2 × In)), isParams x.2.2 = true →
      (handle x.1.1.secParam x.1.1.corrupted (.inl x.2)).run x.1.2 =
        if guard x.1.1 x.1.2 then
          if x.2.1 ∈ x.1.1.corrupted then pure (none, x.1.2)
          else pure (some (.inl (getDesc x.1.2)), x.1.2)
        else pure (none, x.1.2))
    (keyStep : (PPTParam 2 × State) × (Fin 2 × In) →
      ProbOracleComp OracleSpec.empty (Option (F.Desc ⊕ List Bool) × State))
    (hkeyEq : ∀ (x : (PPTParam 2 × State) × (Fin 2 × In)), isParams x.2.2 = false →
      (handle x.1.1.secParam x.1.1.corrupted (.inl x.2)).run x.1.2 = keyStep x)
    (hkey : IsOraclePPTOn
      (encProd (encProd (encPPTParam 2) stateEnc) (WordPort.party (n := 2) inPort).query)
      (encProd (encSilentOption (encSum F.encDesc encBits)) stateEnc)
      (fun x => ProbOracleComp.lowerWith WordInterface.empty x.1.1.replyBound (keyStep x)))
    (duplexStep : PPTParam 2 → State → SubQ1 ⊕ SubQ2 →
      RoutedNetR (List Bool) (Option (List Bool)) × State)
    (hduplex : ComputableInPolyTime
      (fun x : (PPTParam 2 × State) × (SubQ1 ⊕ SubQ2) => duplexStep x.1.1 x.1.2 x.2)
      (encProd (encProd (encPPTParam 2) stateEnc) (encSum encSub1 encSub2))
      (encProd (encSum (encSilentOption encBits) (encSilentOption encBits)) stateEnc))
    (hnetEq : ∀ (x : (PPTParam 2 × State) × (Unit ⊕ (SubQ1 ⊕ SubQ2))),
      (handle x.1.1.secParam x.1.1.corrupted (.inr x.2)).run x.1.2 =
        if guard x.1.1 x.1.2 then
          match x.2 with
          | .inl () => pure (.inl (some (getDesc x.1.2)), x.1.2)
          | .inr a =>
            let st := duplexStep x.1.1 x.1.2 a
            pure (.inr st.1, st.2)
        else
          pure (match x.2 with
            | .inl () => (.inl none, x.1.2)
            | .inr (.inl _) => (.inr (.inl none), x.1.2)
            | .inr (.inr _) => (.inr (.inr none), x.1.2))) :
    Protocol.IsPPT (fun κ C => { State, init := init κ C, handle := handle κ C })
      (WordPort.party (n := 2) inPort) rawNet :=
  protocol_isPPT_of_two_channels stateDec hinit a b hb hpartyPres hnetPres
    (dhCutParty_isOraclePPTOn inPort hpartyR isParams hisParams guard hguard getDesc hdesc
      (fun κ C q => handle κ C (.inl q)) hparams keyStep hkeyEq hkey)
    (dhCutNet_isOraclePPTOn hrawQ hrawR guard hguard getDesc hdesc duplexStep hduplex
      (fun κ C q => handle κ C (.inr q)) hnetEq)

private lemma isPPT_exec_of_cutProtocol {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {party : WordPort (Fin n × In) (Option Out)} {rawNet : WordPort NetQ NetR}
    {control : WordPort AdvQ AdvR}
    (hPartyIdx : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    {π πCut : Protocol n In Out NetQ NetR}
    (hP : πCut.IsPPT party rawNet)
    {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    (hA : A.IsPPT (WordPort.sum party rawNet) control)
    (hAcost : AdversaryRequestCostBounded (WordPort.sum party rawNet) control A)
    (C : Finset (Fin n)) {Z : Environment n In Out AdvQ AdvR}
    (hZ : Z.IsPPT party control) (hcost : HasPolyRequestCost party control Z)
    (heq : ∀ κ z, (exec π A C Z κ z).eval = (exec πCut A C Z κ z).eval) :
    IsPPT encBool (fun κ z => exec π A C Z κ z) := by
  have hCapA := (hA.liftAdversary (party := party)).replyCapOn_of_cost C Z hcost
  have hCapP := (hP.corruptRouter hPartyIdx).replyCapOn_of_cost C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary party (WordPort.sum party rawNet) control hAcost C Z hcost)
  exact (isPPT_exec_of_reachable hPartyIdx hP hA hZ C hCapA hCapP).congr fun κ z =>
    (heq κ z).symm

@[local fun_prop] private theorem dhExps_get_pt {α : Type} {encα : α ↪ List Bool}
    {f : α → DhExps} {g : α → Fin 2}
    (hf : ComputableInPolyTime f encα encDhExps)
    (hg : ComputableInPolyTime g encα (encFinEnum (Fin 2))) :
    ComputableInPolyTime (fun x => (f x).get (g x)) encα encNat := by
  dsimp only [DhExps.get]
  realize_ppt

@[local fun_prop] private theorem duplexState_get_pt {α : Type} {encα : α ↪ List Bool}
    {f : α → DuplexState} {g : α → Fin 2}
    (hf : ComputableInPolyTime f encα encDuplexState)
    (hg : ComputableInPolyTime g encα (encFinEnum (Fin 2))) :
    ComputableInPolyTime (fun x => (f x).get (g x)) encα encAuthSlot := by
  dsimp only [DuplexState.get]
  realize_ppt

@[local fun_prop] private theorem duplexState_set_pt {α : Type} {encα : α ↪ List Bool}
    {f : α → DuplexState} {g : α → Fin 2} {h : α → AuthSlot}
    (hf : ComputableInPolyTime f encα encDuplexState)
    (hg : ComputableInPolyTime g encα (encFinEnum (Fin 2)))
    (hh : ComputableInPolyTime h encα encAuthSlot) :
    ComputableInPolyTime (fun x => (f x).set (g x) (h x)) encα encDuplexState := by
  dsimp only [DuplexState.set]
  realize_ppt

@[local fun_prop] private theorem fin2_sub_pt {α : Type} {encα : α ↪ List Bool}
    {f g : α → Fin 2} (hf : ComputableInPolyTime f encα (encFinEnum (Fin 2)))
    (hg : ComputableInPolyTime g encα (encFinEnum (Fin 2))) :
    ComputableInPolyTime (fun x => f x - g x) encα (encFinEnum (Fin 2)) :=
  (ComputableInPolyTime.of_finite (fun p : Fin 2 × Fin 2 => p.1 - p.2)
    (encIn := encProd (encFinEnum (Fin 2)) (encFinEnum (Fin 2)))
    (encOut := encFinEnum (Fin 2))).comp (hf.prod hg)

@[local fun_prop] private theorem submitSlot_pt {α : Type} {encα : α ↪ List Bool}
    {f : α → AuthSlot} {g : α → List Bool}
    (hf : ComputableInPolyTime f encα encAuthSlot)
    (hg : ComputableInPolyTime g encα encBits) :
    ComputableInPolyTime (fun x => (f x).submit (fun _ => true) (g x)) encα encAuthSlot :=
  (computable_authSlot_submit (dom := fun _ _ => true) (by realize_ppt)).comp
    (((ComputableInPolyTime.const 0).prod hg).prod hf)

@[local fun_prop] private theorem shareWord_pt {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {encα : α ↪ List Bool} {fd : α → F.Desc} {fe : α → ℕ}
    (hfd : ComputableInPolyTime fd encα F.encDesc)
    (hfe : ComputableInPolyTime fe encα encNat) :
    ComputableInPolyTime (fun x => shareWord F (fd x) (fe x)) encα encBits :=
  (by realize_ppt [shareWord] : ComputableInPolyTime (fun p : F.Desc × ℕ => shareWord F p.1 p.2)
    (encProd F.encDesc encNat) encBits).comp (hfd.prod hfe)

@[local fun_prop] private theorem deriveKey_pt {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {encα : α ↪ List Bool}
    {fd : α → F.Desc} {fe : α → ℕ} {fw : α → List Bool}
    (hfd : ComputableInPolyTime fd encα F.encDesc)
    (hfe : ComputableInPolyTime fe encα encNat)
    (hfw : ComputableInPolyTime fw encα encBits) :
    ComputableInPolyTime (fun x => deriveKey F (fd x) (fe x) (fw x))
      encα (encSilentOption encBits) :=
  (by realize_ppt [deriveKey] : ComputableInPolyTime (fun p : F.Desc × ℕ × List Bool =>
    deriveKey F p.1 p.2.1 p.2.2) (encProd F.encDesc (encProd encNat encBits))
    (encSilentOption encBits)).comp (hfd.prod (hfe.prod hfw))

@[local fun_prop] private theorem optionElim_deriveKey_pt {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {encα : α ↪ List Bool}
    {fd : α → F.Desc} {fe : α → ℕ} {fo : α → Option (List Bool)}
    (hfd : ComputableInPolyTime fd encα F.encDesc)
    (hfe : ComputableInPolyTime fe encα encNat)
    (hfo : ComputableInPolyTime fo encα (encSilentOption encBits)) :
    ComputableInPolyTime (fun x => (fo x).elim none (deriveKey F (fd x) (fe x)))
      encα (encSilentOption encBits) := by
  realize_ppt

private theorem dhAuthKeyStep_pt (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {encα : α ↪ List Bool}
    {fd : α → F.Desc} {fi : α → Fin 2} {fe : α → ℕ} {fb : α → Bool} {fax : α → DuplexState}
    (hfd : ComputableInPolyTime fd encα F.encDesc)
    (hfi : ComputableInPolyTime fi encα (encFinEnum (Fin 2)))
    (hfe : ComputableInPolyTime fe encα encNat)
    (hfb : ComputableInPolyTime fb encα encBool)
    (hfax : ComputableInPolyTime fax encα encDuplexState) :
    ComputableInPolyTime
      (fun x => Sum.inr <$> ((if !(fb x) then (fax x).set (fi x)
        (((fax x).get (fi x)).submit (fun _ => true) (shareWord F (fd x) (fe x)))
        else fax x).get (1 - fi x)).read.elim none (deriveKey F (fd x) (fe x)))
      encα (encSilentOption (encSum F.encDesc encBits)) ∧
    ComputableInPolyTime
      (fun x => if !(fb x) then (fax x).set (fi x)
        (((fax x).get (fi x)).submit (fun _ => true) (shareWord F (fd x) (fe x)))
        else fax x) encα encDuplexState := by
  have hax' : ComputableInPolyTime (fun x => if !(fb x) then (fax x).set (fi x)
      (((fax x).get (fi x)).submit (fun _ => true) (shareWord F (fd x) (fe x)))
      else fax x) encα encDuplexState := by
    convert (by realize_ppt : ComputableInPolyTime (fun x => if fb x then fax x else
        (fax x).set (fi x) (((fax x).get (fi x)).submit (fun _ => true)
          (shareWord F (fd x) (fe x)))) encα encDuplexState) using 1
    ext x
    cases fb x <;> rfl
  have _ := computable_authSlot_read
  have hread : ComputableInPolyTime (fun x =>
      ((if !(fb x) then (fax x).set (fi x) (((fax x).get (fi x)).submit (fun _ => true)
        (shareWord F (fd x) (fe x))) else fax x).get (1 - fi x)).read)
      encα (encSilentOption encBits) := by
    realize_ppt
  have hout : ComputableInPolyTime (fun x => Option.map (Sum.inr (α := F.Desc))
      (((if !(fb x) then (fax x).set (fi x) (((fax x).get (fi x)).submit (fun _ => true)
        (shareWord F (fd x) (fe x))) else fax x).get (1 - fi x)).read.elim none
        (deriveKey F (fd x) (fe x)))) encα (encSilentOption (encSum F.encDesc encBits)) :=
    (optionElim_deriveKey_pt hfd hfe hread).optionMapWithInput (f := fun _ y => Sum.inr y)
      (by realize_ppt)
  exact ⟨hout, hax'⟩

@[local fun_prop] private theorem keGroupInput_eq_params_pt (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {encα : α ↪ List Bool} {f : α → KeGroupInput}
    (hf : ComputableInPolyTime f encα (keGroupInputPort F descDecoder).query) :
    ComputableInPolyTime (fun x => decide (f x = .params)) encα encBool := by
  let : Finite KeGroupInput :=
    Finite.of_injective (fun k : KeGroupInput => match k with | .params => false | .key => true)
      (by rintro (_ | _) (_ | _) h <;> cases h <;> rfl)
  exact (ComputableInPolyTime.of_finite (fun k : KeGroupInput => decide (k = .params))).comp hf

/-! ### Single-session closed strict-PPT execution laws (`IsPPT encBool`) -/

section SingleSessionClosedExecPPT

private enc_structure encDhState (F : DecodablePrimeOrderGroupFamily) : DhState F where
  desc : F.encDesc, exps : encDhExps, started0 : encBool, started1 : encBool

attribute [local fun_prop] encDhState_desc_polyTime encDhState_exps_polyTime
  encDhState_started0_polyTime encDhState_started1_polyTime encDhState_mk_polyTime

private def dhStateDecoder {F : DecodablePrimeOrderGroupFamily} (descDecoder : Decoder F.encDesc) :
    Decoder (encDhState F) :=
  (descDecoder.pair ((Decoder.nat.pair Decoder.nat).pair (Decoder.bool.pair Decoder.bool))).map
    (fun (desc, ((exp0, exp1), started0, started1)) =>
      { desc, exps := { exp0, exp1 }, started0, started1 })
    (fun s => (s.desc, ((s.exps.exp0, s.exps.exp1), s.started0, s.started1)))
    (fun _ => rfl) (fun _ => rfl)

private def dhRealStep (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (q : (Fin 2 × KeGroupInput) ⊕ DhNetQ) (s : DhState F × DuplexState) :
    protocolSpec 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) q ×
      (DhState F × DuplexState) :=
  match q with
  | .inl (i, x) =>
    if i ∈ C then (none, s)
    else match x with
      | .params => (some (.inl s.1.desc), s)
      | .key => dhRealKeyStep F i s.1 s.2
  | .inr (.inl ()) => (.inl (some s.1.desc), s)
  | .inr (.inr a) =>
    let step := DuplexState.routed (fun _ _ => true) C a s.2
    (.inr step.1, (s.1, step.2))

@[reducible] private noncomputable def dhRealCut (F : DecodablePrimeOrderGroupFamily)
    (descCap : ℕ → ℕ) (gen : ℕ → ProbComp F.Desc) :
    Protocol 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) := fun κ C =>
  { State := DhState F × DuplexState
    init := (dhReal F gen κ C).init
    handle q s :=
      if (F.encDesc s.1.desc).length ≤ descCap κ then pure (dhRealStep F C q s)
      else pure (match q with
        | .inl _ => (none, s)
        | .inr (.inl ()) => (.inl none, s)
        | .inr (.inr (.inl _)) => (.inr (.inl none), s)
        | .inr (.inr (.inr _)) => (.inr (.inr none), s)) }

@[local fun_prop] private theorem dhState_started_pt {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {encα : α ↪ List Bool} {f : α → DhState F} {g : α → Fin 2}
    (hf : ComputableInPolyTime f encα (encDhState F))
    (hg : ComputableInPolyTime g encα (encFinEnum (Fin 2))) :
    ComputableInPolyTime (fun x => (f x).started (g x)) encα encBool := by
  dsimp only [DhState.started]
  realize_ppt

@[local fun_prop] private theorem dhState_setStarted_pt {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {encα : α ↪ List Bool} {f : α → DhState F} {g : α → Fin 2}
    (hf : ComputableInPolyTime f encα (encDhState F))
    (hg : ComputableInPolyTime g encα (encFinEnum (Fin 2))) :
    ComputableInPolyTime (fun x => (f x).setStarted (g x)) encα (encDhState F) := by
  dsimp only [DhState.setStarted]
  realize_ppt

private theorem dhRealCut_init_isPPT (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (descCap : ℕ → ℕ) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) :
    IsPPTOn (encPPTParam 2) encBits (fun p =>
      (WordCodec.ofDecoder ((dhStateDecoder descDecoder).pair duplexStateDecoder)).enc <$>
        (dhRealCut F descCap gen p.secParam p.corrupted).init) := by
  have _ := hgen
  have _ := F.computableInPolyTime_order
  refine (by realize_ppt : IsPPTOn (encPPTParam 2) encBits (fun p : PPTParam 2 => do
      let d ← gen p.secParam
      let x0 ← F.sampleExp p.secParam d
      let x1 ← F.sampleExp p.secParam d
      return encProd (encDhState F) encDuplexState ({ desc := d, exps :=
        { exp0 := x0 % F.order d, exp1 := x1 % F.order d } }, { secParam := p.secParam })))
    |>.congr fun p => by
    dsimp only [dhRealCut, dhReal, compose, hybridWrap, dhProtocol, fauthDuplex,
      IdealFunctionality.toProtocol, corruptRouter, Machine.comp, WordCodec.ofDecoder]
    simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
      Function.comp_apply, PMF.bind_bind, PMF.pure_bind]

private theorem dhRealCut_party_pres (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (descCap elemCap : ℕ → ℕ) (gen : ℕ → ProbComp F.Desc)
    (helemB : ∀ κ d, (F.encDesc d).length ≤ descCap κ →
      ∀ x : F.Carrier d, (F.encode d x).length ≤ elemCap κ)
    (p : PPTParam 2) (q : Fin 2 × KeGroupInput) (s : DhState F × DuplexState)
    (y : Option (F.Desc ⊕ List Bool) × (DhState F × DuplexState))
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      (((dhRealCut F descCap gen p.secParam p.corrupted).handle (.inl q)).run s))) :
    (encProd (encDhState F) encDuplexState y.2).length ≤
      (encProd (encDhState F) encDuplexState s).length +
        (6 * ((keGroupPartyPort F descDecoder).query q).length +
          (4 * elemCap p.secParam + 24)) := by
  rcases y with ⟨r, s'⟩
  dsimp only [dhRealCut, StateT.run, StateT.pure] at hy
  split_ifs at hy with hds
  · rcases q with ⟨i, x⟩
    by_cases hi : i ∈ p.corrupted
    · simp only [dhRealStep, hi, ↓reduceIte] at hy
      obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy)
      exact Nat.le_add_right _ _
    · rcases x with ⟨⟩ | ⟨⟩ <;> simp only [dhRealStep, hi, ↓reduceIte] at hy <;>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy)
      · exact Nat.le_add_right _ _
      · have hst1 : ((encDhState F) (if !s.1.started i then s.1.setStarted i else s.1)).length =
            (encDhState F s.1).length := by
          split_ifs <;> fin_cases i <;>
            simp [DhState.setStarted, encDhState_apply, encDhStateFields]
        have hdu1 := length_encDuplexState_submit_le F s.1.desc i (s.1.exps.get i)
          (elemCap p.secParam) (s.1.started i) s.2 (helemB p.secParam s.1.desc hds
            ((s.1.exps.get i : ZMod (F.order s.1.desc)) • F.generator s.1.desc))
        enc_len [dhRealKeyStep]
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy)
    exact Nat.le_add_right _ _

private theorem dhRealCut_net_pres (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (descCap elemCap : ℕ → ℕ) (gen : ℕ → ProbComp F.Desc)
    (p : PPTParam 2) (q : DhNetQ) (s : DhState F × DuplexState)
    (y : DhNetR F × (DhState F × DuplexState))
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      (((dhRealCut F descCap gen p.secParam p.corrupted).handle (.inr q)).run s))) :
    (encProd (encDhState F) encDuplexState y.2).length ≤
      (encProd (encDhState F) encDuplexState s).length +
        (6 * ((dhRawNetPort F descDecoder).query q).length + (4 * elemCap p.secParam + 24)) := by
  rcases y with ⟨r, s'⟩
  dsimp only [dhRealCut, StateT.run, StateT.pure] at hy
  split_ifs at hy with hds
  · rcases q with ⟨⟩ | a <;> simp only [dhRealStep] at hy <;>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy)
    · exact Nat.le_add_right _ _
    · have hro := length_encDuplexState_routed_le
        (B := ((dhRawNetPort F descDecoder).query (.inr a)).length) p.corrupted a s.2
        fun i m hm => by
          rw [hm]
          enc_len [dhRawNetPort_query, duplexNetPort, duplexPartyPort_query, WordPort.sum,
            WordPort.party, authInputPort_query, length_encAuthInput_send]
      enc_len
  · rcases q with ⟨⟩ | (_ | _) <;>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy) <;>
      exact Nat.le_add_right _ _

private theorem dhRealCut_isPPT (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {descCap elemCap : ℕ → ℕ}
    (hdesc : ComputableInPolyTime descCap encUnary encUnary)
    (helem : ComputableInPolyTime elemCap encUnary encUnary)
    (helemB : ∀ κ d, (F.encDesc d).length ≤ descCap κ →
      ∀ x : F.Carrier d, (F.encode d x).length ≤ elemCap κ) :
    (dhRealCut F descCap gen).IsPPT (keGroupPartyPort F descDecoder)
      (dhRawNetPort F descDecoder) := by
  let party := keGroupPartyPort F descDecoder
  let αCtx := (PPTParam 2 × (DhState F × DuplexState)) × (Fin 2 × KeGroupInput)
  let encCtx : αCtx ↪ List Bool :=
    encProd (encProd (encPPTParam 2) (encProd (encDhState F) encDuplexState)) party.query
  have _ := computable_authSlot_read
  have _ := computable_duplexRouted
  obtain ⟨_, _⟩ := dhAuthKeyStep_pt F (encα := encCtx) (fd := fun x : αCtx => x.1.2.1.desc)
    (fi := fun x : αCtx => x.2.1) (fe := fun x : αCtx => x.1.2.1.exps.get x.2.1)
    (fb := fun x : αCtx => x.1.2.1.started x.2.1) (fax := fun x : αCtx => x.1.2.2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  refine dhCut_isPPT ((dhStateDecoder descDecoder).pair duplexStateDecoder)
    (encSub1 := duplexPartyPort.query) (encSub2 := duplexBackdoorPort.query)
    (keGroupInputPort F descDecoder) (DFunLike.ext _ _ fun r => by cases r <;> rfl)
    (DFunLike.ext _ _ fun q => by rcases q with ⟨⟩ | (_ | _) <;> rfl)
    (DFunLike.ext _ _ fun r => by cases r <;> rfl)
    (dhRealCut_init_isPPT F descDecoder descCap gen hgen) 6 (fun p => 4 * elemCap p.secParam + 24)
    (by realize_ppt) (dhRealCut_party_pres F descDecoder descCap elemCap gen helemB)
    (dhRealCut_net_pres F descDecoder descCap elemCap gen) (fun k => decide (k = .params))
    (by realize_ppt) (fun p s => decide ((F.encDesc s.1.desc).length ≤ descCap p.secParam))
    (by realize_ppt) (fun s => s.1.desc) (by fun_prop)
    (fun ⟨⟨p, s⟩, ⟨i, k⟩⟩ hx => by
      cases k <;> simp at hx
      by_cases h : (F.encDesc s.1.desc).length ≤ descCap p.secParam <;>
        by_cases hi : i ∈ p.corrupted <;> simp [dhRealStep, StateT.run, h, hi])
    (fun x => if decide ((F.encDesc x.1.2.1.desc).length ≤ descCap x.1.1.secParam) then
      if x.2.1 ∈ x.1.1.corrupted then pure (none, x.1.2)
      else pure (dhRealKeyStep F x.2.1 x.1.2.1 x.1.2.2) else pure (none, x.1.2))
    (fun ⟨⟨p, s⟩, ⟨i, k⟩⟩ hx => by
      cases k <;> simp at hx
      by_cases h : (F.encDesc s.1.desc).length ≤ descCap p.secParam <;>
        by_cases hi : i ∈ p.corrupted <;> simp [dhRealStep, StateT.run, h, hi])
    (by
      simp only [dhRealKeyStep, ProbOracleComp.lowerWith_ite, ProbOracleComp.lowerWith_pure]
      realize_ppt)
    (fun p s a =>
      let st := DuplexState.routed (fun _ _ => true) p.corrupted a s.2
      (st.1, (s.1, st.2))) (by realize_ppt)
    (fun x => by
      dsimp only [dhRealCut, dhRealStep, StateT.run, StateT.pure]
      rcases x.2 with ⟨⟩ | (_ | _) <;> simp)

private theorem eval_exec_dhReal_eq_cut (F : DecodablePrimeOrderGroupFamily)
    (descCap : ℕ → ℕ) (gen : ℕ → ProbComp F.Desc)
    (hgenB : ∀ κ d, d ∈ (gen κ).eval.support → (F.encDesc d).length ≤ descCap κ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (dhReal F gen) A C Z κ z).eval = (exec (dhRealCut F descCap gen) A C Z κ z).eval := by
  refine (eval_exec_eq_of_proj (π₁ := dhRealCut F descCap gen) (π₂ := dhReal F gen)
    A C Z κ z (fun s => (F.encDesc s.1.desc).length ≤ descCap κ) id (PMF.map_id _)
    (fun s hs => ?_) (fun q s hds => ?_) (fun q s hds y hy => ?_)).symm
  · simp only [corruptRouter, dhRealCut, dhReal, compose, hybridWrap, dhProtocol, fauthDuplex,
      IdealFunctionality.toProtocol, Machine.comp, StateT.run, ProbComp.eval_bind,
      ProbComp.eval_pure, bind_assoc, pure_bind] at hs
    supp_cases hs with ⟨d, hd, _, -, _, -, rfl⟩
    exact hgenB κ d hd
  · dsimp only [dhRealCut, StateT.run]
    simp only [hds, ↓reduceIte]
    refine closeEval_pure_map_eq id ?_
    rcases q with ⟨i, x⟩ | (⟨⟨⟩⟩ | a)
    · by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte]
        exact closeEval_handle_inl_of_router_mem C (dhReal F gen κ C) hi x s s
          (dhRealMachine_handle_inr_inl F gen κ C i x s.1 s.2)
      · rw [← corruptRouter_handle_inl_of_notMem C (dhReal F gen κ C) hi]
        cases x
        · simp only [hi, ↓reduceIte]
          exact closeEval_eq_pure (dhRealMachine_handle_params F gen κ C hi s.1 s.2)
        · simp only [hi, ↓reduceIte]
          exact closeEval_eq_pure (dhRealMachine_handle_key F gen κ C hi s.1 s.2)
    · exact closeEval_handle_inr_of_router C (dhReal F gen κ C) (.inl ()) s s
        (closeEval_eq_pure (dhRealMachine_handle_net_params F gen κ C s.1 s.2))
    · exact closeEval_handle_inr_of_router C (dhReal F gen κ C) (.inr a) s _
        (closeEval_eq_pure (dhRealMachine_handle_net_duplex F gen κ C a s.1 s.2))
  · dsimp only [dhRealCut, StateT.run, StateT.pure] at hy
    simp only [hds, ↓reduceIte, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hy
    subst hy
    rcases q with ⟨i, x⟩ | (⟨⟨⟩⟩ | a)
    · by_cases hi : i ∈ C
      · simpa [dhRealStep, hi] using hds
      · cases x
        · simpa [dhRealStep, hi] using hds
        · dsimp only [dhRealStep, hi, ↓reduceIte, dhRealKeyStep, DhState.setStarted]
          split_ifs <;> exact hds
    · exact hds
    · exact hds

/-- Under `hgen`, `A.IsPPT`, `AdversaryRequestCostBounded A`, `Z.IsPPT`, and
`HasPolyRequestCost Z`, one uniform closed strict-PPT machine realizes the output law of
untruncated `exec (dhReal F gen) A C Z` for every `C : Finset (Fin 2)` (no
`SteadyAdversaryAdmissible` or `DhAdversaryAdmissible` required, `#10521`, `#5293`). -/
theorem isPPT_real_exec_dh_execCut (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR}
    (hA : A.IsPPT (dhRealNetPort F descDecoder) control)
    (hAcost : AdversaryRequestCostBounded (dhRealNetPort F descDecoder) control A)
    (C : Finset (Fin 2))
    {Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR}
    (hZ : Z.IsPPT (keGroupPartyPort F descDecoder) control)
    (hcost : HasPolyRequestCost (keGroupPartyPort F descDecoder) control Z) :
    IsPPT encBool (fun κ z => exec (dhReal F gen) A C Z κ z) := by
  obtain ⟨descCap, elemCap, _, hdesc, helem, _, hgenB, helemB, _⟩ :=
    exists_genBounds_of_isPPTOn F hgen
  exact isPPT_exec_of_cutProtocol (WordPort.computable_partyIndex (keGroupInputPort F descDecoder))
    (dhRealCut_isPPT F descDecoder gen hgen hdesc helem helemB) hA hAcost C hZ hcost
    (eval_exec_dhReal_eq_cut F descCap gen hgenB A C Z)

/-- For every nonempty corruption set `C.Nonempty`, the output law of untruncated ideal execution
`exec (fkeGroup F gen).toProtocol (compSim (dhSim F) A) C Z` is realized by one uniform closed
strict-PPT machine under `AdversaryRequestCostBounded` (`#10521`, `#5293`). -/
theorem isPPT_ideal_exec_dh_corrupt_execCut (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR}
    (hA : A.IsPPT (dhRealNetPort F descDecoder) control)
    (hAcost : AdversaryRequestCostBounded (dhRealNetPort F descDecoder) control A)
    {C : Finset (Fin 2)} (hC : C.Nonempty)
    {Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR}
    (hZ : Z.IsPPT (keGroupPartyPort F descDecoder) control)
    (hcost : HasPolyRequestCost (keGroupPartyPort F descDecoder) control Z) :
    IsPPT encBool (fun κ z =>
      exec (fkeGroup F gen).toProtocol (compSim (dhSim F) A) C Z κ z) :=
  (isPPT_real_exec_dh_execCut F descDecoder gen hgen control hA hAcost C hZ hcost).congr
    fun κ z => eval_exec_dh_eq_of_nonempty F gen A hC Z κ z

end SingleSessionClosedExecPPT

/-! ### Multi-session closed strict-PPT execution laws (`IsPPT encBool`) -/

section MultiSessionClosedExecPPT

private enc_structure encDhSessionState : DhSessionState where
  exps : (encSilentOption encDhExps), started0 : encBool, started1 : encBool

attribute [local fun_prop] encDhSessionState_exps_polyTime encDhSessionState_started0_polyTime
  encDhSessionState_started1_polyTime encDhSessionState_mk_polyTime

private def dhSessionStateDecoder : Decoder encDhSessionState :=
  ((Decoder.option ((Decoder.pair Decoder.nat Decoder.nat).map
      (fun p => { exp0 := p.1, exp1 := p.2 }) (fun e => (e.exp0, e.exp1))
      (fun _ => rfl) (fun _ => rfl))).pair (Decoder.bool.pair Decoder.bool)).map
    (fun (exps, started0, started1) => { exps, started0, started1 })
    (fun s => (s.exps, s.started0, s.started1))
    (fun _ => rfl) (fun _ => rfl)

private enc_structure encDhMultiState (F : DecodablePrimeOrderGroupFamily)
    (SID : Type) (encSID : SID ↪ List Bool) : DhMultiState F SID where
  secParam : encNat, desc : F.encDesc, sessions : (encAssocList encSID encDhSessionState)

attribute [local fun_prop] encDhMultiState_secParam_polyTime encDhMultiState_desc_polyTime
  encDhMultiState_sessions_polyTime encDhMultiState_mk_polyTime
  computable_assocGet computable_assocSet

private def dhMultiStateDecoder {F : DecodablePrimeOrderGroupFamily}
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) : Decoder (encDhMultiState F SID encSID) :=
  (Decoder.nat.pair (descDecoder.pair (Decoder.list (sidDecoder.pair dhSessionStateDecoder)))).map
    (fun (secParam, desc, sessions) => { secParam, desc, sessions })
    (fun s => (s.secParam, s.desc, s.sessions))
    (fun _ => rfl) (fun _ => rfl)

private def dhMultiDuplexAssocOut (κ : ℕ) (C : Finset (Fin 2)) {SID : Type} [DecidableEq SID]
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (authTbl : List (SID × DuplexState)) :
    RoutedNetR (List Bool) (Option (List Bool)) × List (SID × DuplexState) :=
  let sid := routedNetSID a
  let step := DuplexState.routed (fun _ _ => true) C (routedNetToSingle a)
    ((assocGet authTbl sid).getD { secParam := κ })
  match a with
  | .inl (i, _) =>
    if i ∈ C then (step.1, assocSet authTbl sid step.2) else (.inl none, authTbl)
  | .inr _ => (step.1, assocSet authTbl sid step.2)

private noncomputable def dhMultiRealAssocCutInit (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (SID : Type) (κ : ℕ) (_ : Finset (Fin 2)) :
    ProbComp (DhMultiState F SID × List (SID × DuplexState)) := do
  let d ← gen κ
  pure ({ secParam := κ, desc := d, sessions := [] }, [])

private noncomputable def dhMultiAssocKeyStep (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] (κ : ℕ) (i : Fin 2) (sid : SID) (e : DhExps)
    (s : DhMultiState F SID × List (SID × DuplexState)) :
    Option (F.Desc ⊕ List Bool) × (DhMultiState F SID × List (SID × DuplexState)) :=
  let sess := (assocGet s.1.sessions sid).getD {}
  let st := (assocGet s.2 sid).getD { secParam := κ }
  let step := dhMultiRealKeyStep F s.1.desc i e sess st
  (step.1, ({ s.1 with sessions := assocSet s.1.sessions sid step.2.1 }, assocSet s.2 sid step.2.2))

private noncomputable def dhMultiRealAssocCutHandle (F : DecodablePrimeOrderGroupFamily)
    (descCap : ℕ → ℕ) (SID : Type) [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × SubSessionInput SID KeGroupInput) ⊕ DhMultiNetQ SID) :
    StateT (DhMultiState F SID × List (SID × DuplexState)) (ProbOracleComp OracleSpec.empty)
      (protocolSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiNetQ SID) (DhNetR F) q) := fun s =>
  if s.1.secParam == κ && (F.encDesc s.1.desc).length ≤ descCap κ then
    match q with
    | .inl (i, req) =>
      if i ∈ C then pure (none, s)
      else match req.input with
        | .params => pure (some (.inl s.1.desc), s)
        | .key => do
          let sess := (assocGet s.1.sessions req.ssid).getD {}
          let e ← ProbOracleComp.sample (dhResolveExps F κ s.1.desc sess.exps)
          pure (dhMultiAssocKeyStep F κ i req.ssid e s)
    | .inr (.inl ()) => pure (.inl (some s.1.desc), s)
    | .inr (.inr a) =>
      let stepOut := dhMultiDuplexAssocOut κ C a s.2
      pure (.inr stepOut.1, (s.1, stepOut.2))
  else
    pure (match q with
      | .inl _ => (none, s)
      | .inr (.inl ()) => (.inl none, s)
      | .inr (.inr (.inl _)) => (.inr (.inl none), s)
      | .inr (.inr (.inr _)) => (.inr (.inr none), s))

@[reducible] private noncomputable def dhMultiRealAssocCut (F : DecodablePrimeOrderGroupFamily)
    (descCap : ℕ → ℕ) (gen : ℕ → ProbComp F.Desc) (SID : Type) [DecidableEq SID] :
    Protocol 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) := fun κ C =>
  { State := DhMultiState F SID × List (SID × DuplexState)
    init := dhMultiRealAssocCutInit F gen SID κ C
    handle := dhMultiRealAssocCutHandle F descCap SID κ C }

private theorem length_encDuplexState_default (κ : ℕ) :
    (encDuplexState { secParam := κ }).length ≤ 2 * κ + 12 := by
  have := length_encNat_le_self κ
  enc_len [encDuplexState_apply, encDuplexStateFields, encAuthSlot_apply, encAuthSlotFields]

private theorem dhMultiRealAssocCut_party_pres (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (descCap elemCap ordCap : ℕ → ℕ) (p : PPTParam 2)
    (helemB : ∀ κ d, (F.encDesc d).length ≤ descCap κ →
      ∀ x : F.Carrier d, (F.encode d x).length ≤ elemCap κ)
    (hordB : ∀ κ d, (F.encDesc d).length ≤ descCap κ → (encNat (F.order d)).length ≤ ordCap κ)
    (q : Fin 2 × SubSessionInput SID KeGroupInput)
    (s : DhMultiState F SID × List (SID × DuplexState))
    (y : Option (F.Desc ⊕ List Bool) × (DhMultiState F SID × List (SID × DuplexState)))
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      ((dhMultiRealAssocCutHandle F descCap SID p.secParam p.corrupted (.inl q)).run s))) :
    (encProd (encDhMultiState F SID encSID) (encList (encProd encSID encDuplexState)) y.2).length ≤
      (encProd (encDhMultiState F SID encSID) (encList (encProd encSID encDuplexState)) s).length +
        (32 * ((keGroupMultiPartyPort F descDecoder sidDecoder).query q).length +
          (24 * ordCap p.secParam + 16 * elemCap p.secParam + 16 * p.secParam + 168)) := by
  rcases q with ⟨i, inp⟩
  rcases y with ⟨r, s'⟩
  dsimp only [dhMultiRealAssocCutHandle, StateT.run, StateT.pure] at hy
  by_cases hguard : (s.1.secParam == p.secParam &&
      (F.encDesc s.1.desc).length ≤ descCap p.secParam) = true <;>
    simp only [hguard, ↓reduceIte] at hy
  · by_cases hi : i ∈ p.corrupted <;> simp only [hi, ↓reduceIte] at hy
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy)
      exact Nat.le_add_right _ _
    · cases hinp : inp.input <;> simp only [hinp] at hy
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy)
        exact Nat.le_add_right _ _
      · simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] at hy
        supp_cases hy with ⟨e, he, heq⟩
        obtain ⟨_, rfl⟩ := Prod.mk.inj heq
        have hds' := of_decide_eq_true (Bool.and_eq_true_iff.mp hguard).2
        have hlt := mem_support_dhResolveExps
          (ProbOracleComp.support_sample _ ▸ ProbOracleComp.support_lowerWith_subset _ _ _ he)
        have hord0 := (length_encNat_mono hlt.1.le).trans (hordB _ _ hds')
        have hord1 := (length_encNat_mono hlt.2.le).trans (hordB _ _ hds')
        let sess0 := (assocGet s.1.sessions inp.ssid).getD {}
        let st0 := (assocGet s.2 inp.ssid).getD { secParam := p.secParam }
        let step := dhMultiRealKeyStep F s.1.desc i e sess0 st0
        have hsessLen (v : DhSessionState) : (encDhSessionState step.2.1).length ≤
            (encDhSessionState v).length + (6 * ordCap p.secParam + 8) := by
          dsimp only [step, dhMultiRealKeyStep, DhSessionState.started, DhSessionState.setStarted]
          fin_cases i <;> dsimp only <;> split_ifs <;> rcases hve : v.exps with _ | _ <;>
            enc_len [encDhSessionState_apply, encDhSessionStateFields, encSilentOption_some,
              encSilentOption_none, encDhExps_apply, encDhExpsFields, encBool_apply]
        have htbl1 := length_encList_assocSet_le encSID encDhSessionState s.1.sessions inp.ssid
          {} step.2.1 (6 * ordCap p.secParam + 8) (fun _ => hsessLen _) (fun v _ => hsessLen v)
        have hstLen := length_encDuplexState_submit_le F s.1.desc i (e.get i) (elemCap p.secParam)
          (sess0.started i) st0 (helemB _ _ hds' _)
        have htbl2 := length_encList_assocSet_le encSID encDuplexState s.2 inp.ssid
          { secParam := p.secParam } step.2.2 (4 * elemCap p.secParam + 8)
          (fun hg => by simpa [step, st0, dhMultiRealKeyStep, hg] using hstLen)
          (fun _ hg => by simpa [step, st0, dhMultiRealKeyStep, hg] using hstLen)
        have hk0 : (encDhSessionState ({} : DhSessionState)).length ≤ 8 := by
          enc_len [encDhSessionState_apply, encDhSessionStateFields, encSilentOption_none,
            encBool_apply]
        have hsid : (encSID inp.ssid).length ≤
            ((keGroupMultiPartyPort F descDecoder sidDecoder).query (i, inp)).length := by
          enc_len [keGroupMultiPartyPort, WordPort.party, keGroupMultiInputPort,
            subSessionInputPort, encSubSessionInput_apply, encSubSessionInputFields]
        have hve2 := length_encDuplexState_default p.secParam
        dsimp only [dhMultiAssocKeyStep, step, sess0, st0, encAssocList] at htbl1 htbl2 ⊢
        enc_len [encDhMultiState_apply, encDhMultiStateFields, encAssocList]
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy)
    exact Nat.le_add_right _ _

private theorem dhMultiRealAssocCut_net_pres (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (descCap elemCap ordCap : ℕ → ℕ) (p : PPTParam 2)
    (q : DhMultiNetQ SID) (s : DhMultiState F SID × List (SID × DuplexState))
    (y : DhNetR F × (DhMultiState F SID × List (SID × DuplexState)))
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      ((dhMultiRealAssocCutHandle F descCap SID p.secParam p.corrupted (.inr q)).run s))) :
    (encProd (encDhMultiState F SID encSID) (encList (encProd encSID encDuplexState)) y.2).length ≤
      (encProd (encDhMultiState F SID encSID) (encList (encProd encSID encDuplexState)) s).length +
        (32 * ((dhMultiRawNetPort F descDecoder sidDecoder).query q).length +
          (24 * ordCap p.secParam + 16 * elemCap p.secParam + 16 * p.secParam + 168)) := by
  rcases y with ⟨r, s'⟩
  dsimp only [dhMultiRealAssocCutHandle, StateT.run, StateT.pure] at hy
  by_cases hguard : (s.1.secParam == p.secParam &&
      (F.encDesc s.1.desc).length ≤ descCap p.secParam) = true <;>
    simp only [hguard, ↓reduceIte] at hy
  · rcases q with ⟨⟩ | a <;>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy)
    · exact Nat.le_add_right _ _
    · let cap := ((dhMultiRawNetPort F descDecoder sidDecoder).query (.inr a)).length
      have hle := length_routed_send_and_sid_le F descDecoder sidDecoder a
      have hw : ((dhMultiRealNetPort F descDecoder sidDecoder).query (.inr (.inr a))).length ≤
          cap + 1 := by
        enc_len [cap, dhMultiRealNetPort, WordPort.sum]
      let st0 := (assocGet s.2 (routedNetSID a)).getD { secParam := p.secParam }
      have hstLen := length_encDuplexState_routed_le p.corrupted (routedNetToSingle a) st0
        fun _ _ h => (h ▸ hle.2).trans hw
      have htbl2 := length_encList_assocSet_le encSID encDuplexState s.2 (routedNetSID a)
        { secParam := p.secParam } (DuplexState.routed (fun _ _ => true) p.corrupted
          (routedNetToSingle a) st0).2 (6 * (cap + 1) + 6)
        (fun hg => by simpa [st0, hg] using hstLen) (fun _ hg => by simpa [st0, hg] using hstLen)
      have hsid : (encSID (routedNetSID a)).length ≤ cap + 1 := hle.1.trans hw
      have hve2 := length_encDuplexState_default p.secParam
      dsimp only [st0, dhMultiDuplexAssocOut, encAssocList] at htbl2 ⊢
      rcases a with ⟨i, _⟩ | _
      · by_cases hi : i ∈ p.corrupted <;> simp only [hi, ↓reduceIte] <;>
          enc_len [encDhMultiState_apply, encDhMultiStateFields, encAssocList]
      · enc_len [encDhMultiState_apply, encDhMultiStateFields, encAssocList]
  · rcases q with ⟨⟩ | (_ | _) <;>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hy) <;>
      exact Nat.le_add_right _ _

@[local fun_prop] private theorem dhSessionState_started_pt
    {α : Type} {encα : α ↪ List Bool} {f : α → DhSessionState} {g : α → Fin 2}
    (hf : ComputableInPolyTime f encα encDhSessionState)
    (hg : ComputableInPolyTime g encα (encFinEnum (Fin 2))) :
    ComputableInPolyTime (fun x => (f x).started (g x)) encα encBool := by
  dsimp only [DhSessionState.started]
  realize_ppt

@[local fun_prop] private theorem dhSessionState_setStarted_pt
    {α : Type} {encα : α ↪ List Bool} {f : α → DhSessionState} {g : α → Fin 2}
    (hf : ComputableInPolyTime f encα encDhSessionState)
    (hg : ComputableInPolyTime g encα (encFinEnum (Fin 2))) :
    ComputableInPolyTime (fun x => (f x).setStarted (g x)) encα encDhSessionState := by
  dsimp only [DhSessionState.setStarted]
  realize_ppt

private theorem dhMultiRealAssocCut_init_isPPT (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (descCap : ℕ → ℕ) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) :
    IsPPTOn (encPPTParam 2) encBits (fun p =>
      (WordCodec.ofDecoder ((dhMultiStateDecoder descDecoder sidDecoder).pair
        (Decoder.list (sidDecoder.pair duplexStateDecoder)))).enc <$>
        (dhMultiRealAssocCut F descCap gen SID p.secParam p.corrupted).init) := by
  have _ := hgen
  refine (by realize_ppt : IsPPTOn (encPPTParam 2) encBits (fun p : PPTParam 2 => do
      let d ← gen p.secParam
      return encProd (encDhMultiState F SID encSID) (encAssocList encSID encDuplexState)
        ({ secParam := p.secParam, desc := d, sessions := [] }, []))).congr fun p => by
    dsimp only [dhMultiRealAssocCut, dhMultiRealAssocCutInit, WordCodec.ofDecoder]
    simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
      Function.comp_apply, PMF.bind_bind, PMF.pure_bind]

private theorem dhMultiRealAssocCut_isPPT (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {descCap elemCap ordCap : ℕ → ℕ}
    (hdesc : ComputableInPolyTime descCap encUnary encUnary)
    (helem : ComputableInPolyTime elemCap encUnary encUnary)
    (hord : ComputableInPolyTime ordCap encUnary encUnary)
    (helemB : ∀ κ d, (F.encDesc d).length ≤ descCap κ →
      ∀ x : F.Carrier d, (F.encode d x).length ≤ elemCap κ)
    (hordB : ∀ κ d, (F.encDesc d).length ≤ descCap κ → (encNat (F.order d)).length ≤ ordCap κ) :
    (dhMultiRealAssocCut F descCap gen SID).IsPPT
      (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRawNetPort F descDecoder sidDecoder) := by
  have _ := isPPTOn_dhResolveExps F
  have _ := computable_authSlot_read
  have _ := computable_duplexRouted
  have _ := computable_routedNetSID sidDecoder
  have _ := computable_routedNetToSingle sidDecoder
  obtain ⟨_, _⟩ := dhAuthKeyStep_pt F
    (encα := encProd (encProd (encProd (encPPTParam 2) (encProd (encDhMultiState F SID encSID)
      (encAssocList encSID encDuplexState))) (keGroupMultiPartyPort F descDecoder sidDecoder).query)
      encDhExps)
    (fd := fun x : ((PPTParam 2 × (DhMultiState F SID × List (SID × DuplexState))) ×
      (Fin 2 × SubSessionInput SID KeGroupInput)) × DhExps => x.1.1.2.1.desc)
    (fi := fun x => x.1.2.1) (fe := fun x => x.2.get x.1.2.1)
    (fb := fun x => ((assocGet x.1.1.2.1.sessions x.1.2.2.ssid).getD {}).started x.1.2.1)
    (fax := fun x => (assocGet x.1.1.2.2 x.1.2.2.ssid).getD { secParam := x.1.1.1.secParam })
    (by fun_prop) (by fun_prop) (by fun_prop) (by realize_ppt) (by realize_ppt)
  refine dhCut_isPPT ((dhMultiStateDecoder descDecoder sidDecoder).pair
      (Decoder.list (sidDecoder.pair duplexStateDecoder)))
    (keGroupMultiInputPort F descDecoder sidDecoder) (DFunLike.ext _ _ fun r => by cases r <;> rfl)
    (DFunLike.ext _ _ fun q => by rcases q with ⟨⟩ | (_ | _) <;> rfl)
    (DFunLike.ext _ _ fun r => by
      rcases r with _ | (_ | _) <;> simp [dhMultiRawNetPort_reply, WordPort.sum,
        duplexMultiPartyPort_reply, duplexPartyPort_reply, duplexBackdoorPort_reply])
    (dhMultiRealAssocCut_init_isPPT F descDecoder sidDecoder descCap gen hgen) 32
    (fun p => 24 * ordCap p.secParam + 16 * elemCap p.secParam + 16 * p.secParam + 168)
    (by realize_ppt)
    (dhMultiRealAssocCut_party_pres F descDecoder sidDecoder descCap elemCap ordCap · helemB hordB)
    (dhMultiRealAssocCut_net_pres F descDecoder sidDecoder descCap elemCap ordCap)
    (fun inp => decide (inp.input = .params)) (by realize_ppt)
    (fun p s => s.1.secParam == p.secParam &&
      decide ((F.encDesc s.1.desc).length ≤ descCap p.secParam))
    (by realize_ppt) (fun s => s.1.desc) (by fun_prop)
    (fun ⟨⟨_, _⟩, ⟨_, ⟨_, k⟩⟩⟩ hx => match k, hx with | .params, _ => rfl)
    (fun x => if x.1.2.1.secParam == x.1.1.secParam &&
        decide ((F.encDesc x.1.2.1.desc).length ≤ descCap x.1.1.secParam) then
      if x.2.1 ∈ x.1.1.corrupted then pure (none, x.1.2)
      else do
        let e ← ProbOracleComp.sample (dhResolveExps F x.1.1.secParam x.1.2.1.desc
          ((assocGet x.1.2.1.sessions x.2.2.ssid).getD {}).exps)
        pure (dhMultiAssocKeyStep F x.1.1.secParam x.2.1 x.2.2.ssid e x.1.2)
      else pure (none, x.1.2))
    (fun ⟨⟨_, _⟩, ⟨_, ⟨_, k⟩⟩⟩ hx => match k, hx with | .key, _ => rfl)
    (by
      simp only [dhMultiAssocKeyStep, dhMultiRealKeyStep, ProbOracleComp.lowerWith_ite,
        ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample,
        ProbOracleComp.lowerWith_pure]
      realize_ppt)
    (fun p s a => ((dhMultiDuplexAssocOut p.secParam p.corrupted a s.2).1,
      (s.1, (dhMultiDuplexAssocOut p.secParam p.corrupted a s.2).2)))
    (by
      dsimp only [dhMultiDuplexAssocOut]
      realize_ppt)
    (fun x => by
      dsimp only [dhMultiRealAssocCutHandle, StateT.run, StateT.pure]
      rcases x.2 with ⟨⟩ | (_ | _) <;> simp)

private theorem eval_exec_dhMultiReal_eq_assocCut (F : DecodablePrimeOrderGroupFamily)
    (descCap : ℕ → ℕ) (gen : ℕ → ProbComp F.Desc) (SID : Type) [DecidableEq SID]
    (hgenB : ∀ κ d, d ∈ (gen κ).eval.support → (F.encDesc d).length ≤ descCap κ)
    {AdvQ AdvR : Type} (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (dhMultiReal F gen SID) A C Z κ z).eval =
      (exec (dhMultiRealAssocCut F descCap gen SID) A C Z κ z).eval := by
  let proj : DhMultiState F SID × List (SID × DuplexState) → (dhMultiReal F gen SID κ C).State :=
    fun t => (t.1, assocGet t.2)
  refine (eval_exec_eq_of_proj (π₁ := dhMultiRealAssocCut F descCap gen SID)
    (π₂ := dhMultiReal F gen SID) A C Z κ z (fun s => s.1.secParam = κ ∧
      (F.encDesc s.1.desc).length ≤ descCap κ) proj ?_
    (fun s hs => ?_) (fun q s ⟨hsp, hds⟩ => ?_) (fun q s ⟨hsp, hds⟩ y hy => ?_)).symm
  · simp only [corruptRouter, dhMultiRealAssocCut, dhMultiRealAssocCutInit, dhMultiReal, compose,
      dhMultiProtocol, hybridWrap, IdealFunctionality.multiSessionProtocol, Machine.comp,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
      PMF.pure_bind, proj]
    exact congrArg (PMF.bind _) (funext fun _ =>
      congrArg PMF.pure (Prod.ext rfl (funext assocGet_nil)))
  · supp_cases hs [dhMultiRealAssocCut, dhMultiRealAssocCutInit] with ⟨d, hd, rfl⟩
    exact ⟨rfl, hgenB κ d hd⟩
  · let M := dhMultiReal F gen SID κ C
    have hupd (sid0 : SID) (st' : DuplexState) : assocGet (assocSet s.2 sid0 st') =
        Function.update (assocGet s.2) sid0 (some st') := funext fun sid' => by
      by_cases hsid : sid' = sid0 <;> simp [hsid, assocGet_assocSet_self, assocGet_assocSet_ne]
    rcases q with ⟨i, ⟨sid, inp⟩⟩ | (⟨⟨⟩⟩ | a) <;>
      simp only [dhMultiRealAssocCut, dhMultiRealAssocCutHandle, StateT.run,
        Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hsp, decide_eq_true hds⟩, ↓reduceIte]
    · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
      · exact closeEval_pure_map_eq proj (closeEval_handle_inl_of_router_mem C M hi ⟨sid, inp⟩
          (proj s) _ (dhMultiRealMachine_handle_inr_inl F gen κ C i ⟨sid, inp⟩ s.1 (assocGet s.2)))
      · rw [← corruptRouter_handle_inl_of_notMem C M hi]
        cases inp
        · exact closeEval_pure_map_eq proj (closeEval_eq_pure
            (dhMultiRealMachine_handle_inl_params F gen κ C hi sid (proj s)))
        · simp only [Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure,
            PMF.map_bind, PMF.pure_map, proj]
          refine Eq.trans ?_
            (dhMultiRealMachine_handle_inl_key F gen κ C hi sid s.1 (assocGet s.2)).symm
          rw [hsp, ← PMF.bind_pure_comp]
          refine congrArg (PMF.bind _) (funext fun e => ?_)
          dsimp only [dhMultiAssocKeyStep, Function.comp_def]
          rw [← hsp]
          exact congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl (hupd sid _)))
    · exact closeEval_pure_map_eq proj (closeEval_handle_inr_of_router C M (.inl ()) (proj s) _
        (closeEval_eq_pure (dhMultiRealMachine_handle_inr_inr_inl F gen κ C (proj s))))
    · refine closeEval_pure_map_eq proj (closeEval_handle_inr_of_router C M (.inr a) (proj s) _
        ((dhMultiRealMachine_handle_inr_inr_inr F gen κ C a s.1 (assocGet s.2)).trans ?_))
      rcases a with ⟨i, ⟨sid0, x0⟩⟩ | ⟨sid0, b0⟩
      · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte, dhMultiDuplexAssocOut, routedNetSID,
          routedNetToSingle]
        · exact congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl (hupd sid0 _).symm))
        · rfl
      · exact congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl (hupd sid0 _).symm))
  · have hp {α : Type} {x : α} {t} {z : α × DhMultiState F SID × List (SID × DuplexState)}
        (h : z ∈ (Machine.closeEval (pure (x, s.1, t))).support) :
        z.2.1.secParam = κ ∧ (F.encDesc z.2.1.desc).length ≤ descCap κ :=
      ((PMF.mem_support_pure_iff _ _).mp (Machine.closeEval_pure _ ▸ h)) ▸ ⟨hsp, hds⟩
    simp only [dhMultiRealAssocCut, dhMultiRealAssocCutHandle, StateT.run,
      Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hsp, decide_eq_true hds⟩, ↓reduceIte] at hy
    rcases q with ⟨i, ⟨sid, ⟨⟩ | ⟨⟩⟩⟩ | (⟨⟨⟩⟩ | a)
    · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hy <;> exact hp hy
    · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hy
      · exact hp hy
      · supp_cases hy [Machine.closeEval_bind, Machine.closeEval_sample] with ⟨e, -, heq⟩
        exact ((PMF.mem_support_pure_iff _ _).mp (Machine.closeEval_pure _ ▸ heq)) ▸ ⟨hsp, hds⟩
    all_goals exact hp hy

/-- Under `hgen`, `A.IsPPT`, `AdversaryRequestCostBounded A`, `Z.IsPPT`, and
`HasPolyRequestCost Z`, one uniform closed strict-PPT machine realizes the output law of
untruncated `exec (dhMultiReal F gen SID) A C Z` for every `C : Finset (Fin 2)` (no
`SteadyAdversaryAdmissible` or `DhMultiAdversaryAdmissible` required, `#10521`, `#11047`). -/
theorem isPPT_real_exec_dhMulti_execCut (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR}
    (hA : A.IsPPT (dhMultiRealNetPort F descDecoder sidDecoder) control)
    (hAcost : AdversaryRequestCostBounded (dhMultiRealNetPort F descDecoder sidDecoder) control A)
    (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR}
    (hZ : Z.IsPPT (keGroupMultiPartyPort F descDecoder sidDecoder) control)
    (hcost : HasPolyRequestCost (keGroupMultiPartyPort F descDecoder sidDecoder) control Z) :
    IsPPT encBool (fun κ z => exec (dhMultiReal F gen SID) A C Z κ z) := by
  obtain ⟨descCap, elemCap, ordCap, hdesc, helem, hord, hgenB, helemB, hordB⟩ :=
    exists_genBounds_of_isPPTOn F hgen
  exact isPPT_exec_of_cutProtocol
    (WordPort.computable_partyIndex (keGroupMultiInputPort F descDecoder sidDecoder))
    (dhMultiRealAssocCut_isPPT F descDecoder sidDecoder gen hgen hdesc helem hord helemB hordB)
    hA hAcost C hZ hcost (eval_exec_dhMultiReal_eq_assocCut F descCap gen SID hgenB A C Z)

/-- For every nonempty corruption set `C.Nonempty`, the output law of untruncated multi-session
ideal execution `exec (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A) C Z` is
realized by one uniform closed strict-PPT machine under `AdversaryRequestCostBounded` (`#10521`,
`#11047`). -/
theorem isPPT_ideal_exec_dhMulti_corrupt_execCut (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR}
    (hA : A.IsPPT (dhMultiRealNetPort F descDecoder sidDecoder) control)
    (hAcost : AdversaryRequestCostBounded (dhMultiRealNetPort F descDecoder sidDecoder) control A)
    {C : Finset (Fin 2)} (hC : C.Nonempty)
    {Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR}
    (hZ : Z.IsPPT (keGroupMultiPartyPort F descDecoder sidDecoder) control)
    (hcost : HasPolyRequestCost (keGroupMultiPartyPort F descDecoder sidDecoder) control Z) :
    IsPPT encBool (fun κ z =>
      exec (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A) C Z κ z) :=
  (isPPT_real_exec_dhMulti_execCut F descDecoder sidDecoder gen hgen control hA hAcost C hZ
    hcost).congr fun κ z => eval_exec_dhMulti_eq_of_nonempty F gen C hC A Z κ z

end MultiSessionClosedExecPPT

end Cslib.Crypto.Protocols.UC

end
