/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Crypto.Protocols.UC.PPT.HetSingleSlot
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT and Steady-Adversary Closure for `hetMultiHybridSim`

Certifies the parallel heterogeneous multi-session simulator `hetMultiHybridSim` over
`WordPort.hetMultiNet` for every fixed session arity `m : ℕ` (including `m = 0`) and party count
`n : ℕ` (#1212, #5293). Per-session simulator states are packed with `finPiCodec`, outer party and
outer network queries are forwarded with their replies projected through `outerReply`, and each
session-`j` query runs `S j` adapted through a `WordInterface.PortMap` to `HetMultiNetQ.sub j`.

## Main results

* `Cslib.Crypto.Protocols.UC.Adversary.IsPPT.hetMultiHybridSim`: `hetMultiHybridSim` preserves
  `Adversary.IsPPT` for every fixed arity `m : ℕ`.
* `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible.hetMultiHybridSim`: `hetMultiHybridSim`
  preserves `SteadyAdversaryAdmissible` for every fixed arity `m : ℕ`.

## Scope

Original library infrastructure (no cited theorem) in this library's fixed-arity, fixed-party,
static-corruption, pull-based word-port UC model. No equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

section HetMultiHybridSim

private theorem computable_fin_sum_unary {α : Type} {eA : α ↪ List Bool} :
    ∀ {m : ℕ} {f : Fin m → α → ℕ},
      (∀ j, ComputableInPolyTime (f j) eA encUnary) →
      ComputableInPolyTime (fun x => ∑ j : Fin m, f j x) eA encUnary
  | 0, _, _ => by
    simpa only [Finset.univ_eq_empty, Finset.sum_empty] using
      (ComputableInPolyTime.const (encIn := eA) (encOut := encUnary) 0)
  | m + 1, f, hf => by
    have h0 := hf 0
    have htail := computable_fin_sum_unary (f := fun j : Fin m => f j.succ) fun j => hf j.succ
    simpa only [Fin.sum_univ_succ] using
      (show ComputableInPolyTime (fun x => f 0 x + ∑ j : Fin m, f j.succ x) eA encUnary by
        realize_ppt)

private theorem decodeQuery_sum_hetMultiNet_any {m n : ℕ} {In Out NetQ NetR : Type}
    {SubQ SubR : Fin m → Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subNet : (j : Fin m) → WordPort (SubQ j) (SubR j)) (w : List Bool) :
    (party.sum (net.hetMultiNet subNet)).queryDecoder.decode w =
      if w.headD false then
        if w.tail.headD false then
          if hm : 0 < m then
            let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
            let j := (Decoder.finite (Fin m)).decode (undelimit w.tail.tail)
            .inr (.sub j ((subNet j).queryDecoder.decode (dropDelimited w.tail.tail)))
          else .inr (.outer (net.queryDecoder.decode []))
        else .inr (.outer (net.queryDecoder.decode w.tail.tail))
      else .inl (party.queryDecoder.decode w.tail) := by
  dsimp only [WordPort.sum, Decoder.sum, WordPort.hetMultiNet, WordPort.ofEquiv, Decoder.map,
    Decoder.mapEquiv]
  cases w.headD false <;> simp only [Bool.false_eq_true, ↓reduceIte]
  cases w.tail.headD false <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rfl
  · by_cases hm : 0 < m <;> simp only [hm, ↓reduceDIte] <;> rfl

private noncomputable def hetSubReplyWord (m : ℕ) (j : Fin m) (c₀ w : List Bool) : List Bool :=
  let _ : Nonempty (Fin m) := ⟨j⟩
  if w.headD false && w.tail.headD false &&
      ((Decoder.finite (Fin m)).decode (undelimit w.tail.tail) == j) then
    dropDelimited w.tail.tail
  else false :: c₀

private noncomputable def hetSubPortMap {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₂ NR₂ : Fin m → Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (back₂ : (j : Fin m) → WordPort (NQ₂ j) (NR₂ j)) (j : Fin m) :
    WordInterface.PortMap (WordInterface.net ((subParty j).sum (back₂ j)))
      (WordInterface.net (party.sum (net.hetMultiNet fun i => (subParty i).sum (back₂ i)))) where
  queryMap q := .inr (.sub j q)
  replyBack _ := pkgSubReply (hetReplyPkg m SubOut NR₂) j
  channelMap _ := ()
  wordMap _ w := true :: true :: encProd (encFinite (Fin m)) encBits (j, w)
  replyMap _ w := hetSubReplyWord m j ((subParty j).reply none) w
  channelMap_channel _ := rfl
  wordMap_request _ := rfl
  decodeReply_replyMap _ w := by
    cases m with
    | zero => exact j.elim0
    | succ k =>
      let subNet := fun i => (subParty i).sum (back₂ i)
      change ((subParty j).sum (back₂ j)).replyDecoder.decode _ =
        pkgSubReply (hetReplyPkg (k + 1) SubOut NR₂) j
          ((party.sum (net.hetMultiNet subNet)).replyDecoder.decode w)
      rw [decodeReply_sum_hetMultiNet party net subNet w]
      have hnone : ((subParty j).sum (back₂ j)).replyDecoder.decode
          (false :: (subParty j).reply none) = .inl none :=
        ((subParty j).sum (back₂ j)).replyDecoder.decode_enc (.inl none)
      dsimp only [hetSubReplyWord]
      cases w.headD false <;> cases w.tail.headD false <;>
        simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          pkgSubReply, hetReplyPkg, hnone]
      set i := (Decoder.finite (Fin (k + 1))).decode (undelimit w.tail.tail)
      by_cases hij : i = j
      · subst hij
        simp only [beq_self_eq_true, ↓reduceIte, ↓reduceDIte, subNet]
      · simp only [beq_false_of_ne hij, Bool.false_eq_true, ↓reduceIte, hij, ↓reduceDIte, hnone]
  wordMap_poly := by realize_ppt
  replyMap_poly := by
    let _ : Nonempty (Fin m) := ⟨j⟩
    unfold hetSubReplyWord
    realize_ppt

private theorem hetSubPortMap_reply_fit {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₂ NR₂ : Fin m → Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (back₂ : (j : Fin m) → WordPort (NQ₂ j) (NR₂ j)) (j : Fin m)
    (b : ℕ) (c : Unit) (w : List Bool) :
    ((hetSubPortMap party net subParty back₂ j).replyMap c (List.take b w)).length ≤
      b + (((subParty j).reply none).length + 1) := by
  dsimp only [hetSubPortMap, hetSubReplyWord]
  split_ifs
  · have := List.length_take_le b w
    have := Cslib.Encoding.length_dropDelimited_le (List.take b w).tail.tail
    simp only [List.length_tail] at *
    omega
  · simp only [List.length_cons]
    omega

private theorem adapt_hetSubPortMap {m n : ℕ} {In Out NetQ NetR α : Type}
    {SubIn SubOut NQ₂ NR₂ : Fin m → Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (back₂ : (j : Fin m) → WordPort (NQ₂ j) (NR₂ j)) (j : Fin m)
    (prog : ProbOracleComp (netSpec (RoutedNetQ n (SubIn j) (NQ₂ j))
      (RoutedNetR (SubOut j) (NR₂ j))) α) :
    (hetSubPortMap party net subParty back₂ j).adapt prog =
      liftPkgMultiSubNet (hetReplyPkg m SubOut NR₂) j prog := by
  rw [WordInterface.PortMap.adapt, liftPkgMultiSubNet, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret]
  exact congrArg (OracleComp.interpret · prog) (funext fun | .inl _ => rfl | .inr _ => rfl)

private def hetOuterReplyWord (c₀ u : List Bool) : List Bool :=
  if u.headD false && u.tail.headD false then false :: c₀ else u

section Cert

variable {m n : ℕ} {In Out NetQ NetR : Type}
  {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
  (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
  (subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
  (back₁ : (j : Fin m) → WordPort (NQ₁ j) (NR₁ j))
  (back₂ : (j : Fin m) → WordPort (NQ₂ j) (NR₂ j))
  {S : (j : Fin m) → Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
    (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))}

private abbrev hetSimShift (subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (j : Fin m) (p : PPTParam n) : PPTParam n :=
  ⟨p.secParam, p.replyBound + (((subParty j).reply none).length + 1), p.corrupted⟩

private noncomputable def hetSimSubStep
    (certs : (j : Fin m) → PPTCertificate (S j)
      (WordInterface.net ((subParty j).sum (back₂ j)))
      (WordInterface.net ((subParty j).sum (back₁ j))))
    (j : Fin m) (call : WordCodec.Call n Unit) :
    FunctionOracleComp Unit (List Bool × List Bool) :=
  let iK := WordInterface.net (party.sum (net.hetMultiNet fun i => (subParty i).sum (back₂ i)))
  let iSub := WordInterface.net ((subParty j).sum (back₁ j))
  let p := call.param
  let u := dropDelimited call.request.payload.tail.tail
  let swj := (Decoder.finFn m Decoder.bits).decode call.stateWord j
  let c := fun k => (certs k).codec p.secParam p.corrupted
  (fun res : List Bool × List Bool =>
      (true :: true :: encProd (encFinite (Fin m)) encBits (j, res.1),
        finPiUpdateWord c j call.stateWord res.2)) <$>
    ((fun r => (iSub.reply (iSub.decodeQuery () u) r.1, (c j).enc r.2)) <$>
      ProbOracleComp.lowerWith iK p.replyBound
        ((hetSubPortMap party net subParty back₂ j).adapt
          (((S j p.secParam p.corrupted).handle (iSub.decodeQuery () u)).run ((c j).decode swj))))

private theorem isOraclePPTOn_hetSimSubStep
    (certs : (j : Fin m) → PPTCertificate (S j)
      (WordInterface.net ((subParty j).sum (back₂ j)))
      (WordInterface.net ((subParty j).sum (back₁ j))))
    (j : Fin m) :
    IsOraclePPTOn (Operation := Unit) (WordCodec.callEnc (ch := Unit) n) (encProd encBits encBits)
      (hetSimSubStep party net subParty back₁ back₂ certs j) := by
  let eC := WordCodec.callEnc (ch := Unit) n
  have had := CertifiedStep.adapt (chOut := Unit) (certs j)
    (hetSubPortMap party net subParty back₂ j) (hetSimShift subParty j) (by fun_prop)
    (fun _ => rfl) (fun _ => rfl)
    (fun p => hetSubPortMap_reply_fit party net subParty back₂ j p.replyBound)
    () (fun w => dropDelimited w.tail.tail) (by realize_ppt) fun _ _ => le_rfl
  have := (Decoder.finFn m Decoder.bits).computableInPolyTime
  have := WordCodec.call_param_pt (n := n) (ch := Unit)
  have := WordCodec.call_pay_pt (n := n) (ch := Unit)
  have := WordCodec.call_sw_pt (n := n) (ch := Unit)
  have harg : ComputableInPolyTime
      (fun call : WordCodec.Call n Unit =>
        (call.param, ((), call.request.payload),
          (Decoder.finFn m Decoder.bits).decode call.stateWord j))
      eC (encHandlerCall (encPPTParam n) (encFinite Unit) encBits) := by
    realize_ppt
  have hupd := computable_finPiUpdateWord
    (fun k (p : PPTParam n) => (certs k).codec p.secParam p.corrupted)
    (fun k => (certs k).normalize) j
  have hret : ComputableInPolyTime
      (fun z : WordCodec.Call n Unit × (List Bool × List Bool) =>
        (true :: true :: encProd (encFinite (Fin m)) encBits (j, z.2.1),
          finPiUpdateWord (fun k => (certs k).codec z.1.param.secParam z.1.param.corrupted)
            j z.1.stateWord z.2.2))
      (encProd eC (encProd encBits encBits)) (encProd encBits encBits) := by
    have := hupd
    realize_ppt
  exact (had.ppt.preprocess harg).map_with hret

private noncomputable def hetSimOuterStep
    (certs : (j : Fin m) → PPTCertificate (S j)
      (WordInterface.net ((subParty j).sum (back₂ j)))
      (WordInterface.net ((subParty j).sum (back₁ j))))
    (call : WordCodec.Call n Unit) :
    FunctionOracleComp Unit (List Bool × List Bool) :=
  let iK := WordInterface.net (party.sum (net.hetMultiNet fun i => (subParty i).sum (back₂ i)))
  let p := call.param
  let w := call.request.payload
  let c := finPiCodec fun k => (certs k).codec p.secParam p.corrupted
  (fun u => (hetOuterReplyWord (party.reply none) u, c.enc (c.decode call.stateWord))) <$>
    (iK.reply (iK.decodeQuery () w) <$>
      ProbOracleComp.lowerWith iK p.replyBound (ProbOracleComp.query (iK.decodeQuery () w)))

private theorem isOraclePPTOn_hetSimOuterStep
    (certs : (j : Fin m) → PPTCertificate (S j)
      (WordInterface.net ((subParty j).sum (back₂ j)))
      (WordInterface.net ((subParty j).sum (back₁ j)))) :
    IsOraclePPTOn (Operation := Unit) (WordCodec.callEnc (ch := Unit) n) (encProd encBits encBits)
      (hetSimOuterStep party net subParty back₁ back₂ certs) := by
  let iK := WordInterface.net (party.sum (net.hetMultiNet fun i => (subParty i).sum (back₂ i)))
  let eC := WordCodec.callEnc (ch := Unit) n
  have hparam := WordCodec.call_param_pt (n := n) (ch := Unit)
  have hpay := WordCodec.call_pay_pt (n := n) (ch := Unit)
  have hsw := WordCodec.call_sw_pt (n := n) (ch := Unit)
  have hq : IsOraclePPTOn (Operation := Unit) eC encBits fun call =>
      iK.reply (iK.decodeQuery () call.request.payload) <$>
        ProbOracleComp.lowerWith iK call.param.replyBound
          (ProbOracleComp.query (iK.decodeQuery () call.request.payload)) :=
    iK.isOraclePPTOn_lowerWith_decodeQuery (.const ()) hpay (by realize_ppt)
  have hnorm := computable_finPiCodec_normalize
    (fun k (p : PPTParam n) => (certs k).codec p.secParam p.corrupted)
    (fun k => (certs k).normalize)
  have hst : ComputableInPolyTime
      (fun z : WordCodec.Call n Unit × List Bool =>
        (finPiCodec fun k => (certs k).codec z.1.param.secParam z.1.param.corrupted).enc
          ((finPiCodec fun k => (certs k).codec z.1.param.secParam z.1.param.corrupted).decode
            z.1.stateWord))
      (encProd eC encBits) encBits :=
    hnorm.comp ((hparam.prod hsw).comp (.fst _ _))
  exact hq.map_with (by realize_ppt [hetOuterReplyWord])

private theorem wordHandle_pkgHetSim_eq
    (certs : (j : Fin m) → PPTCertificate (S j)
      (WordInterface.net ((subParty j).sum (back₂ j)))
      (WordInterface.net ((subParty j).sum (back₁ j))))
    (p : PPTParam n) (w sw : List Bool) :
    let iK := WordInterface.net (party.sum (net.hetMultiNet fun i => (subParty i).sum (back₂ i)))
    let iE := WordInterface.net (party.sum (net.hetMultiNet fun i => (subParty i).sum (back₁ i)))
    let M := pkgMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (hetReplyPkg m SubOut NR₁) (hetReplyPkg m SubOut NR₂) S
    wordHandle M iK iE (fun κ C => finPiCodec fun k => (certs k).codec κ C) p ((), w) sw =
      if hm : 0 < m then
        if w.headD false && w.tail.headD false then
          let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
          hetSimSubStep party net subParty back₁ back₂ certs
            ((Decoder.finite (Fin m)).decode (undelimit w.tail.tail)) ⟨p, ⟨(), w⟩, sw⟩
        else hetSimOuterStep party net subParty back₁ back₂ certs ⟨p, ⟨(), w⟩, sw⟩
      else hetSimOuterStep party net subParty back₁ back₂ certs ⟨p, ⟨(), w⟩, sw⟩ := by
  intro iK iE M
  let sn₁ := fun i => (subParty i).sum (back₁ i)
  let sn₂ := fun i => (subParty i).sum (back₂ i)
  have houter {qE qK}
      (hE : (party.sum (net.hetMultiNet sn₁)).queryDecoder.decode w = qE)
      (hK : (party.sum (net.hetMultiNet sn₂)).queryDecoder.decode w = qK)
      (hM : ∀ s, ((M p.secParam p.corrupted).handle qE).run s =
        (StateT.lift (outerReply <$> ProbOracleComp.query qK)).run s) :
      wordHandle M iK iE (fun κ C => finPiCodec fun k => (certs k).codec κ C) p ((), w) sw =
        hetSimOuterStep party net subParty back₁ back₂ certs ⟨p, ⟨(), w⟩, sw⟩ := by
    dsimp only [wordHandle, hetSimOuterStep, iE, iK, WordInterface.net]
    rw [hE, hK, hM, StateT.run_lift, bind_pure_comp, Functor.map_map,
      ProbOracleComp.lowerWith_map, Functor.map_map, Functor.map_map]
    exact congrArg (· <$> _) (funext fun r => Prod.ext (by
      rcases r with _ | (_ | ⟨_, _⟩) <;> rfl) rfl)
  have hd₁ := decodeQuery_sum_hetMultiNet_any party net sn₁ w
  have hd₂ := decodeQuery_sum_hetMultiNet_any party net sn₂ w
  by_cases hm : 0 < m
  · rw [dite_eq_left hm]
    cases h1 : w.headD false <;> cases h2 : w.tail.headD false <;>
      simp only [h1, h2, hm, Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.and_self,
        ↓reduceIte, ↓reduceDIte] at hd₁ hd₂ ⊢
    · exact houter hd₁ hd₂ fun _ => rfl
    · exact houter hd₁ hd₂ fun _ => rfl
    · exact houter hd₁ hd₂ fun _ => rfl
    · dsimp only [wordHandle, hetSimSubStep, iE, WordInterface.net]
      rw [hd₁]
      dsimp only [M, pkgMultiHybridSim, pkgMultiHybridSimMachine, StateT.run]
      rw [← adapt_hetSubPortMap party net subParty back₂, WordInterface.PortMap.adapt,
        ProbOracleComp.simulate_map, ProbOracleComp.lowerWith_map, Functor.map_map,
        Functor.map_map]
      exact congrArg (· <$> _) (funext fun r => Prod.ext rfl
        (finPiUpdateWord_eq (fun k => (certs k).codec p.secParam p.corrupted) _ sw r.2).symm)
  · rw [dite_eq_right hm]
    cases h1 : w.headD false <;> cases h2 : w.tail.headD false <;>
      simp only [h1, h2, hm, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at hd₁ hd₂ <;>
      exact houter hd₁ hd₂ fun _ => rfl

private theorem pkgHetSim_handle_ppt
    (certs : (j : Fin m) → PPTCertificate (S j)
      (WordInterface.net ((subParty j).sum (back₂ j)))
      (WordInterface.net ((subParty j).sum (back₁ j)))) :
    let iK := WordInterface.net (party.sum (net.hetMultiNet fun i => (subParty i).sum (back₂ i)))
    let iE := WordInterface.net (party.sum (net.hetMultiNet fun i => (subParty i).sum (back₁ i)))
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle
        (pkgMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
          (hetReplyPkg m SubOut NR₁) (hetReplyPkg m SubOut NR₂) S)
        iK iE (fun κ C => finPiCodec fun k => (certs k).codec κ C) x.1 x.2.1 x.2.2) := by
  have hout := isOraclePPTOn_hetSimOuterStep party net subParty back₁ back₂ certs
  have hcall : IsOraclePPTOn (Operation := Unit) (WordCodec.callEnc (ch := Unit) n)
      (encProd encBits encBits) fun call =>
        if hm : 0 < m then
          if call.request.payload.headD false && call.request.payload.tail.headD false then
            let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
            hetSimSubStep party net subParty back₁ back₂ certs
              ((Decoder.finite (Fin m)).decode (undelimit call.request.payload.tail.tail)) call
          else hetSimOuterStep party net subParty back₁ back₂ certs call
        else hetSimOuterStep party net subParty back₁ back₂ certs call := by
    by_cases hm : 0 < m
    · let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      have hpay := WordCodec.call_pay_pt (n := n) (ch := Unit)
      have hsub := IsOraclePPTOn.finite_cases (Operation := Unit) (tagEncoding := encFinite (Fin m))
        (tag := fun call : WordCodec.Call n Unit =>
          (Decoder.finite (Fin m)).decode (undelimit call.request.payload.tail.tail))
        (branch := fun j call => hetSimSubStep party net subParty back₁ back₂ certs j call)
        (by realize_ppt) fun j => isOraclePPTOn_hetSimSubStep party net subParty back₁ back₂ certs j
      simp only [hm, ↓reduceDIte]
      exact IsOraclePPTOn.cond (by realize_ppt) hsub hout
    · simpa only [hm, ↓reduceDIte] using hout
  refine (hcall.preprocess (WordCodec.callEnc_of_handler n)).congr
    fun ⟨p, ⟨⟨⟩, w⟩, sw⟩ _ _ _ => congrArg (fun prog => ProbOracleComp.runWith _ prog _) ?_
  exact (wordHandle_pkgHetSim_eq party net subParty back₁ back₂ certs p w sw).symm

private theorem pkgHetSim_preserve
    (certs : (j : Fin m) → PPTCertificate (S j)
      (WordInterface.net ((subParty j).sum (back₂ j)))
      (WordInterface.net ((subParty j).sum (back₁ j))))
    (p : PPTParam n) (req : Unit × List Bool)
    (s : (j : Fin m) → (S j p.secParam p.corrupted).State) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle
      (pkgMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (hetReplyPkg m SubOut NR₁) (hetReplyPkg m SubOut NR₂) S)
      (WordInterface.net (party.sum (net.hetMultiNet fun i => (subParty i).sum (back₂ i))))
      (WordInterface.net (party.sum (net.hetMultiNet fun i => (subParty i).sum (back₁ i))))
      (fun κ C => finPiCodec fun k => (certs k).codec κ C) p req
      ((finPiCodec fun k => (certs k).codec p.secParam p.corrupted).enc s))) :
    res.2.length ≤
      ((finPiCodec fun k => (certs k).codec p.secParam p.corrupted).enc s).length +
        2 * ∑ j : Fin m,
          (certs j).growth (hetSimShift subParty j p) (dropDelimited req.2.tail.tail) := by
  rcases req with ⟨⟨⟩, w⟩
  let c := fun k => (certs k).codec p.secParam p.corrupted
  have hout (h : res ∈ OracleComp.support
      (hetSimOuterStep party net subParty back₁ back₂ certs ⟨p, ⟨(), w⟩, (finPiCodec c).enc s⟩)) :
      res.2.length ≤ ((finPiCodec c).enc s).length +
        2 * ∑ j : Fin m,
          (certs j).growth (hetSimShift subParty j p) (dropDelimited w.tail.tail) := by
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
    rw [(finPiCodec c).decode_enc]
    exact Nat.le_add_right _ _
  replace hres := (congrArg (res ∈ OracleComp.support ·)
    (wordHandle_pkgHetSim_eq party net subParty back₁ back₂ certs p w
      ((finPiCodec c).enc s))).mp hres
  by_cases hm : 0 < m
  · rw [dite_eq_left hm] at hres
    split_ifs at hres with h12
    · let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      set j := (Decoder.finite (Fin m)).decode (undelimit w.tail.tail)
      dsimp only [hetSimSubStep] at hres
      obtain ⟨_, hmid, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      obtain ⟨⟨rj, sj'⟩, hmem, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hmid
      have hsub := support_lowerWith_portMap_subset (hetSubPortMap party net subParty back₂ j)
        (hetSubPortMap_reply_fit party net subParty back₂ j p.replyBound) _ hmem
      have hdecj : (c j).decode ((Decoder.finFn m Decoder.bits).decode ((finPiCodec c).enc s) j) =
          s j := congrFun ((finPiCodec c).decode_enc s) j
      rw [hdecj] at hsub
      have hpres := (certs j).preserve (hetSimShift subParty j p) ((), dropDelimited w.tail.tail)
        (s j) (((subParty j).sum (back₁ j)).reply rj, (c j).enc sj') (by
          dsimp only [wordHandle, hetSimShift, WordInterface.net]
          rw [(c j).decode_enc]
          exact OracleComp.mem_supportWith_map_iff.mpr ⟨(rj, sj'), hsub, rfl⟩)
      dsimp only
      rw [finPiUpdateWord_eq c j ((finPiCodec c).enc s) sj', (finPiCodec c).decode_enc]
      exact (length_finPiCodec_update_le c s j sj' hpres).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2
          (Finset.single_le_sum (f := fun k =>
            (certs k).growth (hetSimShift subParty k p) (dropDelimited w.tail.tail))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))) _)
    · exact hout hres
  · rw [dite_eq_right hm] at hres
    exact hout hres

private noncomputable def pkgHetMultiHybridSimCert
    (certs : (j : Fin m) → PPTCertificate (S j)
      (WordInterface.net ((subParty j).sum (back₂ j)))
      (WordInterface.net ((subParty j).sum (back₁ j)))) :
    PPTCertificate
      (pkgMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (hetReplyPkg m SubOut NR₁) (hetReplyPkg m SubOut NR₂) S)
      (WordInterface.net (party.sum (net.hetMultiNet fun i => (subParty i).sum (back₂ i))))
      (WordInterface.net (party.sum (net.hetMultiNet fun i => (subParty i).sum (back₁ i)))) where
  codec κ C := finPiCodec fun j => (certs j).codec κ C
  init := isPPTOn_finPiCodec_init
    (fun j (p : PPTParam n) => (S j p.secParam p.corrupted).init)
    (fun j (p : PPTParam n) => (certs j).codec p.secParam p.corrupted)
    fun j => (certs j).init
  handle := pkgHetSim_handle_ppt party net subParty back₁ back₂ certs
  normalize := computable_finPiCodec_normalize
    (fun j (p : PPTParam n) => (certs j).codec p.secParam p.corrupted)
    fun j => (certs j).normalize
  growth p w := 2 * ∑ j : Fin m,
    (certs j).growth (hetSimShift subParty j p) (dropDelimited w.tail.tail)
  growth_poly := (PolyBounded.const 2).mul (PolyBounded.sum Finset.univ fun j _ =>
    (certs j).growth_poly.comp
      (ComputableInPolyTime.prod
        (f := fun x : PPTParam n × List Bool => hetSimShift subParty j x.1)
        (g := fun x : PPTParam n × List Bool => dropDelimited x.2.tail.tail)
        (by fun_prop) (by realize_ppt)).polyBounded_length)
  preserve := pkgHetSim_preserve party net subParty back₁ back₂ certs

/-- Parallel heterogeneous multi-session simulator lifting `hetMultiHybridSim` preserves
`Adversary.IsPPT` over `WordPort.hetMultiNet` for every fixed session arity `m : ℕ` (including
`m = 0`). -/
theorem Adversary.IsPPT.hetMultiHybridSim
    (hS : ∀ j, (S j).IsPPT ((subParty j).sum (back₂ j)) ((subParty j).sum (back₁ j))) :
    (UC.hetMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S).IsPPT
      (party.sum (net.hetMultiNet fun i => (subParty i).sum (back₂ i)))
      (party.sum (net.hetMultiNet fun i => (subParty i).sum (back₁ i))) := by
  rw [hetMultiHybridSim_eq_pkg]
  exact ⟨pkgHetMultiHybridSimCert party net subParty back₁ back₂ fun j => (hS j).some⟩

private theorem isCostBounded_hetSub {α : Type} (j : Fin m)
    {prog : ProbOracleComp (netSpec (RoutedNetQ n (SubIn j) (NQ₂ j))
      (RoutedNetR (SubOut j) (NR₂ j))) α} {B : ℕ}
    (h : OracleComp.IsCostBounded (WordInterface.net ((subParty j).sum (back₂ j))).requestCost
      prog B) :
    OracleComp.IsCostBounded
      (WordInterface.net (party.sum (net.hetMultiNet fun i =>
        (subParty i).sum (back₂ i)))).requestCost
      (liftPkgMultiSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (hetReplyPkg m SubOut NR₂) j prog)
      (B * (2 * (encFinite (Fin m) j).length + 4)) := by
  let portK := party.sum (net.hetMultiNet fun i => (subParty i).sum (back₂ i))
  let K := 2 * (encFinite (Fin m) j).length + 4
  dsimp only [liftPkgMultiSubNet]
  refine OracleComp.IsCostBounded.interpret (fun
      | .inl _ => .query _
      | .inr _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _))
    (h.mul_of_le (c := K)
      (cost' := Sum.elim (fun _ => 0) fun q => (portK.query (.inr (.sub j q))).length + 1)
      fun q => ?_)
  rcases q with _ | q
  · exact Nat.zero_le _
  · have hlen : (true :: true :: encProd (encFinite (Fin m)) encBits
        (j, ((subParty j).sum (back₂ j)).query q)).length + 1 =
        (((subParty j).sum (back₂ j)).query q).length + K := by
      enc_len [K]
    change (true :: true :: encProd (encFinite (Fin m)) encBits
        (j, ((subParty j).sum (back₂ j)).query q)).length + 1 ≤
      ((((subParty j).sum (back₂ j)).query q).length + 1) * K
    rw [hlen, Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) K

/-- Parallel heterogeneous multi-session simulator lifting `hetMultiHybridSim` preserves
`SteadyAdversaryAdmissible` over `WordPort.hetMultiNet` for every fixed session arity `m : ℕ`
(including `m = 0`). -/
theorem SteadyAdversaryAdmissible.hetMultiHybridSim
    (hS : ∀ j, SteadyAdversaryAdmissible
      ((subParty j).sum (back₂ j)) ((subParty j).sum (back₁ j)) (S j)) :
    SteadyAdversaryAdmissible
      (party.sum (net.hetMultiNet fun i => (subParty i).sum (back₂ i)))
      (party.sum (net.hetMultiNet fun i => (subParty i).sum (back₁ i)))
      (UC.hetMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S) := by
  rw [hetMultiHybridSim_eq_pkg]
  choose certs hsteady using fun j => (hS j).steady
  choose budget hbudget hsends using fun j => (hS j).sends
  let portK := party.sum (net.hetMultiNet fun i => (subParty i).sum (back₂ i))
  let K (j : Fin m) : ℕ := 2 * (encFinite (Fin m) j).length + 4
  let B (p : PPTParam n) (w : List Bool) : ℕ :=
    (∑ j : Fin m, budget j p (dropDelimited w.tail.tail) * K j) +
      ((portK.query (portK.queryDecoder.decode w)).length + 1)
  refine ⟨⟨pkgHetMultiHybridSimCert party net subParty back₁ back₂ certs, fun p b w =>
      Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun j _ =>
        hsteady j (hetSimShift subParty j p) _ _)⟩, B, ?_, fun p w s => ?_⟩
  · have hsum : ComputableInPolyTime
        (fun x : PPTParam n × List Bool =>
          ∑ j : Fin m, budget j x.1 (dropDelimited x.2.tail.tail) * K j)
        (encProd (encPPTParam n) encBits) encUnary :=
      computable_fin_sum_unary fun j => by
        have := hbudget j
        realize_ppt
    have := portK.queryDecoder.computableInPolyTime
    realize_ppt [B]
  · have hfwd (q) (hq : portK.queryDecoder.decode w = q) :
        OracleComp.IsCostBounded (WordInterface.net portK).requestCost
          ((StateT.lift (outerReply (OuterR₁ := (i : Fin m) × RoutedNetR (SubOut i) (NR₁ i)) <$>
            ProbOracleComp.query (spec := PkgNetSpec n In Out NetQ NetR SubIn NQ₂
              ((i : Fin m) × RoutedNetR (SubOut i) (NR₂ i))) q)).run s)
          (B p w) := by
      subst hq
      rw [StateT.run_lift, bind_pure_comp, Functor.map_map]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.IsCostBounded.query (cost := (WordInterface.net portK).requestCost)
          (Sum.inr _)).mono (Nat.le_add_left _ _))
    have hK := decodeQuery_sum_hetMultiNet_any party net
      (fun i => (subParty i).sum (back₂ i)) w
    rw [decodeQuery_sum_hetMultiNet_any]
    cases h1 : w.headD false <;> cases h2 : w.tail.headD false <;>
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hK ⊢
    · exact hfwd _ hK
    · exact hfwd _ hK
    · exact hfwd _ hK
    · by_cases hm : 0 < m
      · rw [dite_eq_left hm]
        let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
        set j := (Decoder.finite (Fin m)).decode (undelimit w.tail.tail)
        refine (isCostBounded_hetSub party net subParty back₂ j ?_).mono ((Finset.single_le_sum
          (f := fun k => budget k p (dropDelimited w.tail.tail) * K k)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (Nat.le_add_right _ _))
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (hsends j p (dropDelimited w.tail.tail) (s j))
      · simp only [hm, ↓reduceDIte] at hK
        rw [dite_eq_right hm]
        exact hfwd _ hK

end Cert

end HetMultiHybridSim

end Cslib.Crypto.Protocols.UC

end
