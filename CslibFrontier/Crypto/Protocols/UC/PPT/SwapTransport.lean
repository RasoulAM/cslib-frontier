/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.PairEmbed
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Crypto.Protocols.UC.PPT.PairEmbedSim
import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Generic Uniform Strict-PPT Party-Swap Transport (`embedPair 1 0`)

Constructs and certifies uniform strict-PPT two-party swap transport across `Protocol.embedPair 1 0`
over any party port `WordPort.party inPort` (`inPort : WordPort In Out`), reusing the pairwise
routing, dummy-simulator, and environment-restriction helpers of `PairEmbed`, the port-map and
certified-step combinators of `PPT.Wrappers`, and the word-remapping helpers of `PPT.StepBounds`
(#1212).

## Model boundary

Every result holds in this library's two-party, static-corruption, pull-based, uniform strict-PPT
word-port UC model (`Computational`, `PPT`, `PPT.Composition`), with zero computational hardness
assumptions (no equivalence with interactive Turing machine UC [Canetti2020] is claimed):

* Dummy-adversary transport reuses `embedDummySim (1 : Fin 2) (0 : Fin 2) (by decide)` and
  `restrictPairEnv (1 : Fin 2) (0 : Fin 2) (by decide)` from `PairEmbed` together with
  `exec_embedPair_dummy` and `exec_embedPair_sim`; `Adversary.IsPPT.embedDummySim` (in
  `PairEmbedSim.lean`) certifies that `embedDummySim 1 0 _` preserves `Adversary.IsPPT`.
* `pairSwapAdv` permutes static corruption sets via `pairCorrupt 1 0 _` and translates outgoing
  routed network calls via `embedRoutedNetQ 1 0 _`, preserving both `Adversary.IsPPT`
  (`pairSwapAdv_isPPT`) and `SteadyAdversaryAdmissible` (`steadyAdversaryAdmissible_pairSwapAdv`,
  scaling the per-activation request-cost budget by `2` via `length_partyQuery_two_le`).
* Execution equivalences hold as exact `0`-error equalities of `exec` programs across
  `embedPair 1 0` without hardness assumptions.
* `embedPair_swap_dummyWitness` returns a `Computational.Witness` over `Profile.all` for
  `dummyAdversary` paired with `embedDummySim 1 0 _ S₀`, starting from any dummy-adversary witness
  with unconstrained testers (`tester := fun _ _ _ => True`) and uncapped `Profile.all` target
  (#10521).
* `embedPair_swap_emulatesOn` lifts `Computational.EmulatesOn` for any pair of `pairSwapAdv`-closed
  adversary predicates with unconstrained testers over any total polynomial-time
  `control : WordPort Q R`, with direct corollary `embedPair_swap_emulatesOn_steady`
  (`SteadyAdversaryAdmissible` targeting uncapped `Profile.all`, #5293, #10521).

## Main definitions

* `Cslib.Crypto.Protocols.UC.pairSwapAdv`: involutive adversary adapter across `embedPair 1 0`.

## Main results

* `Cslib.Crypto.Protocols.UC.steadyAdversaryAdmissible_embedDummySim_swap`:
  `embedDummySim 1 0 _` preserves `SteadyAdversaryAdmissible`.
* `Cslib.Crypto.Protocols.UC.pairSwapAdv_isPPT`: `pairSwapAdv` preserves uniform strict PPT.
* `Cslib.Crypto.Protocols.UC.steadyAdversaryAdmissible_pairSwapAdv`: `pairSwapAdv` preserves
  `SteadyAdversaryAdmissible`.
* `Cslib.Crypto.Protocols.UC.embedPair_swap_dummyWitness`: dummy-adversary `Computational.Witness`
  transport across `embedPair 1 0`.
* `Cslib.Crypto.Protocols.UC.embedPair_swap_emulatesOn`,
  `Cslib.Crypto.Protocols.UC.embedPair_swap_emulatesOn_steady`: profile-closed and
  `SteadyAdversaryAdmissible` `Computational.EmulatesOn` transport across `embedPair 1 0`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC protocol execution,
  UC emulation, and dummy-adversary completeness, instantiated here in this library's
  static-corruption pull-based word-port framework. The `embedPair 1 0` party-swap transport is
  original library infrastructure.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Party-swap adversary adapter -/

/-- Adversary adapter transporting a two-party adversary across the `embedPair 1 0` party swap
(`pairCorrupt 1 0 _` on static corruptions and `embedRoutedNetQ 1 0 _` on outgoing routed network
queries, keeping control queries unchanged). -/
@[expose] def pairSwapAdv {In Out Q R NQ NR : Type}
    (A : ExecAdversary 2 In Out NQ NR Q R) : ExecAdversary 2 In Out NQ NR Q R :=
  fun κ C =>
    let M₀ := A κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)
    { State := M₀.State
      init := M₀.init
      handle := fun q => StateT.mk fun s =>
        ProbOracleComp.simulate
          (fun qOut => ProbOracleComp.query
            (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) qOut))
          ((M₀.handle q).run s) }

/-! ### 2. Index identities and word-level port maps -/

private theorem pairEmb_swap_eq (i : Fin 2) :
    pairEmb (1 : Fin 2) (0 : Fin 2) (by decide) i = 1 - i := by
  fin_cases i <;> rfl

private theorem pairIndex_swap_eq (i : Fin 2) :
    pairIndex (1 : Fin 2) (0 : Fin 2) (by decide) i = some (1 - i) := by
  fin_cases i <;> rfl

private theorem mem_pairCorrupt_swap (C : Finset (Fin 2)) (i : Fin 2) :
    1 - i ∈ pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C ↔ i ∈ C := by
  rw [mem_pairCorrupt, pairEmb_swap_eq]
  fin_cases i <;> rfl

private theorem pairCorrupt_swap_involutive (C : Finset (Fin 2)) :
    pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide)
      (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C) = C := by
  ext i
  rw [mem_pairCorrupt, pairEmb_swap_eq, mem_pairCorrupt_swap]

private theorem embedRoutedNetQ_swap_involutive {In NQ : Type} (q : RoutedNetQ 2 In NQ) :
    embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide)
      (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) q) = q := by
  rcases q with ⟨i, x⟩ | q
  · fin_cases i <;> rfl
  · rfl

private theorem remapPartyWord_swap_query {In Out : Type}
    (inPort : WordPort In Out) (q : Fin 2 × In) :
    remapPartyWord inPort (1 : Fin 2) (0 : Fin 2) (by decide) ((WordPort.party inPort).query q) =
      (WordPort.party inPort).query (1 - q.1, q.2) := by
  dsimp only [remapPartyWord]
  rw [(WordPort.party inPort).queryDecoder.decode_enc, pairIndex_swap_eq]

private def swapRoutedBits {In Out : Type} (inPort : WordPort In Out)
    (_ : Unit) (w : List Bool) : List Bool :=
  if w.headD false then w
  else false :: remapPartyWord inPort (1 : Fin 2) (0 : Fin 2) (by decide) w.tail

private theorem computable_swapRoutedBits {In Out : Type} (inPort : WordPort In Out) :
    ComputableInPolyTime (fun x : Unit × List Bool => swapRoutedBits inPort x.1 x.2)
      (encProd (encFinite Unit) encBits) encBits := by
  have := computable_remapPartyWord inPort (1 : Fin 2) (0 : Fin 2) (by decide)
  realize_ppt [swapRoutedBits]

private theorem swapRoutedBits_query {In Out NQ NR : Type}
    (inPort : WordPort In Out) (subNet : WordPort NQ NR) (q : RoutedNetQ 2 In NQ) :
    swapRoutedBits inPort () (((WordPort.party inPort).sum subNet).query q) =
      ((WordPort.party inPort).sum subNet).query
        (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) q) := by
  rcases q with ⟨i, x⟩ | q
  · change false :: remapPartyWord inPort 1 0 (by decide) ((WordPort.party inPort).query (i, x)) =
      false :: (WordPort.party inPort).query (pairEmb 1 0 (by decide) i, x)
    rw [remapPartyWord_swap_query, pairEmb_swap_eq]
  · rfl

private theorem swapRoutedBits_decode {In Out NQ NR : Type}
    (inPort : WordPort In Out) (subNet : WordPort NQ NR) (w : List Bool) :
    ((WordPort.party inPort).sum subNet).queryDecoder.decode (swapRoutedBits inPort () w) =
      embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide)
        (((WordPort.party inPort).sum subNet).queryDecoder.decode w) := by
  have hrem (u : List Bool) :
      (WordPort.party (n := 2) inPort).queryDecoder.decode
          (remapPartyWord inPort (1 : Fin 2) (0 : Fin 2) (by decide) u) =
        (pairEmb (1 : Fin 2) (0 : Fin 2) (by decide)
            ((WordPort.party (n := 2) inPort).queryDecoder.decode u).1,
          ((WordPort.party (n := 2) inPort).queryDecoder.decode u).2) := by
    rw [decode_remap_party inPort (pairIndex_swap_eq _), pairEmb_swap_eq]
  rcases w with _ | ⟨b, u⟩
  · simpa only [swapRoutedBits, WordPort.sum, Decoder.sum, List.headD_nil, List.tail_nil,
      Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, embedRoutedNetQ] using
      congrArg Sum.inl (hrem [])
  · cases b <;>
      simp only [swapRoutedBits, WordPort.sum, Decoder.sum, List.headD_cons, List.tail_cons,
        Bool.false_eq_true, ↓reduceIte, embedRoutedNetQ, hrem]

private def swapPartyPortMap {In Out : Type} (inPort : WordPort In Out) :
    (WordInterface.net (WordPort.party (n := 2) inPort)).PortMap
      (WordInterface.net (WordPort.party (n := 2) inPort)) where
  queryMap q := (1 - q.1, q.2)
  replyBack _ r := r
  channelMap _ := ()
  wordMap _ := remapPartyWord inPort (1 : Fin 2) (0 : Fin 2) (by decide)
  replyMap _ w := w
  channelMap_channel _ := rfl
  wordMap_request := remapPartyWord_swap_query inPort
  decodeReply_replyMap _ _ := rfl
  wordMap_poly :=
    (computable_remapPartyWord inPort (1 : Fin 2) (0 : Fin 2) (by decide)).comp
      (.snd (encFinite Unit) encBits)
  replyMap_poly := .snd (encFinite Unit) encBits

private def swapNetPortMap {In Out NQ NR : Type}
    (inPort : WordPort In Out) (netPort : WordPort NQ NR) :
    (WordInterface.net ((WordPort.party (n := 2) inPort).sum netPort)).PortMap
      (WordInterface.net ((WordPort.party (n := 2) inPort).sum netPort)) where
  queryMap := embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide)
  replyBack _ r := r
  channelMap _ := ()
  wordMap := swapRoutedBits inPort
  replyMap _ w := w
  channelMap_channel _ := rfl
  wordMap_request := swapRoutedBits_query inPort netPort
  decodeReply_replyMap _ _ := rfl
  wordMap_poly := computable_swapRoutedBits inPort
  replyMap_poly := .snd (encFinite Unit) encBits

private def swapExecPortMap {In Out NQ NR : Type}
    (inPort : WordPort In Out) (netPort : WordPort NQ NR) :
    (WordInterface.exec (WordPort.party (n := 2) inPort)
        ((WordPort.party (n := 2) inPort).sum netPort)).PortMap
      (WordInterface.exec (WordPort.party (n := 2) inPort)
        ((WordPort.party (n := 2) inPort).sum netPort)) where
  queryMap := Sum.map (fun q => (1 - q.1, q.2))
    (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide))
  replyBack
    | .inl _, r => r
    | .inr _, r => r
  channelMap := _root_.id
  wordMap := Sum.elim (swapPartyPortMap inPort).wordMap (swapNetPortMap inPort netPort).wordMap
  replyMap _ w := w
  channelMap_channel
    | .inl _ => rfl
    | .inr _ => rfl
  wordMap_request
    | .inl q => remapPartyWord_swap_query inPort q
    | .inr q => swapRoutedBits_query inPort netPort q
  decodeReply_replyMap
    | .inl _, _ => rfl
    | .inr _, _ => rfl
  wordMap_poly := WordInterface.computable_sum_channel_word
    (swapPartyPortMap inPort).wordMap_poly (swapNetPortMap inPort netPort).wordMap_poly
  replyMap_poly := .snd (encFinite (Unit ⊕ Unit)) encBits

private theorem env_isPPT_adapt {In Out Q R : Type}
    {party : WordPort (Fin 2 × In) (Option Out)} {adv : WordPort Q R}
    (m : (WordInterface.exec party adv).PortMap (WordInterface.exec party adv))
    (hreply : ∀ c w, m.replyMap c w = w)
    {Z : Environment 2 In Out Q R} (hZ : Z.IsPPT party adv) :
    Environment.IsPPT (fun κ z => m.adapt (Z κ z)) party adv :=
  WordInterface.isOraclePPTOn_lowerWith_adapt m hZ (by realize_ppt) fun e c w => by
    rw [hreply]
    exact List.length_take_le e.replyBound w

/-! ### 3. Uniform strict-PPT and steady-admissibility certificates -/

private theorem liftRoutedProgram_eq_simulate {n : ℕ} {In Out NQ NR α : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)) α) :
    liftRoutedProgram p0 p1 hne prog =
      ProbOracleComp.simulate
        (fun q => ProbOracleComp.query (embedRoutedNetQ p0 p1 hne q)) prog := by
  rw [liftRoutedProgram, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact congrArg (OracleComp.interpret · prog) (funext fun | .inl _ => rfl | .inr _ => rfl)

private def pairSwapMachine {In Out AdvQ AdvR NQ NR : Type} (qMap : AdvQ → AdvQ)
    (M : ExecAdversary 2 In Out NQ NR AdvQ AdvR) : ExecAdversary 2 In Out NQ NR AdvQ AdvR :=
  fun κ C =>
    let M₀ := M κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)
    { State := M₀.State
      init := M₀.init
      handle := fun q => StateT.mk fun s =>
        ProbOracleComp.simulate
          (fun qOut => ProbOracleComp.query
            (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) qOut))
          ((M₀.handle (qMap q)).run s) }

private theorem embedDummySim_swap_eq {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    (S₀ : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)) :
    embedDummySim (1 : Fin 2) (0 : Fin 2) (by decide) S₀ =
      pairSwapMachine (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide)) S₀ := by
  funext κ C
  dsimp only [embedDummySim, pairSwapMachine]
  congr 1
  funext q s
  rcases q with ⟨i, x⟩ | q
  · dsimp only [embedRoutedNetQ]
    rw [pairIndex_swap_eq, pairEmb_swap_eq]
    exact liftRoutedProgram_eq_simulate _ _ _ _
  · exact liftRoutedProgram_eq_simulate _ _ _ _

private def pairSwapMachineCert {In Out AdvQ AdvR NQ NR : Type}
    (inPort : WordPort In Out) (netOut : WordPort NQ NR) (ctrl : WordPort AdvQ AdvR)
    (qMap : AdvQ → AdvQ) (wMap : List Bool → List Bool)
    (hwMap : ComputableInPolyTime wMap encBits encBits)
    (hdec : ∀ w, ctrl.queryDecoder.decode (wMap w) = qMap (ctrl.queryDecoder.decode w))
    {M : ExecAdversary 2 In Out NQ NR AdvQ AdvR}
    (cert₀ : PPTCertificate M (WordInterface.net ((WordPort.party inPort).sum netOut))
      (WordInterface.net ctrl)) :
    PPTCertificate (pairSwapMachine qMap M)
      (WordInterface.net ((WordPort.party inPort).sum netOut)) (WordInterface.net ctrl) :=
  have hp := computable_pairParam (1 : Fin 2) (0 : Fin 2) (by decide)
  have had := CertifiedStep.adapt (chOut := (WordInterface.net ctrl).Channel)
    cert₀ (swapNetPortMap inPort netOut) _root_.id .id' (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => List.length_take_le _ _) () wMap hwMap fun _ _ => le_rfl
  { codec := fun κ C => cert₀.codec κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)
    init := cert₀.init.preprocess hp
    handle := by
      have hmap : ComputableInPolyTime
          (fun x : PPTParam 2 × ((WordInterface.net ctrl).Channel × List Bool) × List Bool =>
            (pairParam (1 : Fin 2) (0 : Fin 2) (by decide) x.1, x.2))
          (encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net ctrl).Channel) encBits)
          (encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net ctrl).Channel) encBits) :=
        (hp.comp (.fst _ _)).prod (.snd _ _)
      refine (had.ppt.preprocess hmap).congr fun ⟨p, ⟨⟨⟩, w⟩, state⟩ _ _ _ => ?_
      dsimp only [wordHandle, pairSwapMachine, pairParam, WordInterface.net,
        WordInterface.PortMap.adapt]
      rw [hdec w]
      rfl
    normalize := cert₀.normalize.comp ((hp.comp (.fst _ _)).prod (.snd _ _))
    growth := fun p w => cert₀.growth (pairParam (1 : Fin 2) (0 : Fin 2) (by decide) p) (wMap w)
    growth_poly := cert₀.growth_poly.comp
      (g := fun x : PPTParam 2 × List Bool =>
        (pairParam (1 : Fin 2) (0 : Fin 2) (by decide) x.1, wMap x.2))
      ((hp.comp (.fst (encPPTParam 2) encBits)).prod
        (hwMap.comp (.snd (encPPTParam 2) encBits))).polyBounded_length
    preserve := fun p ⟨⟨⟩, w⟩ s res hres => by
      refine had.preserve (pairParam (1 : Fin 2) (0 : Fin 2) (by decide) p) () w s res ?_
      dsimp only [wordHandle, pairSwapMachine, pairParam, WordInterface.net,
        WordInterface.PortMap.adapt] at hres ⊢
      rw [hdec w]
      exact hres }

/-- `pairSwapAdv` preserves uniform strict-PPT adversaries over any party port
`WordPort.party inPort`. -/
theorem pairSwapAdv_isPPT {In Out Q R NQ NR : Type}
    (inPort : WordPort In Out) {netOut : WordPort NQ NR} {control : WordPort Q R}
    {A : ExecAdversary 2 In Out NQ NR Q R}
    (hA : A.IsPPT ((WordPort.party inPort).sum netOut) control) :
    (pairSwapAdv A).IsPPT ((WordPort.party inPort).sum netOut) control := by
  obtain ⟨cert₀⟩ := hA
  exact ⟨pairSwapMachineCert inPort netOut control _root_.id _root_.id .id' (fun _ => rfl) cert₀⟩

private theorem isCostBounded_simulate_swap {In Out NQ NR α : Type}
    (inPort : WordPort In Out) (netOut : WordPort NQ NR)
    {prog : ProbOracleComp (netSpec (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)) α} {B : ℕ}
    (h : OracleComp.IsCostBounded
      (WordInterface.net ((WordPort.party inPort).sum netOut)).requestCost prog B) :
    OracleComp.IsCostBounded
      (WordInterface.net ((WordPort.party inPort).sum netOut)).requestCost
      (ProbOracleComp.simulate
        (spec' := netSpec (RoutedNetQ 2 In NQ) (RoutedNetR Out NR))
        (fun q => ProbOracleComp.query
          (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) q)) prog) (2 * B) := by
  let net := (WordPort.party (n := 2) inPort).sum netOut
  let c : RoutedNetQ 2 In NQ → ℕ := fun q => (net.query q).length + 1
  have hcost : (fun x => (WordInterface.net net).requestCost x +
      (WordInterface.net net).requestCost x) =
      Sum.elim (fun _ => 0) (fun q => c q + c q) := funext fun | .inl _ => rfl | .inr _ => rfl
  rw [Nat.two_mul]
  refine ProbOracleComp.isCostBounded_simulate (fun q => ?_) (hcost ▸ h.add h)
  refine (ProbOracleComp.isCostBounded_query c _).mono ?_
  rcases q with ⟨i, x⟩ | nq
  · have hlen := length_partyQuery_two_le inPort (pairEmb (1 : Fin 2) (0 : Fin 2) (by decide) i) i x
    dsimp only [c, net, embedRoutedNetQ, WordPort.sum]
    enc_len
  · dsimp only [c, embedRoutedNetQ]
    omega

/-- `pairSwapAdv` preserves `SteadyAdversaryAdmissible`, keeping the same steady additive state
growth (up to `pairParam 1 0 _`) and scaling the request-cost budget by `2` via
`length_partyQuery_two_le`. -/
theorem steadyAdversaryAdmissible_pairSwapAdv {In Out Q R NQ NR : Type}
    (inPort : WordPort In Out) {netOut : WordPort NQ NR} {control : WordPort Q R}
    {A : ExecAdversary 2 In Out NQ NR Q R}
    (hA : SteadyAdversaryAdmissible ((WordPort.party inPort).sum netOut) control A) :
    SteadyAdversaryAdmissible ((WordPort.party inPort).sum netOut) control (pairSwapAdv A) where
  steady := by
    obtain ⟨cert₀, hsteady⟩ := hA.steady
    exact ⟨pairSwapMachineCert inPort netOut control _root_.id _root_.id .id' (fun _ => rfl) cert₀,
      fun p b req => hsteady (pairParam (1 : Fin 2) (0 : Fin 2) (by decide) p) b req⟩
  sends := by
    obtain ⟨budget, hbudget, hsends⟩ := hA.sends
    have hpb : ComputableInPolyTime
        (fun x : PPTParam 2 × List Bool =>
          budget (pairParam (1 : Fin 2) (0 : Fin 2) (by decide) x.1) x.2)
        (encProd (encPPTParam 2) encBits) encUnary :=
      hbudget.comp
        (((computable_pairParam (1 : Fin 2) (0 : Fin 2) (by decide)).comp (.fst _ _)).prod
          (.snd _ _))
    exact ⟨fun p req => 2 * budget (pairParam (1 : Fin 2) (0 : Fin 2) (by decide) p) req,
      by realize_ppt, fun p req s => isCostBounded_simulate_swap inPort netOut
        (hsends (pairParam (1 : Fin 2) (0 : Fin 2) (by decide) p) req s)⟩

/-- `embedDummySim (1 : Fin 2) (0 : Fin 2) _` preserves `SteadyAdversaryAdmissible` over any party
port `WordPort.party inPort`. -/
theorem steadyAdversaryAdmissible_embedDummySim_swap {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    (inPort : WordPort In Out) {netOut : WordPort NQ₂ NR₂} {netIn : WordPort NQ₁ NR₁}
    {S₀ : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)}
    (hS₀ : SteadyAdversaryAdmissible ((WordPort.party inPort).sum netOut)
      ((WordPort.party inPort).sum netIn) S₀) :
    SteadyAdversaryAdmissible ((WordPort.party inPort).sum netOut)
      ((WordPort.party inPort).sum netIn)
      (embedDummySim (1 : Fin 2) (0 : Fin 2) (by decide) S₀) := by
  obtain ⟨⟨cert₀, hsteady⟩, budget, hbudget, hsends⟩ := hS₀
  have hw : ComputableInPolyTime (swapRoutedBits inPort ()) encBits encBits := by
    have := computable_swapRoutedBits inPort
    realize_ppt
  rw [embedDummySim_swap_eq]
  refine ⟨⟨pairSwapMachineCert inPort netOut ((WordPort.party inPort).sum netIn)
      (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide)) (swapRoutedBits inPort ()) hw
      (swapRoutedBits_decode inPort netIn) cert₀,
    fun p b req => hsteady (pairParam (1 : Fin 2) (0 : Fin 2) (by decide) p) b _⟩,
    fun p req => 2 * budget (pairParam (1 : Fin 2) (0 : Fin 2) (by decide) p)
      (swapRoutedBits inPort () req), ?_, fun p req s => ?_⟩
  · have hpb : ComputableInPolyTime
        (fun x : PPTParam 2 × List Bool =>
          (pairParam (1 : Fin 2) (0 : Fin 2) (by decide) x.1, swapRoutedBits inPort () x.2))
        (encProd (encPPTParam 2) encBits) (encProd (encPPTParam 2) encBits) :=
      ((computable_pairParam (1 : Fin 2) (0 : Fin 2) (by decide)).comp (.fst _ _)).prod
        (hw.comp (.snd _ _))
    have := hbudget.comp hpb
    realize_ppt
  · have h := hsends (pairParam (1 : Fin 2) (0 : Fin 2) (by decide) p)
      (swapRoutedBits inPort () req) s
    rw [swapRoutedBits_decode] at h
    exact isCostBounded_simulate_swap inPort netOut h

/-! ### 4. Exact execution equivalences via `PairEmbed` and `Machine.link_simulate_left` -/

private theorem simulate_embedRoutedNetQ_involutive {In Out NQ NR α : Type}
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)) α) :
    ProbOracleComp.simulate
      (fun q => ProbOracleComp.query (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) q))
      (ProbOracleComp.simulate
        (fun q => ProbOracleComp.query (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) q))
        prog) = prog := by
  simp only [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_query]
  refine (congrArg (ProbOracleComp.simulate · prog) (funext fun q => ?_)).trans
    (ProbOracleComp.simulate_query_self prog)
  let qNet : RoutedNetQ 2 In NQ →
      ProbOracleComp (netSpec (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)) (RoutedNetR Out NR) :=
    fun r => ProbOracleComp.query r
  exact congrArg qNet (embedRoutedNetQ_swap_involutive q)

private theorem pairSwapAdv_involutive {In Out Q R NQ NR : Type}
    (A : ExecAdversary 2 In Out NQ NR Q R) : pairSwapAdv (pairSwapAdv A) = A := by
  funext κ C
  have h : ∀ {C₁ C₂ : Finset (Fin 2)}, C₁ = C₂ →
      Machine.mk (A κ C₁).State (A κ C₁).init (fun q => StateT.mk fun s =>
        ProbOracleComp.simulate
          (fun qOut => ProbOracleComp.query
            (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) qOut))
          (ProbOracleComp.simulate
            (fun qOut => ProbOracleComp.query
              (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) qOut))
            (((A κ C₁).handle q).run s))) = A κ C₂ := by
    rintro C₁ _ rfl
    cases A κ C₁ with
    | mk S init handle =>
      congr 1
      funext q
      exact StateT.ext fun s => simulate_embedRoutedNetQ_involutive ((handle q).run s)
  exact h (pairCorrupt_swap_involutive C)

private theorem runFrom_corruptRouter_embedPair_swap {In Out NQ NR α : Type}
    (π₀ : Protocol 2 In Out NQ NR) (C : Finset (Fin 2)) (κ : ℕ)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)) α)
    (sP : (π₀ κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)).State) :
    (corruptRouter C ((π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) κ C)).runFrom
        (liftNet prog) sP =
      (corruptRouter (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)
          (π₀ κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C))).runFrom
        (liftNet (ProbOracleComp.simulate
          (fun q => ProbOracleComp.query
            (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) q)) prog)) sP := by
  have h := runFrom_corruptRouter_embedPair_liftRouted (1 : Fin 2) (0 : Fin 2) (by decide) π₀ κ C
    (liftRoutedProgram (1 : Fin 2) (0 : Fin 2) (by decide) prog) sP
  rwa [liftRoutedProgram_eq_simulate, liftRoutedProgram_eq_simulate,
    simulate_embedRoutedNetQ_involutive] at h

private theorem restrictPairEnv_swap_eq_adapt {In Out NQ NR : Type}
    (inPort : WordPort In Out) (subNet : WordPort NQ NR)
    (D : Environment 2 In Out (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)) :
    restrictPairEnv (1 : Fin 2) (0 : Fin 2) (by decide) D =
      fun κ z => (swapExecPortMap inPort subNet).adapt (D κ z) := by
  funext κ z
  rw [restrictPairEnv, WordInterface.PortMap.adapt, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret]
  refine congrArg (OracleComp.interpret · (D κ z)) (funext fun q => ?_)
  rcases q with k | (⟨i, x⟩ | (⟨i, x⟩ | nq))
  · rfl
  · simp only [OracleComp.sumHandler, restrictQuery, pairIndex_swap_eq, swapExecPortMap,
      Sum.map_inl, id_map']
  · simp only [OracleComp.sumHandler, restrictQuery, pairIndex_swap_eq, swapExecPortMap,
      Sum.map_inr, embedRoutedNetQ, id_map']
    exact congrArg (fun j => queryAdv (Sum.inl (j, x))) (pairEmb_swap_eq i).symm
  · simp only [OracleComp.sumHandler, restrictQuery, swapExecPortMap, Sum.map_inr,
      embedRoutedNetQ, id_map']

private theorem exec_embedPair_swap {In Out Q R NQ NR : Type}
    (inPort : WordPort In Out) (control : WordPort Q R)
    (π₀ : Protocol 2 In Out NQ NR) (A : ExecAdversary 2 In Out NQ NR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 In Out Q R) (κ : ℕ) (z : List Bool) :
    exec (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) A C Z κ z =
      exec π₀ (pairSwapAdv A) (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)
        (fun κ' z' =>
          ((swapPartyPortMap inPort).sumLeft (WordInterface.net control)).adapt (Z κ' z')) κ z := by
  let C' := pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C
  let π₁ := π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)
  let m := (swapPartyPortMap inPort).sumLeft (WordInterface.net control)
  let mkSwap (X : Finset (Fin 2)) := pairSwapAdv (fun _ _ => A κ X) κ C
  let A₂ : ExecAdversary 2 In Out NQ NR Q R := fun _ _ => mkSwap C
  have hA : pairSwapAdv A κ C' = A₂ κ C' := congrArg mkSwap (pairCorrupt_swap_involutive C)
  let M₁ := execMachine π₀ A₂ κ C'
  let M₂ := execMachine π₁ A κ C
  let φ : M₂.State → M₁.State := fun s => s
  have hrun (q' : (Fin 2 × In) ⊕ Q) (st : M₁.State) :
      M₁.runFrom ((fun r => r) <$> ProbOracleComp.query q') st = (M₁.handle q').run st := by
    rw [id_map', Machine.runFrom_query]
  have hlink := Machine.link_simulate_left M₁ M₂ φ
    (fun q => m.replyBack q <$> ProbOracleComp.query (m.queryMap q))
    ProbOracleComp.query (id_map' M₂.init).symm (fun q s => by
      have hrhs : Prod.map _root_.id _root_.id <$>
          ProbOracleComp.simulate ProbOracleComp.query ((M₂.handle q).run s) =
          (M₂.handle q).run s := by
        rw [ProbOracleComp.simulate_query_self, Prod.map_id, id_map]
      refine Eq.trans ?_ hrhs.symm
      rcases s with ⟨sA, sP⟩
      rcases q with ⟨i, x⟩ | advq
      · refine (hrun (.inl (1 - i, x)) (sA, sP)).trans ?_
        by_cases hi : i ∈ C
        · have h1 := congrArg (fun f => f.run (sA, sP))
            (execMachine_handle_inl_of_mem π₀ A₂ κ C' ((mem_pairCorrupt_swap C i).mpr hi) x)
          have h2 := congrArg (fun f => f.run (sA, sP))
            (execMachine_handle_inl_of_mem π₁ A κ C hi x)
          exact h1.trans h2.symm
        · refine (execMachine_handle_inl_of_notMem π₀ A₂ κ C'
            (mt (mem_pairCorrupt_swap C i).mp hi) x (sA, sP)).trans ?_
          refine Eq.trans ?_ (execMachine_handle_inl_of_notMem π₁ A κ C hi x (sA, sP)).symm
          have hp (st : (π₀ κ C').State) : ((π₁ κ C).handle (.inl (i, x))).run st =
              ((π₀ κ C').handle (.inl (1 - i, x))).run st := by
            dsimp only [π₁, Protocol.embedPair]
            rw [pairIndex_swap_eq]
          exact (congrArg (fun t =>
            (fun p : Option Out × (π₀ κ C').State => (p.1, (sA, p.2))) <$> t) (hp sP)).symm
      · refine (hrun (.inr advq) (sA, sP)).trans ?_
        refine (execMachine_handle_inr π₀ A₂ κ C' advq (sA, sP)).trans ?_
        refine Eq.trans ?_ (execMachine_handle_inr π₁ A κ C advq (sA, sP)).symm
        exact (congrArg (fun t =>
          (fun x : (R × (A κ C).State) × (π₀ κ C').State => (x.1.1, (x.1.2, x.2))) <$> t)
          (runFrom_corruptRouter_embedPair_swap π₀ C κ (((A κ C).handle advq).run sA) sP)).symm)
    (Z κ z)
  rw [ProbOracleComp.simulate_query_self] at hlink
  dsimp only [exec, Machine.run, WordInterface.PortMap.adapt]
  rw [show execMachine π₀ (pairSwapAdv A) κ C' = M₁ from
    congrArg (fun M => (liftAdversary M).comp (corruptRouter C' (π₀ κ C'))) hA]
  exact congrArg Machine.closeProgram hlink.symm

/-! ### 5. Dummy-witness and profile-closed `EmulatesOn` transport -/

/-- Generic uniform strict-PPT dummy-adversary transport across `embedPair 1 0` (pull-based
word-port UC model with unconstrained testers and uncapped `Profile.all` target `#10521`, not ITM
UC [Canetti2020]): lifts a `Computational.Witness` pairing `dummyAdversary` with `S₀` between `π₀`
and `φ₀` to a `Computational.Witness` pairing `dummyAdversary` with
`embedDummySim (1 : Fin 2) (0 : Fin 2) _ S₀` between `π₀.embedPair 1 0 _` and
`φ₀.embedPair 1 0 _`. -/
theorem embedPair_swap_dummyWitness {In Out NQ NR NQ₀ NR₀ : Type}
    (inPort : WordPort In Out) (subNet : WordPort NQ NR) (backPort : WordPort NQ₀ NR₀)
    {srcAdv : ExecAdversary 2 In Out NQ NR (RoutedNetQ 2 In NQ) (RoutedNetR Out NR) → Prop}
    (π₀ : Protocol 2 In Out NQ NR) (φ₀ : Protocol 2 In Out NQ₀ NR₀)
    (S₀ : ExecAdversary 2 In Out NQ₀ NR₀ (RoutedNetQ 2 In NQ) (RoutedNetR Out NR))
    (hw : Computational.Witness (WordPort.party inPort) ((WordPort.party inPort).sum subNet)
      ⟨(WordPort.party inPort).sum subNet, srcAdv, fun _ _ _ => True⟩
      (Computational.Profile.all ((WordPort.party inPort).sum backPort))
      π₀ φ₀ (dummyAdversary 2 _ _) S₀) :
    Computational.Witness (WordPort.party inPort) ((WordPort.party inPort).sum subNet)
      (Computational.Profile.all ((WordPort.party inPort).sum subNet))
      (Computational.Profile.all ((WordPort.party inPort).sum backPort))
      (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide))
      (φ₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide))
      (dummyAdversary 2 _ _) (embedDummySim (1 : Fin 2) (0 : Fin 2) (by decide) S₀) where
  eligible := ⟨hw.eligible.1.embedDummySim inPort (1 : Fin 2) (0 : Fin 2) (by decide), trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C D hD := by
    have hD' : (restrictPairEnv (1 : Fin 2) (0 : Fin 2) (by decide) D).IsPPT
        (WordPort.party inPort) ((WordPort.party inPort).sum subNet) := by
      rw [restrictPairEnv_swap_eq_adapt inPort subNet D]
      exact env_isPPT_adapt (swapExecPortMap inPort subNet) (fun _ _ => rfl) hD.1
    have hL : exec (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) (dummyAdversary 2 _ _) C D =
        exec π₀ (dummyAdversary 2 _ _) (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)
          (restrictPairEnv (1 : Fin 2) (0 : Fin 2) (by decide) D) :=
      funext fun κ => funext fun z => exec_embedPair_dummy 1 0 (by decide) π₀ C D κ z
    have hR : exec (φ₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide))
          (embedDummySim (1 : Fin 2) (0 : Fin 2) (by decide) S₀) C D =
        exec φ₀ S₀ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)
          (restrictPairEnv (1 : Fin 2) (0 : Fin 2) (by decide) D) :=
      funext fun κ => funext fun z => exec_embedPair_sim 1 0 (by decide) φ₀ S₀ C D κ z
    rw [hL, hR]
    exact hw.close _ _ ⟨hD', trivial⟩

/-- Generic profile-closed strict-PPT party-swap transport (`embedPair 1 0`) over any
`inPort : WordPort In Out` and `control : WordPort Q R` (pull-based word-port UC model with
unconstrained testers, not ITM UC [Canetti2020]): whenever `srcAdv` and `tgtAdv` are preserved by
`pairSwapAdv`, `Computational.EmulatesOn` lifts from `(π₀, φ₀)` to
`(π₀.embedPair 1 0 _, φ₀.embedPair 1 0 _)`. -/
theorem embedPair_swap_emulatesOn {In Out Q R NQ NR NQ₀ NR₀ : Type}
    (inPort : WordPort In Out) (subNet : WordPort NQ NR) (backPort : WordPort NQ₀ NR₀)
    (control : WordPort Q R)
    {srcAdv : ExecAdversary 2 In Out NQ NR Q R → Prop}
    {tgtAdv : ExecAdversary 2 In Out NQ₀ NR₀ Q R → Prop}
    (hsrc : ∀ A, A.IsPPT ((WordPort.party inPort).sum subNet) control →
      srcAdv A → srcAdv (pairSwapAdv A))
    (htgt : ∀ S, S.IsPPT ((WordPort.party inPort).sum backPort) control →
      tgtAdv S → tgtAdv (pairSwapAdv S))
    (π₀ : Protocol 2 In Out NQ NR) (φ₀ : Protocol 2 In Out NQ₀ NR₀)
    (hEm : Computational.EmulatesOn (WordPort.party inPort) control
      ⟨(WordPort.party inPort).sum subNet, srcAdv, fun _ _ _ => True⟩
      ⟨(WordPort.party inPort).sum backPort, tgtAdv, fun _ _ _ => True⟩ π₀ φ₀) :
    Computational.EmulatesOn (WordPort.party inPort) control
      ⟨(WordPort.party inPort).sum subNet, srcAdv, fun _ _ _ => True⟩
      ⟨(WordPort.party inPort).sum backPort, tgtAdv, fun _ _ _ => True⟩
      (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide))
      (φ₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) := by
  intro A hA
  obtain ⟨S₀, hS₀_elig, _, hS₀_close⟩ :=
    hEm (pairSwapAdv A) ⟨pairSwapAdv_isPPT inPort hA.1, hsrc A hA.1 hA.2⟩
  refine ⟨pairSwapAdv S₀, ⟨pairSwapAdv_isPPT inPort hS₀_elig.1, htgt S₀ hS₀_elig.1 hS₀_elig.2⟩,
    fun _ _ hZ => hZ, fun C Z hZ => ?_⟩
  let m := (swapPartyPortMap inPort).sumLeft (WordInterface.net control)
  let Z' : Environment 2 In Out Q R := fun κ' z' => m.adapt (Z κ' z')
  have hZ' : Z'.IsPPT (WordPort.party inPort) control :=
    env_isPPT_adapt m (fun | .inl _, _ => rfl | .inr _, _ => rfl) hZ.1
  have hL : exec (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) A C Z =
      exec π₀ (pairSwapAdv A) (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C) Z' :=
    funext fun κ => funext fun z => exec_embedPair_swap inPort control π₀ A C Z κ z
  have hR : exec (φ₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) (pairSwapAdv S₀) C Z =
      exec φ₀ S₀ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C) Z' :=
    funext fun κ => funext fun z => by
      rw [exec_embedPair_swap inPort control, pairSwapAdv_involutive]
  rw [hL, hR]
  exact hS₀_close _ Z' ⟨hZ', trivial⟩

/-- `SteadyAdversaryAdmissible` specialization of `embedPair_swap_emulatesOn` targeting uncapped
`Profile.all` (`#5293`, `#10521`). -/
theorem embedPair_swap_emulatesOn_steady {In Out Q R NQ NR NQ₀ NR₀ : Type}
    (inPort : WordPort In Out) (subNet : WordPort NQ NR) (backPort : WordPort NQ₀ NR₀)
    (control : WordPort Q R)
    (π₀ : Protocol 2 In Out NQ NR) (φ₀ : Protocol 2 In Out NQ₀ NR₀)
    (hEm : Computational.EmulatesOn (WordPort.party inPort) control
      ⟨(WordPort.party inPort).sum subNet,
        SteadyAdversaryAdmissible ((WordPort.party inPort).sum subNet) control, fun _ _ _ => True⟩
      (Computational.Profile.all ((WordPort.party inPort).sum backPort)) π₀ φ₀) :
    Computational.EmulatesOn (WordPort.party inPort) control
      ⟨(WordPort.party inPort).sum subNet,
        SteadyAdversaryAdmissible ((WordPort.party inPort).sum subNet) control, fun _ _ _ => True⟩
      (Computational.Profile.all ((WordPort.party inPort).sum backPort))
      (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide))
      (φ₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) :=
  embedPair_swap_emulatesOn inPort subNet backPort control
    (fun _ _ h => steadyAdversaryAdmissible_pairSwapAdv inPort h)
    (fun _ _ _ => trivial) π₀ φ₀ hEm

end Cslib.Crypto.Protocols.UC

end
