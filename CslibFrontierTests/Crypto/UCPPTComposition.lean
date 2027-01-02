/-
Copyright (c) 2026 Peter Rindal, Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal, Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Computational
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.AuthGMW2WordOfHCom2ExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2WordOfHCom2ExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2WordOfHComAnd
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfBitOT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfHCom2
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfHCom2OT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Crypto.Protocols.UC.PPT.Execution
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Set.Finite.List

/-!
# UC PPT composition and hybrid simulator tests
-/

set_option linter.privateModule false

/-!
## Two calls to a strict-PPT composed simulator

The outer adversary submits its saved bit and retains the current request on acknowledgment.
The inner simulator complements each submitted bit. Both the strict-PPT result and the trace
below use the literal `compSim` from UC. The first network acknowledgment controls the second
network request. The second acknowledgment controls the state for a subsequent activation.

A second simulator installs a uniform κ-bit key and later reads its first bit. Its unpadded state
grows on install. A polynomial state capacity certifies it against every strict-PPT caller.
-/

namespace CslibFrontierTests.Crypto.UCPPTComposition

open Cslib Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-- Commands and acknowledgments use one bit each. -/
def bitPort : WordPort Bool Bool := ⟨encBool, Decoder.bool, encBool, Decoder.bool⟩

/-- One-bit machine specified by its network command and its update on acknowledgment. -/
def bitMachine (send : Bool × Bool → Bool) (save : (Bool × Bool) × Bool → Bool) :
    Adversary 1 Bool Bool Bool Bool := fun _ _ => {
  State := Bool
  init := pure false
  handle q s := (fun ack => (ack, save ((q, s), ack))) <$>
    ProbOracleComp.query (spec := netSpec Bool Bool) (send (q, s)) }

private def bitCodec (send save) : StateCodec (bitMachine send save) := fun _ _ =>
  ⟨encBool, Decoder.bool.decode, Decoder.bool.decode_enc⟩

private noncomputable def bitCertificate (send save) :
    PPTCertificate (bitMachine send save)
      (WordInterface.net bitPort) (WordInterface.net bitPort) := by
  let T := PPTParam 1 × (Unit × List Bool) × List Bool
  let E := encHandlerCall (encPPTParam 1) (encFinite Unit) encBits
  let pre := fun x : T => (Decoder.bool.decode x.2.1.2, Decoder.bool.decode x.2.2)
  let B := encProd encBool encBool
  have hp : ComputableInPolyTime pre E B := by
    apply ComputableInPolyTime.prod
    all_goals apply Decoder.bool.computableInPolyTime.comp
    all_goals unfold T E encHandlerCall; fun_prop
  have hb : ComputableInPolyTime (fun x : T => x.1.replyBound) E encUnary := by
    unfold T E encHandlerCall; fun_prop
  have hsend := ComputableInPolyTime.of_finite send (encIn := B) (encOut := encBool)
  have hsave := ComputableInPolyTime.of_finite save (encIn := encProd B encBool) (encOut := encBool)
  have hquery := (IsOraclePPTOn.query_take () (hsend.comp hp).encoding_comp hb).map
    Decoder.bool.computableInPolyTime
  have hreturned := ComputableInPolyTime.snd E encBool
  have hnext := hsave.comp ((hp.comp (ComputableInPolyTime.fst E encBool)).prod hreturned)
  have impl := hquery.map_with (f := fun x ack => (encBool ack, encBool (save (pre x, ack))))
    (hreturned.encoding_comp.prod hnext.encoding_comp)
  refine { codec := bitCodec send save
           init := (ComputableInPolyTime.const (encIn := encPPTParam 1) (encOut := encBits)
             (encBool false)).isPPTOn
           normalize := Decoder.bool.computableInPolyTime.encoding_comp.comp
             (ComputableInPolyTime.snd (encPPTParam 1) encBits)
           handle := ?_
           growth _ _ := 0
           growth_poly := PolyBounded.const 0
           preserve := ?_ }
  · refine impl.congr fun x σ o t => ?_
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp [wordHandle, bitMachine, bitCodec, bitPort, pre, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net, Functor.map_map]
    rfl
  · intro p rq s v hv
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hv
    rfl

/-- Send the saved bit and retain the latest request on acknowledgment. -/
abbrev outer := bitMachine Prod.snd (fun ((q, _), ack) => q && ack)

/-- Complement the received command and remember its original value. -/
abbrev relay := bitMachine (fun (q, _) => !q) (fun ((q, _), _) => q)

/-- The command-translating simulator composed with the stateful adversary is strict PPT. -/
theorem compSim_isPPT : (compSim relay outer).IsPPT bitPort bitPort := by
  apply PPTCertificate.isPPT_comp_of_computableCap_nongrowing
    (A := outer) (D := relay) (bitCertificate _ _) (bitCertificate _ _) (fun _ => 1)
  · exact ComputableInPolyTime.const 1
  · intro _ _ _ _ _; exact le_rfl
  · intro _ _ _ _ _; exact le_rfl

/-- Submit two adversary requests in order, retaining both responses. -/
def twoCalls (q₁ q₂ : Bool) :
    ProbOracleComp (netSpec Bool Bool) (Bool × Bool) := do
  let a ← ProbOracleComp.query (spec := netSpec Bool Bool) q₁
  let b ← ProbOracleComp.query (spec := netSpec Bool Bool) q₂
  return (a, b)

/-- The first acknowledgment controls the second network request when the first input is true.
The result records both acknowledgments and the two persistent states. -/
theorem compSim_twoCalls (κ : ℕ) (C : Finset (Fin 1)) (q₁ q₂ : Bool) :
    ((compSim relay outer) κ C).runFrom (twoCalls q₁ q₂) (false, false) =
      (do let a ← ProbOracleComp.query (spec := netSpec Bool Bool) true
          let b ← ProbOracleComp.query (spec := netSpec Bool Bool) (!(q₁ && a))
          return ((a, b), (q₂ && b, q₁ && a))) := by
  rfl

/-! ### A key allocated on one activation and read on the next -/

/-- Draw new key material only on install and return an observation of the selected key. -/
noncomputable def keyStep (κ : ℕ) (install : Bool) (saved : List Bool) :
    ProbComp (Bool × List Bool) :=
  (fun fresh =>
    let key := if install then fresh else saved
    (key.headD false, key)) <$> BitString.sampleList (if install then κ else 0)

/-- Install samples a fresh uniform key of length κ. Read returns its first bit, or false if empty.
Both commands return one bit, and the state encoding stores the actual key word. -/
noncomputable def keyRelay : Adversary 1 Bool Bool Bool Bool := fun κ _ => {
  State := List Bool
  init := pure []
  handle q s := ProbOracleComp.sample (keyStep κ q s) }

private def keyCodec : StateCodec keyRelay := fun _ _ => ⟨encBits, id, fun _ => rfl⟩

private theorem keyStep_size (κ : ℕ) (q : Bool) (s : List Bool) (v : Bool × List Bool)
    (hv : v ∈ (keyStep κ q s).eval.support) : v.2.length ≤ max κ s.length := by
  rw [keyStep, ProbComp.eval_map, PMF.mem_support_map_iff] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  rw [BitString.eval_sampleList] at hw
  have len := BitString.length_of_mem_support_uniformList hw
  cases q <;> simp_all

private noncomputable def keyCertificate :
    PPTCertificate keyRelay (WordInterface.net bitPort) (WordInterface.net bitPort) := by
  let T := PPTParam 1 × (Unit × List Bool) × List Bool
  let E := encHandlerCall (encPPTParam 1) (encFinite Unit) encBits
  let install := fun x : T => Decoder.bool.decode x.2.1.2
  have qi : ComputableInPolyTime install E encBool := by
    apply Decoder.bool.computableInPolyTime.comp
    unfold T E encHandlerCall; fun_prop
  have sec : ComputableInPolyTime (fun x : T => x.1.secParam) E encUnary := by
    unfold T E encHandlerCall; fun_prop
  have old : ComputableInPolyTime (fun x : T => x.2.2) E encBits := by
    unfold T E encHandlerCall; fun_prop
  have count := qi.ite' sec (ComputableInPolyTime.const (encOut := encUnary) 0)
  let input := ComputableInPolyTime.fst E encBits
  let fresh := ComputableInPolyTime.snd E encBits
  have kept := (qi.comp input).ite' fresh (old.comp input)
  have head := ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false
  have impl := IsPPTOn.of_seeded count (((head.comp kept).encoding_comp).prod kept)
  refine { codec := keyCodec
           init := (ComputableInPolyTime.const (encIn := encPPTParam 1) (encOut := encBits)
             ([] : List Bool)).isPPTOn
           normalize := ComputableInPolyTime.snd (encPPTParam 1) encBits
           handle := ?_
           growth p _ := p.secParam
           growth_poly := ?_
           preserve := ?_ }
  · refine impl.isOraclePPTOn.congr fun x σ o t => ?_
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [wordHandle, keyRelay, keyStep, keyCodec, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_sample, ← ProbOracleComp.sample_map, Functor.map_map]
    rfl
  · simpa only [encUnary_apply, List.length_replicate] using
      (show ComputableInPolyTime (fun x : PPTParam 1 × List Bool => x.1.secParam)
        (encProd (encPPTParam 1) encBits) encUnary by fun_prop).polyBounded_length
  · intro p req s r hr
    obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    simp only [keyRelay, StateT.run, keyCodec, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_sample,
      ProbOracleComp.support_sample] at hv
    have bound := keyStep_size _ _ _ _ hv
    change v.2.length ≤ max p.secParam s.length at bound
    change v.2.length ≤ s.length + p.secParam
    omega

/-- Install and read each return exactly one encoded bit. -/
theorem keyRelay_replyBounded :
    Machine.IsReplyBounded keyRelay (WordInterface.net bitPort) (WordInterface.net bitPort) :=
  ⟨fun _ => 1, PolyBounded.const 1, fun _ _ _ _ _ => le_rfl⟩

/-- Any strict-PPT caller can use the key simulator with its natural variable-length state. -/
theorem keyRelay_comp_isPPT {Q R : Type} (control : WordPort Q R)
    {A : Adversary 1 Q R Bool Bool} (hA : A.IsPPT bitPort control) :
    (compSim keyRelay A).IsPPT bitPort control := by
  obtain ⟨a⟩ := hA
  apply PPTCertificate.isPPT_comp_of_replyBounded_boundedState a keyCertificate
    keyRelay_replyBounded PPTParam.secParam
  · simpa only [encUnary_apply, List.length_replicate] using
      (show ComputableInPolyTime (PPTParam.secParam : PPTParam 1 → ℕ)
        (encPPTParam 1) encUnary by fun_prop).polyBounded_length
  · intro p q s v hv
    simp only [keyRelay, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_sample,
      ProbOracleComp.support_sample] at hv
    exact keyStep_size _ _ _ _ hv

/-- A tester can absorb the actual composed adversary when the outer caller bounds its replies. -/
theorem absorbKeyRelay_isPPT {In Out Q R : Type}
    {party : WordPort (Fin 1 × In) (Option Out)} {control : WordPort Q R}
    {A : Adversary 1 Q R Bool Bool} {Z : Environment 1 In Out Q R}
    (hz : Z.IsPPT party control) (ha : A.IsPPT bitPort control)
    (bound : Machine.IsReplyBounded A (WordInterface.net bitPort) (WordInterface.net control))
    (C : Finset (Fin 1)) :
    (absorbAdversary C (compSim keyRelay A) Z).IsPPT party bitPort :=
  hz.absorbAdversary (keyRelay_comp_isPPT control ha) (bound.comp keyRelay_replyBounded) C

/-- On the unpadded encoding, a supported install violates per-call non-growth already at κ = 1. -/
theorem keyRelay_allocates :
    ¬ ∀ v ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net bitPort) 0
      (((keyRelay 1 ∅).handle true).run [])), v.2.length ≤ ([] : List Bool).length := by
  intro h
  have growing := h (true, [true]) (by
    simp only [keyRelay, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_sample,
      ProbOracleComp.support_sample, keyStep, ite_true, ProbComp.eval_map,
      BitString.eval_sampleList]
    apply (PMF.mem_support_map_iff _ _ _).mpr
    exact ⟨[true], BitString.mem_support_uniformList_iff.mpr rfl, rfl⟩)
  exact Nat.not_succ_le_zero 0 growing

private theorem forward_key_handle (κ : ℕ) (C : Finset (Fin 1)) (q : Bool)
    (s : (keyRelay κ C).State) :
    (((compSim keyRelay (dummyAdversary 1 Bool Bool) κ C).handle q).run (PUnit.unit, s)) =
      (fun v => (v.1, (PUnit.unit, v.2))) <$> ProbOracleComp.sample (keyStep κ q s) := by
  change Equiv.prodAssoc _ _ _ <$> (keyRelay κ C).runFrom
    ((fun r => (r, PUnit.unit)) <$> ProbOracleComp.query (spec := netSpec Bool Bool) q) s = _
  erw [Machine.runFrom_map, Machine.runFrom_query, Functor.map_map]
  rfl

/-- Install and then read through the actual composite. Both replies expose the same sampled bit. -/
theorem keyRelay_twoCalls (κ : ℕ) (C : Finset (Fin 1)) :
    (compSim keyRelay (dummyAdversary 1 Bool Bool) κ C).runFrom
      (twoCalls true false) (PUnit.unit, []) =
      (fun key : List Bool => ((key.headD false, key.headD false), (PUnit.unit, key))) <$>
        ProbOracleComp.sample (spec := netSpec Bool Bool) (BitString.sampleList κ) := by
  unfold twoCalls
  erw [Machine.runFrom_bind, Machine.runFrom_query, forward_key_handle]
  simp only [keyStep, ↓reduceIte, ProbOracleComp.sample_map, Functor.map_map,
    bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query]
  erw [bind_map_left]
  conv_rhs => rw [map_eq_pure_bind]
  apply bind_congr
  intro key
  erw [forward_key_handle]
  simp [keyStep, BitString.sampleList]
  rfl

/-- The caller can see a true second reply at κ = 1. Resetting the simulator before the read
removes that event, even when the caller observes only the read reply. -/
theorem keyRelay_detectsReset (C : Finset (Fin 1)) :
    true ∈ OracleComp.support ((fun v => v.1.2) <$>
      (compSim keyRelay (dummyAdversary 1 Bool Bool) 1 C).runFrom
        (twoCalls true false) (PUnit.unit, [])) ∧
    true ∉ OracleComp.support (Prod.fst <$>
      (compSim keyRelay (dummyAdversary 1 Bool Bool) 1 C).runFrom
        (ProbOracleComp.query (spec := netSpec Bool Bool) false) (PUnit.unit, [])) := by
  constructor
  · rw [keyRelay_twoCalls]
    apply OracleComp.mem_supportWith_map_iff.mpr
    refine ⟨((true, true), (PUnit.unit, [true])), ?_, rfl⟩
    apply OracleComp.mem_supportWith_map_iff.mpr
    refine ⟨[true], ?_, rfl⟩
    change [true] ∈ OracleComp.support
      (ProbOracleComp.sample (spec := netSpec Bool Bool) (BitString.sampleList 1))
    rw [ProbOracleComp.support_sample, BitString.eval_sampleList]
    exact BitString.mem_support_uniformList_iff.mpr rfl
  · erw [Machine.runFrom_query, forward_key_handle]
    change true ∉ OracleComp.support (pure false : ProbOracleComp (netSpec Bool Bool) Bool)
    simp

end CslibFrontierTests.Crypto.UCPPTComposition

/-!
## Tests for `hybridSim` Strict-PPT and Reply-Bound Closure

Strict private `module` client (0 public declarations) exercising
`Cslib.Crypto.Protocols.UC.PPTCertificate.hybridSim`, `Adversary.IsPPT.hybridSim`, and
`Machine.IsReplyBounded.hybridSim` via a stateful `Bool`-toggling subroutine simulator
`toggleSubSim` lifted through `hybridSim`, verifying strict PPT, global reply bounds, and
behavioral pass-through vs. subroutine routing.
-/
namespace CslibFrontierTests.Crypto.UCPPTHybridSim

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Computational
  Cslib.Probability Turing.MultiTapeTM

/-! ### Shared word ports -/

private def msgPort : WordPort (List Bool) (List Bool) :=
  ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

private def unitPort : WordPort Unit Unit :=
  ⟨encUnit, Decoder.unit, encUnit, Decoder.unit⟩

private def boolPort : WordPort Bool Bool :=
  ⟨encBool, Decoder.bool, encBool, Decoder.bool⟩

private def echoPartyPort : WordPort (Fin 2 × List Bool) (Option (List Bool)) :=
  WordPort.party msgPort

private def bitPartyPort : WordPort (Fin 2 × Bool) (Option Bool) :=
  WordPort.party boolPort

private def bitNetPort : WordPort (RoutedNetQ 2 Bool Unit) (RoutedNetR Bool Unit) :=
  WordPort.sum bitPartyPort unitPort

/-! ### Stateful `hybridSim` simulator tests -/

/-- Stateful 1-bit subroutine simulator that flips its `Bool` state on every subroutine query and
answers `.inl (some s)`. -/
private def toggleSubSim :
    Adversary 2 (RoutedNetQ 2 Bool Unit) (RoutedNetR Bool Unit)
      (RoutedNetQ 2 Bool Unit) (RoutedNetR Bool Unit) :=
  fun _ _ =>
    { State := Bool
      init := pure false
      handle _ s := pure (.inl (some s), !s) }

private theorem toggleSubSim_isPPT : toggleSubSim.IsPPT bitNetPort bitNetPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hst : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      Decoder.bool.decode x.2.2) EArg encBool :=
    Decoder.bool.computableInPolyTime.comp (by unfold EArg encHandlerCall; fun_prop)
  have hrep : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      bitNetPort.reply (.inl (some (Decoder.bool.decode x.2.2)))) EArg encBits :=
    ((ComputableInPolyTime.sumInl bitPartyPort.reply unitPort.reply).comp
      ((ComputableInPolyTime.optionSome encBool).comp hst)).encoding_comp
  have hnext : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      encBool (!(Decoder.bool.decode x.2.2))) EArg encBits :=
    (ComputableInPolyTime.bool_not.comp hst).encoding_comp
  refine ⟨{
    codec := fun _ _ => ⟨encBool, Decoder.bool.decode, Decoder.bool.decode_enc⟩
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
      (encBool false)).isPPTOn
    handle := (hrep.prod hnext).isPPTOn.isOraclePPTOn.congr fun x _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        simp only [wordHandle, toggleSubSim, WordInterface.net, StateT.run,
          ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, ProbOracleComp.sample_pure]
        exact (map_pure _ _).symm)
    normalize := (Decoder.bool.computableInPolyTime.comp
      (ComputableInPolyTime.snd _ _)).encoding_comp
    growth _ _ := 0
    growth_poly := PolyBounded.const 0
    preserve _ _ _ _ hout := by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hout
      exact Nat.le_refl _ }⟩

private theorem toggleSubSim_isReplyBounded :
    Machine.IsReplyBounded toggleSubSim (WordInterface.net bitNetPort)
      (WordInterface.net bitNetPort) :=
  ⟨fun _ => 3, PolyBounded.const 3, fun _ _ s x hx => by
    let s' : Bool := s
    simp only [toggleSubSim, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_pure] at hx
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    change (bitNetPort.reply (.inl (some s'))).length ≤ 3
    dsimp only [bitNetPort, WordPort.sum, bitPartyPort, WordPort.party, boolPort]
    cases s' <;> decide⟩

/-- `Adversary.IsPPT.hybridSim` and `Machine.IsReplyBounded.hybridSim` certify `hybridSim
toggleSubSim` on the composed outer port, while pass-through queries preserve `toggleSubSim`'s
`Bool` state and subroutine queries flip it. -/
example :
    (hybridSim (In := List Bool) (Out := List Bool) (NetQ := Unit) (NetR := Unit)
        toggleSubSim).IsPPT
      (outerNetPort echoPartyPort unitPort bitPartyPort unitPort)
      (outerNetPort echoPartyPort unitPort bitPartyPort unitPort) ∧
    Machine.IsReplyBounded
      (hybridSim (In := List Bool) (Out := List Bool) (NetQ := Unit) (NetR := Unit) toggleSubSim)
      (WordInterface.net (outerNetPort echoPartyPort unitPort bitPartyPort unitPort))
      (WordInterface.net (outerNetPort echoPartyPort unitPort bitPartyPort unitPort)) ∧
    (((hybridSim (In := List Bool) (Out := List Bool) (NetQ := Unit) (NetR := Unit)
        toggleSubSim 0 ∅).handle (Sum.inr (Sum.inr (Sum.inr ())))).run false =
      pure (Sum.inr (Sum.inr (Sum.inl (some false))), true)) ∧
    (((hybridSim (In := List Bool) (Out := List Bool) (NetQ := Unit) (NetR := Unit)
        toggleSubSim 0 ∅).handle (Sum.inr (Sum.inl ()))).run false =
      (fun r => (outerReply r, false)) <$> queryNet (Sum.inr (Sum.inl ()))) :=
  ⟨toggleSubSim_isPPT.hybridSim echoPartyPort unitPort,
   toggleSubSim_isReplyBounded.hybridSim echoPartyPort unitPort,
   rfl,
   (StateT.run_lift _ _).trans ((bind_pure_comp _ _).trans (Functor.map_map _ _ _))⟩

/- `toggleSubSim` composes with a steady adversary, before and after lifting that adversary past the
outer network, using only the strict-PPT certificate of `toggleSubSim`. -/
example :
    (compSim toggleSubSim (dummyAdversary 2 _ _)).IsPPT bitNetPort bitNetPort ∧
      SteadyAdversaryAdmissible (outerNetPort echoPartyPort unitPort bitPartyPort unitPort)
        (outerNetPort echoPartyPort unitPort bitPartyPort unitPort)
        (hybridSim (dummyAdversary 2 _ _)) :=
  ⟨(steadyAdversaryAdmissible_dummy 2 bitNetPort).isPPT_compSim toggleSubSim_isPPT,
    (steadyAdversaryAdmissible_dummy 2 bitNetPort).hybridSim echoPartyPort unitPort⟩

/-- Word-interface cap-boundary check for `subNetPortMap`: truncating a composed outer reply
before both `true` routing tags yields the default subroutine reply `.inl none`, while keeping both
tags exposes and decodes the inner payload cleanly. -/
example :
    let outerPort := outerNetPort echoPartyPort unitPort bitPartyPort unitPort
    let pm := subNetPortMap echoPartyPort unitPort bitPartyPort unitPort
    let payload := bitNetPort.reply (.inl (some true))
    let outerWord := outerPort.reply (.inr (.inr (.inl (some true))))
    pm.replyMap () (List.take 1 outerWord) = bitNetPort.reply (.inl none) ∧
    (WordInterface.net bitNetPort).decodeReply (.inr ())
        (pm.replyMap () (List.take 1 outerWord)) =
      .inl none ∧
    pm.replyMap () (List.take outerWord.length outerWord) = payload ∧
    (WordInterface.net bitNetPort).decodeReply (.inr ())
        (pm.replyMap () (List.take outerWord.length outerWord)) =
      .inl (some true) := by
  intro outerPort pm payload outerWord
  have hfull : List.take outerWord.length outerWord = outerWord :=
    List.take_of_length_le (Nat.le_refl _)
  refine ⟨rfl, ?_, ?_, ?_⟩
  · exact bitNetPort.replyDecoder.decode_enc (.inl none)
  · rw [hfull]; rfl
  · rw [hfull]; exact bitNetPort.replyDecoder.decode_enc (.inl (some true))

end CslibFrontierTests.Crypto.UCPPTHybridSim

/-!
## Authenticated GMW over committed AND and string oblivious transfer

`authGMW2WordProtocolOfHComAnd` replaces the `fHComMulWord` calls of the two-party
authenticated-GMW hybrid by the protocol over `fHComAndWord` and `fMulOTWord`. The tests pin its
routed network encoding, instantiate every certificate and emulation theorem at a growing capacity,
and check that a zero-state `RuntimeBudget` is rejected.
-/

namespace CslibFrontierTests.Crypto.UCAuthGMW2OfHComAnd

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Growing capacity used by the tests. -/
def cap (κ : ℕ) : ℕ := 2 * κ + 6

theorem cap_computable : ComputableInPolyTime cap encUnary encNat := by
  unfold cap
  realize_ppt

theorem cap_polynomiallyBounded : PolynomiallyBounded cap := by
  unfold cap
  fun_prop

/-- Dummy adversary at the routed network port of the composed protocol. -/
abbrev dummy : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
    AuthGMW2OfHComAndNetQ AuthGMW2OfHComAndNetR
    (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHComAndNetQ)
    (RoutedNetR AuthGMWOutput AuthGMW2OfHComAndNetR) := dummyAdversary 2 _ _

/-- Environment that outputs the first bit of its auxiliary input. -/
def headEnv : Environment 2 (AuthGMWInput 2) AuthGMWOutput
    (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHComAndNetQ)
    (RoutedNetR AuthGMWOutput AuthGMW2OfHComAndNetR) :=
  fun _ z => pure (z.headD false)

theorem headEnv_isPPT : headEnv.IsPPT (authGMWPartyPort 2) authGMW2OfHComAndRealNetPort := by
  have hhead : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
      encEnvParam encBool := by
    realize_ppt
  exact hhead.isOraclePPTOn.congr fun _ _ _ _ => rfl

/- Multiplication-layer commands, outer scheduling commands, and acknowledgements carry one routing
tag per composition layer, and the total decoder recovers the outer command. -/
example :
    authGMW2OfHComAndRealNetPort.query (.inr (.inr (.inr (.outer (.initR 0))))) =
        [true, true, true, false, false, false, false] ∧
      authGMW2OfHComAndRealNetPort.reply (.inr (.inr (.inr (.inl .ack)))) =
        [true, true, true, false, true] ∧
      authGMW2OfHComAndRealNetPort.queryDecoder.decode
        (authGMW2OfHComAndRealNetPort.query (.inr (.inl .abort))) = .inr (.inl .abort) :=
  ⟨by decide +kernel, by decide +kernel, rfl⟩

/- Total round trip of the composed real-network port, including subroutine session queries. -/
example (q : RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHComAndNetQ) :
    authGMW2OfHComAndRealNetPort.queryDecoder.decode (authGMW2OfHComAndRealNetPort.query q) = q :=
  authGMW2OfHComAndRealNetPort.queryDecoder.decode_enc q

/- Protocol, dummy simulator, and simulator against the dummy adversary are strict PPT. -/
example :
    (authGMW2WordProtocolOfHComAnd cap).IsPPT
        (authGMWPartyPort 2) authGMW2OfHComAndCompNetPort ∧
      (authGMW2WordSimOfHComAnd cap).IsPPT
        (authGMWIdealNetPort 2) authGMW2OfHComAndRealNetPort ∧
      (compSim (authGMW2WordSimOfHComAnd cap) dummy).IsPPT
        (authGMWIdealNetPort 2) authGMW2OfHComAndRealNetPort :=
  ⟨authGMW2WordProtocolOfHComAnd_isPPT cap_computable,
    authGMW2WordSimOfHComAnd_isPPT cap_computable,
    isPPT_compSim_authGMW2WordSimOfHComAnd cap_computable authGMW2OfHComAndSource_eligible_dummy.2⟩

/- Both asymptotic emulation theorems and the dummy-adversary closeness hold at `cap`. -/
example {Q R : Type} (control : WordPort Q R) (C : Finset (Fin 2)) :
    Computational.EmulatesOn (authGMWPartyPort 2) control (authGMW2OfHComAndSource control)
        (authGMW2Target Q R) (authGMW2WordProtocolOfHComAnd cap) (fAuthGMWWord 2 cap).toProtocol ∧
      Computational.EmulatesOn (authGMWPartyPort 2) control (authGMW2OfHComAndSource control)
        (authGMW2Target Q R) (authGMW2WordProtocolOfHComAnd cap) (fAuthGMW 2 cap).toProtocol ∧
      Computational.Close (exec (authGMW2WordProtocolOfHComAnd cap) dummy C headEnv)
        (exec (fAuthGMWWord 2 cap).toProtocol (authGMW2WordSimOfHComAnd cap) C headEnv) :=
  ⟨authGMW2OfHComAnd_emulatesOn_fAuthGMWWord_of_syncBarrier cap_computable
      cap_polynomiallyBounded _,
    authGMW2OfHComAnd_emulatesOn_of_syncBarrier cap_computable cap_polynomiallyBounded _,
    (authGMW2OfHComAndDummyWitness_of_syncBarrier cap_computable cap_polynomiallyBounded).close C _
      ⟨headEnv_isPPT, trivial⟩⟩

/- Concrete emulation: a polynomial schedule of runtime budgets admits the environment together with
a sampler of growing output length, and the simulator meets the statistical bound at each budget. -/
example (C : Finset (Fin 2)) :
    let port := authGMW2OfHComAndRealNetPort
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    ∃ S, ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
        ∀ κ, (authGMW2OfHComAndRuntimeSource port).tester κ (budget κ) dummy C headEnv draw ∧
          Game.advantage
            (Computational.sampled
              (exec (authGMW2WordProtocolOfHComAnd cap) dummy C headEnv) draw κ)
            (Computational.sampled (exec (fAuthGMWWord 2 cap).toProtocol S C headEnv) draw κ) ≤
              (authGMW2MulCap cap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  intro port draw
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule headEnv_isPPT hdraw (fun _ => 0) (.const 0)
  obtain ⟨S, w⟩ := authGMW2OfHComAnd_concreteEmulates_of_syncBarrier cap_computable port dummy
    authGMW2OfHComAndSource_eligible_dummy
  refine ⟨S, budget, hpoly, fun κ => ?_⟩
  have ht : (authGMW2OfHComAndRuntimeSource port).tester κ (budget κ) dummy C headEnv draw :=
    ⟨trivial, Nat.zero_le _, hrun κ⟩
  exact ⟨ht, w.bound κ (budget κ) C headEnv draw ht⟩

/- The error vanishes when nobody or everybody is corrupted, already at capacity `0`. -/
example (z : List Bool) :
    (exec (authGMW2WordProtocolOfHComAnd fun _ => 0) dummy ∅ headEnv 0 z).eval =
        (exec (fAuthGMWWord 2 fun _ => 0).toProtocol
          (authGMW2WordSimOfHComAnd fun _ => 0) ∅ headEnv 0 z).eval ∧
      (exec (authGMW2WordProtocolOfHComAnd cap) dummy {0, 1} headEnv 5 z).eval =
        (exec (fAuthGMWWord 2 cap).toProtocol
          (authGMW2WordSimOfHComAnd cap) {0, 1} headEnv 5 z).eval :=
  ⟨eval_exec_authGMW2WordProtocolOfHComAnd_eq _ (by decide) headEnv 0 z,
    eval_exec_authGMW2WordProtocolOfHComAnd_eq cap (by decide) headEnv 5 z⟩

/- The concrete source profile rejects a zero-state runtime budget for every environment. -/
example {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfHComAndNetQ AuthGMW2OfHComAndNetR Q R) (C : Finset (Fin 2))
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R) (draw : Computational.Sampler) :
    ¬ (authGMW2OfHComAndRuntimeSource control).tester 0
      ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ A C Z draw :=
  fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun

/- Superpolynomial binary capacities keep the strict-PPT certificates and concrete emulation. -/
example {Q R : Type} (control : WordPort Q R) :
    (authGMW2WordProtocolOfHComAnd fun κ => 2 ^ κ).IsPPT
        (authGMWPartyPort 2) authGMW2OfHComAndCompNetPort ∧
      Computational.ConcreteEmulates (authGMW2OfHComAndRuntimeSource control)
        (authGMW2RuntimeTarget control) (authGMW2WordProtocolOfHComAnd fun κ => 2 ^ κ)
        (fAuthGMWWord 2 fun κ => 2 ^ κ).toProtocol (fun _ b => b)
        (fun κ _ => (authGMW2MulCap (fun κ => 2 ^ κ) κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  ⟨authGMW2WordProtocolOfHComAnd_isPPT .binary_two_pow,
    authGMW2OfHComAnd_concreteEmulates_of_syncBarrier .binary_two_pow control⟩

end CslibFrontierTests.Crypto.UCAuthGMW2OfHComAnd

/-!
## Two-party malicious GMW over committed AND and string oblivious transfer

`maliciousGMW2WordProtocolOfHComAnd` composes `maliciousGMWAuthHybrid` with
`authGMW2WordProtocolOfHComAnd` to realize `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` directly
over `fHComAndWord` and `fMulOTWord`. The tests instantiate a closed concrete two-party circuit,
verify the routed port encoding, prove `0 < err < 1` at `κ = 12`, exercise `dummyAdversary`
eligibility, strict-PPT certificates, concrete `RuntimeBudget` and asymptotic emulation across all
four static corruption sets, exact zero error when both parties share corruption status, and
zero-state `RuntimeBudget` rejection.
-/

namespace CslibFrontierTests.Crypto.UCMaliciousGMW2OfHComAnd

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
  Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Closed two-party, one-bit test circuit computing `(x₀ ∧ x₁, x₀ ∨ x₁)`. -/
def andOrCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) :=
  { size := 2
    program :=
      .gate
        (.gate .empty ⟨.and, fun | 0 => .input 0 | 1 => .input 1⟩)
        ⟨.or, fun | 0 => .input 0 | 1 => .input 1⟩
    outputs := fun | 0 => .gate ⟨0, by decide⟩ | 1 => .gate ⟨1, by decide⟩ }

/-- Dummy adversary at the routed real-network port of `maliciousGMW2WordProtocolOfHComAnd 1 1`. -/
abbrev dummy : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
    MaliciousGMW2OfHComAndNetQ MaliciousGMW2OfHComAndNetR
    (RoutedNetQ 2 (SFEInput (BitString 1)) MaliciousGMW2OfHComAndNetQ)
    (RoutedNetR (SFEOutput (BitString 1)) MaliciousGMW2OfHComAndNetR) :=
  dummyAdversary 2 _ _

/-- Environment outputting the first bit of its auxiliary input. -/
def headEnv : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
    (RoutedNetQ 2 (SFEInput (BitString 1)) MaliciousGMW2OfHComAndNetQ)
    (RoutedNetR (SFEOutput (BitString 1)) MaliciousGMW2OfHComAndNetR) :=
  fun _ z => pure (z.headD false)

theorem headEnv_isPPT :
    headEnv.IsPPT (sfePartyPort 2 1 1) (maliciousGMW2WordOfHComAndRealNetPort 1 1) := by
  have hhead : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
      encEnvParam encBool := by
    realize_ppt
  exact hhead.isOraclePPTOn.congr fun _ _ _ _ => rfl

/- Routed network query encoding pin and total decoder round-trip. -/
example (q : RoutedNetQ 2 (SFEInput (BitString 1)) MaliciousGMW2OfHComAndNetQ) :
    (maliciousGMW2WordOfHComAndRealNetPort 1 1).query
        (.inr (.inr (.inr (.inr (.inr (.outer (.initR 0))))))) =
        [true, true, true, true, true, false, false, false, false] ∧
      (maliciousGMW2WordOfHComAndRealNetPort 1 1).queryDecoder.decode
        ((maliciousGMW2WordOfHComAndRealNetPort 1 1).query q) = q :=
  ⟨by decide +kernel,
    (maliciousGMW2WordOfHComAndRealNetPort 1 1).queryDecoder.decode_enc q⟩

/- Concrete non-vacuous error bound at `κ = 12` on `andOrCircuit` (`gmwCapVal = 14`,
`authGMW2MulCap = 85`, `err = 85 * 14 / 8192 = 1190 / 8192 ∈ (0, 1)`). -/
example :
    let err : ℝ≥0 :=
      (authGMW2MulCap (gmwCap 2 1 1 andOrCircuit) 12 : ℝ≥0) * ((12 + 2 : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (12 + 1)
    0 < err ∧ err < 1 := by
  intro err
  have hcap : authGMW2MulCap (gmwCap 2 1 1 andOrCircuit) 12 = 85 := by
    rw [authGMW2MulCap, gmwCap, gmwCapVal_eq, gmwOutBase_eq]
    decide
  have herr : err = ((1190 : ℕ) : ℝ≥0) / ((8192 : ℕ) : ℝ≥0) := by
    dsimp only [err]
    rw [hcap]
    push_cast
    rw [inv_pow, ← div_eq_mul_inv]
    norm_num
  rw [herr]
  exact ⟨div_pos (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide)),
    (div_lt_one (Nat.cast_pos.mpr (by decide))).mpr (Nat.cast_lt.mpr (by decide))⟩

/- Dummy-adversary eligibility, strict-PPT certificates, asymptotic emulation, and closeness on
`andOrCircuit` across all four static corruption sets. -/
example {Q R : Type} (control : WordPort Q R) (Cset : Finset (Fin 2)) :
    (maliciousGMW2WordOfHComAndSource 1 1
        (maliciousGMW2WordOfHComAndRealNetPort 1 1)).Eligible
        (maliciousGMW2WordOfHComAndRealNetPort 1 1) dummy ∧
      (maliciousGMW2WordProtocolOfHComAnd 1 1 andOrCircuit).IsPPT
        (sfePartyPort 2 1 1) maliciousGMW2WordOfHComAndCompNetPort ∧
      (maliciousGMW2WordDummySimOfHComAnd 1 1 andOrCircuit).IsPPT
        (gmwAuthIdealNetPort 2 1 1) (maliciousGMW2WordOfHComAndRealNetPort 1 1) ∧
      (compSim (maliciousGMW2WordDummySimOfHComAnd 1 1 andOrCircuit) dummy).IsPPT
        (gmwAuthIdealNetPort 2 1 1) (maliciousGMW2WordOfHComAndRealNetPort 1 1) ∧
      Computational.EmulatesOn (sfePartyPort 2 1 1) control
        (maliciousGMW2WordOfHComAndSource 1 1 control) (maliciousGMWAuthTarget 2 1 1 Q R)
        (maliciousGMW2WordProtocolOfHComAnd 1 1 andOrCircuit)
        (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol ∧
      Computational.Close
        (exec (maliciousGMW2WordProtocolOfHComAnd 1 1 andOrCircuit) dummy Cset headEnv)
        (exec (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol
          (maliciousGMW2WordDummySimOfHComAnd 1 1 andOrCircuit) Cset headEnv) :=
  ⟨maliciousGMW2WordOfHComAndSource_eligible_dummy 1 1,
    maliciousGMW2WordProtocolOfHComAnd_isPPT_of_fixedFinite 1 1 andOrCircuit,
    maliciousGMW2WordDummySimOfHComAnd_isPPT_of_fixedFinite 1 1 andOrCircuit,
    isPPT_compSim_maliciousGMW2WordSimOfHComAnd_of_fixedFinite 1 1 andOrCircuit
      (maliciousGMW2WordOfHComAndSource_eligible_dummy 1 1).2,
    maliciousGMW2WordOfHComAnd_emulatesOn_of_syncBarrier andOrCircuit control,
    (maliciousGMW2WordOfHComAndDummyWitness_of_syncBarrier andOrCircuit).close Cset headEnv
      ⟨headEnv_isPPT, trivial⟩⟩

/- Concrete `RuntimeBudget` emulation along a polynomial schedule with growing sampler output. -/
example (Cset : Finset (Fin 2)) :
    let port := maliciousGMW2WordOfHComAndRealNetPort 1 1
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    ∃ S, ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
        ∀ κ, (maliciousGMW2WordOfHComAndRuntimeSource 1 1 port).tester κ (budget κ)
            dummy Cset headEnv draw ∧
          Game.advantage
            (Computational.sampled
              (exec (maliciousGMW2WordProtocolOfHComAnd 1 1 andOrCircuit) dummy Cset headEnv)
              draw κ)
            (Computational.sampled
              (exec (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol S
                Cset headEnv) draw κ) ≤
            (authGMW2MulCap (gmwCap 2 1 1 andOrCircuit) κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) *
              (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  intro port draw
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule headEnv_isPPT hdraw (fun _ => 0) (.const 0)
  obtain ⟨S, w⟩ := maliciousGMW2WordOfHComAnd_concreteEmulates_of_syncBarrier andOrCircuit port
    dummy (maliciousGMW2WordOfHComAndSource_eligible_dummy 1 1)
  refine ⟨S, budget, hpoly, fun κ => ?_⟩
  have ht : (maliciousGMW2WordOfHComAndRuntimeSource 1 1 port).tester κ (budget κ) dummy Cset
      headEnv draw :=
    ⟨trivial, Nat.zero_le _, hrun κ⟩
  exact ⟨ht, w.bound κ (budget κ) Cset headEnv draw ht⟩

/- Exact zero error when both parties are honest or both are corrupted. -/
example (z : List Bool) :
    (exec (maliciousGMW2WordProtocolOfHComAnd 1 1 andOrCircuit) dummy ∅ headEnv 0 z).eval =
        (exec (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol
          (maliciousGMW2WordDummySimOfHComAnd 1 1 andOrCircuit) ∅ headEnv 0 z).eval ∧
      (exec (maliciousGMW2WordProtocolOfHComAnd 1 1 andOrCircuit) dummy {0, 1} headEnv 12
          z).eval =
        (exec (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol
          (maliciousGMW2WordDummySimOfHComAnd 1 1 andOrCircuit) {0, 1} headEnv 12 z).eval :=
  ⟨eval_exec_maliciousGMW2WordProtocolOfHComAnd_eq 1 1 andOrCircuit (by decide) headEnv 0 z,
    eval_exec_maliciousGMW2WordProtocolOfHComAnd_eq 1 1 andOrCircuit (by decide) headEnv 12 z⟩

/- Zero-state `RuntimeBudget` rejection across all adversaries, environments, and samplers. -/
example {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      MaliciousGMW2OfHComAndNetQ MaliciousGMW2OfHComAndNetR Q R)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R)
    (draw : Computational.Sampler) :
    ¬ (maliciousGMW2WordOfHComAndRuntimeSource 1 1 control).tester 0
      ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ A Cset Z draw :=
  fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun

end CslibFrontierTests.Crypto.UCMaliciousGMW2OfHComAnd

/-!
## Two-party malicious GMW over homomorphic commitments and string oblivious transfer

`maliciousGMW2WordProtocolOfHCom2` composes `maliciousGMWAuthHybrid` with
`authGMW2WordProtocolOfHCom2` to emulate `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` directly
over `fHCom2Word` and `fMulOTWord`. The tests reuse `andOrCircuit` to verify routed network port
round-trips across both `fHCom2Word` and `fMulOTWord` layers, prove concrete `0 < err < 1` and
strict tightening at equal corruption status (`∅` and `{0, 1}`) at `κ = 20`, check
`Negligible`, dummy-adversary eligibility, fixed-instance strict-PPT certificates, concrete
`RuntimeBudget` and asymptotic emulation across all four static corruption sets, and zero-state
`RuntimeBudget` rejection.
-/

namespace CslibFrontierTests.Crypto.UCMaliciousGMW2OfHCom2

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
  Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Closed two-party, one-bit test circuit reused from `UCMaliciousGMW2OfHComAnd`. -/
abbrev andOrCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) :=
  UCMaliciousGMW2OfHComAnd.andOrCircuit

/-- Dummy adversary at the routed real-network port of `maliciousGMW2WordProtocolOfHCom2 1 1`. -/
abbrev dummy : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
    MaliciousGMW2OfHCom2NetQ MaliciousGMW2OfHCom2NetR
    (RoutedNetQ 2 (SFEInput (BitString 1)) MaliciousGMW2OfHCom2NetQ)
    (RoutedNetR (SFEOutput (BitString 1)) MaliciousGMW2OfHCom2NetR) :=
  dummyAdversary 2 _ _

/-- Environment outputting the first bit of its auxiliary input. -/
def headEnv : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
    (RoutedNetQ 2 (SFEInput (BitString 1)) MaliciousGMW2OfHCom2NetQ)
    (RoutedNetR (SFEOutput (BitString 1)) MaliciousGMW2OfHCom2NetR) :=
  fun _ z => pure (z.headD false)

theorem headEnv_isPPT :
    headEnv.IsPPT (sfePartyPort 2 1 1) (maliciousGMW2WordOfHCom2RealNetPort 1 1) := by
  have hhead : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
      encEnvParam encBool := by
    realize_ppt
  exact hhead.isOraclePPTOn.congr fun _ _ _ _ => rfl

/- Routed network port round-trips on outer scheduling, `fHCom2Word` (session `0`), and `fMulOTWord`
(session `1`) queries, plus total decoder round-trip. -/
example (q : RoutedNetQ 2 (SFEInput (BitString 1)) MaliciousGMW2OfHCom2NetQ) :
    let port := maliciousGMW2WordOfHCom2RealNetPort 1 1
    let qHCom2 : RoutedNetQ 2 (SFEInput (BitString 1)) MaliciousGMW2OfHCom2NetQ :=
      .inr (.inr (.inr (.inr (.inr (.sub 0 (.inr (.inr (.inl (0, .commit 2 true)))))))))
    let qOT : RoutedNetQ 2 (SFEInput (BitString 1)) MaliciousGMW2OfHCom2NetQ :=
      .inr (.inr (.inr (.inr (.inr (.sub 1 (.inr (⟨⟨⟨0, 0, 0, 0⟩, 0, 0⟩, .query⟩ :
        SubSessionBackdoor MulOTSID OTBackdoor)))))))
    port.queryDecoder.decode (port.query qHCom2) = qHCom2 ∧
      port.queryDecoder.decode (port.query qOT) = qOT ∧
      port.queryDecoder.decode (port.query q) = q :=
  ⟨Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _⟩

/- Concrete non-vacuous error bound at `κ = 20` on `andOrCircuit` (`0 < err < 1`, strictly
tightened when `0 ∈ Cset ↔ 1 ∈ Cset`), `Negligible`, and pointwise advantage bounds across
corruption sets. -/
example {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      MaliciousGMW2OfHCom2NetQ MaliciousGMW2OfHCom2NetR Q R)
    (Z : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R)
    (z : List Bool) :
    let err := hComMulOfHCom2Err (authGMW2MulCap (gmwCap 2 1 1 andOrCircuit)) 20
    let andErr :=
      (mulExtCap (authGMW2MulCap (gmwCap 2 1 1 andOrCircuit)) 20 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 20
    (0 < andErr ∧ andErr < err ∧ err < 1) ∧
      Negligible (hComMulOfHCom2Err (authGMW2MulCap (gmwCap 2 1 1 andOrCircuit))) ∧
      advantage (maliciousGMW2WordProtocolOfHCom2 1 1 andOrCircuit)
        (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol
        dummy (maliciousGMW2WordDummySimOfHCom2 1 1 andOrCircuit) ∅ headEnv 20 z ≤ andErr ∧
      advantage (maliciousGMW2WordProtocolOfHCom2 1 1 andOrCircuit)
        (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol
        dummy (maliciousGMW2WordDummySimOfHCom2 1 1 andOrCircuit) {0, 1} headEnv 20 z ≤ andErr ∧
      advantage (maliciousGMW2WordProtocolOfHCom2 1 1 andOrCircuit)
        (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol
        A (compSim (maliciousGMW2WordDummySimOfHCom2 1 1 andOrCircuit) A) {0} Z 20 z < 1 ∧
      advantage (maliciousGMW2WordProtocolOfHCom2 1 1 andOrCircuit)
        (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol
        A (compSim (maliciousGMW2WordDummySimOfHCom2 1 1 andOrCircuit) A) {1} Z 20 z < 1 := by
  intro err andErr
  have hcap : authGMW2MulCap (gmwCap 2 1 1 andOrCircuit) 20 = 85 := by
    rw [authGMW2MulCap, gmwCap, gmwCapVal_eq, gmwOutBase_eq]
    decide
  have herr : 0 < andErr ∧ andErr < err ∧ err < 1 := by
    norm_num [err, andErr, hComMulOfHCom2Err, mulExtCap, mulSlotStride, mulCheckReps, mulOTLen,
      hcap]
  refine ⟨herr, negligible_maliciousGMW2WordOfHCom2Err 1 1 andOrCircuit,
    advantage_maliciousGMW2WordOfHCom2_dummy_le_of_iff 1 1 andOrCircuit (by decide) headEnv 20 z,
    advantage_maliciousGMW2WordOfHCom2_dummy_le_of_iff 1 1 andOrCircuit (by decide) headEnv 20 z,
    (advantage_maliciousGMW2WordOfHCom2_compSim_le 1 1 andOrCircuit A {0} Z 20 z).trans_lt
      herr.2.2,
    (advantage_maliciousGMW2WordOfHCom2_compSim_le 1 1 andOrCircuit A {1} Z 20 z).trans_lt
      herr.2.2⟩

/- Dummy-adversary eligibility, strict-PPT certificates, asymptotic emulation, and closeness on
`andOrCircuit` across all four static corruption sets. -/
example {Q R : Type} (control : WordPort Q R) (Cset : Finset (Fin 2)) :
    (maliciousGMW2WordOfHCom2Source 1 1
        (maliciousGMW2WordOfHCom2RealNetPort 1 1)).Eligible
        (maliciousGMW2WordOfHCom2RealNetPort 1 1) dummy ∧
      (maliciousGMW2WordProtocolOfHCom2 1 1 andOrCircuit).IsPPT
        (sfePartyPort 2 1 1) maliciousGMW2WordOfHCom2CompNetPort ∧
      (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).IsPPT
        (sfePartyPort 2 1 1) (sfeBackPort 2) ∧
      (maliciousGMW2WordDummySimOfHCom2 1 1 andOrCircuit).IsPPT
        (gmwAuthIdealNetPort 2 1 1) (maliciousGMW2WordOfHCom2RealNetPort 1 1) ∧
      (compSim (maliciousGMW2WordDummySimOfHCom2 1 1 andOrCircuit) dummy).IsPPT
        (gmwAuthIdealNetPort 2 1 1) (maliciousGMW2WordOfHCom2RealNetPort 1 1) ∧
      Computational.EmulatesOn (sfePartyPort 2 1 1) control
        (maliciousGMW2WordOfHCom2Source 1 1 control) (maliciousGMWAuthTarget 2 1 1 Q R)
        (maliciousGMW2WordProtocolOfHCom2 1 1 andOrCircuit)
        (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol ∧
      Computational.Close
        (exec (maliciousGMW2WordProtocolOfHCom2 1 1 andOrCircuit) dummy Cset headEnv)
        (exec (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol
          (maliciousGMW2WordDummySimOfHCom2 1 1 andOrCircuit) Cset headEnv) ∧
      Computational.Close
        (exec (maliciousGMW2WordProtocolOfHCom2 1 1 andOrCircuit) dummy Cset headEnv)
        (exec (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol
          (compSim (maliciousGMW2WordDummySimOfHCom2 1 1 andOrCircuit) dummy) Cset headEnv) :=
  let hD := maliciousGMW2WordOfHCom2Source_eligible_dummy 1 1
  ⟨hD,
    maliciousGMW2WordProtocolOfHCom2_isPPT_of_fixedFinite 1 1 andOrCircuit,
    fsfe_circuitFunctionality_isPPT_of_fixedFinite 2 1 1 andOrCircuit,
    maliciousGMW2WordDummySimOfHCom2_isPPT_of_fixedFinite 1 1 andOrCircuit,
    isPPT_compSim_maliciousGMW2WordSimOfHCom2_of_fixedFinite 1 1 andOrCircuit hD.2,
    maliciousGMW2WordOfHCom2_emulatesOn_of_syncBarrier andOrCircuit control,
    (maliciousGMW2WordOfHCom2DummyWitness_of_syncBarrier andOrCircuit).close Cset headEnv
      ⟨headEnv_isPPT, trivial⟩,
    (maliciousGMW2WordOfHCom2Witness_of_syncBarrier andOrCircuit _ hD).close Cset headEnv
      ⟨headEnv_isPPT, trivial⟩⟩

/- Concrete `RuntimeBudget` emulation along a polynomial schedule with growing sampler for both
`maliciousGMW2WordOfHCom2DummyConcreteWitness_of_syncBarrier` and
`maliciousGMW2WordOfHCom2_concreteEmulates_of_syncBarrier`, with advantage strictly below `1` at
`κ = 20`. -/
example (Cset : Finset (Fin 2)) :
    let port := maliciousGMW2WordOfHCom2RealNetPort 1 1
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    ∃ S, ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
        (∀ κ, (maliciousGMW2WordOfHCom2RuntimeSource 1 1 port).tester κ (budget κ)
            dummy Cset headEnv draw ∧
          Game.advantage
            (Computational.sampled
              (exec (maliciousGMW2WordProtocolOfHCom2 1 1 andOrCircuit) dummy Cset headEnv)
              draw κ)
            (Computational.sampled
              (exec (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol
                (maliciousGMW2WordDummySimOfHCom2 1 1 andOrCircuit) Cset headEnv) draw κ) ≤
            hComMulOfHCom2Err (authGMW2MulCap (gmwCap 2 1 1 andOrCircuit)) κ ∧
          Game.advantage
            (Computational.sampled
              (exec (maliciousGMW2WordProtocolOfHCom2 1 1 andOrCircuit) dummy Cset headEnv)
              draw κ)
            (Computational.sampled
              (exec (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol S
                Cset headEnv) draw κ) ≤
            hComMulOfHCom2Err (authGMW2MulCap (gmwCap 2 1 1 andOrCircuit)) κ) ∧
        Game.advantage
          (Computational.sampled
            (exec (maliciousGMW2WordProtocolOfHCom2 1 1 andOrCircuit) dummy Cset headEnv)
            draw 20)
          (Computational.sampled
            (exec (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol S
              Cset headEnv) draw 20) < 1 := by
  intro port draw
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule headEnv_isPPT hdraw (fun _ => 0) (.const 0)
  have wd := maliciousGMW2WordOfHCom2DummyConcreteWitness_of_syncBarrier andOrCircuit
  obtain ⟨S, w⟩ := maliciousGMW2WordOfHCom2_concreteEmulates_of_syncBarrier andOrCircuit port
    dummy (maliciousGMW2WordOfHCom2Source_eligible_dummy 1 1)
  have hcap : authGMW2MulCap (gmwCap 2 1 1 andOrCircuit) 20 = 85 := by
    rw [authGMW2MulCap, gmwCap, gmwCapVal_eq, gmwOutBase_eq]
    decide
  refine ⟨S, budget, hpoly, fun κ => ?_, ?_⟩
  · have ht : (maliciousGMW2WordOfHCom2RuntimeSource 1 1 port).tester κ (budget κ) dummy Cset
        headEnv draw :=
      ⟨trivial, Nat.zero_le _, hrun κ⟩
    exact ⟨ht, wd.bound κ (budget κ) Cset headEnv draw ht,
      w.bound κ (budget κ) Cset headEnv draw ht⟩
  · have ht20 : (maliciousGMW2WordOfHCom2RuntimeSource 1 1 port).tester 20 (budget 20) dummy Cset
        headEnv draw :=
      ⟨trivial, Nat.zero_le _, hrun 20⟩
    refine (w.bound 20 (budget 20) Cset headEnv draw ht20).trans_lt ?_
    norm_num [hComMulOfHCom2Err, mulExtCap, mulSlotStride, mulCheckReps, mulOTLen, hcap]

/- Zero-state `RuntimeBudget` rejection across all adversaries, environments, and samplers. -/
example {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      MaliciousGMW2OfHCom2NetQ MaliciousGMW2OfHCom2NetR Q R)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R)
    (draw : Computational.Sampler) :
    ¬ (maliciousGMW2WordOfHCom2RuntimeSource 1 1 control).tester 0
      ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ A Cset Z draw :=
  fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun

end CslibFrontierTests.Crypto.UCMaliciousGMW2OfHCom2

/-!
## Execution-capped emulation for two-party malicious GMW over `(fHCom2Word, fMulOTWord)`

External client tests for `MaliciousGMW2WordOfHCom2ExecCut` (`#1212`, `#10521`) reusing
`UCMaliciousGMW2OfHComAnd.andOrCircuit` (AND + OR gates):
* positive multi-round interactive environment `sfePollEnv` querying honest/corrupt party ports
  together with `fHCom2Word` (session `0`) and `fMulOTWord` (session `1`) hybrid queries, exercising
  `maliciousGMW2WordOfHCom2ExecCutSource`, ideal and real `ExecCap`, both `_of_syncBarrier`
  witnesses, negligible sampled advantage under `1 ^ κ`, `EmulatesOn` over an arbitrary `control`
  port, and both closed untruncated strict-PPT output laws across all four static corruption sets
  `∅`, `{0}`, `{1}`, and `{0, 1}`;
* separation from the uncapped target `maliciousGMWAuthTarget` via a steady doubling adversary
  (`w ↦ w ++ w`) against a `κ + 1`-round feedback environment, admitted by
  `maliciousGMW2WordOfHCom2Source` and `maliciousGMWAuthTarget`, yet rejected by
  `maliciousGMWAuthExecCutTarget` (via `2 ^ (κ + 1)` reply growth) and hence rejected by
  `maliciousGMW2WordOfHCom2ExecCutSource`.
-/

namespace CslibFrontierTests.Crypto.UCMaliciousGMW2OfHCom2ExecCut

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
  Cslib.Probability Turing.MultiTapeTM

/-- Commitment query forwarded to `fHCom2Word` (session `0`). -/
private def hcom2SessionQuery :
    RoutedNetQ 2 (SFEInput (BitString 1)) MaliciousGMW2OfHCom2NetQ :=
  .inr (.inr (.inr (.inr (.inr (.sub 0 (.inr (.inr (.inl (0, .commit 2 true)))))))))

/-- Backdoor query forwarded to `fMulOTWord` (session `1`). -/
private def mulOTSessionQuery :
    RoutedNetQ 2 (SFEInput (BitString 1)) MaliciousGMW2OfHCom2NetQ :=
  .inr (.inr (.inr (.inr (.inr (.sub 1 (.inr (⟨⟨⟨0, 0, 0, 0⟩, 0, 0⟩, .query⟩ :
    SubSessionBackdoor MulOTSID OTBackdoor)))))))

/-- Multi-round interactive environment submitting its auxiliary bit on party `1`, forwarding party
`0`'s input and `fHCom2Word` / `fMulOTWord` subroutine queries through the adversary, and polling
party `1`'s output. -/
private def sfePollEnv : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
    (RoutedNetQ 2 (SFEInput (BitString 1)) MaliciousGMW2OfHCom2NetQ)
    (RoutedNetR (SFEOutput (BitString 1)) MaliciousGMW2OfHCom2NetR) := fun _ z => do
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inl ((1 : Fin 2), .input fun _ => z.headD false))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inr (.inl ((0 : Fin 2), .input fun _ => true)))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr hcom2SessionQuery)
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr mulOTSessionQuery)
  let o ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl ((1 : Fin 2), .query))
  pure (o.isSome || z.headD false)

private theorem computable_sfeInput_query {α : Type} {enc : α ↪ List Bool} {b : α → Bool}
    (hb : ComputableInPolyTime b enc encBool) (i : Fin 2) :
    ComputableInPolyTime (fun a => (sfePartyPort 2 1 1).query (i, .input fun _ => b a))
      enc encBits := by
  convert ComputableInPolyTime.ite hb
    (.const ((sfePartyPort 2 1 1).query (i, .input fun _ => true)))
    (.const ((sfePartyPort 2 1 1).query (i, .input fun _ => false))) using 2 with a
  cases b a <;> rfl

private theorem sfePollEnv_isPPT :
    sfePollEnv.IsPPT (sfePartyPort 2 1 1) (maliciousGMW2WordOfHCom2RealNetPort 1 1) := by
  let port := maliciousGMW2WordOfHCom2RealNetPort 1 1
  let iE := WordInterface.exec (sfePartyPort 2 1 1) port
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_sfeInput_query hb 1) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (port.query (.inl ((0 : Fin 2), .input fun _ => true)))) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (port.query hcom2SessionQuery)) hlim
  have hq₄ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (port.query mulOTSessionQuery)) hlim
  have hq₅ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfePartyPort 2 1 1).query ((1 : Fin 2), .query))) hlim
  have _ := (sfePartyPort 2 1 1).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((sfePartyPort 2 1 1).replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by
    realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.seq (hq₄.seq (hq₅.bind_with
    (second := fun e u => pure (((sfePartyPort 2 1 1).replyDecoder.decode u).isSome ||
      e.aux.headD false)) hfin.isOraclePPTOn))))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [sfePollEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem sfePollEnv_cost :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort 2 1 1)
          (maliciousGMW2WordOfHCom2RealNetPort 1 1)).requestCost
        (sfePollEnv κ z) (B (κ, z)) := by
  let port := maliciousGMW2WordOfHCom2RealNetPort 1 1
  have _ := computable_sfeInput_query (enc := encProd encUnary encBits)
    (b := fun p : ℕ × List Bool => p.2.headD false) (by realize_ppt) 1
  exact ⟨fun p =>
      ((sfePartyPort 2 1 1).query ((1 : Fin 2), .input fun _ => p.2.headD false)).length + 1 +
      (((port.query (.inl ((0 : Fin 2), .input fun _ => true))).length + 1) +
      (((port.query hcom2SessionQuery).length + 1) +
      (((port.query mulOTSessionQuery).length + 1) +
      ((((sfePartyPort 2 1 1).query ((1 : Fin 2), .query)).length + 1) + 0)))),
    by realize_ppt, fun κ z =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ =>
              (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/- Positive multi-round interactive check on `andOrCircuit` across every static corruption set
`Cset : Finset (Fin 2)` (covering `∅`, `{0}`, `{1}`, and `{0, 1}`): exercises
`maliciousGMW2WordOfHCom2ExecCutSource`, `execCap_fsfe_circuitFunctionality_of_cost`,
`execCap_maliciousGMW2WordProtocolOfHCom2_of_cost`, both `_of_syncBarrier` witnesses, the three
untruncated strict-PPT output laws, and negligible advantage under the growing sampler `1 ^ κ`. -/
private theorem positive_andOrCircuit (Cset : Finset (Fin 2)) :
    let C := UCMaliciousGMW2OfHComAnd.andOrCircuit
    let D := UCMaliciousGMW2OfHCom2.dummy
    let port := maliciousGMW2WordOfHCom2RealNetPort 1 1
    let π := maliciousGMW2WordProtocolOfHCom2 1 1 C
    let F := (fsfe (MPC.circuitFunctionality 2 1 1 C)).toProtocol
    let S := maliciousGMW2WordDummySimOfHCom2 1 1 C
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (maliciousGMW2WordOfHCom2ExecCutSource 1 1 port).Eligible port D ∧
    (maliciousGMW2WordOfHCom2ExecCutSource 1 1 port).Tests (sfePartyPort 2 1 1) port D Cset
      sfePollEnv ∧
    Computational.ExecCap (sfePartyPort 2 1 1) (sfeBackPort 2) port F S Cset sfePollEnv ∧
    Computational.ExecCap (sfePartyPort 2 1 1) maliciousGMW2WordOfHCom2CompNetPort port π D Cset
      sfePollEnv ∧
    (maliciousGMWAuthExecCutTarget 2 1 1 C port).Tests (sfePartyPort 2 1 1) port S Cset
      sfePollEnv ∧
    (maliciousGMWAuthExecCutTarget 2 1 1 C port).Tests (sfePartyPort 2 1 1) port (compSim S D) Cset
      sfePollEnv ∧
    IsPPT encBool (fun κ z => exec F S Cset sfePollEnv κ z) ∧
    IsPPT encBool (fun κ z => exec F (compSim S D) Cset sfePollEnv κ z) ∧
    IsPPT encBool (fun κ z => exec π D Cset sfePollEnv κ z) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec π D Cset sfePollEnv) draw κ)
      (Computational.sampled (exec F S Cset sfePollEnv) draw κ)) := by
  intro C D port π F S draw
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  have hD : (maliciousGMW2WordOfHCom2ExecCutSource 1 1 port).Eligible port D :=
    maliciousGMW2WordOfHCom2Source_eligible_dummy 1 1
  have hZ : (maliciousGMW2WordOfHCom2ExecCutSource 1 1 port).Tests (sfePartyPort 2 1 1) port D
      Cset sfePollEnv := ⟨sfePollEnv_isPPT, sfePollEnv_cost⟩
  have hdummy := maliciousGMW2WordOfHCom2_execCut_dummy_witness_of_syncBarrier C
  exact ⟨hD, hZ,
    execCap_fsfe_circuitFunctionality_of_cost 2 1 1 C
      (maliciousGMW2WordDummySimOfHCom2_isPPT_of_fixedFinite 1 1 C) Cset sfePollEnv hZ.2,
    execCap_maliciousGMW2WordProtocolOfHCom2_of_cost 1 1 C hD.1 hD.2.requestCostBounded Cset
      sfePollEnv hZ.2,
    hdummy.carry Cset sfePollEnv hZ,
    (maliciousGMW2WordOfHCom2_execCut_admissible_witness_of_syncBarrier C port hD).carry Cset
      sfePollEnv hZ,
    hdummy.isPPT_ideal_exec rfl
      (fun h => ((Computational.Profile.tests_execCut_iff (sfePartyPort 2 1 1) (sfeBackPort 2)
        port F S Cset sfePollEnv).mp h).2)
      (WordPort.computable_partyIndex (sfeInputPort 1 1))
      (fsfe_circuitFunctionality_isPPT_of_fixedFinite 2 1 1 C).toProtocol hZ,
    isPPT_ideal_exec_maliciousGMW2WordOfHCom2_execCut 1 1 C port hD Cset hZ,
    isPPT_real_exec_maliciousGMW2WordOfHCom2_execCut 1 1 C port hD Cset hZ,
    hdummy.close Cset sfePollEnv hZ draw hdraw⟩

/- Explicit instantiation across all four static corruption sets and arbitrary `control` port. -/
example {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort 2 1 1) control
      (maliciousGMW2WordOfHCom2ExecCutSource 1 1 control)
      (maliciousGMWAuthExecCutTarget 2 1 1 UCMaliciousGMW2OfHComAnd.andOrCircuit control)
      (maliciousGMW2WordProtocolOfHCom2 1 1 UCMaliciousGMW2OfHComAnd.andOrCircuit)
      (fsfe (MPC.circuitFunctionality 2 1 1 UCMaliciousGMW2OfHComAnd.andOrCircuit)).toProtocol ∧
    IsPPT encBool (fun κ z => exec
      (maliciousGMW2WordProtocolOfHCom2 1 1 UCMaliciousGMW2OfHComAnd.andOrCircuit)
      UCMaliciousGMW2OfHCom2.dummy ∅ sfePollEnv κ z) ∧
    IsPPT encBool (fun κ z => exec
      (maliciousGMW2WordProtocolOfHCom2 1 1 UCMaliciousGMW2OfHComAnd.andOrCircuit)
      UCMaliciousGMW2OfHCom2.dummy {0} sfePollEnv κ z) ∧
    IsPPT encBool (fun κ z => exec
      (maliciousGMW2WordProtocolOfHCom2 1 1 UCMaliciousGMW2OfHComAnd.andOrCircuit)
      UCMaliciousGMW2OfHCom2.dummy {1} sfePollEnv κ z) ∧
    IsPPT encBool (fun κ z => exec
      (maliciousGMW2WordProtocolOfHCom2 1 1 UCMaliciousGMW2OfHComAnd.andOrCircuit)
      UCMaliciousGMW2OfHCom2.dummy {0, 1} sfePollEnv κ z) :=
  ⟨maliciousGMW2WordOfHCom2_emulatesOn_execCut_admissible_of_syncBarrier _ control,
    (positive_andOrCircuit ∅).2.2.2.2.2.2.2.2.1,
    (positive_andOrCircuit {0}).2.2.2.2.2.2.2.2.1,
    (positive_andOrCircuit {1}).2.2.2.2.2.2.2.2.1,
    (positive_andOrCircuit {0, 1}).2.2.2.2.2.2.2.2.1⟩

/-! ### Separation from the uncapped target `maliciousGMWAuthTarget` -/

private abbrev bitsPort : WordPort (List Bool) (List Bool) := UCPPTHybridSim.msgPort

/-- Stateless adversary that issues no network queries and answers every control word `w` with
`w ++ w`. -/
private def doublingAdv : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
    MaliciousGMW2OfHCom2NetQ MaliciousGMW2OfHCom2NetR (List Bool) (List Bool) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := pure (w ++ w, PUnit.unit) }

private theorem doublingAdv_isPPT :
    doublingAdv.IsPPT (maliciousGMW2WordOfHCom2RealNetPort 1 1) bitsPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.1.2) EArg encBits := by
    unfold EArg encHandlerCall
    fun_prop
  exact ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (((hreq.bitsAppend hreq).prod
      (ComputableInPolyTime.const ([] : List Bool))).isOraclePPTOn).congr
        fun x _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

private theorem doublingAdv_steady :
    SteadyAdversaryAdmissible (maliciousGMW2WordOfHCom2RealNetPort 1 1) bitsPort doublingAdv where
  steady := by
    obtain ⟨a⟩ := doublingAdv_isPPT
    exact a.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Environment feeding each control reply back as the next control request for `κ + 1` rounds,
starting from the one-bit word `[true]`. -/
private def feedbackEnv : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
    (List Bool) (List Bool) := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query (spec := execSpec 2 _ _ (List Bool) (List Bool)) (.inr w)) [true]
  pure true

private theorem feedbackEnv_isPPT : feedbackEnv.IsPPT (sfePartyPort 2 1 1) bitsPort := by
  let iE := WordInterface.exec (sfePartyPort 2 1 1) bitsPort
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool =>
      List Bool) (.inr (), w)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits) (by fun_prop)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth (count := fun e => e.secParam + 1)
    (by fun_prop) (ComputableInPolyTime.const [true]) hstep
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun e _ next hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [feedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem two_pow_mul_le_of_repliesFitOn {ιI : Type} {I : ιI → Type} {iI : WordInterface I}
    {M : Machine I (execSpec 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (List Bool) (List Bool))}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ}
    (cont : List Bool → ProbOracleComp (execSpec 2 (SFEInput (BitString 1))
      (SFEOutput (BitString 1)) (List Bool) (List Bool)) Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec (sfePartyPort 2 1 1) bitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
          (List Bool) (List Bool)) (.inr u)) w >>= cont) s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query (spec := execSpec 2 (SFEInput (BitString 1))
      (SFEOutput (BitString 1)) (List Bool) (List Bool)) (.inr w) >>= _) = prog at hfit
    cases hfit with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      obtain ⟨s', hs'⟩ := hM w s
      have hmem : ((w ++ w, s'), PUnit.unit) ∈ (ProbOracleComp.runWith
          (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
          (ProbOracleComp.lowerWith iI 0 ((M.handle (.inr w)).run s)) PUnit.unit).support := by
        rw [hs']
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      have hlen : (w ++ w).length ≤ L := fits _ hmem
      rcases k.eq_zero_or_pos with rfl | hk
      · rw [pow_one, two_mul, ← List.length_append]
        exact hlen
      · have h := ih hk (w ++ w) s' (next _ hmem)
        rw [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
        exact h

private theorem not_adversaryCap_feedbackEnv {NQ NR : Type} {net : WordPort NQ NR}
    {S : Adversary 2 (List Bool) (List Bool) NQ NR} (Cset : Finset (Fin 2))
    (hS : ∀ κ w s, ∃ s', ((S κ Cset).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap (sfePartyPort 2 1 1) net bitsPort S Cset feedbackEnv := by
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  obtain ⟨s₀, hs₀⟩ := (S κ Cset).init.eval.support_nonempty
  have h := two_pow_mul_le_of_repliesFitOn (M := liftAdversary (S κ Cset)) (fun w s => by
      obtain ⟨s', hs'⟩ := hS κ w s
      refine ⟨s', ?_⟩
      simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
      rw [hs', Machine.liftRightProgram_pure])
    (fun _ => pure true) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

/- Separation (`#10521`) on `andOrCircuit` for every static corruption set `Cset : Finset (Fin 2)`:
`doublingAdv` is steady and eligible in both profiles, and `feedbackEnv` is admitted by both the
uncapped source `maliciousGMW2WordOfHCom2Source` and the uncapped target `maliciousGMWAuthTarget`
(with simulator `S := compSim (maliciousGMW2WordDummySimOfHCom2 1 1 C) doublingAdv`), yet
`maliciousGMWAuthExecCutTarget` rejects `S` with `feedbackEnv`, and hence
`maliciousGMW2WordOfHCom2ExecCutSource` rejects `feedbackEnv` via `carry`. -/
example (Cset : Finset (Fin 2)) :
    let C := UCMaliciousGMW2OfHComAnd.andOrCircuit
    let S := compSim (maliciousGMW2WordDummySimOfHCom2 1 1 C) doublingAdv
    (maliciousGMW2WordOfHCom2ExecCutSource 1 1 bitsPort).Eligible bitsPort doublingAdv ∧
    (maliciousGMW2WordOfHCom2Source 1 1 bitsPort).Tests (sfePartyPort 2 1 1) bitsPort doublingAdv
      Cset feedbackEnv ∧
    Computational.Witness (sfePartyPort 2 1 1) bitsPort
      (maliciousGMW2WordOfHCom2Source 1 1 bitsPort)
      (maliciousGMWAuthTarget 2 1 1 (List Bool) (List Bool))
      (maliciousGMW2WordProtocolOfHCom2 1 1 C)
      (fsfe (MPC.circuitFunctionality 2 1 1 C)).toProtocol doublingAdv S ∧
    S.IsPPT (gmwAuthIdealNetPort 2 1 1) bitsPort ∧
    (maliciousGMWAuthTarget 2 1 1 (List Bool) (List Bool)).Tests (sfePartyPort 2 1 1) bitsPort S
      Cset feedbackEnv ∧
    ¬ (maliciousGMWAuthExecCutTarget 2 1 1 C bitsPort).Tests (sfePartyPort 2 1 1) bitsPort S Cset
      feedbackEnv ∧
    ¬ (maliciousGMW2WordOfHCom2ExecCutSource 1 1 bitsPort).Tests (sfePartyPort 2 1 1) bitsPort
      doublingAdv Cset feedbackEnv := by
  intro C S
  have hA : (maliciousGMW2WordOfHCom2ExecCutSource 1 1 bitsPort).Eligible bitsPort doublingAdv :=
    ⟨doublingAdv_isPPT, doublingAdv_steady⟩
  have hrej : ¬ (maliciousGMWAuthExecCutTarget 2 1 1 C bitsPort).Tests (sfePartyPort 2 1 1)
      bitsPort S Cset feedbackEnv := fun h =>
    not_adversaryCap_feedbackEnv Cset (fun κ w s => ⟨s, by
      simp only [S, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure, map_pure]
      rfl⟩)
      ((Computational.Profile.tests_execCut_iff (sfePartyPort 2 1 1) (sfeBackPort 2) bitsPort
        (fsfe (MPC.circuitFunctionality 2 1 1 C)).toProtocol S Cset feedbackEnv).mp h).2.1
  exact ⟨hA, ⟨feedbackEnv_isPPT, trivial⟩,
    maliciousGMW2WordOfHCom2Witness_of_syncBarrier C bitsPort hA,
    isPPT_compSim_maliciousGMW2WordSimOfHCom2_of_fixedFinite 1 1 C hA.2,
    ⟨feedbackEnv_isPPT, trivial⟩, hrej,
    fun h => hrej
      ((maliciousGMW2WordOfHCom2_execCut_admissible_witness_of_syncBarrier C bitsPort hA).carry
        Cset feedbackEnv h)⟩

end CslibFrontierTests.Crypto.UCMaliciousGMW2OfHCom2ExecCut

/-!
## Uniform Circuit-Family `n`-Party Malicious GMW over `(fHCom2Word, fHComMulWord)`

External `module`-mode client tests for `MaliciousGMWCircuitFamilyOfHCom2` (`#1212`, `#5285`,
`#10521`) over an explicit growing `n`-party `.and` circuit family (`wIn κ = wOut κ = κ + 1`,
`size = n * (κ + 1)`):
1. Uniform strict PPT, concrete `0 < err < 1` at `(n = 3, κ = 20)`, `RuntimeBudget` inhabitation
   via `exists_polyRuntimeSchedule` (`ConcreteWitness.bound`) and zero-state rejection, asymptotic
   `Witness` / `EmulatesOn` (`_of_syncBarrier` / `_admissible_of_syncBarrier`), tighter
   `Cset`-dependent `compSim_le`, and `Negligible` closeout via `Cslib.Crypto.Game.advantage`
   across `n = 1, 2, 3` and corruption regimes `∅`, `{0}`, `{0, 1}` (dishonest majority at
   `n = 3`), and `Finset.univ`.
2. Genuine interactive query-issuing `HasPolyRequestCost` environments (`cfPollEnv` at `n = 3` and
   `cfBitsPollEnv` at `n = 2`) exercising positive `Profile.execCut`, closed ideal/real `IsPPT`,
   `cfEchoAdv`, and `Game.advantage`, alongside separation witnesses on both sides: `cfFeedbackEnv`
   (`IsPPT` without `HasPolyRequestCost`) and `cfEchoAdv` (`IsPPT` +
   `AdversaryRequestCostBounded` without `SteadyAdversaryAdmissible`).
-/

namespace CslibFrontierTests.Crypto.UCMaliciousGMWCircuitFamilyOfHCom2

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private def andInputZeroProg (totalW : ℕ) (ht : 0 < totalW) :
    (m : ℕ) → m ≤ totalW → Program Boolean.signature totalW m
  | 0, _ => .empty
  | k + 1, hk =>
    (andInputZeroProg totalW ht k (Nat.le_of_succ_le hk)).gate
      ⟨.and, fun s => if s = 0 then .input ⟨k, by omega⟩ else .input ⟨0, ht⟩⟩

private theorem code_andInputZeroProg (totalW : ℕ) (ht : 0 < totalW) :
    ∀ (m : ℕ) (hm : m ≤ totalW),
      (andInputZeroProg totalW ht m hm).code =
        (List.range m).map fun j => (Boolean.Op.and, [j, 0])
  | 0, _ => rfl
  | k + 1, hk => by
    rw [andInputZeroProg, Program.code_gate,
      code_andInputZeroProg totalW ht k (Nat.le_of_succ_le hk),
      List.range_succ, List.map_append, List.map_singleton]
    rfl

private def growingAndFamily (n : ℕ) [NeZero n] (κ : ℕ) :
    Circuit Boolean.signature (n * (κ + 1)) (n * (κ + 1)) where
  size := n * (κ + 1)
  program := andInputZeroProg (n * (κ + 1))
    (Nat.mul_pos (NeZero.pos n) (Nat.succ_pos κ)) (n * (κ + 1)) le_rfl
  outputs u := .gate ⟨u.val, u.isLt⟩

private theorem computable_succ_unary :
    ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encUnary :=
  ComputableInPolyTime.unary_add' .id' (.const 1)

private theorem computable_growingAndFamily_code (n : ℕ) [NeZero n] :
    ComputableInPolyTime (fun κ => (growingAndFamily n κ).code) encUnary Boolean.encCode := by
  have hm : ComputableInPolyTime (fun κ : ℕ => n * (κ + 1)) encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (.const n) computable_succ_unary
  have hgates : ComputableInPolyTime
      (fun κ : ℕ => (List.range (n * (κ + 1))).map fun j => (Boolean.Op.and, [j, 0]))
      encUnary (encList Boolean.encGate) :=
    ComputableInPolyTime.listTabulate hm
      ((ComputableInPolyTime.const Boolean.Op.and).prod
        (ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp (.snd _ _))
          (.const [0])))
  have houts : ComputableInPolyTime
      (fun κ : ℕ => (List.range (n * (κ + 1))).map fun u => n * (κ + 1) + u)
      encUnary (encList encNat) :=
    ComputableInPolyTime.listTabulate hm
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (hm.comp (.fst _ _)) (.snd _ _)))
  refine (hgates.prod houts).of_enc_eq fun κ => congrArg Boolean.encCode ?_
  refine Prod.ext ?_ ?_
  · simp only [growingAndFamily, Circuit.code, code_andInputZeroProg]
  · refine List.ext_getElem
      (by simp only [growingAndFamily, Circuit.code, List.length_ofFn, List.length_map,
        List.length_range]) fun u _ _ => ?_
    simp only [growingAndFamily, Circuit.code, List.getElem_ofFn, List.getElem_map,
      List.getElem_range, Wire.toNat_gate]

private theorem gmwCircuitFamilyCap_growingAnd3 (κ : ℕ) :
    gmwCircuitFamilyCap 3 (fun k => k + 1) (fun k => k + 1) (growingAndFamily 3) κ =
      18 * κ + 20 := by
  rw [gmwCircuitFamilyCap_eq_code, gmwCodeCap, gmwCodeOutBase, gmwGateBase,
    Circuit.length_code_fst]
  simp only [Circuit.code, List.length_ofFn, growingAndFamily]
  omega

private theorem gmwCircuitFamilyCap_growingAnd3_20 :
    gmwCircuitFamilyCap 3 (fun k => k + 1) (fun k => k + 1) (growingAndFamily 3) 20 = 380 :=
  gmwCircuitFamilyCap_growingAnd3 20

private theorem computable_sfeFamilyInput_raw {α : Type} {enc : α ↪ List Bool}
    {val : α → List Bool} (hval : ComputableInPolyTime val enc encBits) :
    ComputableInPolyTime (fun a => SFEInput.input (val a)) enc sfeFamilyInputPort.query :=
  ((ComputableInPolyTime.optionSome encBits).comp hval).of_enc_eq fun _ => rfl

private theorem computable_sfeFamilyParty_input {n : ℕ} [NeZero n] {α : Type}
    {enc : α ↪ List Bool} {val : α → List Bool}
    (hval : ComputableInPolyTime val enc encBits) (i : Fin n) :
    ComputableInPolyTime (fun a => (i, SFEInput.input (val a))) enc
      (sfeFamilyPartyPort n).query :=
  (ComputableInPolyTime.const i).prod (computable_sfeFamilyInput_raw hval)

/-- Routed network port of the circuit-family hybrid composed with a subroutine whose routed
network port is `net`. It unfolds to `maliciousGMWCircuitFamilyOfHCom2RealNetPort n` and
`maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n`. -/
private abbrev cfNetPort {NQ NR : Type} (n : ℕ) [NeZero n] (net : WordPort NQ NR) :
    WordPort (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ NQ))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ NR)) :=
  WordPort.sum (sfeFamilyPartyPort n)
    (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) net)

private theorem computable_cfRealNet_input {n : ℕ} [NeZero n] {α NQ NR : Type}
    (net : WordPort NQ NR) {enc : α ↪ List Bool} {val : α → List Bool}
    (hval : ComputableInPolyTime val enc encBits) (i : Fin n) :
    ComputableInPolyTime (fun a => (cfNetPort n net).query (.inl (i, .input (val a))))
      enc encBits :=
  ((ComputableInPolyTime.sumInl (sfeFamilyPartyPort n).query
    (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) net).query).comp
    (computable_sfeFamilyParty_input hval i)).encoding_comp

/-- Commitment query forwarded to `fHCom2Word` inside session `0` (`multiHComWordProtocol`). -/
private def cfHCom2Query :
    RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfHCom2RealQ 3) :=
  .inr (.inr (.inr (.sub 0 (.inr (.sub ⟨0, by decide⟩ (.inl (1, .commit 2 true)))))))

/-- Multiplication query forwarded to the first pairwise `fHComMulWord` session. -/
private def cfHComMulQuery :
    RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfHCom2RealQ 3) :=
  .inr (.inr (.inr (.sub (⟨0, by decide⟩ : Fin (pairCount 3)).succ (.inl (1, .queryMul 4)))))

/-- Multi-round interactive `n = 3` environment submitting a valid-length `(κ + 1)`-bit input
on party `2`, forwarding party `0`'s `(κ + 1)`-bit input plus the two subroutine network queries
`q₁` and `q₂` through the adversary, and polling party `2`'s output. -/
private def pollEnv {NQ NR : Type} (q₁ q₂ : RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ NQ)) :
    Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ NQ))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ NR)) := fun κ z => do
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _)
    (.inl ((2 : Fin 3), .input (z.headD false :: List.replicate κ true)))
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _)
    (.inr (.inl ((0 : Fin 3), .input (List.replicate (κ + 1) true))))
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _) (.inr q₁)
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _) (.inr q₂)
  let o ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _) (.inl ((2 : Fin 3), .query))
  pure (o.isSome || z.headD false)

private theorem pollEnv_isPPT {NQ NR : Type} (net : WordPort NQ NR)
    (q₁ q₂ : RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ NQ)) :
    (pollEnv (NR := NR) q₁ q₂).IsPPT (sfeFamilyPartyPort 3) (cfNetPort 3 net) := by
  let port := cfNetPort 3 net
  let iE := WordInterface.exec (sfeFamilyPartyPort 3) port
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hk : ComputableInPolyTime (fun e : EnvParam => List.replicate e.secParam true)
      encEnvParam encBits :=
    (show ComputableInPolyTime EnvParam.secParam encEnvParam encUnary by fun_prop).encoding_comp
  have hk1 : ComputableInPolyTime (fun e : EnvParam => List.replicate (e.secParam + 1) true)
      encEnvParam encBits :=
    (ComputableInPolyTime.unary_add'
      (show ComputableInPolyTime EnvParam.secParam encEnvParam encUnary by fun_prop)
      (.const 1)).encoding_comp
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    ((computable_sfeFamilyParty_input (hb.encoding_comp.bitsAppend hk) (2 : Fin 3)).encoding_comp)
    hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (computable_cfRealNet_input net hk1 (0 : Fin 3)) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (port.query q₁)) hlim
  have hq₄ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (port.query q₂)) hlim
  have hq₅ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfeFamilyPartyPort 3).query ((2 : Fin 3), .query))) hlim
  have _ := (sfeFamilyPartyPort 3).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((sfeFamilyPartyPort 3).replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by
    realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.seq (hq₄.seq (hq₅.bind_with
    (second := fun e u => pure (((sfeFamilyPartyPort 3).replyDecoder.decode u).isSome ||
      e.aux.headD false)) hfin.isOraclePPTOn))))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [pollEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem pollEnv_hasPolyCost {NQ NR : Type} (net : WordPort NQ NR)
    (q₁ q₂ : RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ NQ)) :
    HasPolyRequestCost (sfeFamilyPartyPort 3) (cfNetPort 3 net) (pollEnv (NR := NR) q₁ q₂) := by
  let port := cfNetPort 3 net
  have hb : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD false)
      (encProd encUnary encBits) encBool := by realize_ppt
  have hk : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 true)
      (encProd encUnary encBits) encBits :=
    (ComputableInPolyTime.fst encUnary encBits).encoding_comp
  have hk1 : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate (p.1 + 1) true)
      (encProd encUnary encBits) encBits :=
    (ComputableInPolyTime.unary_add' (.fst encUnary encBits) (.const 1)).encoding_comp
  have hw : ComputableInPolyTime
      (fun p : ℕ × List Bool => p.2.headD false :: List.replicate p.1 true)
      (encProd encUnary encBits) encBits :=
    (hb.encoding_comp.bitsAppend hk).of_enc_eq fun _ => rfl
  have _ := computable_sfeFamilyInput_raw hw
  have _ : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        port.query (.inl ((0 : Fin 3), .input (List.replicate (p.1 + 1) true))))
      (encProd encUnary encBits) encBits :=
    computable_cfRealNet_input net hk1 (0 : Fin 3)
  exact ⟨fun p =>
      ((sfeFamilyPartyPort 3).query ((2 : Fin 3), .input (p.2.headD false ::
        List.replicate p.1 true))).length + 1 +
      (((port.query (.inl ((0 : Fin 3), .input (List.replicate (p.1 + 1) true)))).length + 1) +
      (((port.query q₁).length + 1) +
      (((port.query q₂).length + 1) +
      ((((sfeFamilyPartyPort 3).query ((2 : Fin 3), .query)).length + 1) + 0)))),
    by realize_ppt, fun κ z =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ =>
              (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- `pollEnv` over `(fHCom2Word, fHComMulWord)`. -/
private abbrev cfPollEnv : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
    (RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfHCom2RealQ 3))
    (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfHCom2RealR 3)) :=
  pollEnv cfHCom2Query cfHComMulQuery

private theorem cfPollEnv_isPPT :
    cfPollEnv.IsPPT (sfeFamilyPartyPort 3) (maliciousGMWCircuitFamilyOfHCom2RealNetPort 3) :=
  pollEnv_isPPT _ _ _

private theorem cfPollEnv_hasPolyCost :
    HasPolyRequestCost (sfeFamilyPartyPort 3) (maliciousGMWCircuitFamilyOfHCom2RealNetPort 3)
      cfPollEnv :=
  pollEnv_hasPolyCost _ _ _

/-- External scaling test across `n = 1, 2, 3`, uniform growing `.and` circuit family
`growingAndFamily n`, concrete `0 < err < 1` at `(n = 3, κ = 20)`, concrete & asymptotic
`EmulatesOn` witnesses (`_of_syncBarrier` / `_admissible_of_syncBarrier`), multiple corruption
regimes (`∅`, `{0}`, `{0, 1}` dishonest majority at `n = 3`, `Finset.univ`) including tighter
`Cset`-dependent `compSim_le` bounds, and `Negligible` closeout via `Cslib.Crypto.Game.advantage`
on interactive `cfPollEnv`. -/
private example (κ : ℕ) (z : List Bool)
    (A3 : ExecAdversary 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2RealQ 3) (Unit ⊕ AuthGMWOfHCom2RealR 3) _ _)
    (Z1 : Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) _ _)
    (Z3 : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) _ _) :
    let w : ℕ → ℕ := fun k => k + 1
    let C1 := growingAndFamily 1
    let C2 := growingAndFamily 2
    let C3 := growingAndFamily 3
    let draw : Computational.Sampler := fun k => pure (encUnary k)
    let mhErr3 :=
      ((3 * authGMWMultiCap 3 (gmwCircuitFamilyCap 3 w w C3) κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)
    (C3 2).size = 9 ∧
    (0 < maliciousGMWCircuitFamilyOfHCom2Err 3 w w C3 20 ∧
      maliciousGMWCircuitFamilyOfHCom2Err 3 w w C3 20 < 1) ∧
    ComputableInPolyTime (gmwCircuitFamilyCap 3 w w C3) encUnary encNat ∧
    PolynomiallyBounded (gmwCircuitFamilyCap 3 w w C3) ∧
    (maliciousGMWCircuitFamilyProtocolOfHCom2 1 w w C1).IsPPT (sfeFamilyPartyPort 1)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWOfHCom2RealNetPort 1)) ∧
    (maliciousGMWCircuitFamilyProtocolOfHCom2 2 w w C2).IsPPT (sfeFamilyPartyPort 2)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWOfHCom2RealNetPort 2)) ∧
    (maliciousGMWCircuitFamilyProtocolOfHCom2 3 w w C3).IsPPT (sfeFamilyPartyPort 3)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWOfHCom2RealNetPort 3)) ∧
    (maliciousGMWCircuitFamilySimOfHCom2 1 w w C1).IsPPT
      (sfeFamilyIdealNetPort 1) (maliciousGMWCircuitFamilyOfHCom2RealNetPort 1) ∧
    (maliciousGMWCircuitFamilySimOfHCom2 2 w w C2).IsPPT
      (sfeFamilyIdealNetPort 2) (maliciousGMWCircuitFamilyOfHCom2RealNetPort 2) ∧
    (maliciousGMWCircuitFamilySimOfHCom2 3 w w C3).IsPPT
      (sfeFamilyIdealNetPort 3) (maliciousGMWCircuitFamilyOfHCom2RealNetPort 3) ∧
    (UC.compSim (maliciousGMWCircuitFamilySimOfHCom2 3 w w C3) (dummyAdversary 3 _ _)).IsPPT
      (sfeFamilyIdealNetPort 3) (maliciousGMWCircuitFamilyOfHCom2RealNetPort 3) ∧
    (maliciousGMWCircuitFamilyOfHCom2Source 3
      (maliciousGMWCircuitFamilyOfHCom2RealNetPort 3)).Eligible
      (maliciousGMWCircuitFamilyOfHCom2RealNetPort 3) (dummyAdversary 3 _ _) ∧
    Computational.ConcreteEmulates
      (maliciousGMWCircuitFamilyOfHCom2RuntimeSource 1
        (maliciousGMWCircuitFamilyOfHCom2RealNetPort 1))
      (maliciousGMWCircuitFamilyRuntimeTarget 1
        (maliciousGMWCircuitFamilyOfHCom2RealNetPort 1))
      (maliciousGMWCircuitFamilyProtocolOfHCom2 1 w w C1)
      (fsfeCircuitFamily 1 w w C1).toProtocol
      (fun _ b => b) (fun k _ => maliciousGMWCircuitFamilyOfHCom2Err 1 w w C1 k) ∧
    Computational.EmulatesOn (sfeFamilyPartyPort 2)
      (maliciousGMWCircuitFamilyOfHCom2RealNetPort 2)
      (maliciousGMWCircuitFamilyOfHCom2Source 2 (maliciousGMWCircuitFamilyOfHCom2RealNetPort 2))
      (maliciousGMWCircuitFamilyTarget 2 _ _)
      (maliciousGMWCircuitFamilyProtocolOfHCom2 2 w w C2)
      (fsfeCircuitFamily 2 w w C2).toProtocol ∧
    Computational.EmulatesOn (sfeFamilyPartyPort 3)
      (maliciousGMWCircuitFamilyOfHCom2RealNetPort 3)
      (maliciousGMWCircuitFamilyOfHCom2Source 3 (maliciousGMWCircuitFamilyOfHCom2RealNetPort 3))
      (maliciousGMWCircuitFamilyTarget 3 _ _)
      (maliciousGMWCircuitFamilyProtocolOfHCom2 3 w w C3)
      (fsfeCircuitFamily 3 w w C3).toProtocol ∧
    Negligible (maliciousGMWCircuitFamilyOfHCom2Err 3 w w C3) ∧
    UC.advantage (maliciousGMWCircuitFamilyProtocolOfHCom2 1 w w C1)
        (fsfeCircuitFamily 1 w w C1).toProtocol
        (dummyAdversary 1 _ _) (maliciousGMWCircuitFamilySimOfHCom2 1 w w C1) ∅ Z1 κ z ≤
      ((1 * authGMWMultiCap 1 (gmwCircuitFamilyCap 1 w w C1) κ : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (κ + 1) ∧
    (∀ Cset ∈ ([∅, {0}, {0, 1}, Finset.univ] : List (Finset (Fin 3))),
      UC.advantage (maliciousGMWCircuitFamilyProtocolOfHCom2 3 w w C3)
        (fsfeCircuitFamily 3 w w C3).toProtocol
        (dummyAdversary 3 _ _) (maliciousGMWCircuitFamilySimOfHCom2 3 w w C3) Cset Z3 κ z ≤
      maliciousGMWCircuitFamilyOfHCom2Err 3 w w C3 κ) ∧
    UC.advantage (maliciousGMWCircuitFamilyProtocolOfHCom2 3 w w C3)
        (fsfeCircuitFamily 3 w w C3).toProtocol
        (dummyAdversary 3 _ _) (maliciousGMWCircuitFamilySimOfHCom2 3 w w C3)
        Finset.univ Z3 κ z ≤ mhErr3 ∧
    UC.advantage (maliciousGMWCircuitFamilyProtocolOfHCom2 3 w w C3)
        (fsfeCircuitFamily 3 w w C3).toProtocol
        A3 (UC.compSim (maliciousGMWCircuitFamilySimOfHCom2 3 w w C3) A3) ∅ Z3 κ z ≤ mhErr3 ∧
    UC.advantage (maliciousGMWCircuitFamilyProtocolOfHCom2 3 w w C3)
        (fsfeCircuitFamily 3 w w C3).toProtocol
        A3 (UC.compSim (maliciousGMWCircuitFamilySimOfHCom2 3 w w C3) A3)
        Finset.univ Z3 κ z ≤ mhErr3 ∧
    UC.advantage (maliciousGMWCircuitFamilyProtocolOfHCom2 3 w w C3)
        (fsfeCircuitFamily 3 w w C3).toProtocol
        A3 (UC.compSim (maliciousGMWCircuitFamilySimOfHCom2 3 w w C3) A3)
        {0, 1} Z3 20 z < 1 ∧
    (∃ S, (maliciousGMWCircuitFamilyTarget 3 _ _).Eligible
        (maliciousGMWCircuitFamilyOfHCom2RealNetPort 3) S ∧
      Negligible fun k => Game.advantage
        (Computational.sampled
          (exec (maliciousGMWCircuitFamilyProtocolOfHCom2 3 w w C3)
            (dummyAdversary 3 _ _) {0, 1} cfPollEnv) draw k)
        (Computational.sampled
          (exec (fsfeCircuitFamily 3 w w C3).toProtocol S {0, 1} cfPollEnv) draw k)) := by
  intro w C1 C2 C3 draw mhErr3
  have hC1 := computable_growingAndFamily_code 1
  have hC2 := computable_growingAndFamily_code 2
  have hC3 := computable_growingAndFamily_code 3
  have hcap3 : gmwCircuitFamilyCap 3 w w C3 20 = 380 :=
    gmwCircuitFamilyCap_growingAnd3_20
  have herr3 : 0 < maliciousGMWCircuitFamilyOfHCom2Err 3 w w C3 20 ∧
      maliciousGMWCircuitFamilyOfHCom2Err 3 w w C3 20 < 1 := by
    norm_num [maliciousGMWCircuitFamilyOfHCom2Err, authGMWMultiCap, mpGMWMultiStride,
      authGMWWordErr, hcap3]
  have hdraw : IsPPTOn encUnary encBits draw :=
    (show ComputableInPolyTime encUnary encUnary encBits by realize_ppt).isPPTOn
  obtain ⟨S3, w3⟩ := maliciousGMWCircuitFamilyOfHCom2_emulatesOn_admissible_of_syncBarrier
    3 C3 computable_succ_unary hC3 (maliciousGMWCircuitFamilyOfHCom2RealNetPort 3)
    (dummyAdversary 3 _ _) (maliciousGMWCircuitFamilyOfHCom2Source_eligible_dummy 3)
  refine ⟨rfl, herr3, computableInPolyTime_gmwCircuitFamilyCap 3 computable_succ_unary hC3,
    polynomiallyBounded_gmwCircuitFamilyCap 3 computable_succ_unary hC3,
    maliciousGMWCircuitFamilyProtocolOfHCom2_isPPT 1 C1 computable_succ_unary hC1,
    maliciousGMWCircuitFamilyProtocolOfHCom2_isPPT 2 C2 computable_succ_unary hC2,
    maliciousGMWCircuitFamilyProtocolOfHCom2_isPPT 3 C3 computable_succ_unary hC3,
    maliciousGMWCircuitFamilySimOfHCom2_isPPT 1 C1 computable_succ_unary hC1,
    maliciousGMWCircuitFamilySimOfHCom2_isPPT 2 C2 computable_succ_unary hC2,
    maliciousGMWCircuitFamilySimOfHCom2_isPPT 3 C3 computable_succ_unary hC3,
    isPPT_compSim_maliciousGMWCircuitFamilySimOfHCom2 3 C3 computable_succ_unary hC3
      (maliciousGMWCircuitFamilyOfHCom2RealNetPort 3)
      (steadyAdversaryAdmissible_dummy 3 (maliciousGMWCircuitFamilyOfHCom2RealNetPort 3)),
    maliciousGMWCircuitFamilyOfHCom2Source_eligible_dummy 3,
    maliciousGMWCircuitFamilyOfHCom2_concreteEmulates_of_syncBarrier 1 C1 computable_succ_unary
      hC1 (maliciousGMWCircuitFamilyOfHCom2RealNetPort 1),
    maliciousGMWCircuitFamilyOfHCom2_emulatesOn_admissible_of_syncBarrier 2 C2 computable_succ_unary
      hC2 (maliciousGMWCircuitFamilyOfHCom2RealNetPort 2),
    maliciousGMWCircuitFamilyOfHCom2_emulatesOn_admissible_of_syncBarrier 3 C3 computable_succ_unary
      hC3 (maliciousGMWCircuitFamilyOfHCom2RealNetPort 3),
    negligible_maliciousGMWCircuitFamilyOfHCom2Err 3 C3
      (polynomiallyBounded_gmwCircuitFamilyCap 3 computable_succ_unary hC3),
    by simpa only [Finset.card_empty, Nat.zero_mul, Nat.cast_zero, zero_mul, mul_zero,
      add_zero] using advantage_maliciousGMWCircuitFamilyOfHCom2_dummy_le 1 w w C1 ∅ Z1 κ z,
    fun Cset _ => (advantage_maliciousGMWCircuitFamilyOfHCom2_dummy_le 3 w w C3 Cset Z3 κ z).trans
      (add_le_add le_rfl (corruptErr_le_authGMWWordErr _ Cset κ)),
    by simpa only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, mul_zero, Nat.zero_mul,
      Nat.cast_zero, zero_mul, add_zero] using
      advantage_maliciousGMWCircuitFamilyOfHCom2_dummy_le 3 w w C3 Finset.univ Z3 κ z,
    by simpa only [Finset.card_empty, Nat.zero_mul, Nat.cast_zero, zero_mul, mul_zero,
      add_zero] using advantage_maliciousGMWCircuitFamilyOfHCom2_compSim_le 3 w w C3 A3 ∅ Z3 κ z,
    by simpa only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, mul_zero, Nat.zero_mul,
      Nat.cast_zero, zero_mul, add_zero] using
      advantage_maliciousGMWCircuitFamilyOfHCom2_compSim_le 3 w w C3 A3 Finset.univ Z3 κ z,
    (advantage_maliciousGMWCircuitFamilyOfHCom2_compSim_le 3 w w C3 A3 {0, 1} Z3 20 z).trans_lt
      (by
        have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
        norm_num [authGMWMultiCap, mpGMWMultiStride, hcap3, hcard]),
    ⟨S3, w3.eligible, w3.close {0, 1} cfPollEnv ⟨cfPollEnv_isPPT, trivial⟩ draw hdraw⟩⟩

/-- Concrete `RuntimeBudget` inhabitation via `exists_polyRuntimeSchedule` on interactive
`cfPollEnv`, instantiating `ConcreteWitness.bound` for both
`maliciousGMWCircuitFamilyOfHCom2_dummy_concreteWitness_of_syncBarrier` and
`maliciousGMWCircuitFamilyOfHCom2_concreteEmulates_of_syncBarrier` with `Game.advantage < 1` at
`(n = 3, κ = 20)`, across all static corruption sets `Cset ∈ {∅, {0}, {0, 1}, Finset.univ}`. -/
private example (Cset : Finset (Fin 3)) :
    let w : ℕ → ℕ := fun k => k + 1
    let C3 := growingAndFamily 3
    let port := maliciousGMWCircuitFamilyOfHCom2RealNetPort 3
    let draw : Computational.Sampler := fun k => pure (encUnary k)
    ∃ S, ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
        (∀ κ, (maliciousGMWCircuitFamilyOfHCom2RuntimeSource 3 port).tester κ (budget κ)
            (dummyAdversary 3 _ _) Cset cfPollEnv draw ∧
          Game.advantage
            (Computational.sampled
              (exec (maliciousGMWCircuitFamilyProtocolOfHCom2 3 w w C3)
                (dummyAdversary 3 _ _) Cset cfPollEnv) draw κ)
            (Computational.sampled
              (exec (fsfeCircuitFamily 3 w w C3).toProtocol
                (maliciousGMWCircuitFamilySimOfHCom2 3 w w C3) Cset cfPollEnv) draw κ) ≤
            maliciousGMWCircuitFamilyOfHCom2Err 3 w w C3 κ ∧
          Game.advantage
            (Computational.sampled
              (exec (maliciousGMWCircuitFamilyProtocolOfHCom2 3 w w C3)
                (dummyAdversary 3 _ _) Cset cfPollEnv) draw κ)
            (Computational.sampled
              (exec (fsfeCircuitFamily 3 w w C3).toProtocol S Cset cfPollEnv) draw κ) ≤
            maliciousGMWCircuitFamilyOfHCom2Err 3 w w C3 κ) ∧
        Game.advantage
          (Computational.sampled
            (exec (maliciousGMWCircuitFamilyProtocolOfHCom2 3 w w C3)
              (dummyAdversary 3 _ _) Cset cfPollEnv) draw 20)
          (Computational.sampled
            (exec (fsfeCircuitFamily 3 w w C3).toProtocol S Cset cfPollEnv) draw 20) < 1 := by
  intro w C3 port draw
  have hw : ComputableInPolyTime w encUnary encUnary := computable_succ_unary
  have hC3 := computable_growingAndFamily_code 3
  have hdraw : IsPPTOn encUnary encBits draw :=
    (show ComputableInPolyTime encUnary encUnary encBits by realize_ppt).isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule cfPollEnv_isPPT hdraw (fun _ => 0) (.const 0)
  have wd := maliciousGMWCircuitFamilyOfHCom2_dummy_concreteWitness_of_syncBarrier 3 C3 hw hC3
  obtain ⟨S, wg⟩ := maliciousGMWCircuitFamilyOfHCom2_concreteEmulates_of_syncBarrier
    3 C3 hw hC3 port (dummyAdversary 3 _ _)
    (maliciousGMWCircuitFamilyOfHCom2Source_eligible_dummy 3)
  have hcap3 : gmwCircuitFamilyCap 3 w w C3 20 = 380 :=
    gmwCircuitFamilyCap_growingAnd3_20
  have herr3 : maliciousGMWCircuitFamilyOfHCom2Err 3 w w C3 20 < 1 := by
    norm_num [maliciousGMWCircuitFamilyOfHCom2Err, authGMWMultiCap, mpGMWMultiStride,
      authGMWWordErr, hcap3]
  have hbound : ∀ κ,
      (maliciousGMWCircuitFamilyOfHCom2RuntimeSource 3 port).tester κ (budget κ)
        (dummyAdversary 3 _ _) Cset cfPollEnv draw ∧
      Game.advantage
        (Computational.sampled
          (exec (maliciousGMWCircuitFamilyProtocolOfHCom2 3 w w C3)
            (dummyAdversary 3 _ _) Cset cfPollEnv) draw κ)
        (Computational.sampled
          (exec (fsfeCircuitFamily 3 w w C3).toProtocol
            (maliciousGMWCircuitFamilySimOfHCom2 3 w w C3) Cset cfPollEnv) draw κ) ≤
        maliciousGMWCircuitFamilyOfHCom2Err 3 w w C3 κ ∧
      Game.advantage
        (Computational.sampled
          (exec (maliciousGMWCircuitFamilyProtocolOfHCom2 3 w w C3)
            (dummyAdversary 3 _ _) Cset cfPollEnv) draw κ)
        (Computational.sampled
          (exec (fsfeCircuitFamily 3 w w C3).toProtocol S Cset cfPollEnv) draw κ) ≤
        maliciousGMWCircuitFamilyOfHCom2Err 3 w w C3 κ := fun κ => by
    have ht : (maliciousGMWCircuitFamilyOfHCom2RuntimeSource 3 port).tester κ (budget κ)
        (dummyAdversary 3 _ _) Cset cfPollEnv draw := ⟨trivial, Nat.zero_le _, hrun κ⟩
    exact ⟨ht, wd.bound κ (budget κ) Cset cfPollEnv draw ht,
      wg.bound κ (budget κ) Cset cfPollEnv draw ht⟩
  exact ⟨S, budget, hpoly, hbound, (hbound 20).2.2.trans_lt herr3⟩

/-- Zero-state `RuntimeBudget` rejection across all adversaries, environments, and samplers,
alongside zero-state stage-environment and sampler rejection. -/
private example {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    (A : ExecAdversary 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2RealQ 3) (Unit ⊕ AuthGMWOfHCom2RealR 3) AdvQ AdvR)
    (Cset : Finset (Fin 3))
    (Z : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler) :
    ¬ (maliciousGMWCircuitFamilyOfHCom2RuntimeSource 3 ctl).tester 0
      ⟨{ tapes := 1, states := 0, steps := 1 }, { tapes := 1, states := 1, steps := 1 }, 0, 0⟩
      A Cset Z draw ∧
    ¬ Computational.WithinStageEnvControlTime (sfeFamilyPartyPort 3) ctl 0 0 0
      { tapes := 1, states := 0, steps := 1 } Z ∧
    ¬ Computational.WithinSamplerControlTime 0 { tapes := 1, states := 0, steps := 1 } draw :=
  ⟨fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun,
    Computational.not_withinStageEnvControlTime_zero_states,
    Computational.not_withinSamplerControlTime_zero_states⟩

private abbrev cfBitsPort : WordPort (List Bool) (List Bool) := UCPPTHybridSim.msgPort

private def cfFeedbackEnv :
    Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) (List Bool) (List Bool) :=
  fun _ _ => do
    let bs ← ProbOracleComp.query
      (spec := execSpec 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) (List Bool) (List Bool))
      (.inr [])
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) (List Bool) (List Bool))
      (.inr bs)
    return false

private theorem cfFeedbackEnv_isPPT :
    cfFeedbackEnv.IsPPT (sfeFamilyPartyPort 2) cfBitsPort := by
  let iE := WordInterface.exec (sfeFamilyPartyPort 2) cfBitsPort
  have hq2 : IsOraclePPTOn (encProd encEnvParam encBits) encBool fun p =>
      ProbOracleComp.lowerWith iE p.1.replyBound
        (ProbOracleComp.query (spec := execSpec 2 (SFEInput (List Bool))
          (SFEOutput (List Bool)) (List Bool) (List Bool)) (.inr p.2) >>= fun _ =>
            pure false) :=
    iE.isOraclePPTOn_lowerWith_queryIgnore (fun p : EnvParam × List Bool => .inr p.2)
      (.const (.inr () : iE.Channel)) (.snd encEnvParam encBits) (by fun_prop)
      (((ComputableInPolyTime.const (encIn := encProd encEnvParam encBits)
        false).isOraclePPTOn).of_eq fun _ => by simp only [ProbOracleComp.lowerWith_pure])
  have hq1 := iE.isOraclePPTOn_lowerWith_queryBind
    (q := fun _ : EnvParam => (.inr [] : RoutedNetQ 2 (SFEInput (List Bool)) (List Bool)))
    (k := fun _ w =>
      ProbOracleComp.query (spec := execSpec 2 (SFEInput (List Bool))
        (SFEOutput (List Bool)) (List Bool) (List Bool)) (.inr w) >>= fun _ => pure false)
    (.const (.inr () : iE.Channel)) (.const []) (by fun_prop) hq2
  exact hq1.of_eq fun _ => rfl

private theorem not_hasPolyRequestCost_cfFeedbackEnv :
    ¬ HasPolyRequestCost (sfeFamilyPartyPort 2) cfBitsPort cfFeedbackEnv := by
  rintro ⟨B, _, hB⟩
  have h1 := hB 0 []
  dsimp only [cfFeedbackEnv, ProbOracleComp.query, OracleComp.query, bind,
    PFunctor.FreeM.bind, pure] at h1
  obtain ⟨_, hcont1⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h1
  have h2 := hcont1 (List.replicate (B (0, []) + 1) true)
  obtain ⟨hcost, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h2
  simp only [WordInterface.exec, WordInterface.requestCost, WordInterface.sum,
    WordInterface.net, cfBitsPort, UCPPTHybridSim.msgPort, Sum.elim_inr, encBits_apply,
    List.length_replicate] at hcost
  omega

private def cfEchoAdv {NQ NR : Type} (net : WordPort NQ NR) :
    ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ NQ) (Unit ⊕ NR) (List Bool) (List Bool) := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => do
      let r ← ProbOracleComp.query
        (spec := netSpec (RoutedNetQ 2 (SFEInput (List Bool)) (Unit ⊕ NQ))
          (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ NR)))
        (.inl ((0 : Fin 2), .query))
      return (s, (cfNetPort 2 net).reply r) }

private theorem cfEchoAdv_isPPT {NQ NR : Type} (subNet : WordPort NQ NR) :
    (cfEchoAdv subNet).IsPPT (cfNetPort 2 subNet) cfBitsPort := by
  let net := cfNetPort 2 subNet
  let iN := WordInterface.net net
  let iE := WordInterface.net cfBitsPort
  let EArg := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
  let q0 : RoutedNetQ 2 (SFEInput (List Bool)) (Unit ⊕ NQ) :=
    .inl ((0 : Fin 2), .query)
  obtain ⟨bound, hbound_poly, hbound_le⟩ := iN.exists_polyBounded_reply_take (n := 2)
  obtain ⟨c, d, hcd⟩ := hbound_poly.exists_le
  have hq : IsOraclePPTOn (Operation := iN.Channel) EArg encBits fun x =>
      iN.reply q0 <$>
        ProbOracleComp.lowerWith iN x.1.replyBound
          (ProbOracleComp.query (spec := netSpec _ _) q0) :=
    iN.isOraclePPTOn_lowerWith_query (.const (iN.channel q0))
      (.const (iN.request q0)) (by
        unfold EArg encHandlerCall
        fun_prop)
  have hmap : IsOraclePPTOn EArg (encProd encBits encBits) fun x =>
      (fun w => (x.2.2, w)) <$>
        (iN.reply q0 <$> ProbOracleComp.lowerWith iN x.1.replyBound
          (ProbOracleComp.query (spec := netSpec _ _) q0)) :=
    hq.map_with (f := fun x w => (x.2.2, w)) (by realize_ppt)
  have hfst := (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length
  have hgrow : PolyBounded (fun x => (encProd (encPPTParam 2) encBits x).length)
      (fun x => bound x.1) :=
    (((PolyBounded.const c).mul ((hfst.add (.const 1)).pow d))).mono fun x => hcd x.1
  refine ⟨{ codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
            init := (show ComputableInPolyTime (fun _ : PPTParam 2 => ([] : List Bool))
              (encPPTParam 2) encBits by realize_ppt).isPPTOn.congr fun _ => by
                dsimp only [cfEchoAdv]
                simp [map_pure]
                rfl
            handle := hmap.of_eq fun x => by
              dsimp only [wordHandle, cfEchoAdv, StateT.run, iN, net]
              rw [ProbOracleComp.lowerWith_bind]
              simp only [Functor.map_map, ProbOracleComp.lowerWith_pure]
              rfl
            normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
            growth := fun p _ => bound p
            growth_poly := hgrow
            preserve := fun p req s y hy => ?_ }⟩
  rw [wordHandle] at hy
  dsimp only [cfEchoAdv, StateT.run] at hy
  rw [ProbOracleComp.lowerWith_bind] at hy
  simp only [ProbOracleComp.lowerWith_pure] at hy
  obtain ⟨z, hz, hyz⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  obtain ⟨r, hr, hzr⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
  rw [OracleComp.eq_of_mem_supportWith_pure hzr] at hyz
  obtain ⟨rfl, rfl⟩ := hyz.symm
  obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound q0 hr
  have hb := hbound_le p q0 u
  rw [List.take_of_length_le hu] at hb
  change (encBits (net.reply (iN.decodeReply q0 u))).length ≤ _
  rw [encBits_apply]
  exact hb.trans (Nat.le_add_left _ _)

private theorem cfEchoAdv_costBounded {NQ NR : Type} (net : WordPort NQ NR) :
    AdversaryRequestCostBounded (cfNetPort 2 net) cfBitsPort (cfEchoAdv net) :=
  ⟨fun _ _ => ((cfNetPort 2 net).query (.inl ((0 : Fin 2), .query))).length + 1,
    .const _, fun _ _ _ => by
      dsimp only [cfEchoAdv, StateT.run, ProbOracleComp.query, OracleComp.query]
      exact ((OracleComp.IsCostBounded.query
        (cost := (WordInterface.net (cfNetPort 2 net)).requestCost)
        (Sum.inr (Sum.inl ((0 : Fin 2), SFEInput.query)))).bind
        fun _ => .pure _ 0).mono (by simp [WordInterface.net, WordInterface.requestCost])⟩

private theorem not_steady_cfEchoAdv {NQ NR : Type} (subNet : WordPort NQ NR) :
    ¬ SteadyAdversaryAdmissible (cfNetPort 2 subNet) cfBitsPort (cfEchoAdv subNet) := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let net := cfNetPort 2 subNet
  let s0 : (cfEchoAdv subNet 0 ∅).State := ([] : List Bool)
  let st0 := (cert.codec 0 ∅).enc s0
  let G := cert.growth ⟨0, 0, ∅⟩ []
  let L := st0.length + G
  let m := 2 * L + 1
  let replyOf : (Fin m → Bool) → List Bool := fun f =>
    net.reply (.inl (some (.output (List.ofFn f))))
  let cap := (Finset.univ : Finset (Fin m → Bool)).sup fun f => (replyOf f).length
  let req0 : (WordInterface.net cfBitsPort).Channel × List Bool := ((), [])
  have hlen : ∀ f : Fin m → Bool, ((cert.codec 0 ∅).enc (replyOf f)).length ≤ L := by
    intro f
    have hmem : (encBits [], (cert.codec 0 ∅).enc (replyOf f)) ∈ OracleComp.support
        (wordHandle (cfEchoAdv subNet) (WordInterface.net net) (WordInterface.net cfBitsPort)
          cert.codec ⟨0, cap, ∅⟩ req0 ((cert.codec 0 ∅).enc s0)) := by
      rw [wordHandle, WordCodec.decode_enc]
      dsimp only [cfEchoAdv, StateT.run, s0]
      rw [ProbOracleComp.lowerWith_bind]
      refine OracleComp.mem_supportWith_map_iff.mpr ⟨([], replyOf f), ?_, rfl⟩
      refine OracleComp.mem_supportWith_bind_iff.mpr ⟨.inl (some (.output (List.ofFn f))), ?_, ?_⟩
      · exact (WordInterface.net net).mem_support_lowerWith_query
          (.inl ((0 : Fin 2), .query)) (.inl (some (.output (List.ofFn f)))) cap
          (Finset.le_sup (f := fun g => (replyOf g).length) (Finset.mem_univ f))
      · rw [ProbOracleComp.lowerWith_pure]
        exact Set.mem_singleton_self _
    have hp := cert.preserve ⟨0, cap, ∅⟩ req0 s0 (encBits [], (cert.codec 0 ∅).enc (replyOf f))
      hmem
    have hg := hsteady ⟨0, 0, ∅⟩ cap []
    exact hp.trans (Nat.add_le_add_left hg _)
  let φ : (Fin m → Bool) → Fin (L + 1) × (Fin L → Bool) := fun f =>
    let w := (cert.codec 0 ∅).enc (replyOf f)
    (⟨w.length, Nat.lt_succ_of_le (hlen f)⟩, fun i => w.getD i false)
  have hφ : Function.Injective φ := by
    intro f₁ f₂ h
    have hlenEq : ((cert.codec 0 ∅).enc (replyOf f₁)).length =
        ((cert.codec 0 ∅).enc (replyOf f₂)).length :=
      congrArg Fin.val (congrArg Prod.fst h)
    have hw : (cert.codec 0 ∅).enc (replyOf f₁) = (cert.codec 0 ∅).enc (replyOf f₂) := by
      refine List.ext_getElem hlenEq fun i hi _ => ?_
      have hiL : i < L := hi.trans_le (hlen f₁)
      have hbit := congrFun (congrArg Prod.snd h) ⟨i, hiL⟩
      dsimp only [φ] at hbit
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlenEq ▸ hi)] at hbit
      simpa only [Option.getD_some] using hbit
    have hrep : replyOf f₁ = replyOf f₂ := (cert.codec 0 ∅).enc.injective hw
    have hdec := congrArg net.replyDecoder.decode hrep
    simp only [replyOf, net.replyDecoder.decode_enc] at hdec
    exact List.ofFn_injective (SFEOutput.output.inj (Option.some.inj (Sum.inl.inj hdec)))
  have hcard := Fintype.card_le_of_injective φ hφ
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hcard
  have hpow : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
  have hm : (L + 1) * 2 ^ L < 2 ^ m := calc
    (L + 1) * 2 ^ L ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_right _ hpow
    _ = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
    _ < 2 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

/-- Interactive `n = 2` `cfBitsPort` environment submitting a valid-length `(κ + 1)`-bit input
on party `1`, exercising `cfEchoAdv` across two control queries (the first triggering `cfEchoAdv`'s
network query and state update, the second reading the saved reply), and polling party `1`. -/
private def cfBitsPollEnv :
    Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) (List Bool) (List Bool) :=
  fun κ z => do
    let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ (List Bool) (List Bool))
      (.inl ((1 : Fin 2), .input (z.headD false :: List.replicate κ true)))
    let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ (List Bool) (List Bool))
      (.inr (z.headD false :: List.replicate κ true))
    let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ (List Bool) (List Bool)) (.inr [true])
    let o ← ProbOracleComp.query (spec := execSpec 2 _ _ (List Bool) (List Bool))
      (.inl ((1 : Fin 2), .query))
    pure (o.isSome || z.headD false)

private theorem cfBitsPollEnv_isPPT : cfBitsPollEnv.IsPPT (sfeFamilyPartyPort 2) cfBitsPort := by
  let iE := WordInterface.exec (sfeFamilyPartyPort 2) cfBitsPort
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hk : ComputableInPolyTime (fun e : EnvParam => List.replicate e.secParam true)
      encEnvParam encBits :=
    (show ComputableInPolyTime EnvParam.secParam encEnvParam encUnary by fun_prop).encoding_comp
  have hw := hb.encoding_comp.bitsAppend hk
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    ((computable_sfeFamilyParty_input hw (1 : Fin 2)).encoding_comp) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ()) hw hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const ([true] : List Bool)) hlim
  have hq₄ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfeFamilyPartyPort 2).query ((1 : Fin 2), .query))) hlim
  have _ := (sfeFamilyPartyPort 2).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((sfeFamilyPartyPort 2).replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by
    realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.seq (hq₄.bind_with
    (second := fun e u => pure (((sfeFamilyPartyPort 2).replyDecoder.decode u).isSome ||
      e.aux.headD false)) hfin.isOraclePPTOn)))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [cfBitsPollEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net, cfBitsPort,
      UCPPTHybridSim.msgPort, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem cfBitsPollEnv_hasPolyCost :
    HasPolyRequestCost (sfeFamilyPartyPort 2) cfBitsPort cfBitsPollEnv := by
  have hb : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD false)
      (encProd encUnary encBits) encBool := by realize_ppt
  have hk : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 true)
      (encProd encUnary encBits) encBits :=
    (ComputableInPolyTime.fst encUnary encBits).encoding_comp
  have hw : ComputableInPolyTime
      (fun p : ℕ × List Bool => p.2.headD false :: List.replicate p.1 true)
      (encProd encUnary encBits) encBits :=
    (hb.encoding_comp.bitsAppend hk).of_enc_eq fun _ => rfl
  have _ := computable_sfeFamilyInput_raw hw
  exact ⟨fun p =>
      ((sfeFamilyPartyPort 2).query ((1 : Fin 2), .input (p.2.headD false ::
        List.replicate p.1 true))).length + 1 +
      ((((p.2.headD false :: List.replicate p.1 true).length + 1)) +
      ((([true] : List Bool).length + 1) +
      ((((sfeFamilyPartyPort 2).query ((1 : Fin 2), .query)).length + 1) + 0))),
    by realize_ppt, fun κ z =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Positive `Profile.execCut` checks, closed `IsPPT` executions, and separation witnesses on
genuine interactive environments (`cfPollEnv` at `n = 3` and `cfBitsPollEnv` at `n = 2`):
* `maliciousGMWCircuitFamilyOfHCom2_execCut_dummy_witness_of_syncBarrier`,
  `maliciousGMWCircuitFamilyOfHCom2_execCut_admissible_witness_of_syncBarrier`,
  `maliciousGMWCircuitFamilyOfHCom2_emulatesOn_execCut_admissible_of_syncBarrier`,
  `isPPT_ideal_exec_maliciousGMWCircuitFamilyOfHCom2`, and
  `isPPT_real_exec_maliciousGMWCircuitFamilyOfHCom2` instantiate across `∅`, `{0}`, `{0, 1}`, and
  `Finset.univ` at `n = 3` on `cfPollEnv` (including `Negligible` sampled `Game.advantage`).
* `cfEchoAdv` is strict PPT and `AdversaryRequestCostBounded` yet `¬ SteadyAdversaryAdmissible`;
  `execCap_maliciousGMWCircuitFamilyProtocolOfHCom2_of_cost` and
  `isPPT_real_exec_maliciousGMWCircuitFamilyOfHCom2` nonetheless accept it unconditionally on the
  multi-activation interactive environment `cfBitsPollEnv`.
* `cfFeedbackEnv` is `IsPPT` and accepted by uncapped `maliciousGMWCircuitFamilyOfHCom2Source`, yet
  rejected by `maliciousGMWCircuitFamilyOfHCom2ExecCutSource` via `¬ HasPolyRequestCost`. -/
private example :
    let w : ℕ → ℕ := fun k => k + 1
    let echo := cfEchoAdv (authGMWOfHCom2RealNetPort 2)
    let C2 := growingAndFamily 2
    let C3 := growingAndFamily 3
    let port3 := maliciousGMWCircuitFamilyOfHCom2RealNetPort 3
    let draw : Computational.Sampler := fun k => pure (encUnary k)
    (∀ Cset ∈ ([∅, {0}, {0, 1}, Finset.univ] : List (Finset (Fin 3))),
      (maliciousGMWCircuitFamilyExecCutTarget 3 w w C3 port3).Tests (sfeFamilyPartyPort 3) port3
        (maliciousGMWCircuitFamilySimOfHCom2 3 w w C3) Cset cfPollEnv ∧
      (maliciousGMWCircuitFamilyExecCutTarget 3 w w C3 port3).Tests (sfeFamilyPartyPort 3) port3
        (UC.compSim (maliciousGMWCircuitFamilySimOfHCom2 3 w w C3) (dummyAdversary 3 _ _))
        Cset cfPollEnv ∧
      IsPPT encBool (fun κ z =>
        exec (fsfeCircuitFamily 3 w w C3).toProtocol
          (UC.compSim (maliciousGMWCircuitFamilySimOfHCom2 3 w w C3) (dummyAdversary 3 _ _))
          Cset cfPollEnv κ z) ∧
      IsPPT encBool (fun κ z =>
        exec (maliciousGMWCircuitFamilyProtocolOfHCom2 3 w w C3)
          (dummyAdversary 3 _ _) Cset cfPollEnv κ z) ∧
      Negligible fun k => Game.advantage
        (Computational.sampled
          (exec (maliciousGMWCircuitFamilyProtocolOfHCom2 3 w w C3)
            (dummyAdversary 3 _ _) Cset cfPollEnv) draw k)
        (Computational.sampled
          (exec (fsfeCircuitFamily 3 w w C3).toProtocol
            (maliciousGMWCircuitFamilySimOfHCom2 3 w w C3) Cset cfPollEnv) draw k)) ∧
    Computational.EmulatesOn (sfeFamilyPartyPort 3) port3
      (maliciousGMWCircuitFamilyOfHCom2ExecCutSource 3 port3)
      (maliciousGMWCircuitFamilyExecCutTarget 3 w w C3 port3)
      (maliciousGMWCircuitFamilyProtocolOfHCom2 3 w w C3)
      (fsfeCircuitFamily 3 w w C3).toProtocol ∧
    Computational.ExecCap (sfeFamilyPartyPort 2)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfHCom2RealNetPort 2)) cfBitsPort
      (maliciousGMWCircuitFamilyProtocolOfHCom2 2 w w C2) echo {0} cfBitsPollEnv ∧
    IsPPT encBool (fun κ z =>
      exec (maliciousGMWCircuitFamilyProtocolOfHCom2 2 w w C2)
        echo {0} cfBitsPollEnv κ z) ∧
    ¬ SteadyAdversaryAdmissible (maliciousGMWCircuitFamilyOfHCom2RealNetPort 2)
      cfBitsPort echo ∧
    (maliciousGMWCircuitFamilyOfHCom2Source 2 cfBitsPort).Tests (sfeFamilyPartyPort 2)
      cfBitsPort echo ∅ cfFeedbackEnv ∧
    ¬ (maliciousGMWCircuitFamilyOfHCom2ExecCutSource 2 cfBitsPort).Tests (sfeFamilyPartyPort 2)
      cfBitsPort echo ∅ cfFeedbackEnv := by
  intro w echo C2 C3 port3 draw
  have hC2 := computable_growingAndFamily_code 2
  have hC3 := computable_growingAndFamily_code 3
  have hDummy3 := maliciousGMWCircuitFamilyOfHCom2Source_eligible_dummy 3
  have hZ3 : (maliciousGMWCircuitFamilyOfHCom2ExecCutSource 3 port3).Tests
      (sfeFamilyPartyPort 3) port3 (dummyAdversary 3 _ _) ∅ cfPollEnv :=
    ⟨cfPollEnv_isPPT, cfPollEnv_hasPolyCost⟩
  have hdw3 := maliciousGMWCircuitFamilyOfHCom2_execCut_dummy_witness_of_syncBarrier
    3 C3 computable_succ_unary hC3
  have haw3 := maliciousGMWCircuitFamilyOfHCom2_execCut_admissible_witness_of_syncBarrier
    3 C3 computable_succ_unary hC3 port3 hDummy3
  have hdraw : IsPPTOn encUnary encBits draw :=
    (show ComputableInPolyTime encUnary encUnary encBits by realize_ppt).isPPTOn
  refine ⟨fun Cset _ => ⟨hdw3.carry Cset cfPollEnv hZ3, haw3.carry Cset cfPollEnv hZ3,
      isPPT_ideal_exec_maliciousGMWCircuitFamilyOfHCom2 3 C3 computable_succ_unary hC3
        port3 hDummy3 Cset hZ3,
      isPPT_real_exec_maliciousGMWCircuitFamilyOfHCom2 3 C3 computable_succ_unary hC3
        port3 hDummy3.1 hDummy3.2.requestCostBounded Cset cfPollEnv_isPPT cfPollEnv_hasPolyCost,
      hdw3.close Cset cfPollEnv hZ3 draw hdraw⟩,
    maliciousGMWCircuitFamilyOfHCom2_emulatesOn_execCut_admissible_of_syncBarrier
      3 C3 computable_succ_unary hC3 port3,
    execCap_maliciousGMWCircuitFamilyProtocolOfHCom2_of_cost 2 C2 computable_succ_unary hC2
      cfBitsPort (cfEchoAdv_isPPT _) (cfEchoAdv_costBounded _) {0} cfBitsPollEnv
      cfBitsPollEnv_hasPolyCost,
    isPPT_real_exec_maliciousGMWCircuitFamilyOfHCom2 2 C2 computable_succ_unary hC2
      cfBitsPort (cfEchoAdv_isPPT _) (cfEchoAdv_costBounded _) {0} cfBitsPollEnv_isPPT
      cfBitsPollEnv_hasPolyCost,
    not_steady_cfEchoAdv _, ⟨cfFeedbackEnv_isPPT, trivial⟩,
    fun h => not_hasPolyRequestCost_cfFeedbackEnv h.2⟩

/-! ### Uniform circuit families directly over `(fHCom2Word, fot Bool)`

Client tests for `MaliciousGMWCircuitFamilyOfHCom2OT` (`#1212`, `#5285`, `#10521`) on
`growingAndFamily n`:
1. Strict-PPT certificates and concrete, asymptotic, and `Profile.execCut` emulation at
   `n = 1, 2, 3` over an arbitrary control port.
2. `0 < err < 1` at `(n = 3, κ = 80, q = 5)`, attained by the 5-call environment `otPollEnv` for
   every static corruption set, with rejection at `q = 0` when the corruption set is not downward
   closed.
3. Refutation of `Computational.EmulatesOn` for a protocol that outputs before any input.
4. Separation of the uncapped and `Profile.execCut` targets by `doublingAdv` and
   `iteratedFeedbackEnv`, and real-side caps for the non-steady `cfEchoAdv`. -/

/-- Commitment query forwarded to `fHCom2Word` inside session `0` (`multiHComWordProtocol`). -/
private def otHCom2Query : RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfHCom2OTRealQ 3) :=
  .inr (.inr (.inr (.sub 0 (.inr (.sub ⟨0, by decide⟩ (.inl (1, .commit 2 true)))))))

/-- Receiver choice forwarded to an `fot Bool` session inside the first pairwise multiplication
session. -/
private def otBitOTQuery : RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfHCom2OTRealQ 3) :=
  .inr (.inr (.inr (.sub (⟨0, by decide⟩ : Fin (pairCount 3)).succ
    (.inr (.sub 1 (.inr (.sub ⟨⟨0, 1, 2, 3⟩, 0, 0⟩ (.inr (.sub 0 (.inl (1, .choose true)))))))))))

/-- `pollEnv` over `(fHCom2Word, fot Bool)`. -/
private abbrev otPollEnv : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
    (RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfHCom2OTRealQ 3))
    (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfHCom2OTRealR 3)) :=
  pollEnv otHCom2Query otBitOTQuery

private theorem pollEnv_isQueryBounded {NQ NR : Type}
    (q₁ q₂ : RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ NQ)) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (pollEnv (NR := NR) q₁ q₂ κ z) 5 :=
  (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem otPollEnv_isQueryBounded (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (otPollEnv κ z) 5 :=
  pollEnv_isQueryBounded otHCom2Query otBitOTQuery κ z

private theorem otPollEnv_tests (Cset : Finset (Fin 3)) :
    (maliciousGMWCircuitFamilyOfHCom2OTExecCutSource 3
      (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort 3)).Tests (sfeFamilyPartyPort 3)
      (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort 3) (dummyAdversary 3 _ _) Cset otPollEnv :=
  ⟨pollEnv_isPPT _ _ _, .inr ⟨Polynomial.C 5, fun κ z => by
    rw [absorbAdversary_dummy, Polynomial.eval_C]
    exact otPollEnv_isQueryBounded κ z⟩, pollEnv_hasPolyCost _ _ _⟩

/-- Auxiliary-input sampler whose output length grows with `κ`. -/
private def unaryDraw : Computational.Sampler := fun k => pure (encUnary k)

private theorem isPPTOn_unaryDraw : IsPPTOn encUnary encBits unaryDraw :=
  (show ComputableInPolyTime encUnary encUnary encBits by realize_ppt).isPPTOn

private theorem ot_certificates (n : ℕ) [NeZero n] {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    let w : ℕ → ℕ := fun k => k + 1
    let C := growingAndFamily n
    let port := maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n
    let P := maliciousGMWCircuitFamilyProtocolOfHCom2OT n w w C
    let F := (fsfeCircuitFamily n w w C).toProtocol
    let Sim := maliciousGMWCircuitFamilySimOfHCom2OT n w w C
    P.IsPPT (sfeFamilyPartyPort n)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
          (authGMWOfHCom2OTRealNetPort n)) ∧
      Sim.IsPPT (sfeFamilyIdealNetPort n) port ∧
      (compSim Sim (dummyAdversary n _ _)).IsPPT (sfeFamilyIdealNetPort n) port ∧
      Computational.ConcreteEmulates (maliciousGMWCircuitFamilyOfHCom2OTCallSource n ctl)
        (maliciousGMWCircuitFamilyCallTarget n ctl) P F (fun _ q => q)
        (maliciousGMWCircuitFamilyOfHCom2OTErr n w w C) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
        (maliciousGMWCircuitFamilyOfHCom2OTSource n ctl)
        (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) P F ∧
      Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
        (maliciousGMWCircuitFamilyOfHCom2OTExecCutSource n ctl)
        (maliciousGMWCircuitFamilyExecCutTarget n w w C ctl) P F ∧
      Negligible fun κ => maliciousGMWCircuitFamilyOfHCom2OTErr n w w C κ (κ + 1) := by
  intro w C port P F Sim
  have hC := computable_growingAndFamily_code n
  exact ⟨maliciousGMWCircuitFamilyProtocolOfHCom2OT_isPPT n C computable_succ_unary hC,
    maliciousGMWCircuitFamilySimOfHCom2OT_isPPT n C computable_succ_unary hC,
    isPPT_compSim_maliciousGMWCircuitFamilySimOfHCom2OT n C computable_succ_unary hC
      (maliciousGMWCircuitFamilyOfHCom2OTSource_eligible_dummy n).2,
    maliciousGMWCircuitFamilyOfHCom2OT_concreteEmulates_of_syncBarrier n C computable_succ_unary hC
      ctl,
    maliciousGMWCircuitFamilyOfHCom2OT_emulatesOn_admissible_of_syncBarrier n C
      computable_succ_unary hC ctl,
    maliciousGMWCircuitFamilyOfHCom2OT_emulatesOn_execCut_admissible_of_syncBarrier n C
      computable_succ_unary hC ctl,
    negligible_maliciousGMWCircuitFamilyOfHCom2OTErr n C
      (polynomiallyBounded_gmwCircuitFamilyCap n computable_succ_unary hC) (by fun_prop)⟩

private example {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :=
  And.intro (ot_certificates 1 ctl) (And.intro (ot_certificates 2 ctl) (ot_certificates 3 ctl))

/-- At `n = 0`, `negligible_maliciousGMWCircuitFamilyOfHCom2OTErr` accepts an exponential output
width `wOut κ = 2 ^ κ` without a separate `PolynomiallyBounded wOut` hypothesis. -/
private example :
    Negligible fun κ => maliciousGMWCircuitFamilyOfHCom2OTErr 0 (fun _ => 0) (fun κ => 2 ^ κ)
      (fun _ => ⟨.empty, fun u => absurd u.isLt (by simp)⟩) κ (κ + 1) :=
  negligible_maliciousGMWCircuitFamilyOfHCom2OTErr 0 _
    ((PolynomiallyBounded.const 2).mono_of_le fun _ => by
      simp [gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq]) (by fun_prop)

private theorem otErr_growingAnd3_80 :
    0 < maliciousGMWCircuitFamilyOfHCom2OTErr 3 (fun k => k + 1) (fun k => k + 1)
        (growingAndFamily 3) 80 5 ∧
      maliciousGMWCircuitFamilyOfHCom2OTErr 3 (fun k => k + 1) (fun k => k + 1)
        (growingAndFamily 3) 80 5 < 1 := by
  have hpc : pairCount 3 = 3 := by decide
  have hnum (cap : ℕ → ℕ) (hcap : cap 80 = 18 * 80 + 20) :
      0 < authGMWOfHCom2OTErr 3 cap 80 (ucAbsorbBound 5 (cap 80 + 3 * (80 + 1 + 1))) ∧
        authGMWOfHCom2OTErr 3 cap 80 (ucAbsorbBound 5 (cap 80 + 3 * (80 + 1 + 1))) < 1 := by
    norm_num [authGMWOfHCom2OTErr, authGMWOfHCom2OTBaseErr, authGMWOfHCom2OTCalls, hpc, hcap,
      hComMulOfHCom2Err, hComMulOTErr, hComMulOTCalls, authGMWWordErr, authGMWPairCap,
      authGMWMultiCap, mpGMWPairStride, mpGMWMultiStride, authGMWHybridBudget, ucAbsorbBound,
      mulExtCap, mulSlotStride, mulCheckReps, mulOTLen]
  exact hnum _ (gmwCircuitFamilyCap_growingAnd3 80)

/-- For every static corruption set at `n = 3` (including `{1}` and the corrupted majority `{1, 2}`,
which are not downward closed), the sampled advantage on `otPollEnv` is bounded by the 5-call error,
below `1` at `κ = 80`, and negligible. -/
private example (Cset : Finset (Fin 3)) :
    let w : ℕ → ℕ := fun k => k + 1
    let C := growingAndFamily 3
    let adv : ℕ → ℝ≥0 := fun κ => Game.advantage
      (Computational.sampled (exec (maliciousGMWCircuitFamilyProtocolOfHCom2OT 3 w w C)
        (dummyAdversary 3 _ _) Cset otPollEnv) unaryDraw κ)
      (Computational.sampled (exec (fsfeCircuitFamily 3 w w C).toProtocol
        (maliciousGMWCircuitFamilySimOfHCom2OT 3 w w C) Cset otPollEnv) unaryDraw κ)
    (∀ κ, adv κ ≤ maliciousGMWCircuitFamilyOfHCom2OTErr 3 w w C κ 5) ∧ adv 80 < 1 ∧
      Negligible adv := by
  intro w C adv
  have hw : ComputableInPolyTime w encUnary encUnary := computable_succ_unary
  have hC := computable_growingAndFamily_code 3
  have wD := maliciousGMWCircuitFamilyOfHCom2OT_dummy_concreteWitness_of_syncBarrier
    (wIn := w) (wOut := w) 3 C hw hC
  have ht (κ : ℕ) : (maliciousGMWCircuitFamilyOfHCom2OTCallSource 3
      (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort 3)).tester κ 5 (dummyAdversary 3 _ _) Cset
      otPollEnv unaryDraw := .inr fun z _ => by
    rw [absorbAdversary_dummy]
    exact otPollEnv_isQueryBounded κ z
  have hbound (κ : ℕ) : adv κ ≤ maliciousGMWCircuitFamilyOfHCom2OTErr 3 w w C κ 5 :=
    wD.bound κ 5 Cset otPollEnv unaryDraw (ht κ)
  exact ⟨hbound, (hbound 80).trans_lt otErr_growingAnd3_80.2,
    (maliciousGMWCircuitFamilyOfHCom2OT_execCut_dummy_witness_of_syncBarrier
      (wIn := w) (wOut := w) 3 C hw hC).close Cset otPollEnv (otPollEnv_tests Cset) unaryDraw
      isPPTOn_unaryDraw⟩

/-- For every static corruption set at `n = 3`, the `Profile.execCut` target admits `otPollEnv` with
both simulators, and both untruncated executions are strict PPT. -/
private example (Cset : Finset (Fin 3)) :
    let w : ℕ → ℕ := fun k => k + 1
    let C := growingAndFamily 3
    let port := maliciousGMWCircuitFamilyOfHCom2OTRealNetPort 3
    let F := (fsfeCircuitFamily 3 w w C).toProtocol
    let Sim := maliciousGMWCircuitFamilySimOfHCom2OT 3 w w C
    let T := maliciousGMWCircuitFamilyExecCutTarget 3 w w C port
    T.Tests (sfeFamilyPartyPort 3) port Sim Cset otPollEnv ∧
      T.Tests (sfeFamilyPartyPort 3) port (compSim Sim (dummyAdversary 3 _ _)) Cset otPollEnv ∧
      IsPPT encBool (fun κ z =>
        exec F (compSim Sim (dummyAdversary 3 _ _)) Cset otPollEnv κ z) ∧
      IsPPT encBool (fun κ z => exec (maliciousGMWCircuitFamilyProtocolOfHCom2OT 3 w w C)
        (dummyAdversary 3 _ _) Cset otPollEnv κ z) := by
  intro w C port F Sim T
  have hw : ComputableInPolyTime w encUnary encUnary := computable_succ_unary
  have hC := computable_growingAndFamily_code 3
  have hD := maliciousGMWCircuitFamilyOfHCom2OTSource_eligible_dummy 3
  have hZ := otPollEnv_tests Cset
  exact ⟨(maliciousGMWCircuitFamilyOfHCom2OT_execCut_dummy_witness_of_syncBarrier
      (wIn := w) (wOut := w) 3 C hw hC).carry Cset otPollEnv hZ,
    (maliciousGMWCircuitFamilyOfHCom2OT_execCut_admissible_witness_of_syncBarrier
      (wIn := w) (wOut := w) 3 C hw hC port hD).carry Cset otPollEnv hZ,
    isPPT_ideal_exec_maliciousGMWCircuitFamilyOfHCom2OT (wIn := w) (wOut := w) 3 C hw hC hD.2 Cset
      (pollEnv_isPPT _ _ _) (pollEnv_hasPolyCost _ _ _),
    isPPT_real_exec_maliciousGMWCircuitFamilyOfHCom2OT (wIn := w) (wOut := w) 3 C hw hC hD.1
      hD.2.requestCostBounded Cset (pollEnv_isPPT _ _ _) (pollEnv_hasPolyCost _ _ _)⟩

/-- Pointwise bounds for arbitrary adversaries and environments at `n = 3`: no call bound on the
downward-closed corruption sets, and the call-indexed tester rejects `otPollEnv` at `q = 0` on `{1}`
and `{1, 2}`. -/
private example {AdvQ AdvR : Type}
    (A : ExecAdversary 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ 3) (Unit ⊕ AuthGMWOfHCom2OTRealR 3) AdvQ AdvR)
    (Z : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ q : ℕ) (z : List Bool) (draw : Computational.Sampler) :
    let w : ℕ → ℕ := fun k => k + 1
    let C := growingAndFamily 3
    let P := maliciousGMWCircuitFamilyProtocolOfHCom2OT 3 w w C
    let F := (fsfeCircuitFamily 3 w w C).toProtocol
    let S := compSim (maliciousGMWCircuitFamilySimOfHCom2OT 3 w w C) A
    (∀ Cset ∈ ([∅, {0}, {0, 1}, Finset.univ] : List (Finset (Fin 3))),
      UC.advantage P F A S Cset Z κ z ≤
        authGMWOfHCom2OTBaseErr 3 (gmwCircuitFamilyCap 3 w w C) κ) ∧
    (OracleComp.IsQueryBounded (absorbAdversary {1, 2} A Z κ z) q →
      UC.advantage P F A S {1, 2} Z κ z ≤ maliciousGMWCircuitFamilyOfHCom2OTErr 3 w w C κ q) ∧
    ∀ Cset ∈ ([{1}, {1, 2}] : List (Finset (Fin 3))),
      ¬ (maliciousGMWCircuitFamilyOfHCom2OTCallSource 3
        (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort 3)).tester κ 0 (dummyAdversary 3 _ _) Cset
        otPollEnv draw := by
  intro w C P F S
  refine ⟨fun Cset hCset =>
    advantage_maliciousGMWCircuitFamilyOfHCom2OT_compSim_le_of_exact 3 w w C A ?_ Z κ z,
    advantage_maliciousGMWCircuitFamilyOfHCom2OT_compSim_le 3 w w C A {1, 2} Z κ q z, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hCset
    rcases hCset with rfl | rfl | rfl | rfl <;> decide
  · rintro Cset hCset (hdown | hq)
    · have h1 : (1 : Fin 3) ∈ Cset ∧ (0 : Fin 3) ∉ Cset := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hCset
        rcases hCset with rfl | rfl <;> decide
      exact h1.2 (hdown 0 1 (by decide) h1.1)
    · obtain ⟨z, hz⟩ := (draw κ).eval.support_nonempty
      have h0 := hq z hz
      rw [absorbAdversary_dummy] at h0
      exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp h0).1 (by decide)

/-! #### A protocol that does not emulate `fsfeCircuitFamily` -/

/-- Outputs an empty word to every polling party, before any input. -/
private def eagerProtocol {NQ NR : Type} : Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Unit ⊕ NQ) (Unit ⊕ NR) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle := fun
      | .inl _, s => pure (some (.output []), s)
      | .inr _, s => pure (.inl (), s) }

/-- Polls party `0` once and reports whether it has an output. -/
private def pollOnceEnv {AdvQ AdvR : Type} :
    Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR := fun _ _ => do
  let o ← ProbOracleComp.query (spec := execSpec 2 _ _ AdvQ AdvR) (.inl ((0 : Fin 2), .query))
  pure o.isSome

private theorem pollOnceEnv_isPPT {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    pollOnceEnv.IsPPT (sfeFamilyPartyPort 2) ctl := by
  let iE := WordInterface.exec (sfeFamilyPartyPort 2) ctl
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have _ := (sfeFamilyPartyPort 2).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((sfeFamilyPartyPort 2).replyDecoder.decode p.2).isSome)
      (encProd encEnvParam encBits) encBool := by
    realize_ppt
  exact ((IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfeFamilyPartyPort 2).query ((0 : Fin 2), .query))) hlim).bind_with
    (second := fun _ u => pure ((sfeFamilyPartyPort 2).replyDecoder.decode u).isSome)
    hfin.isOraclePPTOn).congr fun e _ o t => by
      apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
      simp only [pollOnceEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        bind_map_left, iE, WordInterface.exec, WordInterface.sum, Sum.map_inl, Sum.elim_inl]
      rfl

private theorem eval_exec_fsfe_pollOnce {AdvQ AdvR : Type} {w : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * w κ) (2 * w κ))
    (S : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 2) (SFEBackdoorReply 2) AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec (fsfeCircuitFamily 2 w w C).toProtocol S ∅ pollOnceEnv κ z).eval = PMF.pure false := by
  let F := (fsfeCircuitFamily 2 w w C).toProtocol
  let mkSt (s : (S κ ∅).State) : (execMachine F S κ ∅).State :=
    (s, ({ secParam := κ } : SFEFamilyState 2))
  change (exec F S ∅ pollOnceEnv κ z).eval = PMF.pure false
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  have hinit : (execMachine F S κ ∅).init.eval = (S κ ∅).init.eval.map mkSt := by
    simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter, F,
      IdealFunctionality.toProtocol, fsfeCircuitFamily, mkSt]
  rw [hinit, PMF.bind_map]
  refine (congrArg (PMF.bind _) (funext fun s => ?_)).trans (PMF.bind_const _ _)
  dsimp only [Function.comp_apply, pollOnceEnv]
  rw [Machine.runFrom_bind, Machine.runFrom_query,
    execMachine_handle_inl_of_notMem F S κ ∅ (Finset.notMem_empty _)]
  let res : Option (SFEOutput (List Bool)) × (F κ ∅).State :=
    SFEFamilyState.input w w C (0 : Fin 2) .query { secParam := κ }
  have hq : ((F κ ∅).handle (.inl ((0 : Fin 2), .query))).run (mkSt s).2 = pure res := rfl
  rw [hq, map_pure, pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  refine congrArg PMF.pure ?_
  simp [res, SFEFamilyState.input, SFEState.partyOutput]

private theorem eval_exec_eager_pollOnce {NQ NR : Type} (κ : ℕ) (z : List Bool) :
    (exec (eagerProtocol (NQ := NQ) (NR := NR)) (dummyAdversary 2 _ _) ∅ pollOnceEnv κ z).eval =
      PMF.pure true := by
  rw [exec_dummyAdversary]
  simp [Machine.run, pollOnceEnv, corruptRouter, routeNet, eagerProtocol, StateT.run,
    Machine.runFrom_query, Machine.link]

private theorem not_close_eager {NQ NR : Type} {w : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * w κ) (2 * w κ))
    (S : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 2) (SFEBackdoorReply 2)
      (RoutedNetQ 2 (SFEInput (List Bool)) (Unit ⊕ NQ))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ NR))) :
    ¬ Computational.Close
      (exec (eagerProtocol (NQ := NQ) (NR := NR)) (dummyAdversary 2 _ _) ∅ pollOnceEnv)
      (exec (fsfeCircuitFamily 2 w w C).toProtocol S ∅ pollOnceEnv) := fun h => by
  refine not_negligible_const one_ne_zero
    (negligible_of_le (h unaryDraw isPPTOn_unaryDraw) fun κ => ?_)
  simp [-exec_dummyAdversary, Computational.sampled, unaryDraw, eval_exec_eager_pollOnce,
    eval_exec_fsfe_pollOnce, Game.advantage_pure_false, Game.succProbability]

/-- `eagerProtocol` satisfies neither the uncapped nor the `Profile.execCut` emulation statement
proved for `maliciousGMWCircuitFamilyProtocolOfHCom2OT` at `n = 2`. -/
private example :
    let w : ℕ → ℕ := fun k => k + 1
    let C := growingAndFamily 2
    let port := maliciousGMWCircuitFamilyOfHCom2OTRealNetPort 2
    let F := (fsfeCircuitFamily 2 w w C).toProtocol
    ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) port
        (maliciousGMWCircuitFamilyOfHCom2OTSource 2 port) (maliciousGMWCircuitFamilyTarget 2 _ _)
        eagerProtocol F ∧
      ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) port
        (maliciousGMWCircuitFamilyOfHCom2OTExecCutSource 2 port)
        (maliciousGMWCircuitFamilyExecCutTarget 2 w w C port) eagerProtocol F := by
  intro w C port F
  have hD := maliciousGMWCircuitFamilyOfHCom2OTSource_eligible_dummy 2
  have hdown : ∀ i j : Fin 2, i < j → j ∈ (∅ : Finset (Fin 2)) → i ∈ (∅ : Finset (Fin 2)) := by
    decide
  have hcost : HasPolyRequestCost (sfeFamilyPartyPort 2) port pollOnceEnv :=
    ⟨fun _ => ((sfeFamilyPartyPort 2).query ((0 : Fin 2), .query)).length + 1, .const _, fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, hS⟩ := h _ hD
    exact not_close_eager C S (hS.close ∅ pollOnceEnv ⟨pollOnceEnv_isPPT port, .inl hdown⟩)
  · obtain ⟨S, hS⟩ := h _ hD
    exact not_close_eager C S (hS.close ∅ pollOnceEnv ⟨pollOnceEnv_isPPT port, .inl hdown, hcost⟩)

/-! #### Separation of the uncapped and execution-capped targets -/

/-- Stateless adversary that never uses the network and answers a control word `w` by `w ++ w`. -/
private def doublingAdv {NQ NR : Type} : ExecAdversary 2 (SFEInput (List Bool))
    (SFEOutput (List Bool)) (Unit ⊕ NQ) (Unit ⊕ NR) (List Bool) (List Bool) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle := fun w s => pure (w ++ w, s) }

private theorem doublingAdv_isPPT {NQ NR : Type} (net : WordPort NQ NR) :
    doublingAdv.IsPPT (cfNetPort 2 net) cfBitsPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.1.2) EArg encBits := by
    unfold EArg encHandlerCall
    fun_prop
  exact ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (((hreq.bitsAppend hreq).prod
      (ComputableInPolyTime.const ([] : List Bool))).isOraclePPTOn).congr
        fun x _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

private theorem doublingAdv_steady {NQ NR : Type} (net : WordPort NQ NR) :
    SteadyAdversaryAdmissible (cfNetPort 2 net) cfBitsPort doublingAdv where
  steady := by
    obtain ⟨a⟩ := doublingAdv_isPPT net
    exact a.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

private abbrev CtrlSpec := execSpec 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) (List Bool)
  (List Bool)

/-- Feeds each control reply back as the next control request for `k` rounds. -/
private def feedbackRounds : ℕ → List Bool → ProbOracleComp CtrlSpec Bool
  | 0, _ => pure true
  | k + 1, w => ProbOracleComp.query (spec := CtrlSpec) (.inr w) >>= feedbackRounds k

/-- `κ + 1` feedback rounds starting from a one-bit word. -/
private def iteratedFeedbackEnv :
    Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) (List Bool) (List Bool) :=
  fun κ _ => feedbackRounds (κ + 1) [true]

private theorem lowerWith_feedbackRounds (b k : ℕ) (w : List Bool) :
    ProbOracleComp.lowerWith (WordInterface.exec (sfeFamilyPartyPort 2) cfBitsPort) b
        (feedbackRounds k w) =
      (fun _ => true) <$> OracleComp.iterate k (fun u => List.take b <$> ProbOracleComp.query
        (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool) (.inr (), u)) w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [feedbackRounds, ProbOracleComp.lowerWith_bind, map_eq_bind_pure_comp,
      OracleComp.iterate_succ_bind]
    simp only [ih, map_eq_bind_pure_comp]
    rfl

private theorem iteratedFeedbackEnv_isPPT :
    iteratedFeedbackEnv.IsPPT (sfeFamilyPartyPort 2) cfBitsPort := by
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp (Unit ⊕ Unit) (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool) (.inr (), w)
  have hstep : IsOraclePPTOn (encProd encEnvParam encBits) encBits (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr ()) (.snd encEnvParam encBits) (by fun_prop)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + 1) (by fun_prop) (.const [true]) hstep
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    fun e _ next hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _)
  exact (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t)
      (lowerWith_feedbackRounds e.replyBound (e.secParam + 1) [true]).symm

private theorem two_pow_le_of_repliesFitOn {ιI : Type} {I : ιI → Type} {iI : WordInterface I}
    {M : Machine I CtrlSpec}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ} (k : ℕ)
    (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec (sfeFamilyPartyPort 2) cfBitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool))) (feedbackRounds (k + 1) w) s PUnit.unit) :
    2 ^ (k + 1) * w.length ≤ L := by
  have hstep (k : ℕ) (w : List Bool) (s : M.State)
      (hfit : RepliesFitOn M iI (WordInterface.exec (sfeFamilyPartyPort 2) cfBitsPort) 0 L
        (fun _ => (pure [] : StateT PUnit PMF (List Bool))) (feedbackRounds (k + 1) w) s
        PUnit.unit) :
      (w ++ w).length ≤ L ∧ ∃ s', RepliesFitOn M iI
        (WordInterface.exec (sfeFamilyPartyPort 2) cfBitsPort) 0 L
        (fun _ => (pure [] : StateT PUnit PMF (List Bool))) (feedbackRounds k (w ++ w)) s'
        PUnit.unit := by
    change RepliesFitOn M iI _ 0 L _
      (PFunctor.FreeM.liftBind (Sum.inr (Sum.inr w)) (feedbackRounds k)) s _ at hfit
    cases hfit with
    | query fits next =>
      obtain ⟨s', hs'⟩ := hM w s
      have hmem : ((w ++ w, s'), PUnit.unit) ∈ (ProbOracleComp.runWith
          (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
          (ProbOracleComp.lowerWith iI 0 ((M.handle (.inr w)).run s)) PUnit.unit).support := by
        rw [hs']
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      exact ⟨fits _ hmem, s', next _ hmem⟩
  induction k generalizing w s with
  | zero =>
    obtain ⟨hlen, _⟩ := hstep _ w s hfit
    simpa [two_mul] using hlen
  | succ k ih =>
    obtain ⟨_, s', hnext⟩ := hstep _ w s hfit
    have h := ih (w ++ w) s' hnext
    rw [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
    exact h

/-- No simulator that answers every control word `w` by `w ++ w` satisfies
`Computational.AdversaryCap` with `iteratedFeedbackEnv`. -/
private theorem not_adversaryCap_iteratedFeedbackEnv {NQ NR : Type} {net : WordPort NQ NR}
    {S : Adversary 2 (List Bool) (List Bool) NQ NR} (Cset : Finset (Fin 2))
    (hS : ∀ κ w s, ∃ s', ((S κ Cset).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap (sfeFamilyPartyPort 2) net cfBitsPort S Cset
      iteratedFeedbackEnv := by
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  obtain ⟨s₀, hs₀⟩ := (S κ Cset).init.eval.support_nonempty
  have h := two_pow_le_of_repliesFitOn (M := liftAdversary (S κ Cset)) (fun w s => by
      obtain ⟨s', hs'⟩ := hS κ w s
      refine ⟨s', ?_⟩
      simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
      rw [hs', Machine.liftRightProgram_pure])
    κ [true] s₀ (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

/-- Separation (`#10521`) at `n = 2`, `Cset = {0}`. The uncapped theorem gives a witness for the
`SteadyAdversaryAdmissible` adversary `doublingAdv`, and both uncapped profiles admit
`iteratedFeedbackEnv`. The `Profile.execCut` target rejects the same simulator with
`iteratedFeedbackEnv`, so the hardened source must reject that environment, although it admits
`doublingAdv` with `cfBitsPollEnv`. -/
private example :
    let w : ℕ → ℕ := fun k => k + 1
    let C := growingAndFamily 2
    let P := maliciousGMWCircuitFamilyProtocolOfHCom2OT 2 w w C
    let F := (fsfeCircuitFamily 2 w w C).toProtocol
    let S := compSim (maliciousGMWCircuitFamilySimOfHCom2OT 2 w w C) doublingAdv
    Computational.Witness (sfeFamilyPartyPort 2) cfBitsPort
        (maliciousGMWCircuitFamilyOfHCom2OTSource 2 cfBitsPort)
        (maliciousGMWCircuitFamilyTarget 2 _ _) P F doublingAdv S ∧
      (maliciousGMWCircuitFamilyOfHCom2OTSource 2 cfBitsPort).Tests (sfeFamilyPartyPort 2)
        cfBitsPort doublingAdv {0} iteratedFeedbackEnv ∧
      (maliciousGMWCircuitFamilyTarget 2 _ _).Tests (sfeFamilyPartyPort 2) cfBitsPort S {0}
        iteratedFeedbackEnv ∧
      ¬ (maliciousGMWCircuitFamilyExecCutTarget 2 w w C cfBitsPort).Tests (sfeFamilyPartyPort 2)
        cfBitsPort S {0} iteratedFeedbackEnv ∧
      ¬ (maliciousGMWCircuitFamilyOfHCom2OTExecCutSource 2 cfBitsPort).Tests (sfeFamilyPartyPort 2)
        cfBitsPort doublingAdv {0} iteratedFeedbackEnv ∧
      (maliciousGMWCircuitFamilyOfHCom2OTExecCutSource 2 cfBitsPort).Tests (sfeFamilyPartyPort 2)
        cfBitsPort doublingAdv {0} cfBitsPollEnv ∧
      (maliciousGMWCircuitFamilyExecCutTarget 2 w w C cfBitsPort).Tests (sfeFamilyPartyPort 2)
        cfBitsPort S {0} cfBitsPollEnv := by
  intro w C P F S
  have hC := computable_growingAndFamily_code 2
  have hA : (maliciousGMWCircuitFamilyOfHCom2OTSource 2 cfBitsPort).Eligible cfBitsPort
      doublingAdv := ⟨doublingAdv_isPPT _, doublingAdv_steady _⟩
  have hdown : ∀ i j : Fin 2, i < j → j ∈ ({0} : Finset (Fin 2)) → i ∈ ({0} : Finset (Fin 2)) := by
    decide
  have wC := maliciousGMWCircuitFamilyOfHCom2OT_execCut_admissible_witness_of_syncBarrier 2 C
    computable_succ_unary hC cfBitsPort hA
  have hrej : ¬ (maliciousGMWCircuitFamilyExecCutTarget 2 w w C cfBitsPort).Tests
      (sfeFamilyPartyPort 2) cfBitsPort S {0} iteratedFeedbackEnv := fun h =>
    not_adversaryCap_iteratedFeedbackEnv {0} (fun κ u s => ⟨s, by
      simp only [S, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure, map_pure]
      rfl⟩) h.2.1
  have hpoll : (maliciousGMWCircuitFamilyOfHCom2OTExecCutSource 2 cfBitsPort).Tests
      (sfeFamilyPartyPort 2) cfBitsPort doublingAdv {0} cfBitsPollEnv :=
    ⟨cfBitsPollEnv_isPPT, .inl hdown, cfBitsPollEnv_hasPolyCost⟩
  exact ⟨maliciousGMWCircuitFamilyOfHCom2OT_witness_of_syncBarrier 2 C computable_succ_unary hC
      cfBitsPort hA,
    ⟨iteratedFeedbackEnv_isPPT, .inl hdown⟩, ⟨iteratedFeedbackEnv_isPPT, trivial⟩, hrej,
    fun h => hrej (wC.carry {0} iteratedFeedbackEnv h), hpoll, wC.carry {0} cfBitsPollEnv hpoll⟩

/-- `cfEchoAdv` is strict PPT and `AdversaryRequestCostBounded` but not `SteadyAdversaryAdmissible`,
and still satisfies the real-side cap and closed-execution theorems, on a corruption set that is not
downward closed. -/
private example :
    let w : ℕ → ℕ := fun k => k + 1
    let echo := cfEchoAdv (authGMWOfHCom2OTRealNetPort 2)
    let P := maliciousGMWCircuitFamilyProtocolOfHCom2OT 2 w w (growingAndFamily 2)
    ¬ SteadyAdversaryAdmissible (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort 2) cfBitsPort echo ∧
      Computational.ExecCap (sfeFamilyPartyPort 2)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
          (authGMWOfHCom2OTRealNetPort 2)) cfBitsPort P echo {1} cfBitsPollEnv ∧
      IsPPT encBool (fun κ z => exec P echo {1} cfBitsPollEnv κ z) := by
  intro w echo P
  have hC := computable_growingAndFamily_code 2
  exact ⟨not_steady_cfEchoAdv _,
    execCap_maliciousGMWCircuitFamilyProtocolOfHCom2OT_of_cost 2 _ computable_succ_unary hC
      (cfEchoAdv_isPPT _) (cfEchoAdv_costBounded _) {1} cfBitsPollEnv_hasPolyCost,
    isPPT_real_exec_maliciousGMWCircuitFamilyOfHCom2OT 2 _ computable_succ_unary hC
      (cfEchoAdv_isPPT _) (cfEchoAdv_costBounded _) {1} cfBitsPollEnv_isPPT
      cfBitsPollEnv_hasPolyCost⟩

/-! ### Uniform circuit families directly over `fot Bool` alone

Client tests for `MaliciousGMWCircuitFamilyOfBitOT` (`#1212`, `#5285`, `#10521`) on
`growingAndFamily n` (and a zero-output-width asymmetric family `wIn κ = κ + 1`, `wOut κ = 0`):
1. Strict-PPT certificates and concrete, asymptotic, and `Profile.execCut` emulation at
   `n = 1, 2, 3` over an arbitrary control port, plus `n = 0` boundary checks (exact zero error,
   exponential `wOut`, and emptiness of total party word ports).
2. `0 < err < 1` at `(n = 3, κ = 120, q = 5)` and `(n = 2, κ = 120, q = 0)`, exercised by the
   5-call interactive environment `bitOTPollEnv` (sending leaf `fot Bool` queries into both session
   `0` and the first pairwise multiplication session) across every static corruption set at `n = 3`,
   plus `q = 0` acceptance on downward-closed sets and rejection on `{1}`, `{2}`, `{0, 2}`, and
   `{1, 2}`.
3. Refutation of `ConcreteEmulates`, uncapped `EmulatesOn`, and `Profile.execCut` `EmulatesOn` for
   `eagerProtocol`.
4. Separation of the uncapped and `Profile.execCut` targets by `doublingAdv` and
   `iteratedFeedbackEnv` across every `Cset : Finset (Fin 2)` (including `{1}`), plus
   incomparability at `Cset = {1}` via `auxPollEnv` (accepted by `ExecCutSource`, rejected by the
   `z`-uniform call-bounded `Source`).
5. Minimal-hypothesis checks for the non-steady `cfEchoAdv` across every `Cset : Finset (Fin 2)`,
   covering the real-side `ExecCap` and both the ideal and real closed strict-PPT output laws. -/

/-- Receiver choice forwarded to a party-swapped `fot Bool` leaf inside session `0`
(`multiHComWordProtocolOfBitOT` → `hCom2BitOTWordProtocol` session `1` → `hComBitOTWordProtocol` →
`stringOTWordProtocol` → `fot Bool`). -/
private def bitOTComQuery :
    RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealQ 3) :=
  .inr (.inr (.inr (.sub 0 (.inr (.sub ⟨0, by decide⟩ (.inr (.sub 1 (.inr (.sub 0
    (.inr (.sub 0 (.inl (1, .choose true)))))))))))))

/-- Receiver choice forwarded to a `fot Bool` leaf inside the first pairwise multiplication
session's dynamic string-OT slot (`hComMulWordProtocolOfBitOT` session `1`). -/
private def bitOTMulQuery :
    RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealQ 3) :=
  .inr (.inr (.inr (.sub (⟨0, by decide⟩ : Fin (pairCount 3)).succ
    (.inr (.sub 1 (.inr (.sub ⟨⟨0, 1, 2, 3⟩, 0, 0⟩ (.inr (.sub 0 (.inl (1, .choose true)))))))))))

/-- Receiver choice forwarded to a `fot Bool` leaf inside the first pairwise multiplication
session's committed-AND slot (`hComMulWordProtocolOfBitOT` session `0` → `comAndBitOTWordProtocol`
→ `hCom2BitOTWordProtocol` session `0`). -/
private example : RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealQ 3) :=
  .inr (.inr (.inr (.sub (⟨0, by decide⟩ : Fin (pairCount 3)).succ
    (.inr (.sub 0 (.inr (.inr (.inr (.sub 0 (.inr (.sub 0
      (.inr (.sub 0 (.inl (1, .choose false)))))))))))))))

/-- Interactive 5-call `pollEnv` over `fot Bool` alone, reading both `κ` and `z`. -/
private abbrev bitOTPollEnv : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
    (RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealQ 3))
    (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealR 3)) :=
  pollEnv bitOTComQuery bitOTMulQuery

private theorem bitOT_certificates (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    let w : ℕ → ℕ := fun k => k + 1
    let C := growingAndFamily n
    let port := maliciousGMWCircuitFamilyOfBitOTRealNetPort n
    let P := maliciousGMWCircuitFamilyProtocolOfBitOT n w w C
    let F := (fsfeCircuitFamily n w w C).toProtocol
    let Sim := maliciousGMWCircuitFamilySimOfBitOT n w w C
    P.IsPPT (sfeFamilyPartyPort n)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
          (authGMWOfBitOTRealNetPort n)) ∧
      Sim.IsPPT (sfeFamilyIdealNetPort n) port ∧
      (compSim Sim (dummyAdversary n _ _)).IsPPT (sfeFamilyIdealNetPort n) port ∧
      Computational.ConcreteEmulates (maliciousGMWCircuitFamilyOfBitOTCallSource n ctl)
        (maliciousGMWCircuitFamilyCallTarget n ctl) P F (fun _ q => q)
        (maliciousGMWCircuitFamilyOfBitOTErr n w w C) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
        (maliciousGMWCircuitFamilyOfBitOTSource n ctl)
        (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) P F ∧
      Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
        (maliciousGMWCircuitFamilyOfBitOTExecCutSource n ctl)
        (maliciousGMWCircuitFamilyExecCutTarget n w w C ctl) P F ∧
      Negligible fun κ => maliciousGMWCircuitFamilyOfBitOTErr n w w C κ (κ + 1) := by
  intro w C port P F Sim
  have hC := computable_growingAndFamily_code n
  exact ⟨maliciousGMWCircuitFamilyProtocolOfBitOT_isPPT n C computable_succ_unary hC,
    maliciousGMWCircuitFamilySimOfBitOT_isPPT n C computable_succ_unary hC,
    isPPT_compSim_maliciousGMWCircuitFamilySimOfBitOT n C computable_succ_unary hC
      (maliciousGMWCircuitFamilyOfBitOTSource_eligible_dummy n).2,
    maliciousGMWCircuitFamilyOfBitOT_concreteEmulates_of_syncBarrier n C computable_succ_unary hC
      ctl,
    maliciousGMWCircuitFamilyOfBitOT_emulatesOn_admissible_of_syncBarrier n C
      computable_succ_unary hC ctl,
    maliciousGMWCircuitFamilyOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier n C
      computable_succ_unary hC ctl,
    negligible_maliciousGMWCircuitFamilyOfBitOTErr n C
      (polynomiallyBounded_gmwCircuitFamilyCap n computable_succ_unary hC) (by fun_prop)⟩

private example {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :=
  And.intro (bitOT_certificates 1 ctl)
    (And.intro (bitOT_certificates 2 ctl) (bitOT_certificates 3 ctl))

/-- Asymmetric zero-output-width uniform family (`wIn κ = κ + 1`, `wOut κ = 0`) at `n = 2`. -/
private example {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    let wIn : ℕ → ℕ := fun k => k + 1
    let wOut : ℕ → ℕ := fun _ => 0
    let C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ) :=
      fun _ => ⟨.empty, fun u => absurd u.isLt (by simp [wOut])⟩
    Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl
      (maliciousGMWCircuitFamilyOfBitOTExecCutSource 2 ctl)
      (maliciousGMWCircuitFamilyExecCutTarget 2 wIn wOut C ctl)
      (maliciousGMWCircuitFamilyProtocolOfBitOT 2 wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol := by
  intro wIn wOut C
  have hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode :=
    (ComputableInPolyTime.const (([], []) : Cslib.Complexity.CircuitCode)).of_enc_eq fun _ => rfl
  exact maliciousGMWCircuitFamilyOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier 2 C
    computable_succ_unary hC ctl

/-- `n = 0` boundary: both error functions vanish identically, pointwise advantage is `0` for
arbitrary (possibly unbounded) adversaries and environments,
`negligible_maliciousGMWCircuitFamilyOfBitOTErr` accepts an exponential output width
`wOut κ = 2 ^ κ` without a separate `PolynomiallyBounded wOut` premise, and no total party
`WordPort` exists at `n = 0` (so `[NeZero n]` is necessary for the word-port theorems). -/
private example {AdvQ AdvR : Type}
    (A : ExecAdversary 0 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ 0) (Unit ⊕ AuthGMWOfBitOTRealR 0) AdvQ AdvR)
    (Z : Environment 0 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (ZD : Environment 0 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 0 (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealQ 0))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBitOTRealR 0)))
    (Cset : Finset (Fin 0)) (κ q : ℕ) (z : List Bool) :
    let wIn : ℕ → ℕ := fun _ => 0
    let wOut : ℕ → ℕ := fun k => 2 ^ k
    let C : (k : ℕ) → Circuit Boolean.signature (0 * wIn k) (0 * wOut k) :=
      fun _ => ⟨.empty, fun u => absurd u.isLt (by simp)⟩
    let P := maliciousGMWCircuitFamilyProtocolOfBitOT 0 wIn wOut C
    let F := (fsfeCircuitFamily 0 wIn wOut C).toProtocol
    let Sim := maliciousGMWCircuitFamilySimOfBitOT 0 wIn wOut C
    maliciousGMWCircuitFamilyOfBitOTErr 0 wIn wOut C κ q = 0 ∧
      UC.advantage P F (dummyAdversary 0 _ _) Sim Cset ZD κ z = 0 ∧
      UC.advantage P F A (compSim Sim A) Cset Z κ z = 0 ∧
      Negligible (fun k => maliciousGMWCircuitFamilyOfBitOTErr 0 wIn wOut C k (k + 1)) ∧
      IsEmpty (WordPort (Fin 0 × SFEInput (List Bool)) (Option (SFEOutput (List Bool)))) := by
  intro wIn wOut C P F Sim
  have hpc0 : pairCount 0 = 0 := by decide
  have hbase : authGMWOfBitOTBaseErr 0 (gmwCircuitFamilyCap 0 wIn wOut C) κ = 0 := by
    simp [authGMWOfBitOTBaseErr, authGMWBitOTComErr, authGMWOfHCom2OTBaseErr, authGMWWordErr, hpc0]
  have hdown : ∀ i j : Fin 0, i < j → j ∈ Cset → i ∈ Cset := fun i => i.elim0
  refine ⟨by
      simp [maliciousGMWCircuitFamilyOfBitOTErr, authGMWOfBitOTErr, authGMWBitOTComErr,
        authGMWOfHCom2OTErr, authGMWOfHCom2OTBaseErr, authGMWWordErr, hpc0],
    le_antisymm ((advantage_maliciousGMWCircuitFamilyOfBitOT_dummy_le_of_exact 0 wIn wOut C hdown ZD
      κ z).trans_eq hbase) zero_le,
    le_antisymm ((advantage_maliciousGMWCircuitFamilyOfBitOT_compSim_le_of_exact 0 wIn wOut C A
      hdown Z κ z).trans_eq hbase) zero_le,
    negligible_maliciousGMWCircuitFamilyOfBitOTErr 0 C
      ((PolynomiallyBounded.const 2).mono_of_le fun _ => by
        simp [gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, C]) (by fun_prop),
    ⟨fun p => (p.queryDecoder.decode []).1.elim0⟩⟩

private theorem bitOTErr_growingAnd3_120 :
    0 < maliciousGMWCircuitFamilyOfBitOTErr 3 (fun k => k + 1) (fun k => k + 1)
        (growingAndFamily 3) 120 5 ∧
      maliciousGMWCircuitFamilyOfBitOTErr 3 (fun k => k + 1) (fun k => k + 1)
        (growingAndFamily 3) 120 5 < 1 := by
  have hpc : pairCount 3 = 3 := by decide
  have hnum (cap : ℕ → ℕ) (hcap : cap 120 = 18 * 120 + 20) :
      0 < authGMWOfBitOTErr 3 cap 120 (ucAbsorbBound 5 (cap 120 + 3 * (120 + 1 + 1))) ∧
        authGMWOfBitOTErr 3 cap 120 (ucAbsorbBound 5 (cap 120 + 3 * (120 + 1 + 1))) < 1 := by
    norm_num [authGMWOfBitOTErr, authGMWBitOTComErr, authGMWBitOTSlotSimBudget,
      authGMWOfHCom2OTErr, authGMWOfHCom2OTBaseErr, authGMWOfHCom2OTCalls, hpc, hcap,
      hComMulOfHCom2Err, hComMulOTErr, hComMulOTCalls, authGMWWordErr, authGMWPairCap,
      authGMWMultiCap, mpGMWPairStride, mpGMWMultiStride, authGMWHybridBudget, ucAbsorbBound,
      mulExtCap, mulSlotStride, mulCheckReps, mulOTLen]
  exact hnum _ (gmwCircuitFamilyCap_growingAnd3 120)

private theorem bitOTErr_growingAnd2_120_lt_one :
    maliciousGMWCircuitFamilyOfBitOTErr 2 (fun k => k + 1) (fun k => k + 1)
      (growingAndFamily 2) 120 0 < 1 := by
  have hpc : pairCount 2 = 1 := by decide
  have hcap2 : gmwCircuitFamilyCap 2 (fun k => k + 1) (fun k => k + 1) (growingAndFamily 2) 120 =
      12 * 120 + 14 := by
    rw [gmwCircuitFamilyCap_eq_code, gmwCodeCap, gmwCodeOutBase, gmwGateBase,
      Circuit.length_code_fst]
    simp only [Circuit.code, List.length_ofFn, growingAndFamily]
  have hnum (cap : ℕ → ℕ) (hcap : cap 120 = 12 * 120 + 14) :
      authGMWOfBitOTErr 2 cap 120 (ucAbsorbBound 0 (cap 120 + 2 * (120 + 1 + 1))) < 1 := by
    norm_num [authGMWOfBitOTErr, authGMWBitOTComErr, authGMWBitOTSlotSimBudget,
      authGMWOfHCom2OTErr, authGMWOfHCom2OTBaseErr, authGMWOfHCom2OTCalls, hpc, hcap,
      hComMulOfHCom2Err, hComMulOTErr, hComMulOTCalls, authGMWWordErr, authGMWPairCap,
      authGMWMultiCap, mpGMWPairStride, mpGMWMultiStride, authGMWHybridBudget, ucAbsorbBound,
      mulExtCap, mulSlotStride, mulCheckReps, mulOTLen]
  exact hnum _ hcap2

/-- For every static corruption set at `n = 3` (including `{1}`, `{2}`, `{0, 2}`, and the corrupted
majority `{1, 2}`, none of which is downward closed), the sampled advantage on `bitOTPollEnv` with
`unaryDraw` is bounded by the 5-call error (strictly between `0` and `1` at `κ = 120`) and is
negligible under both the uncapped and `Profile.execCut` witnesses. -/
private example (Cset : Finset (Fin 3)) :
    let w : ℕ → ℕ := fun k => k + 1
    let C := growingAndFamily 3
    let advD : ℕ → ℝ≥0 := fun κ => Game.advantage
      (Computational.sampled (exec (maliciousGMWCircuitFamilyProtocolOfBitOT 3 w w C)
        (dummyAdversary 3 _ _) Cset bitOTPollEnv) unaryDraw κ)
      (Computational.sampled (exec (fsfeCircuitFamily 3 w w C).toProtocol
        (maliciousGMWCircuitFamilySimOfBitOT 3 w w C) Cset bitOTPollEnv) unaryDraw κ)
    let advC : ℕ → ℝ≥0 := fun κ => Game.advantage
      (Computational.sampled (exec (maliciousGMWCircuitFamilyProtocolOfBitOT 3 w w C)
        (dummyAdversary 3 _ _) Cset bitOTPollEnv) unaryDraw κ)
      (Computational.sampled (exec (fsfeCircuitFamily 3 w w C).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfBitOT 3 w w C) (dummyAdversary 3 _ _))
        Cset bitOTPollEnv) unaryDraw κ)
    0 < maliciousGMWCircuitFamilyOfBitOTErr 3 w w C 120 5 ∧
      (∀ κ, advD κ ≤ maliciousGMWCircuitFamilyOfBitOTErr 3 w w C κ 5) ∧
      (∀ κ, advC κ ≤ maliciousGMWCircuitFamilyOfBitOTErr 3 w w C κ 5) ∧
      advD 120 < 1 ∧ Negligible advD ∧ Negligible advC ∧
      (maliciousGMWCircuitFamilyTarget 3 _ _).Tests (sfeFamilyPartyPort 3)
        (maliciousGMWCircuitFamilyOfBitOTRealNetPort 3)
        (maliciousGMWCircuitFamilySimOfBitOT 3 w w C) Cset bitOTPollEnv := by
  intro w C advD advC
  have hw : ComputableInPolyTime w encUnary encUnary := computable_succ_unary
  have hC := computable_growingAndFamily_code 3
  have hD := maliciousGMWCircuitFamilyOfBitOTSource_eligible_dummy 3
  let port := maliciousGMWCircuitFamilyOfBitOTRealNetPort 3
  have hq (κ : ℕ) (z : List Bool) :
      OracleComp.IsQueryBounded (absorbAdversary Cset (dummyAdversary 3 _ _) bitOTPollEnv κ z) 5 :=
    by
      rw [absorbAdversary_dummy]
      exact pollEnv_isQueryBounded bitOTComQuery bitOTMulQuery κ z
  have wD := maliciousGMWCircuitFamilyOfBitOT_dummy_concreteWitness_of_syncBarrier
    (wIn := w) (wOut := w) 3 C hw hC
  have wC := maliciousGMWCircuitFamilyOfBitOT_concreteWitness_of_syncBarrier
    (wIn := w) (wOut := w) 3 C hw hC port hD
  have hZppt := pollEnv_isPPT (authGMWOfBitOTRealNetPort 3) bitOTComQuery bitOTMulQuery
  have hZcost := pollEnv_hasPolyCost (authGMWOfBitOTRealNetPort 3) bitOTComQuery bitOTMulQuery
  have hZsrc : (maliciousGMWCircuitFamilyOfBitOTSource 3 port).Tests (sfeFamilyPartyPort 3) port
      (dummyAdversary 3 _ _) Cset bitOTPollEnv :=
    ⟨hZppt, .inr ⟨Polynomial.C 5, fun κ z => by
      rw [Polynomial.eval_C]
      exact hq κ z⟩⟩
  have hboundD (κ : ℕ) : advD κ ≤ maliciousGMWCircuitFamilyOfBitOTErr 3 w w C κ 5 :=
    wD.bound κ 5 Cset bitOTPollEnv unaryDraw (.inr fun z _ => hq κ z)
  have hboundC (κ : ℕ) : advC κ ≤ maliciousGMWCircuitFamilyOfBitOTErr 3 w w C κ 5 :=
    wC.bound κ 5 Cset bitOTPollEnv unaryDraw (.inr fun z _ => hq κ z)
  exact ⟨bitOTErr_growingAnd3_120.1, hboundD, hboundC,
    (hboundD 120).trans_lt bitOTErr_growingAnd3_120.2,
    (maliciousGMWCircuitFamilyOfBitOT_execCut_dummy_witness_of_syncBarrier
      (wIn := w) (wOut := w) 3 C hw hC).close Cset bitOTPollEnv ⟨hZppt, hZcost⟩ unaryDraw
      isPPTOn_unaryDraw,
    (maliciousGMWCircuitFamilyOfBitOT_witness_of_syncBarrier
      (wIn := w) (wOut := w) 3 C hw hC port hD).close Cset bitOTPollEnv hZsrc unaryDraw
      isPPTOn_unaryDraw,
    (maliciousGMWCircuitFamilyOfBitOT_dummy_witness_of_syncBarrier
      (wIn := w) (wOut := w) 3 C hw hC).carry Cset bitOTPollEnv hZsrc⟩

/-- For every static corruption set at `n = 3`, `maliciousGMWCircuitFamilyExecCutTarget` accepts
`bitOTPollEnv` with both simulators, and both untruncated executions are strict PPT. -/
private example (Cset : Finset (Fin 3)) :
    let w : ℕ → ℕ := fun k => k + 1
    let C := growingAndFamily 3
    let port := maliciousGMWCircuitFamilyOfBitOTRealNetPort 3
    let F := (fsfeCircuitFamily 3 w w C).toProtocol
    let Sim := maliciousGMWCircuitFamilySimOfBitOT 3 w w C
    let T := maliciousGMWCircuitFamilyExecCutTarget 3 w w C port
    T.Tests (sfeFamilyPartyPort 3) port Sim Cset bitOTPollEnv ∧
      T.Tests (sfeFamilyPartyPort 3) port (compSim Sim (dummyAdversary 3 _ _)) Cset bitOTPollEnv ∧
      IsPPT encBool (fun κ z =>
        exec F (compSim Sim (dummyAdversary 3 _ _)) Cset bitOTPollEnv κ z) ∧
      IsPPT encBool (fun κ z => exec (maliciousGMWCircuitFamilyProtocolOfBitOT 3 w w C)
        (dummyAdversary 3 _ _) Cset bitOTPollEnv κ z) := by
  intro w C port F Sim T
  have hw : ComputableInPolyTime w encUnary encUnary := computable_succ_unary
  have hC := computable_growingAndFamily_code 3
  have hD := maliciousGMWCircuitFamilyOfBitOTSource_eligible_dummy 3
  have hZppt := pollEnv_isPPT (authGMWOfBitOTRealNetPort 3) bitOTComQuery bitOTMulQuery
  have hZcost := pollEnv_hasPolyCost (authGMWOfBitOTRealNetPort 3) bitOTComQuery bitOTMulQuery
  exact ⟨(maliciousGMWCircuitFamilyOfBitOT_execCut_dummy_witness_of_syncBarrier
      (wIn := w) (wOut := w) 3 C hw hC).carry Cset bitOTPollEnv ⟨hZppt, hZcost⟩,
    (maliciousGMWCircuitFamilyOfBitOT_execCut_admissible_witness_of_syncBarrier
      (wIn := w) (wOut := w) 3 C hw hC port hD).carry Cset bitOTPollEnv ⟨hZppt, hZcost⟩,
    isPPT_ideal_exec_maliciousGMWCircuitFamilyOfBitOT_of_cost (wIn := w) (wOut := w) 3 C hw hC
      hD.1 hD.2.requestCostBounded Cset hZppt hZcost,
    isPPT_real_exec_maliciousGMWCircuitFamilyOfBitOT_of_cost (wIn := w) (wOut := w) 3 C hw hC
      hD.1 hD.2.requestCostBounded Cset hZppt hZcost⟩

/-- Pointwise bounds across all eight corruption sets at `n = 3`: the four downward-closed sets need
no call bound and pass the call-indexed tester at `q = 0`, while the four remaining sets obey the
call-indexed bound and reject `bitOTPollEnv` at `q = 0`. -/
private example {AdvQ AdvR : Type}
    (A : ExecAdversary 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBitOTRealQ 3) (Unit ⊕ AuthGMWOfBitOTRealR 3) AdvQ AdvR)
    (Z : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ q : ℕ) (z : List Bool) (draw : Computational.Sampler) :
    let w : ℕ → ℕ := fun k => k + 1
    let C := growingAndFamily 3
    let P := maliciousGMWCircuitFamilyProtocolOfBitOT 3 w w C
    let F := (fsfeCircuitFamily 3 w w C).toProtocol
    let Sim := maliciousGMWCircuitFamilySimOfBitOT 3 w w C
    let port := maliciousGMWCircuitFamilyOfBitOTRealNetPort 3
    (∀ Cset ∈ ([∅, {0}, {0, 1}, Finset.univ] : List (Finset (Fin 3))),
      UC.advantage P F A (compSim Sim A) Cset Z κ z ≤
          authGMWOfBitOTBaseErr 3 (gmwCircuitFamilyCap 3 w w C) κ ∧
        (maliciousGMWCircuitFamilyOfBitOTCallSource 3 port).tester κ 0
          (dummyAdversary 3 _ _) Cset bitOTPollEnv draw) ∧
    (∀ Cset ∈ ([{1}, {2}, {0, 2}, {1, 2}] : List (Finset (Fin 3))),
      (OracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q →
        UC.advantage P F A (compSim Sim A) Cset Z κ z ≤
          maliciousGMWCircuitFamilyOfBitOTErr 3 w w C κ q) ∧
      UC.advantage P F (dummyAdversary 3 _ _) Sim Cset bitOTPollEnv κ z ≤
        maliciousGMWCircuitFamilyOfBitOTErr 3 w w C κ 5 ∧
      ¬ (maliciousGMWCircuitFamilyOfBitOTCallSource 3 port).tester κ 0
        (dummyAdversary 3 _ _) Cset bitOTPollEnv draw) := by
  intro w C P F Sim port
  refine ⟨fun Cset hCset => ?_, fun Cset hCset => ?_⟩
  · have hdown : ∀ i j : Fin 3, i < j → j ∈ Cset → i ∈ Cset := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hCset
      rcases hCset with rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · decide
    exact ⟨advantage_maliciousGMWCircuitFamilyOfBitOT_compSim_le_of_exact 3 w w C A hdown Z κ z,
      .inl hdown⟩
  · refine ⟨advantage_maliciousGMWCircuitFamilyOfBitOT_compSim_le 3 w w C A Cset Z κ q z,
      advantage_maliciousGMWCircuitFamilyOfBitOT_dummy_le 3 w w C Cset bitOTPollEnv κ 5 z
        (pollEnv_isQueryBounded bitOTComQuery bitOTMulQuery κ z), ?_⟩
    rintro (hdown | hq)
    · have hnot : ¬ ∀ i j : Fin 3, i < j → j ∈ Cset → i ∈ Cset := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hCset
        rcases hCset with rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
      exact hnot hdown
    · obtain ⟨z', hz'⟩ := (draw κ).eval.support_nonempty
      have h0 := hq z' hz'
      rw [absorbAdversary_dummy] at h0
      exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp h0).1 (by decide)

/-- `eagerProtocol` satisfies none of the call-indexed concrete, uncapped asymptotic, or
`Profile.execCut` emulation statements proved for `maliciousGMWCircuitFamilyProtocolOfBitOT` at
`n = 2`. -/
private example :
    let w : ℕ → ℕ := fun k => k + 1
    let C := growingAndFamily 2
    let port := maliciousGMWCircuitFamilyOfBitOTRealNetPort 2
    let F := (fsfeCircuitFamily 2 w w C).toProtocol
    ¬ Computational.ConcreteEmulates
        (maliciousGMWCircuitFamilyOfBitOTCallSource 2 port)
        (maliciousGMWCircuitFamilyCallTarget 2 port) eagerProtocol F (fun _ q => q)
        (maliciousGMWCircuitFamilyOfBitOTErr 2 w w C) ∧
      ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) port
        (maliciousGMWCircuitFamilyOfBitOTSource 2 port) (maliciousGMWCircuitFamilyTarget 2 _ _)
        eagerProtocol F ∧
      ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) port
        (maliciousGMWCircuitFamilyOfBitOTExecCutSource 2 port)
        (maliciousGMWCircuitFamilyExecCutTarget 2 w w C port) eagerProtocol F := by
  intro w C port F
  have hD := maliciousGMWCircuitFamilyOfBitOTSource_eligible_dummy 2
  have hdown : ∀ i j : Fin 2, i < j → j ∈ (∅ : Finset (Fin 2)) → i ∈ (∅ : Finset (Fin 2)) := by
    decide
  have hcost : HasPolyRequestCost (sfeFamilyPartyPort 2) port pollOnceEnv :=
    ⟨fun _ => ((sfeFamilyPartyPort 2).query ((0 : Fin 2), .query)).length + 1, .const _, fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, hS⟩ := h _ hD
    have hle := hS.bound 120 0 ∅ pollOnceEnv unaryDraw (.inl hdown)
    have hone : (1 : ℝ≥0) ≤ maliciousGMWCircuitFamilyOfBitOTErr 2 w w C 120 0 := by
      have hadv : ∀ κ, Game.advantage
          (Computational.sampled (exec (eagerProtocol (NQ := AuthGMWOfBitOTRealQ 2)
            (NR := AuthGMWOfBitOTRealR 2)) (dummyAdversary 2 _ _) ∅ pollOnceEnv) unaryDraw κ)
          (Computational.sampled (exec (fsfeCircuitFamily 2 w w C).toProtocol S ∅ pollOnceEnv)
            unaryDraw κ) = 1 := fun κ => by
        simp [-exec_dummyAdversary, Computational.sampled, unaryDraw, eval_exec_eager_pollOnce,
          eval_exec_fsfe_pollOnce, Game.advantage_pure_false, Game.succProbability]
      exact (hadv 120).symm.le.trans hle
    exact not_lt_of_ge hone bitOTErr_growingAnd2_120_lt_one
  · obtain ⟨S, hS⟩ := h _ hD
    exact not_close_eager C S (hS.close ∅ pollOnceEnv ⟨pollOnceEnv_isPPT port, .inl hdown⟩)
  · obtain ⟨S, hS⟩ := h _ hD
    exact not_close_eager C S (hS.close ∅ pollOnceEnv ⟨pollOnceEnv_isPPT port, hcost⟩)

private theorem feedbackRounds_isQueryBounded (k : ℕ) (w : List Bool) :
    OracleComp.IsQueryBounded (feedbackRounds k w) k := by
  induction k generalizing w with
  | zero => exact OracleComp.IsCostBounded.pure _ 0
  | succ k ih =>
    rw [feedbackRounds, Nat.add_comm k 1]
    exact (OracleComp.IsCostBounded.query _).bind fun u => ih u

/-- Separation (`#10521`) at `n = 2` for every static corruption set `Cset` (including `{0}` and the
non-downward-closed `{1}`): the uncapped theorem gives a witness for `doublingAdv`, and both
uncapped profiles accept `iteratedFeedbackEnv`, while `maliciousGMWCircuitFamilyExecCutTarget`
rejects the same simulator with `iteratedFeedbackEnv` (so the hardened source rejects it too).
Meanwhile both hardened profiles accept `doublingAdv` with `cfBitsPollEnv`, with negligible sampled
advantage. -/
private example (Cset : Finset (Fin 2)) :
    let w : ℕ → ℕ := fun k => k + 1
    let C := growingAndFamily 2
    let P := maliciousGMWCircuitFamilyProtocolOfBitOT 2 w w C
    let F := (fsfeCircuitFamily 2 w w C).toProtocol
    let S := compSim (maliciousGMWCircuitFamilySimOfBitOT 2 w w C) doublingAdv
    Computational.Witness (sfeFamilyPartyPort 2) cfBitsPort
        (maliciousGMWCircuitFamilyOfBitOTSource 2 cfBitsPort)
        (maliciousGMWCircuitFamilyTarget 2 _ _) P F doublingAdv S ∧
      (maliciousGMWCircuitFamilyOfBitOTSource 2 cfBitsPort).Tests (sfeFamilyPartyPort 2)
        cfBitsPort doublingAdv Cset iteratedFeedbackEnv ∧
      (maliciousGMWCircuitFamilyTarget 2 _ _).Tests (sfeFamilyPartyPort 2) cfBitsPort S Cset
        iteratedFeedbackEnv ∧
      ¬ (maliciousGMWCircuitFamilyExecCutTarget 2 w w C cfBitsPort).Tests (sfeFamilyPartyPort 2)
        cfBitsPort S Cset iteratedFeedbackEnv ∧
      ¬ (maliciousGMWCircuitFamilyOfBitOTExecCutSource 2 cfBitsPort).Tests (sfeFamilyPartyPort 2)
        cfBitsPort doublingAdv Cset iteratedFeedbackEnv ∧
      (maliciousGMWCircuitFamilyOfBitOTExecCutSource 2 cfBitsPort).Tests (sfeFamilyPartyPort 2)
        cfBitsPort doublingAdv Cset cfBitsPollEnv ∧
      (maliciousGMWCircuitFamilyExecCutTarget 2 w w C cfBitsPort).Tests (sfeFamilyPartyPort 2)
        cfBitsPort S Cset cfBitsPollEnv ∧
      Negligible fun κ => Game.advantage
        (Computational.sampled (exec (maliciousGMWCircuitFamilyProtocolOfBitOT 2 w w C)
          doublingAdv Cset cfBitsPollEnv) unaryDraw κ)
        (Computational.sampled (exec (fsfeCircuitFamily 2 w w C).toProtocol
          (compSim (maliciousGMWCircuitFamilySimOfBitOT 2 w w C) doublingAdv)
          Cset cfBitsPollEnv) unaryDraw κ) := by
  intro w C P F S
  have hw : ComputableInPolyTime w encUnary encUnary := computable_succ_unary
  have hC := computable_growingAndFamily_code 2
  have hA : (maliciousGMWCircuitFamilyOfBitOTSource 2 cfBitsPort).Eligible cfBitsPort
      doublingAdv := ⟨doublingAdv_isPPT _, doublingAdv_steady _⟩
  have hpoly : (absorbAdversary Cset
      (doublingAdv (NQ := AuthGMWOfBitOTRealQ 2) (NR := AuthGMWOfBitOTRealR 2))
      iteratedFeedbackEnv).PolyBounded (2 * Polynomial.X + 3) := fun κ _ => by
    have hAb : (doublingAdv (NQ := AuthGMWOfBitOTRealQ 2) (NR := AuthGMWOfBitOTRealR 2)
        κ Cset).IsBounded 0 := ⟨.pure _ 0, fun _ _ => .pure _ 0⟩
    refine (Machine.isQueryBounded_link (Machine.isBounded_liftRight _ hAb)
      (feedbackRounds_isQueryBounded (κ + 1) [true])).mono ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  have wC := maliciousGMWCircuitFamilyOfBitOT_execCut_admissible_witness_of_syncBarrier
    (wIn := w) (wOut := w) 2 C hw hC cfBitsPort hA
  have hrej : ¬ (maliciousGMWCircuitFamilyExecCutTarget 2 w w C cfBitsPort).Tests
      (sfeFamilyPartyPort 2) cfBitsPort S Cset iteratedFeedbackEnv := fun h =>
    not_adversaryCap_iteratedFeedbackEnv Cset (fun _ _ s => ⟨s, by
      simp only [S, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure, map_pure]
      rfl⟩) h.2.1
  have hpoll : (maliciousGMWCircuitFamilyOfBitOTExecCutSource 2 cfBitsPort).Tests
      (sfeFamilyPartyPort 2) cfBitsPort doublingAdv Cset cfBitsPollEnv :=
    ⟨cfBitsPollEnv_isPPT, cfBitsPollEnv_hasPolyCost⟩
  exact ⟨maliciousGMWCircuitFamilyOfBitOT_witness_of_syncBarrier (wIn := w) (wOut := w) 2 C hw hC
      cfBitsPort hA,
    ⟨iteratedFeedbackEnv_isPPT, .inr ⟨_, hpoly⟩⟩, ⟨iteratedFeedbackEnv_isPPT, trivial⟩, hrej,
    fun h => hrej (wC.carry Cset iteratedFeedbackEnv h), hpoll, wC.carry Cset cfBitsPollEnv hpoll,
    wC.close Cset cfBitsPollEnv hpoll unaryDraw isPPTOn_unaryDraw⟩

/-- Polls party `0` `k` times and returns `true`. -/
private def pollRounds {AdvQ AdvR : Type} :
    ℕ → ProbOracleComp (execSpec 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR) Bool
  | 0 => pure true
  | k + 1 =>
    ProbOracleComp.query (spec := execSpec 2 _ _ AdvQ AdvR) (.inl ((0 : Fin 2), .query)) >>=
      fun _ => pollRounds k

/-- Polls party `0` `z.length` times: strict PPT and `HasPolyRequestCost` in `(1^κ, z)`, but not
`z`-uniformly `Environment.PolyBounded`. -/
private def auxPollEnv {AdvQ AdvR : Type} :
    Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR :=
  fun _ z => pollRounds z.length

private theorem lowerWith_pollRounds {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) (b k : ℕ) :
    ProbOracleComp.lowerWith (WordInterface.exec (sfeFamilyPartyPort 2) ctl) b
        (pollRounds (AdvQ := AdvQ) (AdvR := AdvR) k) =
      (fun _ => true) <$> OracleComp.iterate k (fun _ : List Bool =>
        (fun _ => ([] : List Bool)) <$> (List.take b <$> ProbOracleComp.query
          (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool)
          (.inl (), (sfeFamilyPartyPort 2).query ((0 : Fin 2), .query)))) [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pollRounds, ProbOracleComp.lowerWith_bind, map_eq_bind_pure_comp,
      OracleComp.iterate_succ_bind]
    simp only [ih, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    rfl

private theorem auxPollEnv_isPPT {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    (auxPollEnv (AdvQ := AdvQ) (AdvR := AdvR)).IsPPT (sfeFamilyPartyPort 2) ctl := by
  let q0 := (sfeFamilyPartyPort 2).query ((0 : Fin 2), .query)
  let step (e : EnvParam) (_ : List Bool) : FunctionOracleComp (Unit ⊕ Unit) (List Bool) :=
    (fun _ => ([] : List Bool)) <$> (List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool) (.inl (), q0))
  have hstep : IsOraclePPTOn (encProd encEnvParam encBits) encBits (fun p => step p.1 p.2) :=
    (IsOraclePPTOn.query_take (Sum.inl ()) (.const q0) (by fun_prop)).map (.const [])
  have hcnt : ComputableInPolyTime (fun e : EnvParam => e.aux.length) encEnvParam encUnary := by
    realize_ppt
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth hcnt (.const []) hstep
    (PolyBounded.const 0) fun _ _ next hnext => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact Nat.zero_le _
  exact (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t)
      (lowerWith_pollRounds ctl e.replyBound e.aux.length).symm

private theorem auxPollEnv_hasPolyCost {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    HasPolyRequestCost (sfeFamilyPartyPort 2) ctl auxPollEnv := by
  let c0 := ((sfeFamilyPartyPort 2).query ((0 : Fin 2), .query)).length + 1
  have hbd : ∀ k, OracleComp.IsCostBounded
      (WordInterface.exec (sfeFamilyPartyPort 2) ctl).requestCost
      (pollRounds (AdvQ := AdvQ) (AdvR := AdvR) k) (k * c0) := by
    intro k
    induction k with
    | zero => exact OracleComp.IsCostBounded.pure _ 0
    | succ k ih =>
      refine ((OracleComp.IsCostBounded.query _).bind fun _ => ih).mono ?_
      change c0 + k * c0 ≤ (k + 1) * c0
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  exact ⟨fun p => p.2.length * c0, by realize_ppt, fun _ z => hbd z.length⟩

private theorem le_of_pollRounds_isQueryBounded {AdvQ AdvR : Type} :
    ∀ {k q : ℕ}, OracleComp.IsQueryBounded (pollRounds (AdvQ := AdvQ) (AdvR := AdvR) k) q →
      k ≤ q
  | 0, _, _ => Nat.zero_le _
  | k + 1, q, h => by
    obtain ⟨h1, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    have ih := le_of_pollRounds_isQueryBounded (hcont none)
    omega

/-- Call-bound-removal separation at `n = 2`, `Cset = {1}`: `auxPollEnv` is accepted by
`maliciousGMWCircuitFamilyOfBitOTExecCutSource` (carried into `ExecCutTarget` with negligible
sampled advantage on `unaryDraw`), yet rejected by `maliciousGMWCircuitFamilyOfBitOTSource`. -/
private example :
    let w : ℕ → ℕ := fun k => k + 1
    let C := growingAndFamily 2
    let port := maliciousGMWCircuitFamilyOfBitOTRealNetPort 2
    ¬ (maliciousGMWCircuitFamilyOfBitOTSource 2 port).Tests (sfeFamilyPartyPort 2) port
        (dummyAdversary 2 _ _) {1} auxPollEnv ∧
      (maliciousGMWCircuitFamilyOfBitOTExecCutSource 2 port).Tests (sfeFamilyPartyPort 2) port
        (dummyAdversary 2 _ _) {1} auxPollEnv ∧
      (maliciousGMWCircuitFamilyExecCutTarget 2 w w C port).Tests (sfeFamilyPartyPort 2) port
        (maliciousGMWCircuitFamilySimOfBitOT 2 w w C) {1} auxPollEnv ∧
      Negligible fun κ => Game.advantage
        (Computational.sampled (exec (maliciousGMWCircuitFamilyProtocolOfBitOT 2 w w C)
          (dummyAdversary 2 _ _) {1} auxPollEnv) unaryDraw κ)
        (Computational.sampled (exec (fsfeCircuitFamily 2 w w C).toProtocol
          (maliciousGMWCircuitFamilySimOfBitOT 2 w w C) {1} auxPollEnv) unaryDraw κ) := by
  intro w C port
  have hw : ComputableInPolyTime w encUnary encUnary := computable_succ_unary
  have wD := maliciousGMWCircuitFamilyOfBitOT_execCut_dummy_witness_of_syncBarrier
    (wIn := w) (wOut := w) 2 C hw (computable_growingAndFamily_code 2)
  have hZ : (maliciousGMWCircuitFamilyOfBitOTExecCutSource 2 port).Tests (sfeFamilyPartyPort 2) port
      (dummyAdversary 2 _ _) {1} auxPollEnv :=
    ⟨auxPollEnv_isPPT port, auxPollEnv_hasPolyCost port⟩
  refine ⟨?_, hZ, wD.carry {1} auxPollEnv hZ,
    wD.close {1} auxPollEnv hZ unaryDraw isPPTOn_unaryDraw⟩
  rintro ⟨_, hdown | ⟨pZ, hpZ⟩⟩
  · exact absurd (hdown 0 1 (by decide) (by decide)) (by decide)
  · have hq := hpZ 0 (List.replicate (pZ.eval 0 + 1) true)
    rw [absorbAdversary_dummy] at hq
    have hle := le_of_pollRounds_isQueryBounded hq
    simp only [List.length_replicate] at hle
    omega

/-- `cfEchoAdv` is strict PPT and `AdversaryRequestCostBounded` but not `SteadyAdversaryAdmissible`,
and still satisfies the real-side `ExecCap` and both the ideal and real closed strict-PPT output
laws for every static corruption set at `n = 2` (including `{1}`). -/
private example (Cset : Finset (Fin 2)) :
    let w : ℕ → ℕ := fun k => k + 1
    let C := growingAndFamily 2
    let echo := cfEchoAdv (authGMWOfBitOTRealNetPort 2)
    let P := maliciousGMWCircuitFamilyProtocolOfBitOT 2 w w C
    let F := (fsfeCircuitFamily 2 w w C).toProtocol
    let Sim := maliciousGMWCircuitFamilySimOfBitOT 2 w w C
    ¬ SteadyAdversaryAdmissible (maliciousGMWCircuitFamilyOfBitOTRealNetPort 2) cfBitsPort echo ∧
      Computational.ExecCap (sfeFamilyPartyPort 2)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
          (authGMWOfBitOTRealNetPort 2)) cfBitsPort P echo Cset cfBitsPollEnv ∧
      IsPPT encBool (fun κ z => exec F (compSim Sim echo) Cset cfBitsPollEnv κ z) ∧
      IsPPT encBool (fun κ z => exec P echo Cset cfBitsPollEnv κ z) := by
  intro w C echo P F Sim
  have hC := computable_growingAndFamily_code 2
  exact ⟨not_steady_cfEchoAdv _,
    execCap_maliciousGMWCircuitFamilyProtocolOfBitOT_of_cost 2 C computable_succ_unary hC
      (cfEchoAdv_isPPT _) (cfEchoAdv_costBounded _) Cset cfBitsPollEnv_hasPolyCost,
    isPPT_ideal_exec_maliciousGMWCircuitFamilyOfBitOT_of_cost 2 C computable_succ_unary hC
      (cfEchoAdv_isPPT _) (cfEchoAdv_costBounded _) Cset cfBitsPollEnv_isPPT
      cfBitsPollEnv_hasPolyCost,
    isPPT_real_exec_maliciousGMWCircuitFamilyOfBitOT_of_cost 2 C computable_succ_unary hC
      (cfEchoAdv_isPPT _) (cfEchoAdv_costBounded _) Cset cfBitsPollEnv_isPPT
      cfBitsPollEnv_hasPolyCost⟩

end CslibFrontierTests.Crypto.UCMaliciousGMWCircuitFamilyOfHCom2

/-!
## Execution-capped emulation for two-party `fAuthGMWWord 2` over `(fHCom2Word, fMulOTWord)`

External client tests for `AuthGMW2WordOfHCom2ExecCut` (`#1212`, `#10521`), reusing
`UCAuthGMW2OfHComAnd.cap` (`κ ↦ 2 * κ + 6`), `UCPPTHybridSim.msgPort`, and
`UCMaliciousGMWCircuitFamilyOfHCom2.unaryDraw`:
* interactive `(κ, z)`-scaling environment `scaleEnvOn` querying wire index `κ + z.length` on the
  party port alongside outer `AGMWNetQ`, session-`0` `fHCom2Word`, and session-`1` `fMulOTWord`
  control queries, proved strict PPT, polynomial-cost, and unbounded in each of `κ` and `z`
  separately;
* positive non-vacuity across all four static corruption sets `∅`, `{0}`, `{1}`, and `{0, 1}`,
  polymorphic `Computational.EmulatesOn` at `cap` and boundary `fun _ => 0`, concrete error-bound
  checks, minimal-hypothesis real `ExecCap` (without `Environment.IsPPT`), and super-polynomial
  `2 ^ κ` (with `¬ PolynomiallyBounded` and `¬ Negligible` error) plus doubly exponential
  `2 ^ (2 ^ κ)` ideal-cap checks;
* concrete non-steady stateful adversary `stashAdv` failing `SteadyAdversaryAdmissible` (and
  `authGMW2WordOfHCom2ExecCutSource` eligibility) yet accepted by real and ideal `ExecCap` and both
  closed `IsPPT encBool` output laws at both linear and `2 ^ κ` capacities;
* `#10521` echo-doubling separation via `doublingAdv` (`w ↦ w ++ w`) and `(κ + 1)`-round
  `feedbackEnv`, admitted by uncapped `authGMW2OfHCom2Source` and `authGMW2Target` yet rejected by
  real/ideal `AdversaryCap` and `ExecCap`, `authGMWExecCutTarget`,
  `authGMW2WordOfHCom2ExecCutSource`, and any `Witness` from the uncapped source into
  `authGMWExecCutTarget` for that pair, while `doublingAdv` paired with `scaleEnvOn` remains
  admitted with closed strict-PPT executions.
-/

namespace CslibFrontierTests.Crypto.UCAuthGMW2WordOfHCom2ExecCut

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open scoped NNReal
open UCAuthGMW2OfHComAnd (cap cap_computable cap_polynomiallyBounded)
open UCMaliciousGMWCircuitFamilyOfHCom2 (unaryDraw isPPTOn_unaryDraw)

private abbrev RealQ : Type := RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHCom2NetQ
private abbrev RealR : Type := RoutedNetR AuthGMWOutput AuthGMW2OfHCom2NetR
private abbrev bitsPort : WordPort (List Bool) (List Bool) := UCPPTHybridSim.msgPort

/-! ### Interactive `(κ, z)`-scaling environment (unbounded in each argument) -/

/-- Outer scheduling query on `authGMW2OfHCom2RealNetPort`. -/
private def agmwStartQuery : RealQ := .inr (.inl (.startWire 0 0 (.input 0)))

/-- Commitment query forwarded to `fHCom2Word` (session `0`). -/
private def hcom2Query : RealQ :=
  .inr (.inr (.inr (.sub 0 (.inr (.inr (.inl (0, .commit 2 true)))))))

/-- Backdoor query forwarded to `fMulOTWord` (session `1`). -/
private def mulOTQuery : RealQ :=
  .inr (.inr (.inr (.sub 1 (.inr (⟨⟨⟨0, 0, 0, 0⟩, 0, 0⟩, .query⟩ :
    SubSessionBackdoor MulOTSID OTBackdoor)))))

/-- Interactive environment whose wire index `κ + z.length` scales with both `κ` and `z.length`,
sending party `.openTo`, three control queries `q₁, q₂, q₃`, and party `.queryOpen`, then xoring
reply presence with `z.headD false`. -/
private def scaleEnvOn {Q R : Type} (q₁ q₂ q₃ : Q) :
    Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R := fun κ z => do
  let w := κ + z.length
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ Q R) (.inl (0, .openTo w 0))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ Q R) (.inr q₁)
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ Q R) (.inr q₂)
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ Q R) (.inr q₃)
  let o ← ProbOracleComp.query (spec := execSpec 2 _ _ Q R) (.inl (0, .queryOpen w))
  pure (o.isSome ^^ z.headD false)

/-- `scaleEnvOn` instantiated at outer `AGMWNetQ`, `fHCom2Word`, and `fMulOTWord` queries. -/
private abbrev scaleEnv : Environment 2 (AuthGMWInput 2) AuthGMWOutput RealQ RealR :=
  scaleEnvOn agmwStartQuery hcom2Query mulOTQuery

/-- `scaleEnvOn` instantiated on the bit-string control port `bitsPort`. -/
private abbrev bitsScaleEnv :
    Environment 2 (AuthGMWInput 2) AuthGMWOutput (List Bool) (List Bool) :=
  scaleEnvOn [true] [false] []

private theorem scaleEnvOn_isPPT {Q R : Type} (control : WordPort Q R) (q₁ q₂ q₃ : Q) :
    (scaleEnvOn (R := R) q₁ q₂ q₃).IsPPT (authGMWPartyPort 2) control := by
  let iE := WordInterface.exec (authGMWPartyPort 2) control
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hu : ComputableInPolyTime (fun e : EnvParam => e.secParam + e.aux.length) encEnvParam
      encUnary := by realize_ppt
  have hw := ComputableInPolyTime.unary_to_binary.comp hu
  have h0 : ComputableInPolyTime (fun _ : EnvParam => (0 : Fin 2)) encEnvParam
      (encFinEnum (Fin 2)) := .const 0
  have hp₁ : ComputableInPolyTime (fun e : EnvParam =>
      (authGMWPartyPort 2).query (0, .openTo (e.secParam + e.aux.length) 0)) encEnvParam encBits :=
    (h0.prod (computable_authGMWInput_openTo hw h0)).encoding_comp
  have hp₂ : ComputableInPolyTime (fun e : EnvParam =>
      (authGMWPartyPort 2).query (0, .queryOpen (e.secParam + e.aux.length)))
      encEnvParam encBits :=
    (h0.prod (computable_authGMWInput_queryOpen hw)).encoding_comp
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ()) hp₁ hlim
  have hc₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (control.query q₁)) hlim
  have hc₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (control.query q₂)) hlim
  have hc₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (control.query q₃)) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ()) hp₂ hlim
  have _ := (authGMWPartyPort 2).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((authGMWPartyPort 2).replyDecoder.decode p.2).isSome ^^ p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  exact (hq₁.seq (hc₁.seq (hc₂.seq (hc₃.seq (hq₂.bind_with
    (second := fun e u => pure (((authGMWPartyPort 2).replyDecoder.decode u).isSome ^^
      e.aux.headD false)) hfin.isOraclePPTOn))))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [scaleEnvOn, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem scaleEnvOn_cost {Q R : Type} (control : WordPort Q R) (q₁ q₂ q₃ : Q) :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 2) control).requestCost
        (scaleEnvOn (R := R) q₁ q₂ q₃ κ z) (B (κ, z)) := by
  have hu : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 + p.2.length)
      (encProd encUnary encBits) encUnary := by realize_ppt
  have hw := ComputableInPolyTime.unary_to_binary.comp hu
  have h0 : ComputableInPolyTime (fun _ : ℕ × List Bool => (0 : Fin 2))
      (encProd encUnary encBits) (encFinEnum (Fin 2)) := .const 0
  have _ : ComputableInPolyTime (fun p : ℕ × List Bool =>
      (authGMWPartyPort 2).query (0, .openTo (p.1 + p.2.length) 0))
      (encProd encUnary encBits) encBits :=
    (h0.prod (computable_authGMWInput_openTo hw h0)).encoding_comp
  have _ : ComputableInPolyTime (fun p : ℕ × List Bool =>
      (authGMWPartyPort 2).query (0, .queryOpen (p.1 + p.2.length)))
      (encProd encUnary encBits) encBits :=
    (h0.prod (computable_authGMWInput_queryOpen hw)).encoding_comp
  exact ⟨fun p =>
      ((authGMWPartyPort 2).query (0, .openTo (p.1 + p.2.length) 0)).length + 1 +
      (((control.query q₁).length + 1) + (((control.query q₂).length + 1) +
      (((control.query q₃).length + 1) +
      (((authGMWPartyPort 2).query (0, .queryOpen (p.1 + p.2.length))).length + 1 + 0)))),
    by realize_ppt, fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ =>
              (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- `scaleEnvOn` has genuinely unbounded `requestCost` in each argument separately: in `κ` for every
fixed `z` (witnessed at `κ = 2 ^ B`) and in `z` for every fixed `κ` (witnessed at
`z = List.replicate (2 ^ B) false`). -/
private example {Q R : Type} (control : WordPort Q R) (q₁ q₂ q₃ : Q) (κ₀ : ℕ) (z₀ : List Bool) :
    (¬ ∃ B : ℕ, ∀ κ, OracleComp.IsCostBounded
      (WordInterface.exec (authGMWPartyPort 2) control).requestCost
      (scaleEnvOn (R := R) q₁ q₂ q₃ κ z₀) B) ∧
    (¬ ∃ B : ℕ, ∀ z, OracleComp.IsCostBounded
      (WordInterface.exec (authGMWPartyPort 2) control).requestCost
      (scaleEnvOn (R := R) q₁ q₂ q₃ κ₀ z) B) := by
  have hgt (B w : ℕ) (hw : 2 ^ B ≤ w) :
      B < ((authGMWPartyPort 2).query (0, .openTo w 0)).length + 1 := by
    have hlen := length_authGMWPartyPort_query_openTo_le 2 0 w 0
    have hsz : B + 1 ≤ (encNat w).length := by
      rw [encNat_apply, Nat.size_eq_bits_len, ← Nat.size_pow (n := B)]
      exact Nat.size_le_size hw
    omega
  refine ⟨fun ⟨B, hB⟩ => ?_, fun ⟨B, hB⟩ => ?_⟩
  · have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp (hB (2 ^ B))).1
    exact absurd h1 (Nat.not_le_of_lt (hgt B _ (Nat.le_add_right _ _)))
  · have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp (hB (List.replicate (2 ^ B) false))).1
    refine absurd h1 (Nat.not_le_of_lt (hgt B _ ?_))
    rw [List.length_replicate]
    exact Nat.le_add_left _ _

/-! ### Positive non-vacuity, boundary, and super-polynomial capacity schedules -/

/-- Positive non-vacuity across every static corruption set `C ∈ {∅, {0}, {1}, {0, 1}}` at
`cap κ = 2 * κ + 6` using the `(κ, z)`-scaling environment `scaleEnv` and growing sampler
`unaryDraw`. -/
private example (C : Finset (Fin 2)) :
    let port := authGMW2OfHCom2RealNetPort
    let D := dummyAdversary 2 RealQ RealR
    let P := authGMW2WordProtocolOfHCom2 cap
    let F := (fAuthGMWWord 2 cap).toProtocol
    let S := authGMW2WordSimOfHCom2 cap
    (authGMW2WordOfHCom2ExecCutSource port).Eligible port D ∧
    (authGMW2WordOfHCom2ExecCutSource port).Tests (authGMWPartyPort 2) port D C scaleEnv ∧
    (authGMWExecCutTarget 2 cap port).Tests (authGMWPartyPort 2) port S C scaleEnv ∧
    (authGMWExecCutTarget 2 cap port).Tests (authGMWPartyPort 2) port (compSim S D) C scaleEnv ∧
    Computational.ExecCap (authGMWPartyPort 2) authGMW2OfHCom2CompNetPort port P D C scaleEnv ∧
    IsPPT encBool (fun κ z => exec F S C scaleEnv κ z) ∧
    IsPPT encBool (fun κ z => exec F (compSim S D) C scaleEnv κ z) ∧
    IsPPT encBool (fun κ z => exec P D C scaleEnv κ z) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec P D C scaleEnv) unaryDraw κ)
      (Computational.sampled (exec F S C scaleEnv) unaryDraw κ)) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec P D C scaleEnv) unaryDraw κ)
      (Computational.sampled (exec F (compSim S D) C scaleEnv) unaryDraw κ)) := by
  intro port D P F S
  have hD : (authGMW2WordOfHCom2ExecCutSource port).Eligible port D :=
    authGMW2OfHCom2Source_eligible_dummy
  have hZ : (authGMW2WordOfHCom2ExecCutSource port).Tests (authGMWPartyPort 2) port D C scaleEnv :=
    ⟨scaleEnvOn_isPPT port _ _ _, scaleEnvOn_cost port _ _ _⟩
  have hdw := authGMW2WordOfHCom2_execCut_dummy_witness_of_syncBarrier cap_computable
    cap_polynomiallyBounded
  have haw := authGMW2WordOfHCom2_execCut_admissible_witness_of_syncBarrier cap_computable
    cap_polynomiallyBounded port hD
  exact ⟨hD, hZ, hdw.carry C scaleEnv hZ, haw.carry C scaleEnv hZ,
    execCap_authGMW2WordProtocolOfHCom2_of_cost cap_computable hD.1 hD.2.requestCostBounded
      C scaleEnv hZ.2,
    hdw.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex (authGMWInputPort 2))
      (fAuthGMWWord_isPPT 2 cap_computable).toProtocol hZ,
    isPPT_ideal_exec_authGMW2WordOfHCom2_execCut cap_computable hD.1 hD.2.requestCostBounded
      C hZ.1 hZ.2,
    isPPT_real_exec_authGMW2WordOfHCom2_execCut cap_computable hD.1 hD.2.requestCostBounded
      C hZ.1 hZ.2,
    hdw.close C scaleEnv hZ unaryDraw isPPTOn_unaryDraw,
    haw.close C scaleEnv hZ unaryDraw isPPTOn_unaryDraw⟩

/-- Polymorphic control-port `Computational.EmulatesOn` at `cap` and boundary `fun _ => 0`,
explicit `∅`, `{0}`, `{1}`, `{0, 1}` closure at `cap = 0` (where the error bound stays strictly
positive since `authGMW2MulCap (fun _ => 0) 0 = 1`), and sub-`1` error at `κ = 20`. -/
private example {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort 2) control
        (authGMW2WordOfHCom2ExecCutSource control) (authGMWExecCutTarget 2 cap control)
        (authGMW2WordProtocolOfHCom2 cap) (fAuthGMWWord 2 cap).toProtocol ∧
      Computational.EmulatesOn (authGMWPartyPort 2) control
        (authGMW2WordOfHCom2ExecCutSource control) (authGMWExecCutTarget 2 (fun _ => 0) control)
        (authGMW2WordProtocolOfHCom2 fun _ => 0) (fAuthGMWWord 2 fun _ => 0).toProtocol ∧
      (∀ C ∈ ([∅, {0}, {1}, {0, 1}] : List (Finset (Fin 2))),
        Negligible fun κ => Game.advantage
          (Computational.sampled (exec (authGMW2WordProtocolOfHCom2 fun _ => 0)
            (dummyAdversary 2 RealQ RealR) C scaleEnv) unaryDraw κ)
          (Computational.sampled (exec (fAuthGMWWord 2 fun _ => 0).toProtocol
            (authGMW2WordSimOfHCom2 fun _ => 0) C scaleEnv) unaryDraw κ)) ∧
      0 < hComMulOfHCom2Err (authGMW2MulCap fun _ => 0) 0 ∧
      hComMulOfHCom2Err (authGMW2MulCap cap) 20 < 1 := by
  have hzero : ComputableInPolyTime (fun _ : ℕ => 0) encUnary encNat := .const 0
  have hzeroP : PolynomiallyBounded (fun _ : ℕ => 0) := .const 0
  have hdw0 := authGMW2WordOfHCom2_execCut_dummy_witness_of_syncBarrier hzero hzeroP
  refine ⟨authGMW2WordOfHCom2_emulatesOn_execCut_admissible_of_syncBarrier cap_computable
      cap_polynomiallyBounded control,
    authGMW2WordOfHCom2_emulatesOn_execCut_admissible_of_syncBarrier hzero hzeroP control,
    fun C _ => hdw0.close C scaleEnv
      ⟨scaleEnvOn_isPPT authGMW2OfHCom2RealNetPort _ _ _,
        scaleEnvOn_cost authGMW2OfHCom2RealNetPort _ _ _⟩ unaryDraw isPPTOn_unaryDraw,
    by norm_num [hComMulOfHCom2Err, authGMW2MulCap, mulExtCap, mulSlotStride, mulCheckReps],
    by norm_num [cap, hComMulOfHCom2Err, authGMW2MulCap, mulExtCap, mulSlotStride, mulCheckReps,
      mulOTLen]⟩

/-- Minimal-hypothesis check: `execCap_authGMW2WordProtocolOfHCom2_of_cost` needs neither
`SteadyAdversaryAdmissible`, nor `Environment.IsPPT`, nor `PolynomiallyBounded cap`. -/
private example {cap' : ℕ → ℕ} (hcap' : ComputableInPolyTime cap' encUnary encNat)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfHCom2NetQ AuthGMW2OfHCom2NetR Q R}
    (hA : A.IsPPT authGMW2OfHCom2RealNetPort control)
    (hcostA : AdversaryRequestCostBounded authGMW2OfHCom2RealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 2) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (authGMWPartyPort 2) authGMW2OfHCom2CompNetPort control
      (authGMW2WordProtocolOfHCom2 cap') A C Z :=
  execCap_authGMW2WordProtocolOfHCom2_of_cost hcap' hA hcostA C Z hcost

/-- Super-polynomial and doubly exponential schedules: re-exported ideal caps hold at
`2 ^ (2 ^ κ)` with no computability or growth premise, while real-side `ExecCap` and both closed
`IsPPT encBool` output laws hold at `expCap κ = 2 ^ κ`, which is not `PolynomiallyBounded` and
whose statistical error bound `hComMulOfHCom2Err (authGMW2MulCap expCap)` is not `Negligible`. -/
private example (C : Finset (Fin 2)) :
    let towerCap : ℕ → ℕ := fun κ => 2 ^ (2 ^ κ)
    let expCap : ℕ → ℕ := fun κ => 2 ^ κ
    let port := authGMW2OfHCom2RealNetPort
    let D := dummyAdversary 2 RealQ RealR
    let S := authGMW2WordSimOfHCom2 expCap
    Computational.ProtocolCap (authGMWPartyPort 2) (authGMWBackPort 2)
        (fAuthGMWWord 2 towerCap).toProtocol S C scaleEnv ∧
      Computational.ExecCap (authGMWPartyPort 2) (authGMWBackPort 2) port
        (fAuthGMWWord 2 towerCap).toProtocol S C scaleEnv ∧
      ((authGMWExecCutTarget 2 towerCap port).Tests (authGMWPartyPort 2) port S C scaleEnv ↔
        scaleEnv.IsPPT (authGMWPartyPort 2) port ∧
          Computational.AdversaryCap (authGMWPartyPort 2) (authGMWIdealNetPort 2) port S C
            scaleEnv) ∧
      Computational.ExecCap (authGMWPartyPort 2) authGMW2OfHCom2CompNetPort port
        (authGMW2WordProtocolOfHCom2 expCap) D C scaleEnv ∧
      IsPPT encBool (fun κ z =>
        exec (fAuthGMWWord 2 expCap).toProtocol (compSim S D) C scaleEnv κ z) ∧
      IsPPT encBool (fun κ z => exec (authGMW2WordProtocolOfHCom2 expCap) D C scaleEnv κ z) ∧
      ¬ PolynomiallyBounded expCap ∧
      ¬ Negligible (hComMulOfHCom2Err (authGMW2MulCap expCap)) := by
  intro towerCap expCap port D S
  have hexp : ComputableInPolyTime expCap encUnary encNat := ComputableInPolyTime.binary_two_pow
  have hD := authGMW2OfHCom2Source_eligible_dummy
  have hZppt := scaleEnvOn_isPPT port agmwStartQuery hcom2Query mulOTQuery
  have hZcost := scaleEnvOn_cost port agmwStartQuery hcom2Query mulOTQuery
  have hnotNeg : ¬ Negligible (hComMulOfHCom2Err (authGMW2MulCap expCap)) := fun hneg =>
    not_negligible_const (c := (1 : ℝ≥0)) one_ne_zero (negligible_of_le hneg fun κ => by
      have hm : 2 ^ κ ≤ mulExtCap (authGMW2MulCap expCap) κ := by
        dsimp only [mulExtCap, authGMW2MulCap, expCap]
        omega
      have hmR : (2 : ℝ≥0) ^ κ ≤ (mulExtCap (authGMW2MulCap expCap) κ : ℝ≥0) := by
        exact_mod_cast hm
      have hpow : (1 : ℝ≥0) = (2 : ℝ≥0) ^ κ * (2 : ℝ≥0)⁻¹ ^ κ := by
        rw [← mul_pow]
        norm_num
      exact (hpow.le.trans (mul_le_mul_of_nonneg_right hmR zero_le)).trans
        (le_add_of_nonneg_right zero_le))
  exact ⟨protocolCap_fAuthGMWWord 2 towerCap S C scaleEnv,
    execCap_fAuthGMWWord_of_cost 2 towerCap (authGMW2WordSimOfHCom2_isPPT hexp) C scaleEnv hZcost,
    tests_authGMWExecCutTarget_iff 2 towerCap port S C scaleEnv,
    execCap_authGMW2WordProtocolOfHCom2_of_cost hexp hD.1 hD.2.requestCostBounded C scaleEnv hZcost,
    isPPT_ideal_exec_authGMW2WordOfHCom2_execCut hexp hD.1 hD.2.requestCostBounded C hZppt hZcost,
    isPPT_real_exec_authGMW2WordOfHCom2_execCut hexp hD.1 hD.2.requestCostBounded C hZppt hZcost,
    fun hpoly => hnotNeg (negligible_hComMulOfHCom2Err (authGMW2MulCap_polynomiallyBounded hpoly)),
    hnotNeg⟩

/-! ### Concrete non-steady adversary witness -/

/-- Fixed query polling the inner `fHComMul` commitment-receipt port. -/
private def stashQuery : RealQ := .inr (.inr (.inl ((0 : Fin 2), .queryCommit 0)))

/-- Stateful adversary returning its previously stored word and retaining the encoded network reply
to `stashQuery` across activations. -/
private noncomputable def stashAdv : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
    AuthGMW2OfHCom2NetQ AuthGMW2OfHCom2NetR (List Bool) (List Bool) := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => (fun r => (s, authGMW2OfHCom2RealNetPort.reply r)) <$>
      queryNet stashQuery }

private theorem stashAdv_isPPT : stashAdv.IsPPT authGMW2OfHCom2RealNetPort bitsPort := by
  let iN := WordInterface.net authGMW2OfHCom2RealNetPort
  let EArg :=
    encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net bitsPort).Channel) encBits
  obtain ⟨bound, hbound, hle⟩ := iN.exists_polyBounded_reply_take (n := 2)
  have hq := iN.isOraclePPTOn_lowerWith_query (input := EArg) (query := fun _ => stashQuery)
    (limit := fun x => x.1.replyBound) (.const _) (.const _) (by
      unfold EArg encHandlerCall
      fun_prop)
  refine ⟨{ codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
            init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
            handle := (hq.map_with (f := fun x w => (x.2.2, w)) (by realize_ppt)).of_eq fun _ => ?_
            normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
            growth := fun p _ => bound p
            growth_poly := hbound.comp
              (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length
            preserve := fun p _ _ _ hy => ?_ }⟩
  · dsimp only [wordHandle, stashAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map, Functor.map_map]
    rfl
  · dsimp only [wordHandle, stashAdv, StateT.run] at hy
    rw [ProbOracleComp.lowerWith_map, Functor.map_map] at hy
    obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound stashQuery hr
    have hb := hle p stashQuery u
    rw [List.take_of_length_le hu] at hb
    exact hb.trans (Nat.le_add_left _ _)

private theorem stashAdv_cost :
    AdversaryRequestCostBounded authGMW2OfHCom2RealNetPort bitsPort stashAdv :=
  ⟨fun _ _ => (authGMW2OfHCom2RealNetPort.query stashQuery).length + 1, .const _, fun _ _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)⟩

private theorem not_steady_stashAdv :
    ¬ SteadyAdversaryAdmissible authGMW2OfHCom2RealNetPort bitsPort stashAdv := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let net := authGMW2OfHCom2RealNetPort
  let r : ℕ → RealR := fun k => .inr (.inr (.inl (some (.committed k))))
  let s₀ : (stashAdv 0 ∅).State := ([] : List Bool)
  let st (k : ℕ) : (stashAdv 0 ∅).State := net.reply (r k)
  let req : (WordInterface.net bitsPort).Channel × List Bool := ((), [])
  refine Set.infinite_of_injective_forall_mem (f := fun k => (cert.codec 0 ∅).enc (st k))
    (fun _ _ h => HComMulOutput.committed.inj (Option.some.inj (Sum.inl.inj (Sum.inr.inj
      (Sum.inr.inj (net.reply.injective ((cert.codec 0 ∅).enc.injective h))))))) (fun k => ?_)
    (List.finite_length_le Bool (((cert.codec 0 ∅).enc s₀).length + cert.growth ⟨0, 0, ∅⟩ []))
  let lim := (net.reply (r k)).length
  have hmem : (encBits [], (cert.codec 0 ∅).enc (st k)) ∈ OracleComp.support
      (wordHandle stashAdv (WordInterface.net net) (WordInterface.net bitsPort)
        cert.codec ⟨0, lim, ∅⟩ req ((cert.codec 0 ∅).enc s₀)) := by
    rw [wordHandle, WordCodec.decode_enc]
    dsimp only [stashAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨r k,
      (WordInterface.net net).mem_support_lowerWith_query stashQuery (r k) lim le_rfl, rfl⟩
  exact (cert.preserve ⟨0, lim, ∅⟩ req s₀ _ hmem).trans
    (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ lim []) _)

/-- `stashAdv` fails `SteadyAdversaryAdmissible` (hence is ineligible for
`authGMW2WordOfHCom2ExecCutSource`), yet satisfies real and ideal `ExecCap` and both closed
`IsPPT encBool` output laws across every static corruption set at both linear `cap` and
super-polynomial `2 ^ κ` against the `(κ, z)`-scaling `bitsScaleEnv`. -/
private example (C : Finset (Fin 2)) :
    let expCap : ℕ → ℕ := fun κ => 2 ^ κ
    ¬ SteadyAdversaryAdmissible authGMW2OfHCom2RealNetPort bitsPort stashAdv ∧
      ¬ (authGMW2WordOfHCom2ExecCutSource bitsPort).Eligible bitsPort stashAdv ∧
      Computational.ExecCap (authGMWPartyPort 2) authGMW2OfHCom2CompNetPort bitsPort
        (authGMW2WordProtocolOfHCom2 cap) stashAdv C bitsScaleEnv ∧
      Computational.ExecCap (authGMWPartyPort 2) (authGMWBackPort 2) bitsPort
        (fAuthGMWWord 2 cap).toProtocol (compSim (authGMW2WordSimOfHCom2 cap) stashAdv) C
        bitsScaleEnv ∧
      IsPPT encBool (fun κ z => exec (fAuthGMWWord 2 cap).toProtocol
        (compSim (authGMW2WordSimOfHCom2 cap) stashAdv) C bitsScaleEnv κ z) ∧
      IsPPT encBool (fun κ z =>
        exec (authGMW2WordProtocolOfHCom2 cap) stashAdv C bitsScaleEnv κ z) ∧
      Computational.ExecCap (authGMWPartyPort 2) authGMW2OfHCom2CompNetPort bitsPort
        (authGMW2WordProtocolOfHCom2 expCap) stashAdv C bitsScaleEnv ∧
      Computational.ExecCap (authGMWPartyPort 2) (authGMWBackPort 2) bitsPort
        (fAuthGMWWord 2 expCap).toProtocol (compSim (authGMW2WordSimOfHCom2 expCap) stashAdv) C
        bitsScaleEnv ∧
      IsPPT encBool (fun κ z => exec (fAuthGMWWord 2 expCap).toProtocol
        (compSim (authGMW2WordSimOfHCom2 expCap) stashAdv) C bitsScaleEnv κ z) ∧
      IsPPT encBool (fun κ z =>
        exec (authGMW2WordProtocolOfHCom2 expCap) stashAdv C bitsScaleEnv κ z) := by
  intro expCap
  have hexp : ComputableInPolyTime expCap encUnary encNat := ComputableInPolyTime.binary_two_pow
  have hZppt := scaleEnvOn_isPPT bitsPort [true] [false] []
  have hZcost := scaleEnvOn_cost bitsPort [true] [false] []
  exact ⟨not_steady_stashAdv, fun h => not_steady_stashAdv h.2,
    execCap_authGMW2WordProtocolOfHCom2_of_cost cap_computable stashAdv_isPPT stashAdv_cost
      C bitsScaleEnv hZcost,
    execCap_fAuthGMWWord_compSim_of_cost 2 cap (authGMW2WordSimOfHCom2_isPPT cap_computable)
      stashAdv_isPPT stashAdv_cost C bitsScaleEnv hZcost,
    isPPT_ideal_exec_authGMW2WordOfHCom2_execCut cap_computable stashAdv_isPPT stashAdv_cost
      C hZppt hZcost,
    isPPT_real_exec_authGMW2WordOfHCom2_execCut cap_computable stashAdv_isPPT stashAdv_cost
      C hZppt hZcost,
    execCap_authGMW2WordProtocolOfHCom2_of_cost hexp stashAdv_isPPT stashAdv_cost
      C bitsScaleEnv hZcost,
    execCap_fAuthGMWWord_compSim_of_cost 2 expCap (authGMW2WordSimOfHCom2_isPPT hexp)
      stashAdv_isPPT stashAdv_cost C bitsScaleEnv hZcost,
    isPPT_ideal_exec_authGMW2WordOfHCom2_execCut hexp stashAdv_isPPT stashAdv_cost
      C hZppt hZcost,
    isPPT_real_exec_authGMW2WordOfHCom2_execCut hexp stashAdv_isPPT stashAdv_cost
      C hZppt hZcost⟩

/-! ### Echo-doubling separation from uncapped `authGMW2Target` (`#10521`) -/

/-- Stateless adversary issuing no network queries and answering every control word `w` by
`w ++ w`. -/
private def doublingAdv : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
    AuthGMW2OfHCom2NetQ AuthGMW2OfHCom2NetR (List Bool) (List Bool) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle := fun w s => pure (w ++ w, s) }

private theorem doublingAdv_isPPT : doublingAdv.IsPPT authGMW2OfHCom2RealNetPort bitsPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.1.2) EArg encBits := by
    unfold EArg encHandlerCall
    fun_prop
  exact ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (((hreq.bitsAppend hreq).prod
      (ComputableInPolyTime.const ([] : List Bool))).isOraclePPTOn).congr
        fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

private theorem doublingAdv_steady :
    SteadyAdversaryAdmissible authGMW2OfHCom2RealNetPort bitsPort doublingAdv where
  steady := by
    obtain ⟨a⟩ := doublingAdv_isPPT
    exact a.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

private abbrev CtrlSpec := execSpec 2 (AuthGMWInput 2) AuthGMWOutput (List Bool) (List Bool)

/-- Feeds each control reply back as the next control request for `k` rounds. -/
private def feedbackRounds : ℕ → List Bool → ProbOracleComp CtrlSpec Bool
  | 0, _ => pure true
  | k + 1, w => ProbOracleComp.query (spec := CtrlSpec) (.inr w) >>= feedbackRounds k

/-- `κ + 1` reply-feedback rounds starting from `[true]`. -/
private def feedbackEnv :
    Environment 2 (AuthGMWInput 2) AuthGMWOutput (List Bool) (List Bool) :=
  fun κ _ => feedbackRounds (κ + 1) [true]

private theorem feedbackEnv_isPPT : feedbackEnv.IsPPT (authGMWPartyPort 2) bitsPort := by
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp (Unit ⊕ Unit) (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool) (.inr (), w)
  have hlow (b k : ℕ) (w : List Bool) :
      ProbOracleComp.lowerWith (WordInterface.exec (authGMWPartyPort 2) bitsPort) b
          (feedbackRounds k w) =
        (fun _ => true) <$> OracleComp.iterate k (fun u => List.take b <$> ProbOracleComp.query
          (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool) (.inr (), u)) w := by
    induction k generalizing w with
    | zero => rfl
    | succ k ih =>
      rw [feedbackRounds, ProbOracleComp.lowerWith_bind, map_eq_bind_pure_comp,
        OracleComp.iterate_succ_bind]
      simp only [ih, map_eq_bind_pure_comp]
      rfl
  have hstep : IsOraclePPTOn (encProd encEnvParam encBits) encBits (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr ()) (.snd encEnvParam encBits) (by fun_prop)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + 1) (by fun_prop) (.const [true]) hstep
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    fun _ _ _ hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _)
  exact (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t)
      (hlow e.replyBound (e.secParam + 1) [true]).symm

private theorem two_pow_le_of_repliesFitOn {ιI : Type} {I : ιI → Type} {iI : WordInterface I}
    {M : Machine I CtrlSpec}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ} (k : ℕ)
    (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec (authGMWPartyPort 2) bitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool))) (feedbackRounds (k + 1) w) s PUnit.unit) :
    2 ^ (k + 1) * w.length ≤ L := by
  induction k generalizing w s with
  | zero =>
    change RepliesFitOn M iI _ 0 L _
      (PFunctor.FreeM.liftBind (Sum.inr (Sum.inr w)) (feedbackRounds 0)) s _ at hfit
    cases hfit with
    | query fits _ =>
      obtain ⟨s', hs'⟩ := hM w s
      have hmem : ((w ++ w, s'), PUnit.unit) ∈ (ProbOracleComp.runWith
          (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
          (ProbOracleComp.lowerWith iI 0 ((M.handle (.inr w)).run s)) PUnit.unit).support := by
        rw [hs']
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      have hlen : (w ++ w).length ≤ L := fits _ hmem
      simpa [two_mul] using hlen
  | succ k ih =>
    change RepliesFitOn M iI _ 0 L _
      (PFunctor.FreeM.liftBind (Sum.inr (Sum.inr w)) (feedbackRounds (k + 1))) s _ at hfit
    cases hfit with
    | query _ next =>
      obtain ⟨s', hs'⟩ := hM w s
      have hmem : ((w ++ w, s'), PUnit.unit) ∈ (ProbOracleComp.runWith
          (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
          (ProbOracleComp.lowerWith iI 0 ((M.handle (.inr w)).run s)) PUnit.unit).support := by
        rw [hs']
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      have h := ih (w ++ w) s' (next _ hmem)
      rwa [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h

/-- No adversary or simulator answering every control word `w` by `w ++ w` satisfies
`Computational.AdversaryCap` against `feedbackEnv`. -/
private theorem not_adversaryCap_feedbackEnv {NQ NR : Type} {net : WordPort NQ NR}
    {S : Adversary 2 (List Bool) (List Bool) NQ NR} (C : Finset (Fin 2))
    (hS : ∀ κ w s, ∃ s', ((S κ C).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap (authGMWPartyPort 2) net bitsPort S C feedbackEnv := by
  rintro ⟨bd, hbd, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hbd.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle : bd ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  obtain ⟨s₀, hs₀⟩ := (S κ C).init.eval.support_nonempty
  have h := two_pow_le_of_repliesFitOn (M := liftAdversary (S κ C)) (fun w s => by
      obtain ⟨s', hs'⟩ := hS κ w s
      refine ⟨s', ?_⟩
      simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
      rw [hs', Machine.liftRightProgram_pure])
    κ [true] s₀ (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

/-- Echo-doubling separation (`#10521`) across every static corruption set `C : Finset (Fin 2)`:
`doublingAdv` is eligible and `feedbackEnv` is admitted by uncapped `authGMW2OfHCom2Source` and
`authGMW2Target` (with an explicit uncapped `Witness`), yet both real `doublingAdv` and ideal
`compSim (authGMW2WordSimOfHCom2 cap) doublingAdv` fail `AdversaryCap` and `ExecCap`, both
`authGMWExecCutTarget` and `authGMW2WordOfHCom2ExecCutSource` reject `feedbackEnv`, and no
`Witness` maps uncapped `authGMW2OfHCom2Source` into `authGMWExecCutTarget` for this pair. -/
private example (C : Finset (Fin 2)) :
    let P := authGMW2WordProtocolOfHCom2 cap
    let F := (fAuthGMWWord 2 cap).toProtocol
    let S := compSim (authGMW2WordSimOfHCom2 cap) doublingAdv
    (authGMW2WordOfHCom2ExecCutSource bitsPort).Eligible bitsPort doublingAdv ∧
    (authGMW2OfHCom2Source bitsPort).Tests (authGMWPartyPort 2) bitsPort doublingAdv C feedbackEnv ∧
    Computational.Witness (authGMWPartyPort 2) bitsPort (authGMW2OfHCom2Source bitsPort)
      (authGMW2Target (List Bool) (List Bool)) P F doublingAdv S ∧
    S.IsPPT (authGMWIdealNetPort 2) bitsPort ∧
    (authGMW2Target (List Bool) (List Bool)).Tests (authGMWPartyPort 2) bitsPort S C feedbackEnv ∧
    ¬ Computational.AdversaryCap (authGMWPartyPort 2) authGMW2OfHCom2RealNetPort bitsPort
      doublingAdv C feedbackEnv ∧
    ¬ Computational.ExecCap (authGMWPartyPort 2) authGMW2OfHCom2CompNetPort bitsPort
      P doublingAdv C feedbackEnv ∧
    ¬ Computational.AdversaryCap (authGMWPartyPort 2) (authGMWIdealNetPort 2) bitsPort
      S C feedbackEnv ∧
    ¬ Computational.ExecCap (authGMWPartyPort 2) (authGMWBackPort 2) bitsPort F S C feedbackEnv ∧
    ¬ (authGMWExecCutTarget 2 cap bitsPort).Tests (authGMWPartyPort 2) bitsPort S C feedbackEnv ∧
    ¬ (authGMW2WordOfHCom2ExecCutSource bitsPort).Tests (authGMWPartyPort 2) bitsPort doublingAdv C
      feedbackEnv ∧
    ¬ Nonempty (Computational.Witness (authGMWPartyPort 2) bitsPort
      (authGMW2OfHCom2Source bitsPort) (authGMWExecCutTarget 2 cap bitsPort)
      P F doublingAdv S) := by
  intro P F S
  have hA : (authGMW2WordOfHCom2ExecCutSource bitsPort).Eligible bitsPort doublingAdv :=
    ⟨doublingAdv_isPPT, doublingAdv_steady⟩
  have hUncap : (authGMW2OfHCom2Source bitsPort).Tests (authGMWPartyPort 2) bitsPort doublingAdv C
      feedbackEnv := ⟨feedbackEnv_isPPT, trivial⟩
  have hnoReal := not_adversaryCap_feedbackEnv (net := authGMW2OfHCom2RealNetPort)
    (S := doublingAdv) C fun _ _ s => ⟨s, rfl⟩
  have hnoIdeal : ¬ Computational.AdversaryCap (authGMWPartyPort 2) (authGMWIdealNetPort 2)
      bitsPort S C feedbackEnv :=
    not_adversaryCap_feedbackEnv C fun _ _ s => ⟨s, by
      simp only [S, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure, map_pure]
      rfl⟩
  have hrej : ¬ (authGMWExecCutTarget 2 cap bitsPort).Tests (authGMWPartyPort 2) bitsPort S C
      feedbackEnv := fun h => hnoIdeal h.2.1
  exact ⟨hA, hUncap,
    authGMW2OfHCom2Witness_of_syncBarrier cap_computable cap_polynomiallyBounded bitsPort hA,
    isPPT_compSim_authGMW2WordSimOfHCom2 cap_computable hA.2, ⟨feedbackEnv_isPPT, trivial⟩,
    hnoReal, fun h => hnoReal h.1, hnoIdeal, fun h => hnoIdeal h.1, hrej,
    fun h => hrej ((authGMW2WordOfHCom2_execCut_admissible_witness_of_syncBarrier cap_computable
      cap_polynomiallyBounded bitsPort hA).carry C feedbackEnv h),
    fun ⟨w⟩ => hrej (w.carry C feedbackEnv hUncap)⟩

/-- Pairing the same `doublingAdv` with the `(κ, z)`-scaling polynomial-cost `bitsScaleEnv` is
admitted by both hardened profiles and yields closed strict-PPT ideal and real output laws and
negligible sampled advantage across every static corruption set `C`, while `feedbackEnv` is still
rejected at boundary `cap = fun _ => 0` (even though `authGMW2Target` admits it). -/
private example (C : Finset (Fin 2)) :
    let P := authGMW2WordProtocolOfHCom2 cap
    let F := (fAuthGMWWord 2 cap).toProtocol
    let S := compSim (authGMW2WordSimOfHCom2 cap) doublingAdv
    let S0 := compSim (authGMW2WordSimOfHCom2 fun _ => 0) doublingAdv
    (authGMW2WordOfHCom2ExecCutSource bitsPort).Tests (authGMWPartyPort 2) bitsPort doublingAdv C
        bitsScaleEnv ∧
      (authGMWExecCutTarget 2 cap bitsPort).Tests (authGMWPartyPort 2) bitsPort S C bitsScaleEnv ∧
      IsPPT encBool (fun κ z => exec F S C bitsScaleEnv κ z) ∧
      IsPPT encBool (fun κ z => exec P doublingAdv C bitsScaleEnv κ z) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec P doublingAdv C bitsScaleEnv) unaryDraw κ)
        (Computational.sampled (exec F S C bitsScaleEnv) unaryDraw κ)) ∧
      (authGMW2Target (List Bool) (List Bool)).Tests (authGMWPartyPort 2) bitsPort S0 C
        feedbackEnv ∧
      ¬ (authGMWExecCutTarget 2 (fun _ => 0) bitsPort).Tests (authGMWPartyPort 2) bitsPort S0 C
        feedbackEnv := by
  intro P F S S0
  have hA : (authGMW2WordOfHCom2ExecCutSource bitsPort).Eligible bitsPort doublingAdv :=
    ⟨doublingAdv_isPPT, doublingAdv_steady⟩
  have hZ : (authGMW2WordOfHCom2ExecCutSource bitsPort).Tests (authGMWPartyPort 2) bitsPort
      doublingAdv C bitsScaleEnv :=
    ⟨scaleEnvOn_isPPT bitsPort _ _ _, scaleEnvOn_cost bitsPort _ _ _⟩
  have haw := authGMW2WordOfHCom2_execCut_admissible_witness_of_syncBarrier cap_computable
    cap_polynomiallyBounded bitsPort hA
  exact ⟨hZ, haw.carry C bitsScaleEnv hZ,
    isPPT_ideal_exec_authGMW2WordOfHCom2_execCut cap_computable hA.1 hA.2.requestCostBounded
      C hZ.1 hZ.2,
    isPPT_real_exec_authGMW2WordOfHCom2_execCut cap_computable hA.1 hA.2.requestCostBounded
      C hZ.1 hZ.2,
    haw.close C bitsScaleEnv hZ unaryDraw isPPTOn_unaryDraw,
    ⟨feedbackEnv_isPPT, trivial⟩,
    fun h => not_adversaryCap_feedbackEnv C (fun _ _ s => ⟨s, by
      simp only [S0, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure, map_pure]
      rfl⟩) h.2.1⟩

end CslibFrontierTests.Crypto.UCAuthGMW2WordOfHCom2ExecCut
