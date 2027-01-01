/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.TypedPush
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.UCDHKeyExchange

/-!
# UC Diffie-Hellman key exchange PPT, multi-session, and exec-cut tests
-/

set_option linter.privateModule false

/-!
## Tests for strict-PPT certificates and computational UC emulation of Diffie–Hellman key exchange

Concrete off-image descriptor-decoder checks, explicit port wire-layout checks, non-dummy and
dummy adversary admissibility discharges, concrete execution of a nonempty-reply environment on a
two-group Schnorr family, and full instantiations of `isPPT_dhSim`, `isPPT_compSim_dhSim`,
`isPPT_dhSampledDistinguisher`, `dhDummyWitness_of_ddh`, and `dh_emulatesOn_admissible_of_ddh`.

Note: deterministic binary-input primality testing (AKS) is not formalized in this repository, so
no total deterministic polynomial-time `Decoder schnorrDecodableGroups.encDesc` is constructed over
all binary triples `(p, q, g)`. Instead, we build a concrete `DecodablePrimeOrderGroupFamily`
`twoSchnorrGroups` restricting `schnorrDecodableGroups` to the two real prime-order Schnorr groups
`d23 = (23, 11, 2)` and `d47 = (47, 23, 2)` while retaining `schnorrDecodableGroups`'s exact
binary-triple descriptor encoding `encDesc` and an explicit concrete `Decoder` for it. Because
DDH fails on any finite/constant small-order setup, `twoSchnorrGroups` is used only for concrete
PPT, wire-layout, execution, and admissibility checks without `DDH`;
`dh_emulatesOn_admissible_of_ddh` and `dhDummyWitness_of_ddh` are instantiated parametrically over
`schnorrDecodableGroups` and over arbitrary `DecodablePrimeOrderGroupFamily` instances for any
supplied `descDecoder` and `gen`.
-/

section

namespace CslibFrontierTests.Crypto.UCDHKeyExchangePPT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.UCDHKeyExchange
  (d23 d23_ne_d47 encTwoDesc td23 td47 twoDescDecoder twoSchnorrGroups)

/-! ### Concrete off-image decoder and port wire-layout checks -/

private noncomputable abbrev pPort := keGroupPartyPort twoSchnorrGroups twoDescDecoder
private noncomputable abbrev rPort := dhRealNetPort twoSchnorrGroups twoDescDecoder
private noncomputable abbrev iPort := dhIdealNetPort twoSchnorrGroups twoDescDecoder
private noncomputable abbrev bPort := keBackdoorPort twoSchnorrGroups twoDescDecoder

-- Concrete off-image fallback checks for `twoDescDecoder`.
example :
    twoDescDecoder.decode [] = td23 ∧
      twoDescDecoder.decode [true, false, true] = td23 := by
  constructor
  · have hne : ([] : List Bool) ≠ encTwoDesc td47 := by
      intro h
      have hlen : 0 < (encTwoDesc td47).length := by
        change 0 < (encProd encNat (encProd encNat encNat) (47, 23, 2)).length
        rw [length_encProd]; omega
      rw [← h] at hlen; exact Nat.lt_irrefl 0 hlen
    simp only [twoDescDecoder, beq_iff_eq, hne, ↓reduceIte]; rfl
  · have hne : ([true, false, true] : List Bool) ≠ encTwoDesc td47 := by
      intro h
      have hlen : 3 < (encTwoDesc td47).length := by
        change 3 < (encProd encNat (encProd encNat encNat) (47, 23, 2)).length
        rw [length_encProd, length_encProd]
        have : (encNat 47).length = 6 := by decide
        dsimp only
        omega
      rw [← h] at hlen; simp at hlen
    simp only [twoDescDecoder, beq_iff_eq, hne, ↓reduceIte]; rfl

-- Concrete `keGroupPartyPort` and `keBackdoorPort` wire-layout checks on explicit bit words.
example :
    pPort.query (0, .params) = [false, false] ∧
      pPort.query (1, .key) = [true, true, false, true] ∧
      pPort.queryDecoder.decode [false, false] = (0, .params) ∧
      pPort.queryDecoder.decode [true, true, false, true] = (1, .key) ∧
      bPort.query .status = [false] ∧
      bPort.query (.deliver 1) = [true, false, true] ∧
      bPort.query (.setKey [true, false]) = [true, true, true, false] := by
  have hq0 : pPort.query (0, .params) = [false, false] := by
    rw [pPort, keGroupPartyPort_query]; decide
  have hq1 : pPort.query (1, .key) = [true, true, false, true] := by
    rw [pPort, keGroupPartyPort_query]; decide
  refine ⟨hq0, hq1, ?_, ?_,
    by rw [bPort, keBackdoorPort_query]; decide,
    by rw [bPort, keBackdoorPort_query]; decide,
    by rw [bPort, keBackdoorPort_query]; decide⟩
  · rw [← hq0]; exact pPort.queryDecoder.decode_enc (0, .params)
  · rw [← hq1]; exact pPort.queryDecoder.decode_enc (1, .key)

-- External `module` definitional unfolding of all eight exposed `DHKeyExchange.Ports` definitions,
-- including off-image behavior of `authInputDecoder` on malformed word `[false, true]`.
example :
    encAuthInput (.send [true, false]) = [true, true, false] ∧
      authInputDecoder.decode [false, true] = .send [true] ∧
      (keGroupInputPort twoSchnorrGroups twoDescDecoder).query .key = [true] ∧
      authInputPort.queryDecoder = authInputDecoder ∧
      duplexPartyPort = WordPort.party authInputPort ∧
      duplexBackdoorPort.query (.release 1) = [true, true, false, true] ∧
      (dhRawNetPort twoSchnorrGroups twoDescDecoder).query (.inl ()) = [false] ∧
      (keBackdoorPort twoSchnorrGroups twoDescDecoder).query (.deliver 1) = [true, false, true] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Non-vacuity discharges, concrete execution, and headline theorem instantiations -/

/-- Concrete sampler flipping a constant choice on `twoSchnorrGroups` (`td23` on even `κ`, `td47`
on odd `κ`; only for non-vacuity testing since small-order setups fail DDH). -/
private noncomputable def sampleTwoGen : ℕ → ProbComp twoSchnorrGroups.Desc :=
  fun κ => pure (if κ % 2 == 0 then td23 else td47)

private def constAux : Computational.Sampler := fun _ => pure [true, false]

private theorem isPPTOn_constAux : IsPPTOn encUnary encBits constAux :=
  (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) [true, false]).isPPTOn

-- Direct instantiation of `isPPT_dhSim`, `isPPT_compSim_dhSim`, and `dhSource_eligible_dummy`.
example :
    (dhSim twoSchnorrGroups).IsPPT iPort rPort ∧
      (compSim (dhSim twoSchnorrGroups)
        (dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups))).IsPPT iPort rPort ∧
      (dhSource twoSchnorrGroups twoDescDecoder rPort).Eligible rPort
        (dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups)) :=
  ⟨isPPT_dhSim twoSchnorrGroups twoDescDecoder,
    isPPT_compSim_dhSim twoSchnorrGroups twoDescDecoder
      (dhAdversaryAdmissible_dummy twoSchnorrGroups twoDescDecoder),
    dhSource_eligible_dummy twoSchnorrGroups twoDescDecoder⟩

-- Concrete non-dummy passive adversary (Bool control port, ignores queries and returns `true`).
private noncomputable def passiveAdv :
    ExecAdversary 2 KeGroupInput (twoSchnorrGroups.Desc ⊕ List Bool) DhNetQ
      (DhNetR twoSchnorrGroups) Bool Bool :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle _ s := pure (true, s) }

private def boolPort : WordPort Bool Bool := ⟨encBool, Decoder.bool, encBool, Decoder.bool⟩

private theorem passiveAdv_admissible :
    DhAdversaryAdmissible twoSchnorrGroups twoDescDecoder boolPort passiveAdv where
  steady :=
    ⟨{ codec := fun _ _ => punitWordCodec
       init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn
       handle := (ComputableInPolyTime.const (encIn := encHandlerCall (encPPTParam 2)
         (encFinite Unit) encBits) (encOut := encProd encBits encBits) (encBool true, []))
         |>.isPPTOn.isOraclePPTOn
       normalize := ComputableInPolyTime.const (encIn := encProd (encPPTParam 2) encBits)
         (encOut := encBits) []
       growth := fun _ _ => 0
       growth_poly := PolyBounded.const 0
       preserve := fun _ _ _ _ hr => by
         unfold wordHandle at hr
         obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
         exact Nat.le_refl 0 }, fun _ _ _ => le_rfl⟩
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ _ => OracleComp.QueriesSatisfy.pure _⟩

private theorem passiveAdv_isReplyBounded :
    Machine.IsReplyBounded passiveAdv (WordInterface.net rPort) (WordInterface.net boolPort) :=
  ⟨fun _ => 1, PolyBounded.const 1, fun _ _ _ _ hx => by
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    exact le_rfl⟩

private theorem dhSource_tests_passiveAdv (C : Finset (Fin 2))
    {Z : Environment 2 KeGroupInput (twoSchnorrGroups.Desc ⊕ List Bool) Bool Bool}
    (hZ : Z.IsPPT pPort boolPort) :
    (dhSource twoSchnorrGroups twoDescDecoder boolPort).Tests pPort boolPort passiveAdv C Z :=
  ⟨hZ, Computational.ReplyCap.of_global Z C
    (passiveAdv_isReplyBounded.liftRight (iL := WordInterface.net pPort))⟩

-- Nonempty-reply environment: asks honest party `0` for `.params` and accepts only
-- `some (.inl td47)`.
private noncomputable def accept47 (r : Option (twoSchnorrGroups.Desc ⊕ List Bool)) : Bool :=
  pPort.reply r == pPort.reply (some (.inl td47))

private theorem accept47_eq_true_iff (r : Option (twoSchnorrGroups.Desc ⊕ List Bool)) :
    accept47 r = true ↔ r = some (.inl td47) := by
  unfold accept47
  rw [beq_iff_eq]
  exact pPort.reply.injective.eq_iff

private theorem accept47_td23 : accept47 (some (.inl td23)) = false := by
  cases h : accept47 (some (.inl td23)) with
  | false => rfl
  | true =>
    have hEq := (accept47_eq_true_iff _).mp h
    exact (d23_ne_d47 (congrArg Subtype.val (Sum.inl.inj (Option.some.inj hEq)))).elim

private theorem accept47_td47 : accept47 (some (.inl td47)) = true :=
  (accept47_eq_true_iff _).mpr rfl

private noncomputable def params47Env {AdvQ AdvR : Type} :
    Environment 2 KeGroupInput (twoSchnorrGroups.Desc ⊕ List Bool) AdvQ AdvR :=
  fun _ _ => accept47 <$> queryParty (0 : Fin 2) .params

private theorem isPPT_params47Env {AdvQ AdvR : Type} (adv : WordPort AdvQ AdvR) :
    (params47Env (AdvQ := AdvQ) (AdvR := AdvR)).IsPPT pPort adv := by
  have hrb : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hacc : ComputableInPolyTime accept47 pPort.reply encBool :=
    (ComputableInPolyTime.beq ComputableInPolyTime.id'
      (.const (pPort.reply (some (.inl td47))))).comp
      (ComputableInPolyTime.of_eq (encIn := pPort.reply) (encOut := encBits)
        (f := pPort.reply) fun _ => rfl)
  have hq : IsOraclePPTOn (Operation := Unit ⊕ Unit) encEnvParam pPort.reply fun e =>
      pPort.replyDecoder.decode <$>
        (List.take e.replyBound <$>
          ProbOracleComp.query (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool)
            (.inl (), pPort.query (0, .params))) :=
    (IsOraclePPTOn.query_take (Sum.inl () : Unit ⊕ Unit)
      (.const (pPort.query (0, .params))) hrb).map
      pPort.replyDecoder.computableInPolyTime
  refine (hq.map hacc).congr fun e _ o t => ?_
  simp only [params47Env, queryParty, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.exec,
    WordInterface.sum, WordInterface.net]
  rfl

private theorem eval_exec_dhReal_params47 {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KeGroupInput (twoSchnorrGroups.Desc ⊕ List Bool) DhNetQ
      (DhNetR twoSchnorrGroups) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (sA : (A κ ∅).State) (hinit : (A κ ∅).init = pure sA) :
    (exec (dhReal twoSchnorrGroups sampleTwoGen) A ∅ params47Env κ z).eval =
      PMF.pure (if κ % 2 == 0 then false else true) := by
  rw [exec_eq_exec_dummy, exec_dummyAdversary]
  have habs : absorbAdversary ∅ A params47Env κ z = params47Env κ z := by
    change (ProbOracleComp.sample (A κ ∅).init >>= fun s =>
      Prod.fst <$> (liftAdversary (A κ ∅)).runFrom
        (accept47 <$> queryParty (0 : Fin 2) KeGroupInput.params) s) =
        accept47 <$> queryParty (0 : Fin 2) KeGroupInput.params
    rw [hinit, ProbOracleComp.sample_pure, pure_bind]
    erw [Machine.runFrom_map, Machine.runFrom_query]
    change Prod.fst <$> (Prod.map accept47 id <$>
      ((fun r => (r, sA)) <$> queryParty (0 : Fin 2) KeGroupInput.params)) = _
    simp only [Functor.map_map, Prod.map_apply]
  rw [habs]
  change (Machine.closeProgram
    (ProbOracleComp.sample (dhRealMachine twoSchnorrGroups sampleTwoGen κ ∅).init >>= fun s =>
      Prod.fst <$> (dhRealMachine twoSchnorrGroups sampleTwoGen κ ∅).runFrom
        (accept47 <$> queryParty (0 : Fin 2) KeGroupInput.params) s)).eval = _
  have hstep (s : (dhRealMachine twoSchnorrGroups sampleTwoGen κ ∅).State) :
      Prod.fst <$> (dhRealMachine twoSchnorrGroups sampleTwoGen κ ∅).runFrom
        (accept47 <$> queryParty (0 : Fin 2) KeGroupInput.params) s =
        pure (accept47 (some (.inl s.1.desc))) := by
    rw [Machine.runFrom_map, Machine.runFrom_query]
    erw [dhRealMachine_handle_params _ _ _ _ (Finset.notMem_empty 0) s.1 s.2]
    rfl
  simp_rw [hstep, Machine.closeProgram_bind, Machine.closeProgram_sample,
    Machine.closeProgram_pure]
  have hfin :
      ((dhRealMachine twoSchnorrGroups sampleTwoGen κ ∅).init >>= fun s =>
        pure (accept47 (some (.inl s.1.desc)))) =
        (do
          let d ← sampleTwoGen κ
          let _ ← twoSchnorrGroups.sampleExp κ d
          let _ ← twoSchnorrGroups.sampleExp κ d
          pure (accept47 (some (.inl d)))) := by
    simp only [dhRealMachine, corruptRouter, dhReal, compose, hybridWrap, dhProtocol, fauthDuplex,
      IdealFunctionality.toProtocol, Machine.comp, bind_assoc, pure_bind]
  rw [hfin]
  simp only [sampleTwoGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_const]
  cases κ % 2 == 0
  · simp [accept47_td47]
  · simp [accept47_td23]

-- Concrete nonempty-reply tester admission, `isPPT_dhSampledDistinguisher` (both `dummyAdversary`
-- and `passiveAdv`), and execution outputs without DDH: `false` at `κ = 0`, `true` at `κ = 1`.
example :
    (dhSource twoSchnorrGroups twoDescDecoder rPort).Tests pPort rPort
        (dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups)) ∅ params47Env ∧
      (dhSampledDistinguisher twoSchnorrGroups
        (dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups)) params47Env constAux).IsPPT ∧
      (dhSource twoSchnorrGroups twoDescDecoder boolPort).Tests pPort boolPort
        passiveAdv ∅ params47Env ∧
      (dhSampledDistinguisher twoSchnorrGroups passiveAdv params47Env constAux).IsPPT ∧
      (exec (dhReal twoSchnorrGroups sampleTwoGen)
        (dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups)) ∅ params47Env 0 []).eval =
        PMF.pure false ∧
      (exec (dhReal twoSchnorrGroups sampleTwoGen)
        (dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups)) ∅ params47Env 1 []).eval =
        PMF.pure true ∧
      (exec (dhReal twoSchnorrGroups sampleTwoGen) passiveAdv ∅ params47Env 0 []).eval =
        PMF.pure false ∧
      (exec (dhReal twoSchnorrGroups sampleTwoGen) passiveAdv ∅ params47Env 1 []).eval =
        PMF.pure true := by
  have hdElig := dhSource_eligible_dummy twoSchnorrGroups twoDescDecoder
  have hdTest := dhSource_tests_dummy twoSchnorrGroups twoDescDecoder ∅ (isPPT_params47Env rPort)
  have hpTest := dhSource_tests_passiveAdv ∅ (isPPT_params47Env boolPort)
  refine ⟨hdTest,
    isPPT_dhSampledDistinguisher twoSchnorrGroups twoDescDecoder
      hdElig.1 hdTest.1 hdTest.2 isPPTOn_constAux,
    hpTest,
    isPPT_dhSampledDistinguisher twoSchnorrGroups twoDescDecoder
      ⟨passiveAdv_admissible.steady.choose⟩ hpTest.1 hpTest.2 isPPTOn_constAux,
    ?_, ?_, ?_, ?_⟩
  · simpa using eval_exec_dhReal_params47
      (dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups)) 0 [] PUnit.unit rfl
  · simpa using eval_exec_dhReal_params47
      (dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups)) 1 [] PUnit.unit rfl
  · simpa using eval_exec_dhReal_params47 passiveAdv 0 [] PUnit.unit rfl
  · simpa using eval_exec_dhReal_params47 passiveAdv 1 [] PUnit.unit rfl

-- Verify `isPPT_compSim_dhSim` and eligibility for the non-dummy adversary (`boolPort`).
example : (compSim (dhSim twoSchnorrGroups) passiveAdv).IsPPT iPort boolPort :=
  isPPT_compSim_dhSim twoSchnorrGroups twoDescDecoder passiveAdv_admissible

example : (dhSource twoSchnorrGroups twoDescDecoder boolPort).Eligible boolPort passiveAdv :=
  ⟨⟨passiveAdv_admissible.steady.choose⟩, passiveAdv_admissible⟩

-- Parametric instantiation over full `schnorrDecodableGroups` for any `descDecoder` and `gen`.
example (descDecoder : Decoder schnorrDecodableGroups.encDesc)
    (gen : ℕ → ProbComp schnorrDecodableGroups.Desc)
    (hddh : schnorrDecodableGroups.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)) :
    Computational.EmulatesOn
      (keGroupPartyPort schnorrDecodableGroups descDecoder)
      (dhRealNetPort schnorrDecodableGroups descDecoder)
      (dhSource schnorrDecodableGroups descDecoder
        (dhRealNetPort schnorrDecodableGroups descDecoder))
      (dhTarget schnorrDecodableGroups descDecoder DhRealQ (DhRealR schnorrDecodableGroups))
      (dhReal schnorrDecodableGroups gen) (fkeGroup schnorrDecodableGroups gen).toProtocol :=
  dh_emulatesOn_admissible_of_ddh schnorrDecodableGroups descDecoder gen
    (dhRealNetPort schnorrDecodableGroups descDecoder) hddh

-- Parametric ordinary-`module` instantiation of `dh_emulatesOn_admissible_of_ddh` and
-- `dhDummyWitness_of_ddh` over an arbitrary `DecodablePrimeOrderGroupFamily` `F`.
example (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)) :
    Computational.EmulatesOn (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder)
        (dhSource F descDecoder (dhRealNetPort F descDecoder))
        (dhTarget F descDecoder DhRealQ (DhRealR F))
        (dhReal F gen) (fkeGroup F gen).toProtocol ∧
      Computational.Witness (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder)
        (dhSource F descDecoder (dhRealNetPort F descDecoder))
        (dhTarget F descDecoder DhRealQ (DhRealR F))
        (dhReal F gen) (fkeGroup F gen).toProtocol
        (dummyAdversary 2 DhRealQ (DhRealR F)) (dhSim F) :=
  ⟨dh_emulatesOn_admissible_of_ddh F descDecoder gen (dhRealNetPort F descDecoder) hddh,
    dhDummyWitness_of_ddh F descDecoder gen hddh⟩

end CslibFrontierTests.Crypto.UCDHKeyExchangePPT

end

/-!
## Tests for tight multi-session UC Diffie–Hellman key exchange

Concrete multi-session non-interference, port wire-layout checks, non-dummy and dummy adversary
admissibility and tester discharges, and concrete execution of a nonempty-reply multi-session
environment on `twoSchnorrGroups` (`SID := Bool`).

Note: `twoSchnorrGroups` is a finite constant family used only for concrete PPT, wire-layout,
execution, and admissibility checks without `DDH` (any finite/constant setup fails DDH).
-/
namespace CslibFrontierTests.Crypto.UCMultiDHKeyExchange

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal
open CslibFrontierTests.Crypto.UCDHKeyExchange
  (d23_ne_d47 td23 td47 twoDescDecoder twoSchnorrGroups)

/-! ### Multi-session non-interference and port roundtrips -/

private noncomputable abbrev pPort :=
  keGroupMultiPartyPort twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool

private noncomputable abbrev rPort :=
  dhMultiRealNetPort twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool

private noncomputable abbrev bPort :=
  keMultiBackdoorPort twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool

-- Multi-session non-interference: updating distinct `Bool` sessions keeps each session's
-- `KeState` and `DhSessionState` isolated via `assocGet_assocSet`.
example (s0 s1 : DhSessionState) (h01 : s0 ≠ s1) (k0 k1 : KeState) (hk01 : k0 ≠ k1) :
    let m := assocSet (assocSet ([] : List (Bool × DhSessionState)) false s0) true s1
    let mk := assocSet (assocSet ([] : List (Bool × KeState)) false k0) true k1
    assocGet m false = some s0 ∧ assocGet m true = some s1 ∧ assocGet m false ≠ assocGet m true ∧
      assocGet mk false = some k0 ∧ assocGet mk true = some k1 ∧
      assocGet mk false ≠ assocGet mk true := by
  intro m mk
  have hfalse : assocGet m false = some s0 := by
    dsimp only [m]
    rw [assocGet_assocSet_ne _ (by decide : false ≠ true), assocGet_assocSet_self]
  have htrue : assocGet m true = some s1 := assocGet_assocSet_self ..
  have hkfalse : assocGet mk false = some k0 := by
    dsimp only [mk]
    rw [assocGet_assocSet_ne _ (by decide : false ≠ true), assocGet_assocSet_self]
  have hktrue : assocGet mk true = some k1 := assocGet_assocSet_self ..
  exact ⟨hfalse, htrue, fun h => h01 (Option.some.inj (hfalse.symm.trans (h.trans htrue))),
    hkfalse, hktrue, fun h => hk01 (Option.some.inj (hkfalse.symm.trans (h.trans hktrue)))⟩

-- Concrete multi-session wire-layout and explicit bitstring decoder checks over `SID := Bool`.
example :
    pPort.query (0, ⟨false, .params⟩) = [false, true, false, false, false] ∧
      pPort.query (1, ⟨true, .key⟩) = [true, true, false, true, true, false, true] ∧
      bPort.query (.inl ()) = [false] ∧
      bPort.query (.inr ⟨true, .status⟩) = [true, true, true, false, false] ∧
      rPort.query (.inr (.inl ())) = [true, false] ∧
      pPort.queryDecoder.decode [false, true, false, false, false] = (0, ⟨false, .params⟩) ∧
      pPort.queryDecoder.decode [true, true, false, true, true, false, true] = (1, ⟨true, .key⟩) ∧
      bPort.queryDecoder.decode [false] = .inl () ∧
      bPort.queryDecoder.decode [true, true, true, false, false] = .inr ⟨true, .status⟩ ∧
      rPort.queryDecoder.decode [true, false] = .inr (.inl ()) := by
  have hp0 : pPort.query (0, ⟨false, .params⟩) = [false, true, false, false, false] := by
    simp only [pPort, keGroupMultiPartyPort, WordPort.party, keGroupMultiInputPort_query,
      keGroupInputPort]
    decide
  have hp1 : pPort.query (1, ⟨true, .key⟩) = [true, true, false, true, true, false, true] := by
    simp only [pPort, keGroupMultiPartyPort, WordPort.party, keGroupMultiInputPort_query,
      keGroupInputPort]
    decide
  have hb0 : bPort.query (.inl ()) = [false] := by
    simp only [bPort, keMultiBackdoorPort_query]
    decide
  have hb1 : bPort.query (.inr ⟨true, .status⟩) = [true, true, true, false, false] := by
    simp only [bPort, keMultiBackdoorPort_query]
    decide
  have hr0 : rPort.query (.inr (.inl ())) = [true, false] := by
    simp only [rPort, dhMultiRealNetPort, WordPort.sum, encSum_inr, dhMultiRawNetPort_query]
    decide
  refine ⟨hp0, hp1, hb0, hb1, hr0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hp0]
    exact pPort.queryDecoder.decode_enc _
  · rw [← hp1]
    exact pPort.queryDecoder.decode_enc _
  · rw [← hb0]
    exact bPort.queryDecoder.decode_enc _
  · rw [← hb1]
    exact bPort.queryDecoder.decode_enc _
  · rw [← hr0]
    exact rPort.queryDecoder.decode_enc _

/-! ### Sampler and concrete execution checks -/

private noncomputable def sampleTwoGen : ℕ → ProbComp twoSchnorrGroups.Desc :=
  fun κ => pure (if κ == 0 then td23 else td47)

private theorem isPPTOn_sampleTwoGen :
    IsPPTOn encUnary twoSchnorrGroups.encDesc sampleTwoGen := by
  have hcond : ComputableInPolyTime (fun κ : ℕ => κ == 0) encUnary encBool :=
    ComputableInPolyTime.unary_beq ComputableInPolyTime.id' (.const 0)
  exact (hcond.ite' (.const td23) (.const td47)).isPPTOn

-- Concrete non-dummy passive adversary (`Bool` control port, ignores queries and returns `true`).
private noncomputable def passiveAdv :
    ExecAdversary 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
      (DhMultiNetQ Bool) (DhNetR twoSchnorrGroups) Bool Bool :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle _ s := pure (true, s) }

private def boolPort : WordPort Bool Bool := ⟨encBool, Decoder.bool, encBool, Decoder.bool⟩

private theorem passiveAdv_admissible :
    DhMultiAdversaryAdmissible twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool
      boolPort passiveAdv where
  steady :=
    ⟨{ codec := fun _ _ => punitWordCodec
       init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn
       handle := (ComputableInPolyTime.const (encIn := encHandlerCall (encPPTParam 2)
         (encFinite Unit) encBits) (encOut := encProd encBits encBits) (encBool true, []))
         |>.isPPTOn.isOraclePPTOn
       normalize := ComputableInPolyTime.const (encIn := encProd (encPPTParam 2) encBits)
         (encOut := encBits) []
       growth := fun _ _ => 0
       growth_poly := PolyBounded.const 0
       preserve := fun _ _ _ _ hr => by
         unfold wordHandle at hr
         obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
         exact Nat.le_refl 0 }, fun _ _ _ => le_rfl⟩
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

private theorem passiveAdv_isReplyBounded :
    Machine.IsReplyBounded passiveAdv (WordInterface.net rPort) (WordInterface.net boolPort) :=
  ⟨fun _ => 1, PolyBounded.const 1, fun _ _ _ _ hx => by
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    exact le_rfl⟩

private theorem dhMultiSource_tests_passiveAdv (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
      Bool Bool}
    (hZ : Z.IsPPT pPort boolPort) :
    (dhMultiSource twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool
      boolPort).Tests pPort boolPort passiveAdv C Z :=
  ⟨hZ, Computational.ReplyCap.of_global Z C
    (passiveAdv_isReplyBounded.liftRight (iL := WordInterface.net pPort))⟩

-- Nonempty-reply multi-session environment: asks honest party `0` on session `true` for `.params`
-- and accepts only `some (.inl td47)`.
private noncomputable def accept47 (r : Option (twoSchnorrGroups.Desc ⊕ List Bool)) : Bool :=
  pPort.reply r == pPort.reply (some (.inl td47))

private theorem accept47_eq_true_iff (r : Option (twoSchnorrGroups.Desc ⊕ List Bool)) :
    accept47 r = true ↔ r = some (.inl td47) := by
  unfold accept47
  rw [beq_iff_eq]
  exact pPort.reply.injective.eq_iff

private theorem accept47_td23 : accept47 (some (.inl td23)) = false := by
  cases h : accept47 (some (.inl td23)) with
  | false => rfl
  | true =>
    have hEq := (accept47_eq_true_iff _).mp h
    exact (d23_ne_d47 (congrArg Subtype.val (Sum.inl.inj (Option.some.inj hEq)))).elim

private theorem accept47_td47 : accept47 (some (.inl td47)) = true :=
  (accept47_eq_true_iff _).mpr rfl

private noncomputable def params47Env {AdvQ AdvR : Type} :
    Environment 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
      AdvQ AdvR :=
  fun _ _ => accept47 <$> queryParty (0 : Fin 2) ⟨true, .params⟩

private theorem isPPT_params47Env {AdvQ AdvR : Type} (adv : WordPort AdvQ AdvR) :
    (params47Env (AdvQ := AdvQ) (AdvR := AdvR)).IsPPT pPort adv := by
  have hrb : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hacc : ComputableInPolyTime accept47 pPort.reply encBool :=
    (ComputableInPolyTime.beq ComputableInPolyTime.id'
      (.const (pPort.reply (some (.inl td47))))).comp
      (ComputableInPolyTime.of_eq (encIn := pPort.reply) (encOut := encBits)
        (f := pPort.reply) fun _ => rfl)
  have hq : IsOraclePPTOn (Operation := Unit ⊕ Unit) encEnvParam pPort.reply fun e =>
      pPort.replyDecoder.decode <$>
        (List.take e.replyBound <$>
          ProbOracleComp.query (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool)
            (.inl (), pPort.query (0, ⟨true, .params⟩))) :=
    (IsOraclePPTOn.query_take (Sum.inl () : Unit ⊕ Unit)
      (.const (pPort.query (0, ⟨true, .params⟩))) hrb).map
      pPort.replyDecoder.computableInPolyTime
  refine (hq.map hacc).congr fun e _ o t => ?_
  simp only [params47Env, queryParty, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.exec,
    WordInterface.sum, WordInterface.net]
  rfl

private theorem eval_exec_dhMultiReal_params47 {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
      (DhMultiNetQ Bool) (DhNetR twoSchnorrGroups) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (sA : (A κ ∅).State) (hinit : (A κ ∅).init = pure sA) :
    (exec (dhMultiReal twoSchnorrGroups sampleTwoGen Bool) A ∅ params47Env κ z).eval =
      PMF.pure (if κ == 0 then false else true) := by
  rw [exec_eq_exec_dummy, exec_dummyAdversary]
  have habs : absorbAdversary ∅ A params47Env κ z = params47Env κ z := by
    change (ProbOracleComp.sample (A κ ∅).init >>= fun s =>
      Prod.fst <$> (liftAdversary (A κ ∅)).runFrom
        (accept47 <$> queryParty (0 : Fin 2)
          ({ ssid := true, input := .params } : SubSessionInput Bool KeGroupInput)) s) =
        accept47 <$> queryParty (0 : Fin 2)
          ({ ssid := true, input := .params } : SubSessionInput Bool KeGroupInput)
    rw [hinit, ProbOracleComp.sample_pure, pure_bind]
    erw [Machine.runFrom_map, Machine.runFrom_query]
    change Prod.fst <$> (Prod.map accept47 id <$>
      ((fun r => (r, sA)) <$> queryParty (0 : Fin 2)
        ({ ssid := true, input := .params } : SubSessionInput Bool KeGroupInput))) = _
    simp only [Functor.map_map, Prod.map_apply]
  rw [habs]
  change (Machine.closeProgram
    (ProbOracleComp.sample (dhMultiRealMachine twoSchnorrGroups sampleTwoGen Bool κ ∅).init >>=
      fun s => Prod.fst <$>
        (dhMultiRealMachine twoSchnorrGroups sampleTwoGen Bool κ ∅).runFrom
          (accept47 <$> queryParty (0 : Fin 2) ⟨true, .params⟩) s)).eval = _
  have hstep (s : (dhMultiRealMachine twoSchnorrGroups sampleTwoGen Bool κ ∅).State) :
      Prod.fst <$> (dhMultiRealMachine twoSchnorrGroups sampleTwoGen Bool κ ∅).runFrom
        (accept47 <$> queryParty (0 : Fin 2) ⟨true, .params⟩) s =
        pure (accept47 (some (.inl s.1.desc))) := by
    rw [Machine.runFrom_map, Machine.runFrom_query]
    erw [dhMultiRealMachine_handle_inl_params twoSchnorrGroups sampleTwoGen κ ∅
      (Finset.notMem_empty 0) true s]
    rfl
  simp_rw [hstep, Machine.closeProgram_bind, Machine.closeProgram_sample,
    Machine.closeProgram_pure]
  have hfin :
      ((dhMultiRealMachine twoSchnorrGroups sampleTwoGen Bool κ ∅).init >>= fun s =>
        pure (accept47 (some (.inl s.1.desc)))) =
        (sampleTwoGen κ >>= fun d => pure (accept47 (some (.inl d)))) := by
    simp only [dhMultiRealMachine, corruptRouter, dhMultiReal, compose, hybridWrap, dhMultiProtocol,
      IdealFunctionality.multiSessionProtocol, Machine.comp, bind_assoc, pure_bind]
  rw [hfin]
  simp only [sampleTwoGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  cases κ == 0
  · simp [accept47_td47]
  · simp [accept47_td23]

-- Concrete multi-session tester admissions and execution outputs without DDH (`false` at `κ = 0`,
-- `true` at `κ = 1`), alongside `sampleTwoGen` PPT and `passiveAdv` admissibility/eligibility.
example :
    IsPPTOn encUnary twoSchnorrGroups.encDesc sampleTwoGen ∧
      (dhMultiSource twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool rPort).Tests
        pPort rPort (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups))
        ∅ params47Env ∧
      (dhMultiSource twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool boolPort).Tests
        pPort boolPort passiveAdv ∅ params47Env ∧
      (dhMultiSource twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool boolPort).Eligible
        boolPort passiveAdv ∧
      (exec (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
        (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups))
        ∅ params47Env 0 []).eval = PMF.pure false ∧
      (exec (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
        (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups))
        ∅ params47Env 1 []).eval = PMF.pure true ∧
      (exec (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
        passiveAdv ∅ params47Env 0 []).eval = PMF.pure false ∧
      (exec (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
        passiveAdv ∅ params47Env 1 []).eval = PMF.pure true := by
  refine ⟨isPPTOn_sampleTwoGen,
    dhMultiSource_tests_dummy twoSchnorrGroups twoDescDecoder Decoder.bool ∅
      (isPPT_params47Env rPort),
    dhMultiSource_tests_passiveAdv ∅ (isPPT_params47Env boolPort),
    ⟨⟨passiveAdv_admissible.steady.choose⟩, passiveAdv_admissible⟩,
    ?_, ?_, ?_, ?_⟩
  · simpa using eval_exec_dhMultiReal_params47
      (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups)) 0 [] PUnit.unit rfl
  · simpa using eval_exec_dhMultiReal_params47
      (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups)) 1 [] PUnit.unit rfl
  · simpa using eval_exec_dhMultiReal_params47 passiveAdv 0 [] PUnit.unit rfl
  · simpa using eval_exec_dhMultiReal_params47 passiveAdv 1 [] PUnit.unit rfl

/-! ### Concrete `RuntimeBudget` security, extraction, and impossibility checks -/

private noncomputable def twoGroupStepCheck (a : ℕ) (d : twoSchnorrGroups.Desc)
    (u v w : List Bool) : Bool :=
  if u == twoSchnorrGroups.smul
      (d, a, twoSchnorrGroups.encode d (twoSchnorrGroups.generator d)) then
    if twoSchnorrGroups.isElem (d, v) then w == twoSchnorrGroups.smul (d, a, v) else false
  else false

private noncomputable def twoGroupDDHCheckAux :
    ℕ → twoSchnorrGroups.Desc → List Bool → List Bool → List Bool → Bool
  | 0, _, _, _, _ => false
  | a + 1, d, u, v, w =>
    if twoGroupDDHCheckAux a d u v w then true else twoGroupStepCheck a d u v w

private noncomputable def twoGroupDDHCheck (d : twoSchnorrGroups.Desc)
    (u v w : List Bool) : Bool :=
  twoGroupDDHCheckAux 23 d u v w

private theorem twoGroupStepCheck_eq_true_iff (a : ℕ) (d : twoSchnorrGroups.Desc)
    (u v w : List Bool) :
    twoGroupStepCheck a d u v w = true ↔
      u = twoSchnorrGroups.smul
          (d, a, twoSchnorrGroups.encode d (twoSchnorrGroups.generator d)) ∧
        twoSchnorrGroups.isElem (d, v) = true ∧ w = twoSchnorrGroups.smul (d, a, v) := by
  unfold twoGroupStepCheck
  split_ifs with hu hv <;> simp_all [beq_iff_eq]

private theorem twoGroupDDHCheckAux_eq_true_iff (n : ℕ) (d : twoSchnorrGroups.Desc)
    (u v w : List Bool) :
    twoGroupDDHCheckAux n d u v w = true ↔
      ∃ a < n, twoGroupStepCheck a d u v w = true := by
  induction n with
  | zero => simp [twoGroupDDHCheckAux]
  | succ k ih =>
    unfold twoGroupDDHCheckAux
    by_cases hk : twoGroupDDHCheckAux k d u v w = true
    · obtain ⟨a, ha, hstep⟩ := ih.mp hk
      simp only [hk, ↓reduceIte, true_iff]
      exact ⟨a, Nat.lt_succ_of_lt ha, hstep⟩
    · simp only [hk]
      constructor
      · intro hstep; exact ⟨k, Nat.lt_succ_self k, hstep⟩
      · rintro ⟨a, ha, hstep⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
        · exact absurd (ih.mpr ⟨a, hlt, hstep⟩) hk
        · exact hstep

private theorem twoSchnorrGroups_order_le (d : twoSchnorrGroups.Desc) :
    twoSchnorrGroups.order d ≤ 23 := by
  rcases d with ⟨raw, rfl | rfl⟩ <;>
    simp [twoSchnorrGroups, schnorrDecodableGroups, schnorrGroups,
      CslibFrontierTests.Crypto.UCDHKeyExchange.d23,
      CslibFrontierTests.Crypto.UCDHKeyExchange.d47]

private theorem twoGroupDDHCheck_real (κ : ℕ) :
    ∀ d ∈ (sampleTwoGen κ).eval.support, ∀ a b : ZMod (twoSchnorrGroups.order d),
      twoGroupDDHCheck d (twoSchnorrGroups.encode d (a • twoSchnorrGroups.generator d))
        (twoSchnorrGroups.encode d (b • twoSchnorrGroups.generator d))
        (twoSchnorrGroups.encode d ((a * b) • twoSchnorrGroups.generator d)) = true := by
  intro d _ a b
  unfold twoGroupDDHCheck
  rw [twoGroupDDHCheckAux_eq_true_iff]
  refine ⟨a.val, lt_of_lt_of_le (ZMod.val_lt a) (twoSchnorrGroups_order_le d), ?_⟩
  rw [twoGroupStepCheck_eq_true_iff]
  refine ⟨?_, twoSchnorrGroups.isElem_encode d _, ?_⟩
  · rw [twoSchnorrGroups.smul_encode, ZMod.natCast_zmod_val a]
  · rw [twoSchnorrGroups.smul_encode, ZMod.natCast_zmod_val a, smul_smul]

private theorem twoGroupDDHCheck_uniq (d : twoSchnorrGroups.Desc) (u v w₁ w₂ : List Bool)
    (h₁ : twoGroupDDHCheck d u v w₁ = true) (h₂ : twoGroupDDHCheck d u v w₂ = true) :
    w₁ = w₂ := by
  unfold twoGroupDDHCheck at h₁ h₂
  rw [twoGroupDDHCheckAux_eq_true_iff] at h₁ h₂
  obtain ⟨a₁, _, h₁'⟩ := h₁
  obtain ⟨a₂, _, h₂'⟩ := h₂
  rw [twoGroupStepCheck_eq_true_iff] at h₁' h₂'
  rcases h₁' with ⟨hu₁, hv, hw₁⟩
  rcases h₂' with ⟨hu₂, _, hw₂⟩
  have heq_u :
      twoSchnorrGroups.smul (d, a₁, twoSchnorrGroups.encode d (twoSchnorrGroups.generator d)) =
      twoSchnorrGroups.smul (d, a₂, twoSchnorrGroups.encode d (twoSchnorrGroups.generator d)) :=
    hu₁.symm.trans hu₂
  rw [twoSchnorrGroups.smul_encode, twoSchnorrGroups.smul_encode] at heq_u
  have ha : (a₁ : ZMod (twoSchnorrGroups.order d)) = (a₂ : ZMod (twoSchnorrGroups.order d)) :=
    twoSchnorrGroups.smul_generator_injective d (twoSchnorrGroups.encode_injective d heq_u)
  obtain ⟨y, _, rfl⟩ := twoSchnorrGroups.exists_decode_eq_some_of_isElem hv
  rw [hw₁, hw₂, twoSchnorrGroups.smul_encode, twoSchnorrGroups.smul_encode, ha]

private theorem computableInPolyTime_twoGroupDDHCheck :
    ComputableInPolyTime (fun x : twoSchnorrGroups.Desc × List Bool × List Bool × List Bool =>
      twoGroupDDHCheck x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encProd twoSchnorrGroups.encDesc (encProd encBits (encProd encBits encBits))) encBool := by
  let enc := encProd twoSchnorrGroups.encDesc (encProd encBits (encProd encBits encBits))
  let x := ComputableInPolyTime.id' (encIn := enc)
  have hd : ComputableInPolyTime
      (fun p : twoSchnorrGroups.Desc × List Bool × List Bool × List Bool => p.1)
      enc twoSchnorrGroups.encDesc := x.fst'
  have hu : ComputableInPolyTime
      (fun p : twoSchnorrGroups.Desc × List Bool × List Bool × List Bool => p.2.1)
      enc encBits := x.snd'.fst'
  have hv : ComputableInPolyTime
      (fun p : twoSchnorrGroups.Desc × List Bool × List Bool × List Bool => p.2.2.1)
      enc encBits := x.snd'.snd'.fst'
  have hw : ComputableInPolyTime
      (fun p : twoSchnorrGroups.Desc × List Bool × List Bool × List Bool => p.2.2.2)
      enc encBits := x.snd'.snd'.snd'
  have hg := twoSchnorrGroups.computableInPolyTime_encode_generator hd
  have hvis := twoSchnorrGroups.computableInPolyTime_isElem_app hd hv
  have hstep : ∀ a : ℕ, ComputableInPolyTime
      (fun p : twoSchnorrGroups.Desc × List Bool × List Bool × List Bool =>
        twoGroupStepCheck a p.1 p.2.1 p.2.2.1 p.2.2.2) enc encBool := fun a => by
    have hsm1 := twoSchnorrGroups.computableInPolyTime_smul_comp hd (.const a) hg
    have hsm2 := twoSchnorrGroups.computableInPolyTime_smul_comp hd (.const a) hv
    exact (ComputableInPolyTime.beq hu hsm1).ite'
      (hvis.ite' (ComputableInPolyTime.beq hw hsm2) (.const false)) (.const false)
  have haux : ∀ n : ℕ, ComputableInPolyTime
      (fun p : twoSchnorrGroups.Desc × List Bool × List Bool × List Bool =>
        twoGroupDDHCheckAux n p.1 p.2.1 p.2.2.1 p.2.2.2) enc encBool := fun n => by
    induction n with
    | zero => exact .const false
    | succ k ih => exact ih.ite' (.const true) (hstep k)
  exact haux 23

private theorem sampleTwoGen_invOrder_le (κ : ℕ) :
    (∑' d : twoSchnorrGroups.Desc,
      (sampleTwoGen κ).eval d * (twoSchnorrGroups.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      (11 : ℝ≥0)⁻¹ := by
  let d₀ : twoSchnorrGroups.Desc := if κ == 0 then td23 else td47
  have hev : (sampleTwoGen κ).eval = PMF.pure d₀ := by
    simp [sampleTwoGen, d₀, ProbComp.eval_pure]
  rw [hev]
  have hts : (∑' d : twoSchnorrGroups.Desc,
      PMF.pure d₀ d * (twoSchnorrGroups.order d : ℝ≥0∞)⁻¹) =
      (twoSchnorrGroups.order d₀ : ℝ≥0∞)⁻¹ := by
    simp [PMF.pure_apply]
  rw [hts]
  have h11 : 11 ≤ twoSchnorrGroups.order d₀ := by
    cases hκ : (κ == 0) <;>
      simp [d₀, hκ, twoSchnorrGroups, schnorrDecodableGroups, schnorrGroups, td23, td47,
        CslibFrontierTests.Crypto.UCDHKeyExchange.d23,
        CslibFrontierTests.Crypto.UCDHKeyExchange.d47]
  have hle : (twoSchnorrGroups.order d₀ : ℝ≥0∞)⁻¹ ≤ ((11 : ℝ≥0) : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_le_inv.mpr (by exact_mod_cast h11)
  have hnn : ((twoSchnorrGroups.order d₀ : ℝ≥0∞)⁻¹).toNNReal ≤
      (((11 : ℝ≥0) : ℝ≥0∞)⁻¹).toNNReal :=
    ENNReal.toNNReal_mono (by simp) hle
  simpa only [ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, ENNReal.toNNReal_coe] using hnn

private theorem finite_twoCarrier (d : twoSchnorrGroups.Desc) :
    Finite (twoSchnorrGroups.Carrier d) :=
  Nat.finite_of_card_ne_zero (by
    rw [twoSchnorrGroups.card_carrier]
    exact (twoSchnorrGroups.prime_order d).ne_zero)

private noncomputable def twoDescBits : ℕ :=
  max (twoSchnorrGroups.encDesc td23).length (twoSchnorrGroups.encDesc td47).length

private noncomputable def twoElemBits : ℕ :=
  let f23 := @Fintype.ofFinite (twoSchnorrGroups.Carrier td23) (finite_twoCarrier td23)
  let f47 := @Fintype.ofFinite (twoSchnorrGroups.Carrier td47) (finite_twoCarrier td47)
  max (f23.elems.sup fun x => (twoSchnorrGroups.encode td23 x).length)
    (f47.elems.sup fun x => (twoSchnorrGroups.encode td47 x).length)

private noncomputable abbrev twoDummyReplyCap : ℕ :=
  dhMultiDummyReplyCap twoDescBits twoElemBits

private theorem twoDesc_length_le (d : twoSchnorrGroups.Desc) :
    (twoSchnorrGroups.encDesc d).length ≤ twoDescBits := by
  rcases d with ⟨raw, rfl | rfl⟩
  · exact le_max_left _ _
  · exact le_max_right _ _

private theorem twoElem_length_le (d : twoSchnorrGroups.Desc)
    (x : twoSchnorrGroups.Carrier d) :
    (twoSchnorrGroups.encode d x).length ≤ twoElemBits := by
  let f23 := @Fintype.ofFinite (twoSchnorrGroups.Carrier td23) (finite_twoCarrier td23)
  let f47 := @Fintype.ofFinite (twoSchnorrGroups.Carrier td47) (finite_twoCarrier td47)
  rcases d with ⟨raw, rfl | rfl⟩
  · exact (Finset.le_sup (f := fun y => (twoSchnorrGroups.encode td23 y).length)
      (f23.complete x)).trans (le_max_left _ _)
  · exact (Finset.le_sup (f := fun y => (twoSchnorrGroups.encode td47 y).length)
      (f47.complete x)).trans (le_max_right _ _)

private theorem twoDummyReplyCap_ge : 29 ≤ twoDummyReplyCap := by
  have h47 : (twoSchnorrGroups.encDesc td47).length = 26 := by
    change (encProd encNat (encProd encNat encNat) (47, 23, 2)).length = 26
    rw [length_encProd, length_encProd]
    have h1 : (encNat 47).length = 6 := by decide
    have h2 : (encNat 23).length = 5 := by decide
    have h3 : (encNat 2).length = 2 := by decide
    dsimp only at h1 h2 h3 ⊢
    omega
  have hdesc : 26 ≤ twoDescBits := h47 ▸ le_max_right _ _
  dsimp only [twoDummyReplyCap, dhMultiDummyReplyCap]
  omega

private theorem eventually_half_add_invOrder_add_poly_lt_one {f : ℕ → ℕ}
    (hf : PolynomiallyBounded f) :
    ∃ κ₀, ∀ κ ≥ κ₀,
      (1 : ℝ≥0) / 2 + (f κ : ℝ≥0) / 2 ^ κ +
        (∑' d : twoSchnorrGroups.Desc,
          (sampleTwoGen κ).eval d * (twoSchnorrGroups.order d : ℝ≥0∞)⁻¹).toNNReal < 1 := by
  have hneg : Negligible (fun κ => (f κ : ℝ≥0) / 2 ^ κ) :=
    Negligible.polynomiallyBounded_div hf negligible_inv_two_pow
  have htend : Filter.Tendsto (fun κ => (f κ : ℝ≥0) / 2 ^ κ) Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul] using hneg 0
  obtain ⟨κ₀, hκ₀⟩ := Filter.eventually_atTop.mp
    (htend.eventually_lt_const (by norm_num : (0 : ℝ≥0) < 1 / 4))
  refine ⟨κ₀, fun κ hκ => ?_⟩
  have hlt : (f κ : ℝ≥0) / 2 ^ κ < 1 / 4 := hκ₀ κ hκ
  have hord := sampleTwoGen_invOrder_le κ
  rw [← NNReal.coe_lt_coe] at hlt ⊢
  rw [← NNReal.coe_le_coe] at hord
  push_cast at hlt hord ⊢
  linarith

private theorem isPPTOn_unaryDraw :
    IsPPTOn encUnary encBits (fun κ => pure (List.replicate κ true)) :=
  ((ComputableInPolyTime.id' (encIn := encUnary)).of_enc_eq fun κ => by
    simp only [encUnary_apply, encBits_apply]).isPPTOn

private noncomputable def overlongReply : DhMultiRealR twoSchnorrGroups :=
  .inl (some (.inr (List.replicate (twoDummyReplyCap + 1) true)))

private noncomputable def overlongAdv :
    ExecAdversary 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
      (DhMultiNetQ Bool) (DhNetR twoSchnorrGroups) (DhMultiRealQ Bool)
      (DhMultiRealR twoSchnorrGroups) :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle _ s := pure (overlongReply, s) }

private theorem overlongAdv_admissible :
    DhMultiAdversaryAdmissible twoSchnorrGroups twoDescDecoder Decoder.bool rPort overlongAdv where
  steady := ⟨{
    codec := fun _ _ =>
      { enc := encUnit, decode := Decoder.unit.decode, decode_enc := fun _ => rfl }
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn
    handle := (ComputableInPolyTime.const (encIn := encHandlerCall (encPPTParam 2)
      (encFinite Unit) encBits) (encOut := encProd encBits encBits)
      (rPort.reply overlongReply, [])).isPPTOn.isOraclePPTOn
    normalize := ComputableInPolyTime.const (encIn := encProd (encPPTParam 2) encBits)
      (encOut := encBits) []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hr => by
      unfold wordHandle at hr
      obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      exact Nat.le_refl 0 }, fun _ _ _ => le_rfl⟩
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

private theorem overlongAdv_isReplyBounded :
    Machine.IsReplyBounded overlongAdv (WordInterface.net rPort) (WordInterface.net rPort) :=
  ⟨fun _ => (rPort.reply overlongReply).length, PolyBounded.const _, fun _ _ _ _ hx => by
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    exact le_rfl⟩

private theorem not_dhMultiNetReplyBounded_overlongAdv (κ : ℕ) :
    ¬ DhMultiNetReplyBounded twoSchnorrGroups twoDescDecoder Decoder.bool rPort
      twoDescBits twoElemBits twoDummyReplyCap overlongAdv κ := by
  intro hb
  have hnone : (rPort.reply (.inl none)).length ≤ twoDummyReplyCap := by
    have hge := twoDummyReplyCap_ge
    have hlen : (rPort.reply (.inl none)).length ≤ 2 := by
      simp [rPort, dhMultiRealNetPort, WordPort.sum, keGroupMultiPartyPort_reply,
        keGroupPartyPort_reply]
    omega
  let netOracle : DhMultiRealQ Bool → StateT Unit PMF (DhMultiRealR twoSchnorrGroups) :=
    fun _ _ => PMF.pure (.inl none, ())
  have hnet : ∀ nq (s : Unit), True → ∀ y ∈ (netOracle nq s).support,
      (rPort.reply y.1).length ≤ twoDummyReplyCap ∧ True := by
    intro _ _ _ y hy
    simp only [netOracle, PMF.mem_support_pure_iff] at hy
    subst hy
    exact ⟨hnone, trivial⟩
  have hmem : ((overlongReply, PUnit.unit), ()) ∈
      (ProbOracleComp.runWith netOracle
        (((overlongAdv κ ∅).handle (.inr (.inl ()))).run PUnit.unit) ()).support := by
    change ((overlongReply, PUnit.unit), ()) ∈ (PMF.pure ((overlongReply, PUnit.unit), ())).support
    simp
  have hle := hb (.inr (.inl ())) PUnit.unit netOracle (fun _ => True) hnet () trivial
    overlongReply PUnit.unit () hmem
  have hbad : twoDummyReplyCap + 1 ≤ (rPort.reply overlongReply).length := by
    simp [overlongReply, rPort, dhMultiRealNetPort, WordPort.sum, keGroupMultiPartyPort_reply,
      keGroupPartyPort_reply]
  omega

private def replayAdv :
    ExecAdversary 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
      (DhMultiNetQ Bool) (DhNetR twoSchnorrGroups) Bool Bool :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle _ s := do
        let r ← ProbOracleComp.query (spec := netSpec (DhMultiRealQ Bool)
          (DhMultiRealR twoSchnorrGroups)) (.inr (.inr (.inr ⟨false, .leak 1⟩)))
        match r with
        | .inr (.inr (.inr (some m))) =>
          let _ ← ProbOracleComp.query (spec := netSpec (DhMultiRealQ Bool)
            (DhMultiRealR twoSchnorrGroups)) (.inr (.inr (.inl (0, ⟨true, .send m⟩))))
          pure (false, s)
        | _ => pure (false, s) }

private theorem not_dhMultiAdversaryAdmissible_replayAdv :
    ¬ DhMultiAdversaryAdmissible twoSchnorrGroups twoDescDecoder Decoder.bool boolPort
      replayAdv := by
  intro h
  obtain ⟨budget, _, hsend⟩ := h.sends
  have hc := hsend ⟨0, 0, {0}⟩ [] PUnit.unit
  let m : List Bool := List.replicate (budget ⟨0, 0, {0}⟩ [] + 1) true
  have hc2 := ((OracleComp.IsCostBounded.liftBind_iff.mp hc).2
    (.inr (.inr (.inr (some m)))))
  have hcost : (WordInterface.net rPort).requestCost
      (Sum.inr (.inr (.inr (.inl (0, ⟨true, .send m⟩))))) ≤ budget ⟨0, 0, {0}⟩ [] :=
    (OracleComp.IsCostBounded.liftBind_iff.mp hc2).1.trans (Nat.sub_le _ _)
  have hlen : m.length ≤
      (rPort.query (.inr (.inr (.inl (0, ⟨true, .send m⟩))))).length := by
    simp only [rPort, dhMultiRealNetPort, WordPort.sum, dhMultiRawNetPort_query,
      duplexMultiNetPort, duplexMultiPartyPort_query, WordPort.party, subSessionInputPort,
      encSubSessionInput_apply, encSubSessionInputFields, authInputPort, encSum_inr, encSum_inl,
      length_encProd, List.length_cons, length_encAuthInput_send]
    omega
  simp only [WordInterface.net, WordInterface.requestCost, Sum.elim_inr, m,
    List.length_replicate] at hcost hlen
  omega

private noncomputable def expReplyAdv :
    ExecAdversary 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
      (DhMultiNetQ Bool) (DhNetR twoSchnorrGroups) (DhMultiRealQ Bool)
      (DhMultiRealR twoSchnorrGroups) :=
  fun κ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle _ s := pure (.inl (some (.inr (List.replicate (2 ^ κ) true))), s) }

private theorem not_withinAdvControlTime_expReplyAdv {κ replyCap reqCap envSteps : ℕ}
    {b : StageControlBudget} (hlt : b.steps < 2 ^ κ) :
    ¬ Computational.WithinAdvControlTime rPort rPort κ replyCap reqCap envSteps b expReplyAdv := by
  rintro ⟨codec, TInit, initCap, growthCap, THandle, _, _, _, M, hInitCtrl, hInitLe, _, _, _,
    hHandleLe, hM⟩
  let st := (codec κ ∅).enc PUnit.unit
  have hst : st.length ≤ initCap + envSteps * growthCap := by
    have hmem : st ∈ (ProbComp.eval ((codec κ ∅).enc <$> (expReplyAdv κ ∅).init)).support := by
      simp [st, expReplyAdv, ProbComp.eval_pure]
    exact ((hInitCtrl.length_le ⟨κ, 0, ∅⟩ hmem).trans (hInitLe 0 (Nat.zero_le _) ∅).2).trans
      (Nat.le_add_right _ _)
  have hTle : THandle (⟨κ, 0, ∅⟩, ((), []), st) ≤ b.steps :=
    hHandleLe 0 (Nat.zero_le _) ∅ () [] st (Nat.zero_le _) hst
  let bad : DhMultiRealR twoSchnorrGroups := .inl (some (.inr (List.replicate (2 ^ κ) true)))
  let out : List Bool := encProd encBits encBits (rPort.reply bad, st)
  let nop : (WordInterface.net rPort).Channel × List Bool → StateT Unit PMF (List Bool) :=
    fun _ _ => PMF.pure ([], ())
  have hstep : wordHandle expReplyAdv (WordInterface.net rPort) (WordInterface.net rPort)
      codec ⟨κ, 0, ∅⟩ ((), []) st = pure (rPort.reply bad, st) := by
    change (fun result : DhMultiRealR twoSchnorrGroups × (expReplyAdv κ ∅).State =>
        (rPort.reply result.1, (codec κ ∅).enc result.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net rPort) 0
          (pure (bad, (codec κ ∅).decode st)) =
      pure (rPort.reply bad, st)
    rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate, OracleComp.substitute_pure,
      show (codec κ ∅).decode st = (PUnit.unit : (expReplyAdv κ ∅).State) from
        (codec κ ∅).decode_enc PUnit.unit, map_pure]
  have hmem : (out, ()) ∈ (ProbOracleComp.runWith nop
      (M.runOracle (THandle (⟨κ, 0, ∅⟩, ((), []), st))
        (encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net rPort).Channel) encBits
          (⟨κ, 0, ∅⟩, ((), []), st))) ()).support := by
    rw [← (hM ⟨κ, 0, ∅⟩ ((), []) st Unit nop ()).1, hstep, map_pure,
      ProbOracleComp.runWith_pure]
    simp [out]
  have hout := (M.length_output_runOracle_le nop _ _ _ () () hmem).trans hTle
  have hlen : 2 ^ κ ≤ out.length := by
    simp only [out, length_encProd, encBits_apply, bad, rPort, dhMultiRealNetPort, WordPort.sum,
      keGroupMultiPartyPort_reply, keGroupPartyPort_reply, encSum_inl, encSilentOption_some,
      encSum_inr, List.length_cons, List.length_replicate]
    omega
  omega

private theorem not_isPPT_expReplyAdv : ¬ expReplyAdv.IsPPT rPort rPort := by
  intro hPPT
  obtain ⟨budget, hpoly, _, hrun⟩ := Computational.exists_polyFullRuntimeSchedule hPPT
    (isPPT_params47Env rPort) isPPTOn_unaryDraw (fun _ => 0) (.const 0)
  have htend : Filter.Tendsto (fun κ => ((budget κ).adv.steps : ℝ≥0) / 2 ^ κ)
      Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul] using
      (Negligible.polynomiallyBounded_div hpoly.adv_poly.steps_poly negligible_inv_two_pow) 0
  obtain ⟨κ, hκ⟩ := (htend.eventually_lt_const (by norm_num : (0 : ℝ≥0) < 1)).exists
  have hlt : (budget κ).adv.steps < 2 ^ κ := by
    have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ κ := pow_pos (by norm_num) κ
    have hmul : ((budget κ).adv.steps : ℝ≥0) < (2 : ℝ≥0) ^ κ := by
      simpa only [one_mul] using (div_lt_iff₀ hpos).mp hκ
    exact_mod_cast hmul
  exact not_withinAdvControlTime_expReplyAdv hlt (hrun κ).2

-- Impossibility separations on `twoSchnorrGroups` (`ucWithinCalls` pinned at `qZ = 7` with positive
-- error `1 / 2`, `ConcreteWitness` under `FullRuntimeBudget` with connected `budget`, and
-- `ConcreteEmulates` under positive budget-dependent error).
example (S : ExecAdversary 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
    (KeMultiBackdoor Bool) (KeGroupStatus twoSchnorrGroups)
    (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups)) :
    29 ≤ twoDummyReplyCap ∧
      ¬ Game.IndistinguishableWithin
        (ucDummyGame (dhMultiReal twoSchnorrGroups sampleTwoGen Bool))
        (ucGame (fkeGroupMulti twoSchnorrGroups sampleTwoGen Bool).toProtocol S)
        ucWithinCalls (fun _ q => if q = 7 then (1 : ℝ≥0) / 2 else 1) ∧
      (∃ budget : ℕ → Computational.FullRuntimeBudget,
        Computational.FullRuntimeBudget.IsPolynomial budget ∧
        (∀ κ, twoDummyReplyCap ≤ (budget κ).replyCap) ∧
        (∀ (minCap₂ : ℕ → ℕ)
          (Φ : ℕ → Computational.FullRuntimeBudget → Computational.RuntimeBudget)
          (ε : ℕ → Computational.FullRuntimeBudget → ℝ≥0) (κ : ℕ),
          ε κ (budget κ) + (11 : ℝ≥0)⁻¹ < 1 →
          ¬ Computational.ConcreteWitness
            (dhMultiConcreteSource twoSchnorrGroups twoDescDecoder Decoder.bool rPort
              (fun _ => twoDescBits) (fun _ => twoElemBits) (fun _ => 0))
            (dhMultiConcreteTarget twoSchnorrGroups twoDescDecoder Decoder.bool rPort minCap₂)
            (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
            (fkeGroupMulti twoSchnorrGroups sampleTwoGen Bool).toProtocol
            (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups))
            S Φ ε)) ∧
      ¬ Computational.ConcreteEmulates
        (dhMultiConcreteSource twoSchnorrGroups twoDescDecoder Decoder.bool rPort
          (fun _ => twoDescBits) (fun _ => twoElemBits) (fun _ => 0))
        (dhMultiConcreteTarget twoSchnorrGroups twoDescDecoder Decoder.bool rPort (fun _ => 10))
        (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
        (fkeGroupMulti twoSchnorrGroups sampleTwoGen Bool).toProtocol
        (fun _ b => b.toRuntimeBudget)
        (fun κ b => (1 : ℝ≥0) / 2 + (b.env.steps : ℝ≥0) / 2 ^ κ) := by
  have hhalf : ∀ κ, (1 : ℝ≥0) / 2 + (∑' d : twoSchnorrGroups.Desc,
      (sampleTwoGen κ).eval d * (twoSchnorrGroups.order d : ℝ≥0∞)⁻¹).toNNReal < 1 := fun κ => by
    have hord := sampleTwoGen_invOrder_le κ
    rw [← NNReal.coe_lt_coe]
    rw [← NNReal.coe_le_coe] at hord
    push_cast at hord ⊢
    linarith
  refine ⟨twoDummyReplyCap_ge,
    not_dhMulti_indistinguishableWithin_ucWithinCalls twoSchnorrGroups sampleTwoGen Bool true
      S (κ := 1) (qZ := 7) (le_refl 7) (by simpa using hhalf 1), ?_, ?_⟩
  · obtain ⟨budget, hpoly, hcap, hnot⟩ := not_dhMulti_concreteWitness_of_check twoSchnorrGroups
      twoDescDecoder Decoder.bool sampleTwoGen true twoGroupDDHCheck
      computableInPolyTime_twoGroupDDHCheck (.const twoDescBits) (.const twoElemBits) (.const 0)
    refine ⟨budget, hpoly, fun κ => (le_max_right 0 _).trans (hcap κ),
      fun minCap₂ Φ ε κ hε => hnot (minCap₂ := minCap₂) S Φ ε κ (twoGroupDDHCheck_real κ)
        (fun d _ => twoGroupDDHCheck_uniq d)
        ((add_le_add_right (sampleTwoGen_invOrder_le κ) _).trans_lt hε)⟩
  · refine not_dhMulti_concreteEmulates_of_check twoSchnorrGroups twoDescDecoder Decoder.bool
      sampleTwoGen true twoGroupDDHCheck computableInPolyTime_twoGroupDDHCheck
      (minCap₂ := fun _ => 10) (.const twoDescBits) (.const twoElemBits) (.const 0)
      (fun _ b => b.toRuntimeBudget)
      (fun κ b => (1 : ℝ≥0) / 2 + (b.env.steps : ℝ≥0) / 2 ^ κ) fun budget hpoly _ => ?_
    obtain ⟨κ₀, hκ₀⟩ :=
      eventually_half_add_invOrder_add_poly_lt_one hpoly.runtime_poly.env_poly.steps_poly
    exact ⟨κ₀, twoGroupDDHCheck_real κ₀, fun d _ => twoGroupDDHCheck_uniq d, hκ₀ κ₀ le_rfl⟩

-- Positive dummy and non-dummy `dhMultiConcreteSource` admissions (with `dhMultiDummyReplyCap`
-- enforced even at `minCap = 0`), negative oversized-reply trigger rejection for `overlongAdv`
-- (eligible in `dhMultiSource` yet rejected by `dhMultiConcreteSource.tester`), and corrupted
-- `dhMulti_corrupt_concreteEmulates_admissible` + `dhMulti_corrupt_dummy_concreteWitness` paired
-- with negative `replayAdv` exclusion from `DhMultiAdversaryAdmissible`.
example :
    (∃ budget : ℕ → Computational.FullRuntimeBudget,
      Computational.FullRuntimeBudget.IsPolynomial budget ∧
      (∀ κ, twoDummyReplyCap ≤ (budget κ).replyCap) ∧
      ∀ κ, (dhMultiConcreteSource twoSchnorrGroups twoDescDecoder Decoder.bool rPort
        (fun _ => twoDescBits) (fun _ => twoElemBits) (fun _ => 0)).tester κ (budget κ)
        (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups)) ∅
        (dhMultiKeyCheckEnv twoSchnorrGroups Bool true twoGroupDDHCheck)
        (fun n => pure (List.replicate n true))) ∧
    (∃ budget : ℕ → Computational.FullRuntimeBudget,
      Computational.FullRuntimeBudget.IsPolynomial budget ∧
      (∀ κ, twoDummyReplyCap ≤ (budget κ).replyCap) ∧
      ∀ κ, (dhMultiConcreteSource twoSchnorrGroups twoDescDecoder Decoder.bool boolPort
        (fun _ => twoDescBits) (fun _ => twoElemBits) (fun _ => 0)).tester κ (budget κ)
        passiveAdv ∅ params47Env (fun n => pure (List.replicate n true))) ∧
    ((dhMultiSource twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool rPort).Eligible
      rPort overlongAdv ∧
      (dhMultiSource twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool rPort).tester
        overlongAdv ∅ (dhMultiKeyCheckEnv twoSchnorrGroups Bool true twoGroupDDHCheck) ∧
      ∀ κ (b : Computational.FullRuntimeBudget) Z draw, b.replyCap ≤ twoDummyReplyCap →
        ¬ (dhMultiConcreteSource twoSchnorrGroups twoDescDecoder Decoder.bool rPort
          (fun _ => twoDescBits) (fun _ => twoElemBits) (fun _ => 0)).tester
          κ b overlongAdv ∅ Z draw) ∧
    (Computational.ConcreteEmulates
      (dhMultiCorruptConcreteSource twoSchnorrGroups twoDescDecoder Decoder.bool rPort
        (fun _ => 20))
      (dhMultiConcreteTarget twoSchnorrGroups twoDescDecoder Decoder.bool rPort (fun _ => 10))
      (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
      (fkeGroupMulti twoSchnorrGroups sampleTwoGen Bool).toProtocol
      (fun _ b => b) (fun _ _ => 0) ∧
      ¬ (dhMultiCorruptConcreteSource twoSchnorrGroups twoDescDecoder Decoder.bool boolPort
        (fun _ => 0)).adversary replayAdv) := by
  have hEnvPPT := isPPT_dhMultiKeyCheckEnv twoSchnorrGroups twoDescDecoder Decoder.bool true
    twoGroupDDHCheck computableInPolyTime_twoGroupDDHCheck
  obtain ⟨bD, hpolyD, hcapD, hctD⟩ := dhMultiConcreteSource_admits_polyFullRuntimeSchedule
    twoSchnorrGroups twoDescDecoder Decoder.bool (control := rPort)
    (.const twoDescBits) (.const twoElemBits) (.const 0) (.const twoDummyReplyCap)
    (dhMultiSource_eligible_dummy twoSchnorrGroups twoDescDecoder Decoder.bool).1 hEnvPPT
    (dhMultiSource_tests_dummy twoSchnorrGroups twoDescDecoder Decoder.bool ∅ hEnvPPT).2
    isPPTOn_unaryDraw (fun _ κ =>
      dhMultiNetReplyBounded_dummy twoSchnorrGroups twoDescDecoder Decoder.bool
        twoDescBits twoElemBits κ)
  obtain ⟨bP, hpolyP, hcapP, hctP⟩ := dhMultiConcreteSource_admits_polyFullRuntimeSchedule
    twoSchnorrGroups twoDescDecoder Decoder.bool (control := boolPort)
    (.const twoDescBits) (.const twoElemBits) (.const 0) (.const 1)
    ⟨passiveAdv_admissible.steady.choose⟩ (isPPT_params47Env boolPort)
    (dhMultiSource_tests_passiveAdv ∅ (isPPT_params47Env boolPort)).2 isPPTOn_unaryDraw
    (fun _ κ => dhMultiNetReplyBounded_of_forall_reply_le twoSchnorrGroups twoDescDecoder
      Decoder.bool boolPort twoDescBits twoElemBits 1 passiveAdv κ (by rintro (_ | _) <;> decide))
  refine ⟨⟨bD, hpolyD, fun κ => (le_max_right _ _).trans (hcapD κ), hctD⟩,
    ⟨bP, hpolyP, fun κ => ((le_max_right 0 _).trans (le_max_left _ _)).trans (hcapP κ), hctP⟩,
    ⟨⟨⟨overlongAdv_admissible.steady.choose⟩, overlongAdv_admissible⟩,
      Computational.ReplyCap.of_global _ ∅
        (overlongAdv_isReplyBounded.liftRight (iL := WordInterface.net pPort)),
      fun κ b _ _ hle ht =>
        not_dhMultiNetReplyBounded_overlongAdv κ ((ht.2 rfl).mono hle)⟩,
    dhMulti_corrupt_concreteEmulates_admissible twoSchnorrGroups twoDescDecoder Decoder.bool
      sampleTwoGen rPort (fun _ => by omega),
    fun h => not_dhMultiAdversaryAdmissible_replayAdv h.2⟩

-- Positive uniform finite-control `WithinDDHControl` reduction on `dummyAdversary` +
-- `dhMultiKeyCheckEnv` (certifying one uniform lowered `DDHDistinguisher`, non-vacuous zero-state
-- rejection, parametric concrete `(B, εDDH)`-DDH instantiation, and eventual `< 1` additive slack).
example :
    let dummy := dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups)
    let L : ℕ → ℕ := fun _ => twoDummyReplyCap
    let draw : Computational.Sampler := fun n => pure (List.replicate n true)
    let Z := dhMultiKeyCheckEnv twoSchnorrGroups Bool true twoGroupDDHCheck
    ∃ (Q : ℕ → ℕ) (B : ControlTime.ControlProfile),
      ComputableInPolyTime Q encUnary encUnary ∧
      PolynomiallyBounded Q ∧
      PolynomiallyBounded B.profile ∧
      (dhMultiLoweredDDHDistinguisher twoSchnorrGroups twoDescDecoder Decoder.bool L Q dummy Z
        draw).IsPPT ∧
      (∀ κ, twoSchnorrGroups.toPrimeOrderGroupFamily.WithinDDHControl κ B
        (dhMultiLoweredDDHDistinguisher twoSchnorrGroups twoDescDecoder Decoder.bool L Q dummy Z
          draw)) ∧
      (∀ κ, ¬ twoSchnorrGroups.toPrimeOrderGroupFamily.WithinDDHControl κ ⟨B.tapes, 0, B.profile⟩
        (dhMultiLoweredDDHDistinguisher twoSchnorrGroups twoDescDecoder Decoder.bool L Q dummy Z
          draw)) ∧
      (∀ {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (twoSchnorrGroups.toPrimeOrderGroupFamily.ddhRealGame (fun n => (sampleTwoGen n).eval))
          (twoSchnorrGroups.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (sampleTwoGen n).eval))
          (PrimeOrderGroupFamily.WithinDDHControl twoSchnorrGroups.toPrimeOrderGroupFamily) εDDH →
        ∀ κ, Game.advantage
            (Computational.sampled (exec (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
              dummy ∅ Z) draw κ)
            (Computational.sampled
              (exec (fkeGroupMulti twoSchnorrGroups sampleTwoGen Bool).toProtocol
                (dhMultiSim twoSchnorrGroups Bool) ∅ Z) draw κ) ≤
          εDDH κ B +
            (∑' d : twoSchnorrGroups.Desc,
              ((sampleTwoGen κ).eval d).toNNReal * (twoSchnorrGroups.order d : ℝ≥0)⁻¹) +
            (10 * (Q κ + 1) : ℝ≥0) / 2 ^ κ) ∧
      (∃ κ₀, ∀ κ ≥ κ₀,
        (∑' d : twoSchnorrGroups.Desc,
          ((sampleTwoGen κ).eval d).toNNReal * (twoSchnorrGroups.order d : ℝ≥0)⁻¹) +
          (10 * (Q κ + 1) : ℝ≥0) / 2 ^ κ < 1) := by
  obtain ⟨Q, B, hQcomp, hQpoly, hBpoly, hD, hBctrl, hle⟩ :=
    exists_withinDDHControl_dhMulti_dummy_le twoSchnorrGroups twoDescDecoder Decoder.bool
      (L := fun _ => twoDummyReplyCap) (.const twoDummyReplyCap)
      (dhMultiKeyCheckEnv twoSchnorrGroups Bool true twoGroupDDHCheck)
      (fun n => pure (List.replicate n true))
      (isPPT_dhMultiKeyCheckEnv twoSchnorrGroups twoDescDecoder Decoder.bool true twoGroupDDHCheck
        computableInPolyTime_twoGroupDDHCheck)
      isPPTOn_unaryDraw
  obtain ⟨κ₀, hκ₀⟩ := eventually_half_add_invOrder_add_poly_lt_one
    ((PolynomiallyBounded.const 10).mul (hQpoly.add (.const 1)))
  refine ⟨Q, B, hQcomp, hQpoly, hBpoly, hD, hBctrl,
    fun _ => not_computesInControlTimeOn_zero_states,
    fun hDDH κ => hle sampleTwoGen hDDH κ twoDescBits twoElemBits
      (fun d _ => twoDesc_length_le d) (fun d _ => twoElem_length_le d) le_rfl,
    κ₀, fun κ hκ => ?_⟩
  have hord : (∑' d : twoSchnorrGroups.Desc,
      ((sampleTwoGen κ).eval d).toNNReal * (twoSchnorrGroups.order d : ℝ≥0)⁻¹) =
      (∑' d : twoSchnorrGroups.Desc,
        (sampleTwoGen κ).eval d * (twoSchnorrGroups.order d : ℝ≥0∞)⁻¹).toNNReal := by
    let d₀ : twoSchnorrGroups.Desc := if κ == 0 then td23 else td47
    have hev : (sampleTwoGen κ).eval = PMF.pure d₀ := by
      simp [sampleTwoGen, d₀, ProbComp.eval_pure]
    rw [hev]
    simp [PMF.pure_apply, apply_ite ENNReal.toNNReal]
  have hlt := hκ₀ κ hκ
  rw [hord]
  rw [← NNReal.coe_lt_coe] at hlt ⊢
  push_cast at hlt ⊢
  linarith

-- Positive general-adversary `exists_withinDDHControl_dhMulti_le` on `passiveAdv`, parametric
-- `WithinDDHControl` asymptotic recovery (`dhMulti_emulatesOn_admissible_of_ddhControlWithin`,
-- `dhMultiDummyWitness_of_ddhControlWithin`), and negative adversary finite-control / PPT checks
-- (`not_withinAdvControlTime_zero_states` plus `expReplyAdv`, which satisfies
-- `(expReplyAdv κ ∅).IsBounded 0` yet fails `WithinAdvControlTime` at `steps < 2 ^ κ` and `IsPPT`).
example (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID)
    (gen : ℕ → ProbComp F.Desc) (hgen : IsPPTOn encUnary F.encDesc gen)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval))
      (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval))
      (PrimeOrderGroupFamily.WithinDDHControl F.toPrimeOrderGroupFamily) εDDH)
    (hneg : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εDDH κ B) :
    (∃ (Q : ℕ → ℕ) (B : ControlTime.ControlProfile),
      PolynomiallyBounded Q ∧ PolynomiallyBounded B.profile ∧
      ∀ κ, twoSchnorrGroups.toPrimeOrderGroupFamily.WithinDDHControl κ B
        (dhMultiLoweredDDHDistinguisher twoSchnorrGroups twoDescDecoder Decoder.bool
          (fun _ => twoDummyReplyCap) Q passiveAdv params47Env
          (fun n => pure (List.replicate n true)))) ∧
    Computational.EmulatesOn (keGroupMultiPartyPort F descDecoder sidDecoder) control
      (dhMultiSource F descDecoder sidDecoder control)
      (dhMultiTarget F descDecoder sidDecoder AdvQ AdvR)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol ∧
    Computational.Witness (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder)
      (dhMultiSource F descDecoder sidDecoder (dhMultiRealNetPort F descDecoder sidDecoder))
      (dhMultiTarget F descDecoder sidDecoder (DhMultiRealQ SID) (DhMultiRealR F))
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
      (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) (dhMultiSim F SID) ∧
    (∀ κ rc rq es t s,
      ¬ Computational.WithinAdvControlTime rPort boolPort κ rc rq es ⟨t, 0, s⟩ passiveAdv) ∧
    ((∀ κ, (expReplyAdv κ ∅).IsBounded 0) ∧
      (∀ κ rc rq es (b : StageControlBudget), b.steps < 2 ^ κ →
        ¬ Computational.WithinAdvControlTime rPort rPort κ rc rq es b expReplyAdv) ∧
      ¬ expReplyAdv.IsPPT rPort rPort) := by
  obtain ⟨Q, B, _, hQpoly, hBpoly, _, hBctrl, _, _⟩ :=
    exists_withinDDHControl_dhMulti_le twoSchnorrGroups twoDescDecoder Decoder.bool boolPort
      (L := fun _ => twoDummyReplyCap) (.const twoDummyReplyCap) passiveAdv params47Env
      (fun n => pure (List.replicate n true)) ⟨passiveAdv_admissible.steady.choose⟩
      (isPPT_params47Env boolPort)
      (dhMultiSource_tests_passiveAdv ∅ (isPPT_params47Env boolPort)).2 isPPTOn_unaryDraw
  exact ⟨⟨Q, B, hQpoly, hBpoly, hBctrl⟩,
    dhMulti_emulatesOn_admissible_of_ddhControlWithin F descDecoder sidDecoder gen hgen control
      hDDH hneg,
    dhMultiDummyWitness_of_ddhControlWithin F descDecoder sidDecoder gen hgen hDDH hneg,
    fun _ _ _ _ _ _ => Computational.not_withinAdvControlTime_zero_states,
    ⟨fun _ => ⟨OracleComp.IsCostBounded.pure _ 0, fun _ _ => OracleComp.IsCostBounded.pure _ 0⟩,
      fun _ _ _ _ _ hlt => not_withinAdvControlTime_expReplyAdv hlt,
      not_isPPT_expReplyAdv⟩⟩

end CslibFrontierTests.Crypto.UCMultiDHKeyExchange

namespace CslibFrontierTests.Crypto.UCDHKeyExchangeExecCut

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Cslib.Crypto.Protocols.UC.Computational
open CslibFrontierTests.Crypto.UCDHKeyExchange
open Turing.MultiTapeTM
open scoped NNReal ENNReal

section Helpers

private def bitsPort : WordPort (List Bool) (List Bool) where
  query := encBits
  queryDecoder := Decoder.bits
  reply := encBits
  replyDecoder := Decoder.bits

private def bitsWordCodec : WordCodec (List Bool) where
  enc := encBits
  decode := id
  decode_enc _ := rfl

private theorem lowerWith_iterate {ι σ : Type} {E : ι → Type}
    (I : WordInterface E) (limit : ℕ) (n : ℕ)
    (step : σ → ProbOracleComp E σ) (init : σ) :
    ProbOracleComp.lowerWith I limit (OracleComp.iterate n step init) =
      OracleComp.iterate n (fun s => ProbOracleComp.lowerWith I limit (step s)) init := by
  induction n with
  | zero => rfl
  | succ n ih => simp [OracleComp.iterate, ih]

private theorem hasPolyRequestCost_params47Env :
    HasPolyRequestCost UCDHKeyExchangePPT.pPort UCDHKeyExchangePPT.boolPort
      UCDHKeyExchangePPT.params47Env := by
  let q0 : (Fin 2 × KeGroupInput) ⊕ Bool := Sum.inl (0, KeGroupInput.params)
  let c : ℕ := ((WordInterface.exec UCDHKeyExchangePPT.pPort UCDHKeyExchangePPT.boolPort).request
    q0).length + 1
  refine ⟨fun _ => c, ComputableInPolyTime.const c, fun _ _ => ?_⟩
  change OracleComp.IsCostBounded _ (queryParty (0 : Fin 2) KeGroupInput.params >>= fun r =>
    pure (UCDHKeyExchangePPT.accept47 r)) c
  refine (OracleComp.IsCostBounded.liftBind (Sum.inr q0) _ 0
    fun _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
  simp [c, q0, WordInterface.requestCost]

private theorem hasPolyRequestCost_mParams47Env :
    HasPolyRequestCost UCMultiDHKeyExchange.pPort UCMultiDHKeyExchange.boolPort
      UCMultiDHKeyExchange.params47Env := by
  let q0 : (Fin 2 × SubSessionInput Bool KeGroupInput) ⊕ Bool :=
    Sum.inl (0, ⟨true, KeGroupInput.params⟩)
  let c : ℕ := ((WordInterface.exec UCMultiDHKeyExchange.pPort
    UCMultiDHKeyExchange.boolPort).request q0).length + 1
  refine ⟨fun _ => c, ComputableInPolyTime.const c, fun _ _ => ?_⟩
  change OracleComp.IsCostBounded _
    (queryParty (0 : Fin 2) (⟨true, KeGroupInput.params⟩ : SubSessionInput Bool KeGroupInput) >>=
      fun r => pure (UCDHKeyExchangePPT.accept47 r)) c
  refine (OracleComp.IsCostBounded.liftBind (Sum.inr q0) _ 0
    fun _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
  simp [c, q0, WordInterface.requestCost]

private def scalePollEnv {PIn POut Q R : Type} (inp : Fin 2 × PIn) :
    Environment 2 PIn POut Q R := fun κ z =>
  OracleComp.iterate (κ + z.length + 1)
    (fun _ : PUnit =>
      queryParty (Out := POut) (AdvQ := Q) (AdvR := R) inp.1 inp.2 >>= fun _ => pure PUnit.unit)
    PUnit.unit >>= fun _ => pure true

private theorem isPPT_scalePollEnv {PIn POut Q R : Type}
    (party : WordPort (Fin 2 × PIn) (Option POut)) (control : WordPort Q R)
    (inp : Fin 2 × PIn) :
    (scalePollEnv (POut := POut) (Q := Q) (R := R) inp).IsPPT party control := by
  let iE := WordInterface.exec party control
  let q0 : (Fin 2 × PIn) ⊕ Q := Sum.inl inp
  have hq : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encUnit) encBits
      fun p : EnvParam × PUnit =>
        iE.reply q0 <$> ProbOracleComp.lowerWith iE p.1.replyBound (ProbOracleComp.query q0) :=
    iE.isOraclePPTOn_lowerWith_query
      (ComputableInPolyTime.const (encIn := encProd encEnvParam encUnit) (iE.channel q0))
      (ComputableInPolyTime.const (encIn := encProd encEnvParam encUnit) (iE.request q0))
      (by realize_ppt)
  have hstepE : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encUnit) encUnit
      fun p : EnvParam × PUnit =>
        ProbOracleComp.lowerWith iE p.1.replyBound
          (queryParty (Out := POut) (AdvQ := Q) (AdvR := R) inp.1 inp.2 >>=
            fun _ => pure PUnit.unit) :=
    (hq.map_discard (ComputableInPolyTime.const PUnit.unit)).congr fun p _ o t => by
      simp only [queryParty, q0, map_eq_pure_bind, bind_assoc, ProbOracleComp.lowerWith_bind,
        ProbOracleComp.lowerWith_pure, pure_bind]
  have hloop : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encUnit fun e : EnvParam =>
      OracleComp.iterate (e.secParam + e.aux.length + 1) (fun _ : PUnit =>
        ProbOracleComp.lowerWith iE e.replyBound
          (queryParty (Out := POut) (AdvQ := Q) (AdvR := R) inp.1 inp.2 >>=
            fun _ => pure PUnit.unit))
        PUnit.unit :=
    IsOraclePPTOn.iterateWith_of_bounded_growth
      (input := encEnvParam) (stateEncoding := encUnit)
      (count := fun e : EnvParam => e.secParam + e.aux.length + 1)
      (by realize_ppt) (ComputableInPolyTime.const PUnit.unit) hstepE
      (growth := fun _ => 0)
      (ComputableInPolyTime.const (encIn := encEnvParam) 0).polyBounded
      (fun _ _ _ _ => le_rfl)
  refine (hloop.map_discard (ComputableInPolyTime.const true)).congr fun e _ o t => ?_
  dsimp only [iE]
  simp only [scalePollEnv, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure,
    map_eq_pure_bind, lowerWith_iterate]

private theorem hasPolyRequestCost_scalePollEnv {PIn POut Q R : Type}
    (party : WordPort (Fin 2 × PIn) (Option POut)) (control : WordPort Q R)
    (inp : Fin 2 × PIn) :
    HasPolyRequestCost party control
      (scalePollEnv (POut := POut) (Q := Q) (R := R) inp) := by
  let q0 : (Fin 2 × PIn) ⊕ Q := Sum.inl inp
  let c : ℕ := ((WordInterface.exec party control).request q0).length + 1
  have hiter : ∀ k, OracleComp.IsCostBounded (WordInterface.exec party control).requestCost
      (OracleComp.iterate k
        (fun _ : PUnit =>
          queryParty (Out := POut) (AdvQ := Q) (AdvR := R) inp.1 inp.2 >>=
            fun _ => pure PUnit.unit)
        PUnit.unit) (k * c) := by
    intro k
    induction k with
    | zero => simpa [OracleComp.iterate] using OracleComp.IsCostBounded.pure _ 0
    | succ k ih =>
      have h1 : OracleComp.IsCostBounded (WordInterface.exec party control).requestCost
          (queryParty (Out := POut) (AdvQ := Q) (AdvR := R) inp.1 inp.2 >>=
            fun _ => pure PUnit.unit) c := by
        change OracleComp.IsCostBounded _ (ProbOracleComp.query q0 >>= fun _ => pure PUnit.unit) c
        refine (OracleComp.IsCostBounded.liftBind (Sum.inr q0) _ 0
          fun _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
        simp [c, q0, WordInterface.requestCost]
      simpa [OracleComp.iterate, Nat.succ_mul] using ih.bind fun _ => h1
  refine ⟨fun x : ℕ × List Bool => (x.1 + x.2.length + 1) * c, by realize_ppt, fun κ z => ?_⟩
  have h := (hiter (κ + z.length + 1)).bind fun _ => OracleComp.IsCostBounded.pure true 0
  simpa [scalePollEnv] using h

end Helpers

section StashMinimalHypothesis

private noncomputable def dhExtractDuplex (F : DecodablePrimeOrderGroupFamily) :
    DhRealR F → List Bool :=
  Sum.elim (fun _ => []) (Sum.elim (fun _ => []) (Sum.elim (Option.elim · [] id) (fun _ => [])))

private noncomputable def mkDhStashAdv {PIn NQ' : Type} :
    ExecAdversary 2 PIn (twoSchnorrGroups.Desc ⊕ List Bool) (Unit ⊕ NQ')
      (DhNetR twoSchnorrGroups) (List Bool) (List Bool) := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ _ => do
      let r ← ProbOracleComp.query
        (spec := netSpec (RoutedNetQ 2 PIn (Unit ⊕ NQ')) (DhRealR twoSchnorrGroups))
        (.inr (.inl ()))
      pure ([], dhExtractDuplex twoSchnorrGroups r) }

private noncomputable abbrev dhStashAdv :
    ExecAdversary 2 KeGroupInput (twoSchnorrGroups.Desc ⊕ List Bool) DhNetQ
      (DhNetR twoSchnorrGroups) (List Bool) (List Bool) :=
  mkDhStashAdv

private noncomputable abbrev dhMultiStashAdv :
    ExecAdversary 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
      (DhMultiNetQ Bool) (DhNetR twoSchnorrGroups) (List Bool) (List Bool) :=
  mkDhStashAdv

private theorem length_tail_le (l : List Bool) : l.tail.length ≤ l.length := by
  simp [List.length_tail]

private theorem decode_dhExtractDuplex_length_le_ss (v : List Bool) :
    (dhExtractDuplex twoSchnorrGroups (UCDHKeyExchangePPT.rPort.replyDecoder.decode v)).length ≤
      v.length := by
  dsimp only [UCDHKeyExchangePPT.rPort, dhRealNetPort, WordPort.sum, dhRawNetPort,
    duplexNetPort, duplexPartyPort, WordPort.party, authInputPort, Decoder.sum, Decoder.option,
    Decoder.bits, dhExtractDuplex]
  split_ifs <;> first | exact Nat.zero_le _ |
    exact (length_tail_le _).trans ((length_tail_le _).trans
      ((length_tail_le _).trans (length_tail_le _)))

private theorem decode_dhExtractDuplex_length_le_ms (v : List Bool) :
    (dhExtractDuplex twoSchnorrGroups
      ((dhMultiRealNetPort twoSchnorrGroups twoDescDecoder Decoder.bool).replyDecoder.decode
        v)).length ≤ v.length := by
  dsimp only [dhMultiRealNetPort, WordPort.sum, dhMultiRawNetPort, duplexMultiNetPort,
    duplexMultiPartyPort, WordPort.party, subSessionInputPort, authInputPort, Decoder.sum,
    Decoder.option, Decoder.bits, dhExtractDuplex]
  split_ifs <;> first | exact Nat.zero_le _ |
    exact (length_tail_le _).trans ((length_tail_le _).trans
      ((length_tail_le _).trans (length_tail_le _)))

private noncomputable abbrev encDhRealR :=
  encSum (encSilentOption (encSum twoSchnorrGroups.encDesc encBits))
    (encSum (encSilentOption twoSchnorrGroups.encDesc)
      (encSum (encSilentOption encBits) (encSilentOption encBits)))

private theorem computable_dhExtractDuplex :
    ComputableInPolyTime (dhExtractDuplex twoSchnorrGroups) encDhRealR encBits := by
  realize_ppt [dhExtractDuplex]

private theorem mkDhStashAdv_isPPT {PIn NQ' : Type}
    (net : WordPort (RoutedNetQ 2 PIn (Unit ⊕ NQ')) (DhRealR twoSchnorrGroups))
    (hnetR : net.reply = encDhRealR)
    (hlen : ∀ v, (dhExtractDuplex twoSchnorrGroups (net.replyDecoder.decode v)).length ≤
      v.length) :
    (mkDhStashAdv (PIn := PIn) (NQ' := NQ')).IsPPT net bitsPort := by
  have _ : ComputableInPolyTime net.replyDecoder.decode encBits net.reply :=
    net.replyDecoder.computableInPolyTime
  have _ : ComputableInPolyTime (dhExtractDuplex twoSchnorrGroups) net.reply encBits := by
    rw [hnetR]
    exact computable_dhExtractDuplex
  have _ : ComputableInPolyTime bitsPort.reply encBits encBits := ComputableInPolyTime.id'
  have _ : ComputableInPolyTime bitsPort.queryDecoder.decode encBits encBits :=
    bitsPort.queryDecoder.computableInPolyTime
  have hinit : IsPPTOn (encPPTParam 2) encBits
      (fun p : PPTParam 2 => bitsWordCodec.enc <$>
        (mkDhStashAdv (PIn := PIn) (NQ' := NQ') p.secParam p.corrupted).init) :=
    (ComputableInPolyTime.const (bitsWordCodec.enc ([] : List Bool))).isPPTOn.congr fun _ => rfl
  have hpoly : PolyBounded
      (fun pair : PPTParam 2 × List Bool => ((encProd (encPPTParam 2) encBits) pair).length)
      (fun pair => pair.1.replyBound) :=
    (by realize_ppt : ComputableInPolyTime
      (fun pair : PPTParam 2 × List Bool => pair.1.replyBound)
      (encProd (encPPTParam 2) encBits) encUnary).polyBounded
  refine ⟨{
    codec := fun _ _ => bitsWordCodec
    init := hinit
    handle := by
      change IsOraclePPTOn
        (encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net bitsPort).Channel) encBits)
        (encProd encBits encBits) fun x =>
          (fun result : List Bool × List Bool => (bitsPort.reply result.1, result.2)) <$>
            ProbOracleComp.lowerWith (WordInterface.net net) x.1.replyBound
              (ProbOracleComp.query
                  (spec := netSpec (RoutedNetQ 2 PIn (Unit ⊕ NQ')) (DhRealR twoSchnorrGroups))
                  (.inr (.inl ())) >>=
                fun r => pure ([], dhExtractDuplex twoSchnorrGroups r))
      simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure, map_bind, map_pure]
      realize_ppt
    normalize := ComputableInPolyTime.snd (encPPTParam 2) encBits
    growth := fun p _ => p.replyBound
    growth_poly := hpoly
    preserve := by
      intro p req s r hr
      change r ∈ OracleComp.support ((fun result : List Bool × List Bool =>
          (bitsPort.reply result.1, result.2)) <$>
        (ProbOracleComp.lowerWith (WordInterface.net net) p.replyBound
            (ProbOracleComp.query
              (spec := netSpec (RoutedNetQ 2 PIn (Unit ⊕ NQ')) (DhRealR twoSchnorrGroups))
              (.inr (.inl ()))) >>=
          fun r₀ => pure ([], dhExtractDuplex twoSchnorrGroups r₀))) at hr
      rw [OracleComp.mem_supportWith_map_iff] at hr
      rcases hr with ⟨⟨x, s'⟩, hx, rfl⟩
      rw [OracleComp.mem_supportWith_bind_iff] at hx
      rcases hx with ⟨r₀, hr₀, hres⟩
      rcases Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hres) with ⟨_, rfl⟩
      rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
        OracleComp.mem_supportWith_map_iff] at hr₀
      rcases hr₀ with ⟨bs, hbs, rfl⟩
      rw [OracleComp.mem_supportWith_map_iff] at hbs
      rcases hbs with ⟨raw, _, rfl⟩
      exact (hlen _).trans ((List.length_take_le p.replyBound raw).trans (Nat.le_add_left _ _)) }⟩

private theorem dhStashAdv_isPPT :
    dhStashAdv.IsPPT UCDHKeyExchangePPT.rPort bitsPort :=
  mkDhStashAdv_isPPT UCDHKeyExchangePPT.rPort
    (DFunLike.ext _ _ fun r => by
      rcases r with (_ | (_ | _)) | (_ | ((_ | _) | (_ | _))) <;> rfl)
    decode_dhExtractDuplex_length_le_ss

private theorem dhMultiStashAdv_isPPT :
    dhMultiStashAdv.IsPPT (dhMultiRealNetPort twoSchnorrGroups twoDescDecoder Decoder.bool)
      bitsPort :=
  mkDhStashAdv_isPPT (dhMultiRealNetPort twoSchnorrGroups twoDescDecoder Decoder.bool)
    (DFunLike.ext _ _ fun r => by
      rcases r with (_ | (_ | _)) | (_ | ((_ | _) | (_ | _))) <;> rfl)
    decode_dhExtractDuplex_length_le_ms

private theorem mkDhStashAdv_cost {PIn NQ' : Type}
    (net : WordPort (RoutedNetQ 2 PIn (Unit ⊕ NQ')) (DhRealR twoSchnorrGroups)) :
    AdversaryRequestCostBounded net bitsPort (mkDhStashAdv (PIn := PIn) (NQ' := NQ')) := by
  let q0 : RoutedNetQ 2 PIn (Unit ⊕ NQ') := Sum.inr (Sum.inl ())
  let c : ℕ := ((WordInterface.net net).request q0).length + 1
  refine ⟨fun _ _ => c,
    (ComputableInPolyTime.const (encIn := encProd (encPPTParam 2) encBits) c).polyBounded,
    fun _ _ _ => ?_⟩
  change OracleComp.IsCostBounded _
    (ProbOracleComp.query
        (spec := netSpec (RoutedNetQ 2 PIn (Unit ⊕ NQ')) (DhRealR twoSchnorrGroups)) q0 >>=
      fun r => pure ([], dhExtractDuplex twoSchnorrGroups r)) c
  refine (OracleComp.IsCostBounded.liftBind (Sum.inr q0) _ 0
    fun _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
  simp [c, WordInterface.requestCost]

private theorem dhStashAdv_cost :
    AdversaryRequestCostBounded UCDHKeyExchangePPT.rPort bitsPort dhStashAdv :=
  mkDhStashAdv_cost UCDHKeyExchangePPT.rPort

private theorem dhMultiStashAdv_cost :
    AdversaryRequestCostBounded
      (dhMultiRealNetPort twoSchnorrGroups twoDescDecoder Decoder.bool) bitsPort
      dhMultiStashAdv :=
  mkDhStashAdv_cost (dhMultiRealNetPort twoSchnorrGroups twoDescDecoder Decoder.bool)

private def bitWordBox (M : ℕ) (v : List Bool) (hv : v.length ≤ M) :
    Fin (M + 1) × (Fin M → Bool) :=
  (⟨v.length, Nat.lt_succ_of_le hv⟩, fun i => v.getD i false)

private theorem bitWordBox_injective (M : ℕ) :
    ∀ v₁ v₂ (h₁ : v₁.length ≤ M) (h₂ : v₂.length ≤ M),
      bitWordBox M v₁ h₁ = bitWordBox M v₂ h₂ → v₁ = v₂ := by
  intro v₁ v₂ h₁ h₂ heq
  have hlen : v₁.length = v₂.length := congrArg (fun p => p.1.val) heq
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hiM : i < M := lt_of_lt_of_le hi₁ h₁
  have hb := congrFun (congrArg Prod.snd heq) ⟨i, hiM⟩
  simpa [bitWordBox, List.getD_eq_getElem?_getD, hi₁, hi₂] using hb

private theorem card_bits_box_lt (M : ℕ) :
    Fintype.card (Fin (M + 1) × (Fin M → Bool)) < Fintype.card (Fin (2 * M + 2) → Bool) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hpow : M + 1 < 2 ^ (M + 2) := lt_of_lt_of_le (by omega) Nat.lt_two_pow_self
  have hmul := Nat.mul_lt_mul_of_pos_right hpow (pow_pos (by decide : 0 < 2) M)
  simpa [two_mul, pow_add, Nat.mul_comm, Nat.mul_assoc] using hmul

private theorem not_steadyGrowth_mkDhStashAdv {PIn NQ' : Type}
    (net : WordPort (RoutedNetQ 2 PIn (Unit ⊕ NQ')) (DhRealR twoSchnorrGroups))
    (hfit : ∀ w : List Bool, (net.reply (.inr (.inr (.inl (some w))))).length ≤ w.length + 16) :
    ¬ ∃ a : PPTCertificate (mkDhStashAdv (PIn := PIn) (NQ' := NQ'))
        (WordInterface.net net) (WordInterface.net bitsPort),
      ∀ (p : PPTParam 2) (b : ℕ) (req : List Bool),
        a.growth { secParam := p.secParam, replyBound := b, corrupted := p.corrupted } req ≤
          a.growth p req := by
  intro ⟨a, hsteady⟩
  let s0 : (mkDhStashAdv (PIn := PIn) (NQ' := NQ') 0 ∅).State := ([] : List Bool)
  let M : ℕ := ((a.codec 0 ∅).enc s0).length + a.growth ⟨0, 0, ∅⟩ []
  let K : ℕ := 2 * M + 2
  have hencLen : ∀ f : Fin K → Bool,
      ((a.codec 0 ∅).enc (List.ofFn f)).length ≤ M := by
    intro f
    let w := List.ofFn f
    let r₀ : DhRealR twoSchnorrGroups := .inr (.inr (.inl (some w)))
    let qUnit : (WordInterface.net bitsPort).Channel := (WordInterface.net bitsPort).channel []
    have hmem : (bitsPort.reply [], (a.codec 0 ∅).enc w) ∈
        OracleComp.support (wordHandle (mkDhStashAdv (PIn := PIn) (NQ' := NQ'))
          (WordInterface.net net) (WordInterface.net bitsPort)
          a.codec ⟨0, K + 16, ∅⟩ (qUnit, []) ((a.codec 0 ∅).enc s0)) := by
      dsimp only [wordHandle]
      rw [(a.codec 0 ∅).decode_enc]
      refine OracleComp.mem_supportWith_map_iff.mpr ⟨([], w), ?_, rfl⟩
      dsimp only [mkDhStashAdv]
      change (([], w) : List Bool × List Bool) ∈
        OracleComp.support (ProbOracleComp.lowerWith _ _
          ((ProbOracleComp.query (Sum.inr (Sum.inl ())) :
              ProbOracleComp (netSpec (RoutedNetQ 2 PIn (Unit ⊕ NQ'))
                (DhRealR twoSchnorrGroups)) _) >>=
            fun r =>
              pure (([], dhExtractDuplex twoSchnorrGroups r) : List Bool × List Bool)))
      rw [ProbOracleComp.lowerWith_bind]
      simp only [ProbOracleComp.lowerWith_pure]
      refine OracleComp.mem_supportWith_bind_iff.mpr ⟨r₀, ?_, ?_⟩
      · rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery]
        have hw : (net.reply r₀).length ≤ K + 16 := by
          simpa only [w, r₀, List.length_ofFn] using hfit w
        exact (WordInterface.net net).mem_support_decodeReply_query (.inr (.inl ())) r₀ hw _
      · simp [r₀, dhExtractDuplex]
    have hpres := a.preserve ⟨0, K + 16, ∅⟩ (qUnit, []) s0 _ hmem
    exact hpres.trans (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ (K + 16) []) _)
  let φ : (Fin K → Bool) → Fin (M + 1) × (Fin M → Bool) :=
    fun f => bitWordBox M ((a.codec 0 ∅).enc (List.ofFn f)) (hencLen f)
  have hinj : Function.Injective φ := fun f₁ f₂ h => by
    have he := bitWordBox_injective M _ _ (hencLen f₁) (hencLen f₂) h
    exact List.ofFn_injective (Function.LeftInverse.injective (a.codec 0 ∅).decode_enc he)
  exact (not_le_of_gt (card_bits_box_lt M)) (Fintype.card_le_of_injective φ hinj)

private theorem not_steadyGrowth_dhStashAdv :
    ¬ ∃ a : PPTCertificate dhStashAdv (WordInterface.net UCDHKeyExchangePPT.rPort)
        (WordInterface.net bitsPort),
      ∀ (p : PPTParam 2) (b : ℕ) (req : List Bool),
        a.growth { secParam := p.secParam, replyBound := b, corrupted := p.corrupted } req ≤
          a.growth p req :=
  not_steadyGrowth_mkDhStashAdv UCDHKeyExchangePPT.rPort fun w => by
    dsimp only [UCDHKeyExchangePPT.rPort, dhRealNetPort, WordPort.sum, dhRawNetPort,
      duplexNetPort, duplexPartyPort, WordPort.party, authInputPort]
    enc_len

private theorem not_steady_dhStashAdv :
    ¬ SteadyAdversaryAdmissible UCDHKeyExchangePPT.rPort bitsPort dhStashAdv :=
  fun h => not_steadyGrowth_dhStashAdv h.steady

private theorem not_steadyGrowth_dhMultiStashAdv :
    ¬ ∃ a : PPTCertificate dhMultiStashAdv
        (WordInterface.net (dhMultiRealNetPort twoSchnorrGroups twoDescDecoder Decoder.bool))
        (WordInterface.net bitsPort),
      ∀ (p : PPTParam 2) (b : ℕ) (req : List Bool),
        a.growth { secParam := p.secParam, replyBound := b, corrupted := p.corrupted } req ≤
          a.growth p req :=
  not_steadyGrowth_mkDhStashAdv
    (dhMultiRealNetPort twoSchnorrGroups twoDescDecoder Decoder.bool) fun w => by
    simp only [WordPort.sum, dhMultiRawNetPort, duplexMultiNetPort,
      duplexMultiPartyPort_reply]
    dsimp only [duplexPartyPort, WordPort.party, authInputPort]
    enc_len

private theorem not_steady_dhMultiStashAdv :
    ¬ SteadyAdversaryAdmissible
      (dhMultiRealNetPort twoSchnorrGroups twoDescDecoder Decoder.bool) bitsPort dhMultiStashAdv :=
  fun h => not_steadyGrowth_dhMultiStashAdv h.steady

private example (C : Finset (Fin 2)) (hC : C.Nonempty) :
    let gen := UCMultiDHKeyExchange.sampleTwoGen
    let Z : Environment 2 KeGroupInput (twoSchnorrGroups.Desc ⊕ List Bool) (List Bool)
      (List Bool) := scalePollEnv (0, KeGroupInput.params)
    ¬ SteadyAdversaryAdmissible UCDHKeyExchangePPT.rPort bitsPort dhStashAdv ∧
    ¬ DhAdversaryAdmissible twoSchnorrGroups twoDescDecoder bitsPort dhStashAdv ∧
    ExecCap UCDHKeyExchangePPT.pPort (dhRawNetPort twoSchnorrGroups twoDescDecoder) bitsPort
      (dhReal twoSchnorrGroups gen) dhStashAdv C Z ∧
    IsPPT encBool (fun κ z => exec (dhReal twoSchnorrGroups gen) dhStashAdv C Z κ z) ∧
    IsPPT encBool (fun κ z => exec (fkeGroup twoSchnorrGroups gen).toProtocol
      (compSim (dhSim twoSchnorrGroups) dhStashAdv) C Z κ z) := by
  intro gen Z
  have hgen := UCMultiDHKeyExchange.isPPTOn_sampleTwoGen
  have hZ := isPPT_scalePollEnv UCDHKeyExchangePPT.pPort bitsPort (0, KeGroupInput.params)
  have hZcost :=
    hasPolyRequestCost_scalePollEnv UCDHKeyExchangePPT.pPort bitsPort (0, KeGroupInput.params)
  refine ⟨not_steady_dhStashAdv, fun h => not_steadyGrowth_dhStashAdv h.steady,
    execCap_dhReal_of_cost twoSchnorrGroups twoDescDecoder gen hgen
      dhStashAdv_isPPT dhStashAdv_cost C Z hZcost,
    isPPT_real_exec_dh_execCut twoSchnorrGroups twoDescDecoder gen hgen bitsPort
      dhStashAdv_isPPT dhStashAdv_cost C hZ hZcost,
    isPPT_ideal_exec_dh_corrupt_execCut twoSchnorrGroups twoDescDecoder gen hgen bitsPort
      dhStashAdv_isPPT dhStashAdv_cost hC hZ hZcost⟩

private example (C : Finset (Fin 2)) (hC : C.Nonempty) :
    let gen := UCMultiDHKeyExchange.sampleTwoGen
    let net := dhMultiRealNetPort twoSchnorrGroups twoDescDecoder Decoder.bool
    let rawNet := dhMultiRawNetPort twoSchnorrGroups twoDescDecoder Decoder.bool
    let Z : Environment 2 (SubSessionInput Bool KeGroupInput)
      (twoSchnorrGroups.Desc ⊕ List Bool) (List Bool) (List Bool) :=
      scalePollEnv (0, ⟨true, KeGroupInput.params⟩)
    ¬ SteadyAdversaryAdmissible net bitsPort dhMultiStashAdv ∧
    ¬ DhMultiAdversaryAdmissible twoSchnorrGroups twoDescDecoder Decoder.bool bitsPort
      dhMultiStashAdv ∧
    ExecCap UCMultiDHKeyExchange.pPort rawNet bitsPort
      (dhMultiReal twoSchnorrGroups gen Bool) dhMultiStashAdv C Z ∧
    IsPPT encBool
      (fun κ z => exec (dhMultiReal twoSchnorrGroups gen Bool) dhMultiStashAdv C Z κ z) ∧
    IsPPT encBool (fun κ z => exec (fkeGroupMulti twoSchnorrGroups gen Bool).toProtocol
      (compSim (dhMultiSim twoSchnorrGroups Bool) dhMultiStashAdv) C Z κ z) := by
  intro gen net rawNet Z
  have hgen := UCMultiDHKeyExchange.isPPTOn_sampleTwoGen
  have hZ :=
    isPPT_scalePollEnv UCMultiDHKeyExchange.pPort bitsPort (0, ⟨true, KeGroupInput.params⟩)
  have hZcost := hasPolyRequestCost_scalePollEnv UCMultiDHKeyExchange.pPort bitsPort
    (0, ⟨true, KeGroupInput.params⟩)
  refine ⟨not_steady_dhMultiStashAdv, not_steady_dhMultiStashAdv,
    execCap_dhMultiReal_of_cost twoSchnorrGroups twoDescDecoder Decoder.bool gen hgen
      dhMultiStashAdv_isPPT dhMultiStashAdv_cost C Z hZcost,
    isPPT_real_exec_dhMulti_execCut twoSchnorrGroups twoDescDecoder Decoder.bool gen hgen bitsPort
      dhMultiStashAdv_isPPT dhMultiStashAdv_cost C hZ hZcost,
    isPPT_ideal_exec_dhMulti_corrupt_execCut twoSchnorrGroups twoDescDecoder Decoder.bool gen hgen
      bitsPort dhMultiStashAdv_isPPT dhMultiStashAdv_cost hC hZ hZcost⟩

end StashMinimalHypothesis

section PositiveCoverage

private example (C : Finset (Fin 2)) (minCap₁ minCap₂ : ℕ → ℕ)
    (hcap : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    let gen := UCMultiDHKeyExchange.sampleTwoGen
    let D := dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups)
    (dhExecCutSource twoSchnorrGroups twoDescDecoder UCDHKeyExchangePPT.rPort).Eligible
      UCDHKeyExchangePPT.rPort D ∧
    ProtocolCap UCDHKeyExchangePPT.pPort (keBackdoorPort twoSchnorrGroups twoDescDecoder)
      (fkeGroup twoSchnorrGroups gen).toProtocol
      (dhSim twoSchnorrGroups) C UCDHKeyExchangePPT.params47Env ∧
    ExecCap UCDHKeyExchangePPT.pPort (keBackdoorPort twoSchnorrGroups twoDescDecoder)
      UCDHKeyExchangePPT.boolPort (fkeGroup twoSchnorrGroups gen).toProtocol
      (compSim (dhSim twoSchnorrGroups) UCDHKeyExchangePPT.passiveAdv) C
      UCDHKeyExchangePPT.params47Env ∧
    ConcreteWitness
      (dhCorruptExecCutRuntimeSource twoSchnorrGroups twoDescDecoder
        UCDHKeyExchangePPT.rPort minCap₁)
      (dhExecCutRuntimeTarget twoSchnorrGroups twoDescDecoder gen
        UCDHKeyExchangePPT.rPort minCap₂)
      (dhReal twoSchnorrGroups gen) (fkeGroup twoSchnorrGroups gen).toProtocol
      D (dhSim twoSchnorrGroups) (fun _ b => b) (fun _ _ => 0) ∧
    ConcreteWitness
      (dhCorruptExecCutRuntimeSource twoSchnorrGroups twoDescDecoder
        UCDHKeyExchangePPT.boolPort minCap₁)
      (dhExecCutRuntimeTarget twoSchnorrGroups twoDescDecoder gen
        UCDHKeyExchangePPT.boolPort minCap₂)
      (dhReal twoSchnorrGroups gen) (fkeGroup twoSchnorrGroups gen).toProtocol
      UCDHKeyExchangePPT.passiveAdv
      (compSim (dhSim twoSchnorrGroups) UCDHKeyExchangePPT.passiveAdv)
      (fun _ b => b) (fun _ _ => 0) := by
  intro gen D
  have hgen := UCMultiDHKeyExchange.isPPTOn_sampleTwoGen
  refine ⟨dhSource_eligible_dummy twoSchnorrGroups twoDescDecoder,
    protocolCap_fkeGroup twoSchnorrGroups twoDescDecoder gen hgen _ C _,
    execCap_fkeGroup_of_cost twoSchnorrGroups twoDescDecoder gen hgen
      (isPPT_compSim_dhSim twoSchnorrGroups twoDescDecoder
        UCDHKeyExchangePPT.passiveAdv_admissible)
      C _ hasPolyRequestCost_params47Env,
    dh_corrupt_execCut_dummy_concreteWitness twoSchnorrGroups twoDescDecoder gen hgen hcap,
    dh_corrupt_execCut_concreteWitness twoSchnorrGroups twoDescDecoder gen hgen
      UCDHKeyExchangePPT.boolPort hcap UCDHKeyExchangePPT.passiveAdv
      ⟨⟨UCDHKeyExchangePPT.passiveAdv_admissible.steady.choose⟩,
        UCDHKeyExchangePPT.passiveAdv_admissible⟩⟩

private example {Q R : Type} (control : WordPort Q R) (minCap₁ minCap₂ : ℕ → ℕ)
    (hcap : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    let gen := UCMultiDHKeyExchange.sampleTwoGen
    ConcreteEmulates
      (dhCorruptExecCutRuntimeSource twoSchnorrGroups twoDescDecoder control minCap₁)
      (dhExecCutRuntimeTarget twoSchnorrGroups twoDescDecoder gen control minCap₂)
      (dhReal twoSchnorrGroups gen) (fkeGroup twoSchnorrGroups gen).toProtocol
      (fun _ b => b) (fun _ _ => 0) ∧
    ConcreteEmulates
      (dhMultiCorruptExecCutRuntimeSource twoSchnorrGroups twoDescDecoder Decoder.bool control
        minCap₁)
      (dhMultiExecCutRuntimeTarget twoSchnorrGroups twoDescDecoder Decoder.bool gen control minCap₂)
      (dhMultiReal twoSchnorrGroups gen Bool) (fkeGroupMulti twoSchnorrGroups gen Bool).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  ⟨dh_corrupt_execCut_concreteEmulates_admissible twoSchnorrGroups twoDescDecoder
      UCMultiDHKeyExchange.sampleTwoGen UCMultiDHKeyExchange.isPPTOn_sampleTwoGen control hcap,
    dhMulti_corrupt_execCut_concreteEmulates_admissible twoSchnorrGroups twoDescDecoder Decoder.bool
      UCMultiDHKeyExchange.sampleTwoGen UCMultiDHKeyExchange.isPPTOn_sampleTwoGen control hcap⟩

private example (C : Finset (Fin 2)) (minCap₁ minCap₂ : ℕ → ℕ)
    (hcap : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    let gen := UCMultiDHKeyExchange.sampleTwoGen
    let D := dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups)
    (dhMultiExecCutSource twoSchnorrGroups twoDescDecoder Decoder.bool
      UCMultiDHKeyExchange.rPort).Eligible UCMultiDHKeyExchange.rPort D ∧
    ProtocolCap UCMultiDHKeyExchange.pPort
      (keMultiBackdoorPort twoSchnorrGroups twoDescDecoder Decoder.bool)
      (fkeGroupMulti twoSchnorrGroups gen Bool).toProtocol
      (dhMultiSim twoSchnorrGroups Bool) C UCMultiDHKeyExchange.params47Env ∧
    ExecCap UCMultiDHKeyExchange.pPort
      (keMultiBackdoorPort twoSchnorrGroups twoDescDecoder Decoder.bool)
      UCMultiDHKeyExchange.boolPort (fkeGroupMulti twoSchnorrGroups gen Bool).toProtocol
      (compSim (dhMultiSim twoSchnorrGroups Bool) UCMultiDHKeyExchange.passiveAdv) C
      UCMultiDHKeyExchange.params47Env ∧
    ConcreteWitness
      (dhMultiCorruptExecCutRuntimeSource twoSchnorrGroups twoDescDecoder Decoder.bool
        UCMultiDHKeyExchange.rPort minCap₁)
      (dhMultiExecCutRuntimeTarget twoSchnorrGroups twoDescDecoder Decoder.bool gen
        UCMultiDHKeyExchange.rPort minCap₂)
      (dhMultiReal twoSchnorrGroups gen Bool) (fkeGroupMulti twoSchnorrGroups gen Bool).toProtocol
      D (dhMultiSim twoSchnorrGroups Bool) (fun _ b => b) (fun _ _ => 0) ∧
    ConcreteWitness
      (dhMultiCorruptExecCutRuntimeSource twoSchnorrGroups twoDescDecoder Decoder.bool
        UCMultiDHKeyExchange.boolPort minCap₁)
      (dhMultiExecCutRuntimeTarget twoSchnorrGroups twoDescDecoder Decoder.bool gen
        UCMultiDHKeyExchange.boolPort minCap₂)
      (dhMultiReal twoSchnorrGroups gen Bool) (fkeGroupMulti twoSchnorrGroups gen Bool).toProtocol
      UCMultiDHKeyExchange.passiveAdv
      (compSim (dhMultiSim twoSchnorrGroups Bool) UCMultiDHKeyExchange.passiveAdv)
      (fun _ b => b) (fun _ _ => 0) := by
  intro gen D
  have hgen := UCMultiDHKeyExchange.isPPTOn_sampleTwoGen
  refine ⟨dhMultiSource_eligible_dummy twoSchnorrGroups twoDescDecoder Decoder.bool,
    protocolCap_fkeGroupMulti twoSchnorrGroups twoDescDecoder Decoder.bool gen hgen _ C _,
    execCap_fkeGroupMulti_of_cost twoSchnorrGroups twoDescDecoder Decoder.bool gen hgen
      (isPPT_compSim_dhMultiSim twoSchnorrGroups twoDescDecoder Decoder.bool
        UCMultiDHKeyExchange.passiveAdv_admissible)
      C _ hasPolyRequestCost_mParams47Env,
    dhMulti_corrupt_execCut_dummy_concreteWitness twoSchnorrGroups twoDescDecoder Decoder.bool gen
      hgen hcap,
    dhMulti_corrupt_execCut_concreteWitness twoSchnorrGroups twoDescDecoder Decoder.bool gen hgen
      UCMultiDHKeyExchange.boolPort hcap UCMultiDHKeyExchange.passiveAdv
      ⟨⟨UCMultiDHKeyExchange.passiveAdv_admissible.steady.choose⟩,
        UCMultiDHKeyExchange.passiveAdv_admissible⟩⟩

private example (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID)
    (gen : ℕ → ProbComp F.Desc) (hgen : IsPPTOn encUnary F.encDesc gen)
    {Q R : Type} (control : WordPort Q R)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun κ => (gen κ).eval)) :
    Witness (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder)
      (dhExecCutSource F descDecoder (dhRealNetPort F descDecoder))
      (dhExecCutTarget F descDecoder gen (dhRealNetPort F descDecoder))
      (dhReal F gen) (fkeGroup F gen).toProtocol
      (dummyAdversary 2 DhRealQ (DhRealR F)) (dhSim F) ∧
    EmulatesOn (keGroupPartyPort F descDecoder) control
      (dhExecCutSource F descDecoder control) (dhExecCutTarget F descDecoder gen control)
      (dhReal F gen) (fkeGroup F gen).toProtocol ∧
    Witness (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder)
      (dhMultiExecCutSource F descDecoder sidDecoder
        (dhMultiRealNetPort F descDecoder sidDecoder))
      (dhMultiExecCutTarget F descDecoder sidDecoder gen
        (dhMultiRealNetPort F descDecoder sidDecoder))
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
      (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) (dhMultiSim F SID) ∧
    EmulatesOn (keGroupMultiPartyPort F descDecoder sidDecoder) control
      (dhMultiExecCutSource F descDecoder sidDecoder control)
      (dhMultiExecCutTarget F descDecoder sidDecoder gen control)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol :=
  ⟨dh_execCut_dummy_witness_of_ddh F descDecoder gen hgen hddh,
    dh_emulatesOn_execCut_admissible_of_ddh F descDecoder gen hgen control hddh,
    dhMulti_execCut_dummy_witness_of_ddh F descDecoder sidDecoder gen hgen hddh,
    dhMulti_emulatesOn_execCut_admissible_of_ddh F descDecoder sidDecoder gen hgen control hddh⟩

private example (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID)
    (gen : ℕ → ProbComp F.Desc) (hgen : IsPPTOn encUnary F.encDesc gen)
    {Q R : Type} (control : WordPort Q R)
    {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun κ => (gen κ).eval)
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun κ => (gen κ).eval)
      (PrimeOrderGroupFamily.WithinDDHControl F.toPrimeOrderGroupFamily) εDDH)
    (hneg : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible (fun κ => εDDH κ B)) :
    Witness (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder)
      (dhMultiExecCutSource F descDecoder sidDecoder
        (dhMultiRealNetPort F descDecoder sidDecoder))
      (dhMultiExecCutTarget F descDecoder sidDecoder gen
        (dhMultiRealNetPort F descDecoder sidDecoder))
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
      (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) (dhMultiSim F SID) ∧
    EmulatesOn (keGroupMultiPartyPort F descDecoder sidDecoder) control
      (dhMultiExecCutSource F descDecoder sidDecoder control)
      (dhMultiExecCutTarget F descDecoder sidDecoder gen control)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol :=
  ⟨dhMulti_execCut_dummy_witness_of_ddh F descDecoder sidDecoder gen hgen
      (PrimeOrderGroupFamily.ddh_of_controlWithin hDDH hneg),
    dhMulti_emulatesOn_execCut_admissible_of_ddh F descDecoder sidDecoder gen hgen control
      (PrimeOrderGroupFamily.ddh_of_controlWithin hDDH hneg)⟩

end PositiveCoverage

section ForgedRefutations

open Classical in
private theorem one_div_eleven_ne_dyadic (m t : ℕ) : (1 : ℚ) / 11 ≠ (m : ℚ) / 2 ^ t := by
  intro h
  have h11 : 11 ∣ 2 ^ t := by
    refine ⟨m, ?_⟩
    have hq : ((2 ^ t : ℕ) : ℚ) = (11 * m : ℕ) := by
      have hne : (2 ^ t : ℚ) ≠ 0 := by positivity
      field_simp at h
      push_cast
      linarith
    exact_mod_cast hq
  have h2 : 11 ∣ 2 := (by decide : Nat.Prime 11).dvd_of_dvd_pow h11
  revert h2
  decide

private noncomputable abbrev td23Desc : twoSchnorrGroups.Desc := td23

private noncomputable def constGen23 : ℕ → ProbComp twoSchnorrGroups.Desc :=
  fun _ => pure td23Desc

open Classical in
private theorem constGen23_inv_sum (κ : ℕ) :
    ∑' d : twoSchnorrGroups.Desc,
      ((constGen23 κ).eval d).toNNReal * (twoSchnorrGroups.order d : ℝ≥0)⁻¹ = (11 : ℝ≥0)⁻¹ := by
  have hsupp : ∀ d, ((constGen23 κ).eval d).toNNReal = if d = td23Desc then 1 else 0 := fun d => by
    dsimp only [constGen23]
    rw [ProbComp.eval_pure, PMF.pure_apply, eq_comm]
    split_ifs <;> simp
  simp only [hsupp, ite_mul, one_mul, zero_mul]
  rw [tsum_ite_eq]
  rfl

private example (Φ : ℕ → FullRuntimeBudget → RuntimeBudget)
    (ε : ℕ → FullRuntimeBudget → ℝ≥0)
    (hneg : ∀ b, FullRuntimeBudget.IsPolynomial b → Negligible (fun κ => ε κ (b κ))) :
    HasPolyRequestCost UCMultiDHKeyExchange.pPort UCMultiDHKeyExchange.rPort
      (dhMultiKeyCheckEnv twoSchnorrGroups Bool true UCMultiDHKeyExchange.twoGroupDDHCheck) ∧
    (∀ m t : ℕ, (1 : ℚ) / 11 ≠ (m : ℚ) / 2 ^ t) ∧
    ¬ ConcreteEmulates
      (dhMultiExecCutFullConcreteSource twoSchnorrGroups twoDescDecoder Decoder.bool
        UCMultiDHKeyExchange.rPort (fun _ => UCMultiDHKeyExchange.twoDescBits)
        (fun _ => UCMultiDHKeyExchange.twoElemBits)
        (fun _ => UCMultiDHKeyExchange.twoDummyReplyCap))
      (dhMultiExecCutRuntimeTarget twoSchnorrGroups twoDescDecoder Decoder.bool constGen23
        UCMultiDHKeyExchange.rPort (fun _ => UCMultiDHKeyExchange.twoDummyReplyCap))
      (dhMultiReal twoSchnorrGroups constGen23 Bool)
      (fkeGroupMulti twoSchnorrGroups constGen23 Bool).toProtocol Φ ε := by
  refine ⟨hasPolyRequestCost_dhMultiKeyCheckEnv twoSchnorrGroups twoDescDecoder Decoder.bool true
      UCMultiDHKeyExchange.twoGroupDDHCheck,
    one_div_eleven_ne_dyadic,
    not_dhMulti_execCut_concreteEmulates_of_check twoSchnorrGroups twoDescDecoder Decoder.bool
      constGen23 true UCMultiDHKeyExchange.twoGroupDDHCheck
      UCMultiDHKeyExchange.computableInPolyTime_twoGroupDDHCheck
      (by fun_prop) (by fun_prop) (by fun_prop) Φ ε fun budget hpoly _ => ?_⟩
  obtain ⟨κ, hκ⟩ := (((hneg budget hpoly) 0).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 2))).exists
  have hmem23 : td23Desc ∈ (UCMultiDHKeyExchange.sampleTwoGen 0).eval.support := by
    dsimp only [UCMultiDHKeyExchange.sampleTwoGen]
    rw [show ((if (0 : ℕ) % 2 == 0 then td23 else td47) :
          twoSchnorrGroups.Desc) = td23Desc from rfl,
      ProbComp.eval_pure, PMF.support_pure]
    rfl
  refine ⟨κ, fun d hd a b => ?_, fun d hd u v w₁ w₂ h1 h2 => ?_, ?_⟩
  · rw [constGen23, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    exact UCMultiDHKeyExchange.twoGroupDDHCheck_real 0 td23Desc hmem23 a b
  · rw [constGen23, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    exact UCMultiDHKeyExchange.twoGroupDDHCheck_uniq td23Desc u v w₁ w₂ h1 h2
  · rw [constGen23_inv_sum]
    simp only [pow_zero, one_mul] at hκ
    have hκR : (ε κ (budget κ) : ℝ) < 1 / 2 := hκ
    have hlt : (ε κ (budget κ) : ℝ) + (11 : ℝ)⁻¹ < 1 := by linarith
    exact_mod_cast hlt

private example :
    ¬ (dhMultiExecCutSource twoSchnorrGroups twoDescDecoder Decoder.bool
        UCMultiDHKeyExchange.boolPort).Eligible
        UCMultiDHKeyExchange.boolPort UCMultiDHKeyExchange.replayAdv ∧
    ¬ (dhMultiExecCutSource twoSchnorrGroups twoDescDecoder Decoder.bool
        UCMultiDHKeyExchange.rPort).Eligible
        UCMultiDHKeyExchange.rPort UCMultiDHKeyExchange.expReplyAdv ∧
    ¬ (dhMultiCorruptExecCutRuntimeSource twoSchnorrGroups twoDescDecoder Decoder.bool
        UCMultiDHKeyExchange.rPort (fun _ => 1)).tester 0 ⟨⟨1, 1, 1⟩, ⟨1, 1, 1⟩, 0, 0⟩
        UCMultiDHKeyExchange.overlongAdv {0} UCMultiDHKeyExchange.params47Env
        (fun _ => pure []) := by
  refine ⟨fun h => UCMultiDHKeyExchange.not_dhMultiAdversaryAdmissible_replayAdv h.2,
    fun h => UCMultiDHKeyExchange.not_isPPT_expReplyAdv h.1, fun h => ?_⟩
  have hlt : 1 ≤ 0 := h.2.1
  exact absurd hlt (by decide)

end ForgedRefutations

section EchoDoublingSeparation

private def dhDoublingAdv {PIn POut NQ NR : Type} :
    ExecAdversary 2 PIn POut NQ NR (List Bool) (List Bool) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle := fun q _ => pure (q ++ q, PUnit.unit) }

private theorem dhDoublingAdv_cost {PIn POut NQ NR : Type}
    (net : WordPort (RoutedNetQ 2 PIn NQ) (RoutedNetR POut NR)) :
    AdversaryRequestCostBounded net bitsPort
      (dhDoublingAdv (PIn := PIn) (POut := POut) (NQ := NQ) (NR := NR)) := by
  refine ⟨fun _ _ => 0,
    (ComputableInPolyTime.const (encIn := encProd (encPPTParam 2) encBits) 0).polyBounded,
    fun _ _ _ => ?_⟩
  change OracleComp.IsCostBounded _ (pure _) 0
  exact OracleComp.IsCostBounded.pure _ 0

private theorem dhDoublingAdv_steady {PIn POut NQ NR : Type}
    (net : WordPort (RoutedNetQ 2 PIn NQ) (RoutedNetR POut NR)) :
    SteadyAdversaryAdmissible net bitsPort
      (dhDoublingAdv (PIn := PIn) (POut := POut) (NQ := NQ) (NR := NR)) := by
  have _ : ComputableInPolyTime bitsPort.reply encBits encBits := ComputableInPolyTime.id'
  have _ : ComputableInPolyTime bitsPort.queryDecoder.decode encBits encBits :=
    bitsPort.queryDecoder.computableInPolyTime
  refine ⟨⟨{
      codec := fun _ _ => punitWordCodec
      init := by
        dsimp only [dhDoublingAdv, punitWordCodec]
        exact (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
      handle := by
        dsimp only [wordHandle, dhDoublingAdv, punitWordCodec, StateT.run]
        simp only [ProbOracleComp.lowerWith_pure, map_pure]
        change IsOraclePPTOn (Operation := (WordInterface.net net).Channel)
          (encHandlerCall (encPPTParam 2)
            (encFinite (WordInterface.net bitsPort).Channel) encBits)
          (encProd encBits encBits)
          (fun x => pure (x.2.1.2 ++ x.2.1.2, ([] : List Bool)))
        realize_ppt
      normalize := by
        dsimp only [punitWordCodec]
        realize_ppt
      growth := fun _ _ => 0
      growth_poly :=
        (ComputableInPolyTime.const (encIn := encProd (encPPTParam 2) encBits) 0).polyBounded
      preserve := fun _ _ _ _ hr => by
        rcases hr with ⟨_, _, rfl⟩
        dsimp only [punitWordCodec]
        exact Nat.le_add_right _ _ },
      fun _ _ _ => le_rfl⟩,
    ⟨fun _ _ => 0, ComputableInPolyTime.const 0,
      fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩⟩

private theorem dhDoublingAdv_dhAdmissible (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    DhAdversaryAdmissible F descDecoder bitsPort
      (dhDoublingAdv (PIn := KeGroupInput) (POut := F.Desc ⊕ List Bool) (NQ := DhNetQ)
        (NR := DhNetR F)) :=
  ⟨(dhDoublingAdv_steady _).steady,
    ⟨fun _ _ => 0, ComputableInPolyTime.const 0,
      fun _ _ _ _ => by
        dsimp only [dhDoublingAdv, StateT.run]
        exact OracleComp.QueriesSatisfy.pure _⟩⟩

private theorem dhDoublingAdv_compSim_step {PIn POut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (S : ExecAdversary 2 PIn POut NQ₂ NR₂ (RoutedNetQ 2 PIn NQ₁) (RoutedNetR POut NR₁)) :
    ∀ κ C (q : List Bool) s, ∃ s',
      (((compSim S (dhDoublingAdv (PIn := PIn) (POut := POut) (NQ := NQ₁) (NR := NR₁)) κ
        C).handle q).run s) = pure (q ++ q, s') := by
  intro κ C q s
  refine ⟨(PUnit.unit, s.2), ?_⟩
  dsimp only [compSim, Machine.comp, dhDoublingAdv, StateT.run]
  rw [Machine.runFrom_pure, map_pure]
  rfl

private def dhFeedbackEnv {PIn POut : Type} :
    Environment 2 PIn POut (List Bool) (List Bool) := fun κ _ =>
  OracleComp.iterate (κ + 1)
    (fun w : List Bool => queryAdv (In := PIn) (Out := POut) w) [true] >>= fun _ => pure true

private theorem dhFeedbackEnv_isPPT {PIn POut : Type}
    (party : WordPort (Fin 2 × PIn) (Option POut)) :
    (dhFeedbackEnv (PIn := PIn) (POut := POut)).IsPPT party bitsPort := by
  let iE := WordInterface.exec party bitsPort
  let inv (e : EnvParam) (_ : ℕ) (w : List Bool) : Prop := w.length ≤ max 1 e.replyBound
  have _ : ComputableInPolyTime bitsPort.query encBits encBits := ComputableInPolyTime.id'
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      fun p : EnvParam × List Bool =>
        ProbOracleComp.lowerWith iE p.1.replyBound (queryAdv (In := PIn) (Out := POut) p.2) :=
    (iE.isOraclePPTOn_lowerWith_query
      (query := fun p : EnvParam × List Bool => Sum.inr p.2)
      (ComputableInPolyTime.const (encIn := encProd encEnvParam encBits) (iE.channel (Sum.inr [])))
      (ComputableInPolyTime.snd encEnvParam encBits)
      (by realize_ppt : ComputableInPolyTime (fun p : EnvParam × List Bool => p.1.replyBound)
        (encProd encEnvParam encBits) encUnary)).congr fun p _ o t => by
      dsimp only [queryAdv]
      rw [show ⇑(iE.reply (Sum.inr p.2)) = id from rfl, id_map]
  have hloop : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBits fun e : EnvParam =>
      OracleComp.iterate (e.secParam + 1) (fun w : List Bool =>
        ProbOracleComp.lowerWith iE e.replyBound (queryAdv (In := PIn) (Out := POut) w))
        [true] := by
    refine (IsOraclePPTOn.iterateWith_spec
      (input := encEnvParam) (stateEncoding := encBits)
      (count := fun e : EnvParam => e.secParam + 1) (initial := fun _ => [true])
      (by realize_ppt) (ComputableInPolyTime.const [true]) hstep inv
      (fun _ => Nat.le_max_left 1 _) (fun e _ _ _ _ w hw => ?_)
      (size := fun e : EnvParam => max 1 e.replyBound)
      ((by realize_ppt : ComputableInPolyTime (fun e : EnvParam => max 1 e.replyBound)
        encEnvParam encUnary).polyBounded)
      (fun _ _ _ _ hw => hw)).1
    simp only [queryAdv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_query,
      WordInterface.lowerQuery, OracleComp.mem_supportWith_map_iff] at hw
    rcases hw with ⟨bs, ⟨raw, _, rfl⟩, rfl⟩
    dsimp only [inv, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      WordInterface.decodeReply, bitsPort, Decoder.bits]
    exact (List.length_take_le e.replyBound raw).trans (Nat.le_max_right 1 _)
  refine (hloop.map_discard (ComputableInPolyTime.const true)).congr fun e _ o t => ?_
  dsimp only [iE]
  simp only [dhFeedbackEnv, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure,
    map_eq_pure_bind, lowerWith_iterate]

private theorem iterate_succ_left {ι : Type _} {spec : OracleSpec ι} {State : Type _}
    (n : ℕ) (step : State → OracleComp spec State) (w : State) :
    OracleComp.iterate (n + 1) step w = step w >>= OracleComp.iterate n step := by
  induction n generalizing w with
  | zero => simp [OracleComp.iterate]
  | succ n ih =>
    calc OracleComp.iterate (n + 2) step w
        = OracleComp.iterate (n + 1) step w >>= step := rfl
      _ = (step w >>= OracleComp.iterate n step) >>= step := by rw [ih w]
      _ = step w >>= fun w' => (OracleComp.iterate n step w' >>= step) := bind_assoc _ _ _
      _ = step w >>= OracleComp.iterate (n + 1) step := rfl

private theorem mem_support_liftAdversary_doubling {PIn POut NetQ NetR : Type}
    {party : WordPort (Fin 2 × PIn) (Option POut)} {net : WordPort NetQ NetR}
    (A : Adversary 2 (List Bool) (List Bool) NetQ NetR)
    {κ : ℕ} {C : Finset (Fin 2)} {b : ℕ} {w₀ : List Bool}
    {s s' : (A κ C).State} (hs' : (((A κ C).handle w₀).run s) = pure (w₀ ++ w₀, s')) :
    ((w₀ ++ w₀, s'), PUnit.unit) ∈
      (ProbOracleComp.runWith (fun _ _ => pure ([], PUnit.unit))
        (ProbOracleComp.lowerWith (WordInterface.exec party net) b
          (((liftAdversary (Out := POut) (A κ C)).handle (Sum.inr w₀)).run s))
        PUnit.unit).support := by
  have heq : (((liftAdversary (n := 2) (In := PIn) (Out := POut) (A κ C)).handle
      (Sum.inr w₀)).run s) = pure (w₀ ++ w₀, s') := by
    dsimp only [liftAdversary, Machine.liftRight]
    change Machine.liftRightProgram _ (((A κ C).handle w₀).run s) = _
    rw [hs']
    rfl
  rw [heq]
  change (((w₀ ++ w₀, s'), PUnit.unit) : (List Bool × (A κ C).State) × PUnit) ∈
    (ProbOracleComp.runWith (fun _ _ => pure ([], PUnit.unit))
      (ProbOracleComp.lowerWith (WordInterface.exec party net) b
        (pure ((w₀ ++ w₀, s') : List Bool × (A κ C).State))) PUnit.unit).support
  rw [ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
  simp

private theorem two_pow_mul_le_of_repliesFitOn {PIn POut NetQ NetR : Type}
    {party : WordPort (Fin 2 × PIn) (Option POut)} {net : WordPort NetQ NetR}
    (A : Adversary 2 (List Bool) (List Bool) NetQ NetR)
    (hstep : ∀ κ C q s, ∃ s', (((A κ C).handle q).run s) = pure (q ++ q, s'))
    {κ : ℕ} {C : Finset (Fin 2)} {b cap : ℕ} :
    ∀ (t : ℕ) (w₀ : List Bool) (s : (liftAdversary (Out := POut) (A κ C)).State),
      RepliesFitOn (liftAdversary (Out := POut) (A κ C))
        (WordInterface.exec party net) (WordInterface.exec party bitsPort)
        b cap (fun _ _ => pure ([], PUnit.unit))
        (OracleComp.iterate (t + 1) (fun w : List Bool => queryAdv w) w₀ >>=
          fun _ => pure true)
        s PUnit.unit →
      2 ^ (t + 1) * w₀.length ≤ cap := by
  intro t
  induction t with
  | zero =>
    intro w₀ s hfit
    rw [iterate_succ_left, bind_assoc] at hfit
    cases hfit with
    | query hq _ =>
      obtain ⟨s', hs'⟩ := hstep κ C w₀ s
      have hlen := hq _ (mem_support_liftAdversary_doubling A hs')
      simpa [WordInterface.exec, WordInterface.sum, WordInterface.net, bitsPort,
        List.length_append, two_mul] using hlen
  | succ t ih =>
    intro w₀ s hfit
    rw [iterate_succ_left, bind_assoc] at hfit
    cases hfit with
    | query _ hcont =>
      obtain ⟨s', hs'⟩ := hstep κ C w₀ s
      have ihb := ih (w₀ ++ w₀) s' (hcont _ (mem_support_liftAdversary_doubling A hs'))
      have hpow : 2 ^ (t + 1 + 1) * w₀.length =
          2 ^ (t + 1) * (w₀.length + w₀.length) := by ring
      rw [hpow]
      simpa [List.length_append] using ihb

private theorem not_adversaryCap_dhFeedbackEnv {PIn POut NetQ NetR : Type}
    {party : WordPort (Fin 2 × PIn) (Option POut)} {net : WordPort NetQ NetR}
    (A : Adversary 2 (List Bool) (List Bool) NetQ NetR)
    (hstep : ∀ κ C q s, ∃ s', (((A κ C).handle q).run s) = pure (q ++ q, s'))
    (C : Finset (Fin 2)) :
    ¬ AdversaryCap party net bitsPort A C dhFeedbackEnv := by
  intro ⟨cap, hcapPoly, hreach⟩
  have hfn : ComputableInPolyTime (fun κ => cap ⟨κ, 0, []⟩) encUnary encUnary :=
    hcapPoly.comp (by realize_ppt)
  obtain ⟨c, d, hc⟩ := hfn.polyBounded.exists_le
  obtain ⟨κ, hκ⟩ := (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow
    (c : ℝ) d (by norm_num : (1 : ℝ) < 2)).exists
  obtain ⟨s₀, hs₀⟩ := PMF.support_nonempty ((A κ C).init.eval)
  have hle := two_pow_mul_le_of_repliesFitOn A hstep κ [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ _ => pure ([], PUnit.unit)) PUnit.unit s₀ hs₀)
  have hpow : (2 : ℝ) ^ κ ≤ (cap ⟨κ, 0, []⟩ : ℝ) := by
    have : 2 ^ κ ≤ cap ⟨κ, 0, []⟩ := (Nat.pow_le_pow_right (by decide) (Nat.le_succ κ)).trans
      (by simpa using hle)
    exact_mod_cast this
  have hcκ : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by simpa using hc κ
  have hcR : (cap ⟨κ, 0, []⟩ : ℝ) ≤ (c : ℝ) * ((κ : ℝ) + 1) ^ d := by exact_mod_cast hcκ
  linarith

private example (C : Finset (Fin 2)) :
    let gen := UCMultiDHKeyExchange.sampleTwoGen
    let A : ExecAdversary 2 KeGroupInput (twoSchnorrGroups.Desc ⊕ List Bool) DhNetQ
      (DhNetR twoSchnorrGroups) (List Bool) (List Bool) := dhDoublingAdv
    let S := compSim (dhSim twoSchnorrGroups) A
    (dhTarget twoSchnorrGroups twoDescDecoder (List Bool) (List Bool)).Tests
      UCDHKeyExchangePPT.pPort bitsPort S C dhFeedbackEnv ∧
    ¬ (dhExecCutTarget twoSchnorrGroups twoDescDecoder gen bitsPort).Tests
      UCDHKeyExchangePPT.pPort bitsPort S C dhFeedbackEnv ∧
    ¬ (dhExecCutSource twoSchnorrGroups twoDescDecoder bitsPort).Tests
      UCDHKeyExchangePPT.pPort bitsPort A C dhFeedbackEnv := by
  intro gen A S
  have hgen := UCMultiDHKeyExchange.isPPTOn_sampleTwoGen
  have hTgt : (dhTarget twoSchnorrGroups twoDescDecoder (List Bool) (List Bool)).Tests
      UCDHKeyExchangePPT.pPort bitsPort S C dhFeedbackEnv :=
    ⟨dhFeedbackEnv_isPPT UCDHKeyExchangePPT.pPort, trivial⟩
  have hNoCut : ¬ (dhExecCutTarget twoSchnorrGroups twoDescDecoder gen bitsPort).Tests
      UCDHKeyExchangePPT.pPort bitsPort S C dhFeedbackEnv := by
    intro h
    dsimp only [dhExecCutTarget] at h
    rw [Profile.tests_execCut_iff] at h
    exact not_adversaryCap_dhFeedbackEnv S (dhDoublingAdv_compSim_step _) C h.2.1
  refine ⟨hTgt, hNoCut, fun hSrc => ?_⟩
  have hcap := (execCap_dhReal_of_cost twoSchnorrGroups twoDescDecoder gen hgen
    ⟨(dhDoublingAdv_steady UCDHKeyExchangePPT.rPort).steady.choose⟩
    (dhDoublingAdv_cost UCDHKeyExchangePPT.rPort) C dhFeedbackEnv hSrc.2).1
  exact not_adversaryCap_dhFeedbackEnv A (fun _ _ q s => ⟨s, rfl⟩) C hcap

private example (C : Finset (Fin 2)) :
    let gen := UCMultiDHKeyExchange.sampleTwoGen
    let A : ExecAdversary 2 (SubSessionInput Bool KeGroupInput)
      (twoSchnorrGroups.Desc ⊕ List Bool) (DhMultiNetQ Bool) (DhNetR twoSchnorrGroups)
      (List Bool) (List Bool) := dhDoublingAdv
    let S := compSim (dhMultiSim twoSchnorrGroups Bool) A
    (dhMultiTarget twoSchnorrGroups twoDescDecoder Decoder.bool (List Bool) (List Bool)).Tests
      UCMultiDHKeyExchange.pPort bitsPort S C dhFeedbackEnv ∧
    ¬ (dhMultiExecCutTarget twoSchnorrGroups twoDescDecoder Decoder.bool gen bitsPort).Tests
      UCMultiDHKeyExchange.pPort bitsPort S C dhFeedbackEnv ∧
    ¬ (dhMultiExecCutSource twoSchnorrGroups twoDescDecoder Decoder.bool bitsPort).Tests
      UCMultiDHKeyExchange.pPort bitsPort A C dhFeedbackEnv := by
  intro gen A S
  have hgen := UCMultiDHKeyExchange.isPPTOn_sampleTwoGen
  have hTgt :
      (dhMultiTarget twoSchnorrGroups twoDescDecoder Decoder.bool (List Bool) (List Bool)).Tests
        UCMultiDHKeyExchange.pPort bitsPort S C dhFeedbackEnv :=
    ⟨dhFeedbackEnv_isPPT UCMultiDHKeyExchange.pPort, trivial⟩
  have hNoCut : ¬ (dhMultiExecCutTarget twoSchnorrGroups twoDescDecoder Decoder.bool gen
      bitsPort).Tests UCMultiDHKeyExchange.pPort bitsPort S C dhFeedbackEnv := by
    intro h
    dsimp only [dhMultiExecCutTarget] at h
    rw [Profile.tests_execCut_iff] at h
    exact not_adversaryCap_dhFeedbackEnv S (dhDoublingAdv_compSim_step _) C h.2.1
  refine ⟨hTgt, hNoCut, fun hSrc => ?_⟩
  have hcap := (execCap_dhMultiReal_of_cost twoSchnorrGroups twoDescDecoder Decoder.bool gen hgen
    ⟨(dhDoublingAdv_steady _).steady.choose⟩ (dhDoublingAdv_cost _) C dhFeedbackEnv hSrc.2).1
  exact not_adversaryCap_dhFeedbackEnv A (fun _ _ q s => ⟨s, rfl⟩) C hcap

private example (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    (gen : ℕ → ProbComp F.Desc) (hgen : IsPPTOn encUnary F.encDesc gen)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun κ => (gen κ).eval)) (C : Finset (Fin 2)) :
    let A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F)
      (List Bool) (List Bool) := dhDoublingAdv
    let S := compSim (dhSim F) A
    ¬ (dhSource F descDecoder bitsPort).Tests (keGroupPartyPort F descDecoder)
      bitsPort A C dhFeedbackEnv ∧
    (dhTarget F descDecoder (List Bool) (List Bool)).Tests (keGroupPartyPort F descDecoder)
      bitsPort S C dhFeedbackEnv ∧
    ¬ (dhExecCutTarget F descDecoder gen bitsPort).Tests (keGroupPartyPort F descDecoder)
      bitsPort S C dhFeedbackEnv ∧
    ¬ (dhExecCutSource F descDecoder bitsPort).Tests (keGroupPartyPort F descDecoder)
      bitsPort A C dhFeedbackEnv := by
  intro A S
  have hw := dh_execCut_witness_of_ddh F descDecoder gen hgen bitsPort hddh A
    ⟨⟨(dhDoublingAdv_dhAdmissible F descDecoder).steady.choose⟩,
      dhDoublingAdv_dhAdmissible F descDecoder⟩
  have hNoSrc : ¬ (dhSource F descDecoder bitsPort).Tests (keGroupPartyPort F descDecoder)
      bitsPort A C dhFeedbackEnv :=
    fun hSrc => not_adversaryCap_dhFeedbackEnv A (fun _ _ q s => ⟨s, rfl⟩) C hSrc.2
  have hNoCut : ¬ (dhExecCutTarget F descDecoder gen bitsPort).Tests
      (keGroupPartyPort F descDecoder) bitsPort S C dhFeedbackEnv := by
    intro h
    dsimp only [dhExecCutTarget] at h
    rw [Profile.tests_execCut_iff] at h
    exact not_adversaryCap_dhFeedbackEnv S (dhDoublingAdv_compSim_step _) C h.2.1
  exact ⟨hNoSrc, ⟨dhFeedbackEnv_isPPT _, trivial⟩, hNoCut,
    fun hSrc => hNoCut (hw.carry C dhFeedbackEnv hSrc)⟩

private example (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID)
    (gen : ℕ → ProbComp F.Desc) (hgen : IsPPTOn encUnary F.encDesc gen)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun κ => (gen κ).eval)) (C : Finset (Fin 2)) :
    let A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) (List Bool) (List Bool) := dhDoublingAdv
    let S := compSim (dhMultiSim F SID) A
    (dhMultiTarget F descDecoder sidDecoder (List Bool) (List Bool)).Tests
      (keGroupMultiPartyPort F descDecoder sidDecoder) bitsPort S C dhFeedbackEnv ∧
    ¬ (dhMultiExecCutTarget F descDecoder sidDecoder gen bitsPort).Tests
      (keGroupMultiPartyPort F descDecoder sidDecoder) bitsPort S C dhFeedbackEnv ∧
    ¬ (dhMultiExecCutSource F descDecoder sidDecoder bitsPort).Tests
      (keGroupMultiPartyPort F descDecoder sidDecoder) bitsPort A C dhFeedbackEnv := by
  intro A S
  have hw := dhMulti_execCut_witness_of_ddh F descDecoder sidDecoder gen hgen bitsPort hddh A
    ⟨⟨(dhDoublingAdv_steady _).steady.choose⟩, dhDoublingAdv_steady _⟩
  have hNoCut : ¬ (dhMultiExecCutTarget F descDecoder sidDecoder gen bitsPort).Tests
      (keGroupMultiPartyPort F descDecoder sidDecoder) bitsPort S C dhFeedbackEnv := by
    intro h
    dsimp only [dhMultiExecCutTarget] at h
    rw [Profile.tests_execCut_iff] at h
    exact not_adversaryCap_dhFeedbackEnv S (dhDoublingAdv_compSim_step _) C h.2.1
  exact ⟨⟨dhFeedbackEnv_isPPT _, trivial⟩, hNoCut,
    fun hSrc => hNoCut (hw.carry C dhFeedbackEnv hSrc)⟩

end EchoDoublingSeparation

end CslibFrontierTests.Crypto.UCDHKeyExchangeExecCut

/-!
## Push-semantics (`UC.TypedPush`) DHKE witnesses

Concrete witnesses on `twoSchnorrGroups` (`twoDescDecoder`) and unbounded `schnorrDecodableGroups`
at `d23` (constant setups fail DDH; used only for budget, completion, and sharpness checks).
-/
namespace CslibFrontierTests.Crypto.UCDHKeyExchangeTypedPush

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open TypedPush (ucTypedPushSystem ucPullBridgeFuel extBounded_of_total)
open CslibFrontierTests.Crypto.UCDHKeyExchange (d23 td23 twoDescDecoder twoSchnorrGroups)

private example :
    let F := twoSchnorrGroups
    let gD : ℕ → ProbComp F.Desc := fun _ => pure td23
    let A1 := dummyAdversary 2 DhRealQ (DhRealR F)
    let rR1 := TypedPush.run (ucTypedPushSystem (dhReal F gD) A1 {0}
      (TypedPush.repeatPushProbeEnv (.inr (.inl ())) 1) 2) [] 5
    let rI1 := TypedPush.run (ucTypedPushSystem (fkeGroup F gD).toProtocol (compSim (dhSim F) A1)
      {0} (TypedPush.repeatPushProbeEnv (.inr (.inl ())) 1) 2) [] 9
    (dhSource F twoDescDecoder (dhRealNetPort F twoDescDecoder)).Eligible
        (dhRealNetPort F twoDescDecoder) A1 ∧ rR1.IsQueryBounded 73 ∧ rI1.IsQueryBounded 311 ∧
      (rR1.eval none = 0 ∧ rI1.eval none = 0) ∧ rR1.eval = rI1.eval := by
  intro F gD A1
  have hord : ∀ d ∈ (gD 2).eval.support, (Encoding.encNat (F.order d)).length ≤ 4 := fun d hd =>
    ((PMF.mem_support_pure_iff (a := td23) (a' := d)).mp hd) ▸
      show (Encoding.encNat 11).length ≤ 4 by decide
  have hA1 : (A1 2 {0}).IsBounded 1 := Machine.isBounded_id _
  have hZ1 := TypedPush.repeatPushProbeEnv_isQueryBounded (n := 2) (In := KeGroupInput)
    (Out := F.Desc ⊕ List Bool) (AdvR := DhRealR F) (.inr (.inl ()) : DhRealQ) 1 2 []
  exact ⟨dhSource_eligible_dummy F twoDescDecoder,
    (isQueryBounded_run_dhReal_typedPush F (.pure td23 0) hord hA1 hZ1 5).mono (by decide),
    (isQueryBounded_run_fkeGroup_dhSim_typedPush F (.pure td23 0) hord hA1 hZ1 9).mono (by decide),
    dh_typedPush_none_eq_zero F gD A1 _ 2 [] {0} (extBounded_of_total hZ1) hA1.isExtQueryBounded
      (by decide) (by decide),
    eval_run_dh_typedPush_eq_of_nonempty F gD A1 _ 2 [] (Finset.singleton_nonempty 0)
      (extBounded_of_total hZ1) hA1.isExtQueryBounded (by decide) (by decide)⟩

private example :
    let F := schnorrDecodableGroups
    let gD : ℕ → ProbComp F.Desc := fun _ => pure d23
    let w := F.encode d23 (F.generator d23)
    let A1 := dummyAdversary 2 DhRealQ (DhRealR F)
    (TypedPush.run (ucTypedPushSystem (fkeGroup F gD).toProtocol (compSim (dhSim F) A1) {0}
      (TypedPush.repeatPushProbeEnv (.inr (.inl ())) 1) 2) [] 9).IsQueryBounded 311 ∧
    (TypedPush.run (ucTypedPushSystem (dhReal F gD) A1 ∅
      (TypedPush.repeatPushProbeEnv (.inr (.inl ())) 2) 0) [] 8).eval = PMF.pure none ∧
    (TypedPush.run (ucTypedPushSystem (dhReal F gD) A1 ∅
      (TypedPush.repeatPushProbeEnv (.inr (.inl ())) 2) 0) [] 9).eval = PMF.pure (some true) ∧
    Game.advantage (TypedPush.exec (ucTypedPushSystem (dhReal F gD) A1 {0}
        (dhCorruptReleaseEnv F w 1) 0) [] 9).eval
      (TypedPush.exec (ucTypedPushSystem (fkeGroup F gD).toProtocol (dhSim F) {0}
        (dhCorruptReleaseEnv F w 1) 0) [] 9).eval = 1 ∧
    Game.advantage (TypedPush.exec (ucTypedPushSystem (dhReal F gD) A1 {0}
        (dhCorruptReleaseEnv F w 2) 0) [] (ucPullBridgeFuel 3 2)).eval
      (TypedPush.exec (ucTypedPushSystem (fkeGroup F gD).toProtocol (dhSim F) {0}
        (dhCorruptReleaseEnv F w 2) 0) [] (ucPullBridgeFuel 3 2)).eval = 1 := by
  have hord : ∀ d ∈ (pure d23 : ProbComp schnorrDecodableGroups.Desc).eval.support,
      (Encoding.encNat (schnorrDecodableGroups.order d)).length ≤ 4 := fun d h => by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
    subst h
    exact show (Encoding.encNat 11).length ≤ 4 by decide
  have hw : ∀ d ∈ (pure d23 : ProbComp schnorrDecodableGroups.Desc).eval.support,
      schnorrDecodableGroups.isElem (d, schnorrDecodableGroups.encode d23
        (schnorrDecodableGroups.generator d23)) = true := fun d h => by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
    subst h
    exact schnorrDecodableGroups.isElem_encode d23 _
  exact ⟨(isQueryBounded_run_fkeGroup_dhSim_typedPush schnorrDecodableGroups (.pure d23 0) hord
      (Machine.isBounded_id _) (TypedPush.repeatPushProbeEnv_isQueryBounded _ 1 2 []) 9).mono
      (by decide),
    (TypedPush.eval_run_repeatPushProbeEnv_dummy _ ∅ _ 0 [] 2).1 8 (by decide),
    (TypedPush.eval_run_repeatPushProbeEnv_dummy _ ∅ _ 0 [] 2).2 9 (by decide),
    advantage_dh_typedPush_corruptRelease_eq_one _ _ _ 1 0 [] hw (by decide) (by decide),
    advantage_dh_typedPush_corruptRelease_eq_one _ _ _ 2 0 [] hw (by decide) (by decide)⟩

end CslibFrontierTests.Crypto.UCDHKeyExchangeTypedPush
