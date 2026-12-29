/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily
public import CslibFrontier.Languages.Probabilistic.BitString.UniformBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Randomized Uniform Circuit-Family Ideal SFE with Abort

Original library infrastructure (no cited theorem) defining the `n`-party ideal functionality
`fsfeRandCircuitFamily n wIn wRand wOut C` for secure function evaluation with abort of a
`κ`-indexed family of *randomized* De Morgan Boolean circuits
`C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)`. The last `wRand κ`
input wires carry a uniform random tape that the functionality draws itself, once, after all `n`
parties have submitted. It extends the deterministic `fsfeCircuitFamily`, whose party and backdoor
ports, state, and codec it reuses; `fsfe` itself adapts [BonehShoup2023], v0.6, §23.5.3, printed
pp. 1043–1044.

## Functionality box (textbook style)

```text
+---------------------------------------------------------------------------------+
| Ideal Functionality fsfeRandCircuitFamily n wIn wRand wOut C                    |
| Parties: i : Fin n. Static Cset routed externally via corruptRouter Cset.       |
| Init:    base := initial fsfeCircuitFamily state for kappa,                     |
|          tape := 0^(wRand kappa) (placeholder, never read).                     |
+---------------------------------------------------------------------------------+
| Party i -- SFEInput.input val / query  (val : List Bool):                       |
|   input val: write-once submission of val as in fsfeCircuitFamily (wrong        |
|              lengths and later inputs are no-ops). If this submission completes |
|              the inputs, draw tape uniformly from {0,1}^(wRand kappa).          |
|              Return none.                                                       |
|   query:     return base.sfe.partyOutput applied to C kappa on (inputs, tape).  |
| Backdoor -- SFEBackdoor.query / deliver i / abort:                              |
|   As in fsfeCircuitFamily. The tape is not leaked.                              |
+---------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Model boundary and design notes

* **Placeholder tape.** The state growth allowed by a strict-PPT certificate
  (`Cslib.Crypto.Protocols.UC.IdealFunctionality.IsPPT`) may depend on the activating request but
  not on `κ`. The tape therefore has its full length from the start, filled with `false`, and the
  completing submission overwrites it in place. Polls answer from the tape only once every input is
  present (and for `n = 0` no party exists to poll), so the placeholder is never observed.
* **Exact coins.** `Cslib.BitString.uniformBits` is an exact uniform word sampler, so no rounding
  error enters.
* **Scope.** `n` is a fixed constant, corruption is static, and all certificates concern the
  uniform strict-PPT word-port model of this library (`#1212`, `#5285`).
* **Uniformity premises.** `fsfeRandCircuitFamily_isPPT` assumes that the input width, the tape
  width, and the circuit code are polynomial-time computable from unary `κ`. The output width needs
  no premise (`computable_wOut_of_code`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.randCircuitEval`: a party's output word of a circuit on all inputs and
  a tape.
* `Cslib.Crypto.Protocols.UC.RandSFEFamilyState`, `Cslib.Crypto.Protocols.UC.SFEFamilyState.submit`,
  `Cslib.Crypto.Protocols.UC.RandSFEFamilyState.inputWith`,
  `Cslib.Crypto.Protocols.UC.RandSFEFamilyState.input`,
  `Cslib.Crypto.Protocols.UC.RandSFEFamilyState.backdoor`: state and activations.
* `Cslib.Crypto.Protocols.UC.fsfeRandCircuitFamily`: the ideal functionality.
* `Cslib.Crypto.Protocols.UC.encRandSFEFamilyState`,
  `Cslib.Crypto.Protocols.UC.randSFEFamilyStateDecoder`: binary state codec.

## Main results

* `Cslib.Crypto.Protocols.UC.length_randCircuitEval`: exact output width of `randCircuitEval`.
* `Cslib.Crypto.Protocols.UC.RandSFEFamilyState.isPPTOn_inputWith`,
  `Cslib.Crypto.Protocols.UC.RandSFEFamilyState.isPPTOn_input`,
  `Cslib.Crypto.Protocols.UC.RandSFEFamilyState.isPPT_of_inputWith`,
  `Cslib.Crypto.Protocols.UC.fsfeRandCircuitFamily_isPPT`: shared and circuit-family uniform strict
  PPT.
* `Cslib.Crypto.Protocols.UC.fsfeRandCircuitFamily_replyCap`: polynomial bound on every reply of an
  execution, for every corruption set and environment.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6,
  §23.5.3: ideal secure function evaluation.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1: randomized functionalities evaluated on a joint random tape.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM

/-- Output word of party `i` when the circuit `C` is evaluated on the concatenated inputs `x`
followed by the random tape `tape`. -/
@[expose] def randCircuitEval (n wIn wRand wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn + wRand) (n * wOut))
    (tape : List Bool) (x : Fin n → List Bool) (i : Fin n) : List Bool :=
  BitString.listBlock wOut
    (Cslib.Complexity.evalCircuitOutputs C.code ((List.ofFn x).flatten ++ tape)) i.val

/-- Every party's output word has the declared output width. -/
@[simp] theorem length_randCircuitEval (n wIn wRand wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn + wRand) (n * wOut))
    (tape : List Bool) (x : Fin n → List Bool) (i : Fin n) :
    (randCircuitEval n wIn wRand wOut C tape x i).length = wOut := by
  have hi : (i.val + 1) * wOut ≤ n * wOut := Nat.mul_le_mul_right wOut i.isLt
  simp only [randCircuitEval, BitString.listBlock, Cslib.Complexity.evalCircuitOutputs,
    evalOutputs, Circuit.code, List.length_take, List.length_drop, List.length_map,
    List.length_ofFn]
  rw [Nat.add_mul, Nat.one_mul] at hi
  omega

/-- State of `fsfeRandCircuitFamily`: the state of the deterministic functionality and the random
tape. -/
structure RandSFEFamilyState (n : ℕ) : Type where
  /-- Submissions, deliveries, abort flag, and security parameter. -/
  base : SFEFamilyState n := {}
  /-- Random tape: a placeholder of the right length until all inputs are present. -/
  tape : List Bool := []

/-- The state change of a submission in `fsfeCircuitFamily`, delegating to
`SFEFamilyState.inputWith`: a word of length `wIn κ` fills the write-once input slot of party `i`,
and any other word is ignored. It does not involve the circuit. -/
@[expose] def SFEFamilyState.submit {n : ℕ} (wIn : ℕ → ℕ) (i : Fin n) (val : List Bool)
    (s : SFEFamilyState n) : SFEFamilyState n :=
  (SFEFamilyState.inputWith wIn (fun _ _ _ => []) i (.input val) s).2

/-- Party activation of randomized secure function evaluation with abort, with outputs given by
`eval κ tape : (Fin n → List Bool) → Fin n → List Bool`. The submission that completes the inputs
draws a uniform tape of the stored length; a poll returns `SFEState.partyOutput`. -/
@[expose] def RandSFEFamilyState.inputWith {n : ℕ} (wIn : ℕ → ℕ)
    (eval : ℕ → List Bool → (Fin n → List Bool) → Fin n → List Bool)
    (i : Fin n) (x : SFEInput (List Bool)) (s : RandSFEFamilyState n) :
    ProbComp (Option (SFEOutput (List Bool)) × RandSFEFamilyState n) :=
  match x with
  | .input val =>
    let b := s.base.submit wIn i val
    if !s.base.sfe.allSubmitted && b.sfe.allSubmitted then
      (fun r => (none, { base := b, tape := r })) <$> BitString.uniformBits s.tape.length
    else pure (none, { s with base := b })
  | .query =>
    pure (s.base.sfe.partyOutput (eval s.base.secParam s.tape) i, s)

/-- `RandSFEFamilyState.inputWith` on `.input val` records `val` via `SFEFamilyState.submit` and
draws a fresh uniform tape of length `s.tape.length` iff this submission completes all inputs. -/
@[simp] theorem RandSFEFamilyState.inputWith_input {n : ℕ} (wIn : ℕ → ℕ)
    (eval : ℕ → List Bool → (Fin n → List Bool) → Fin n → List Bool)
    (i : Fin n) (val : List Bool) (s : RandSFEFamilyState n) :
    RandSFEFamilyState.inputWith wIn eval i (.input val) s =
      let b := s.base.submit wIn i val
      if !s.base.sfe.allSubmitted && b.sfe.allSubmitted then
        (fun r => (none, { base := b, tape := r })) <$> BitString.uniformBits s.tape.length
      else pure (none, { s with base := b }) := rfl

/-- `RandSFEFamilyState.inputWith` on `.query` returns `SFEState.partyOutput` without changing `s`.
-/
@[simp] theorem RandSFEFamilyState.inputWith_query {n : ℕ} (wIn : ℕ → ℕ)
    (eval : ℕ → List Bool → (Fin n → List Bool) → Fin n → List Bool)
    (i : Fin n) (s : RandSFEFamilyState n) :
    RandSFEFamilyState.inputWith wIn eval i .query s =
      pure (s.base.sfe.partyOutput (eval s.base.secParam s.tape) i, s) := rfl

/-- Party activation of `fsfeRandCircuitFamily`, instantiating `RandSFEFamilyState.inputWith` at
`randCircuitEval`. The submission that completes the inputs draws a uniform tape of the stored
length; a poll evaluates the circuit on the inputs and the tape. -/
@[expose] def RandSFEFamilyState.input {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (i : Fin n) (x : SFEInput (List Bool)) (s : RandSFEFamilyState n) :
    ProbComp (Option (SFEOutput (List Bool)) × RandSFEFamilyState n) :=
  RandSFEFamilyState.inputWith wIn
    (fun κ tape => randCircuitEval n (wIn κ) (wRand κ) (wOut κ) (C κ) tape) i x s

/-- Backdoor activation of `fsfeRandCircuitFamily`: that of `fsfeCircuitFamily`, with the tape
neither changed nor leaked. -/
@[expose] def RandSFEFamilyState.backdoor {n : ℕ} (q : SFEBackdoor n) (s : RandSFEFamilyState n) :
    SFEBackdoorReply n × RandSFEFamilyState n :=
  let r := SFEFamilyState.backdoor q s.base
  (r.1, { s with base := r.2 })

/-- Ideal `n`-party secure function evaluation with abort for a `κ`-indexed family `C` of
randomized circuits. The last `wRand κ` input wires carry a uniform tape, which the functionality
draws when the last input arrives. -/
@[expose] def fsfeRandCircuitFamily (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) :
    IdealFunctionality n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) where
  State := RandSFEFamilyState n
  init κ _ := pure { base := { secParam := κ }, tape := List.replicate (wRand κ) false }
  onInput i x s := RandSFEFamilyState.input wIn wRand wOut C i x s
  onBackdoor q s := pure (RandSFEFamilyState.backdoor q s)

/-- Binary codec of `RandSFEFamilyState`, extending that of `SFEFamilyState` by the tape. -/
dec_structure encRandSFEFamilyState randSFEFamilyStateDecoder (n : ℕ) : RandSFEFamilyState n where
  base : (sfeFamilyStateDecoder n),
  tape : Decoder.bits

section PolyTime

open ComputableInPolyTime

private theorem isPPTOn_randSFE_input_submit {n : ℕ} [NeZero n] {α : Type} {encIn : α ↪ List Bool}
    {wIn : ℕ → ℕ} (hwIn : ComputableInPolyTime wIn encUnary encNat)
    (eval : ℕ → List Bool → (Fin n → List Bool) → Fin n → List Bool)
    {s : α → RandSFEFamilyState n} {idx : α → Fin n} {val : α → List Bool}
    (hs : ComputableInPolyTime s encIn (encRandSFEFamilyState n))
    (hidx : ComputableInPolyTime idx encIn (encFinEnum (Fin n)))
    (hval : ComputableInPolyTime val encIn encBits) :
    IsPPTOn encIn (encProd (sfeFamilyPartyPort n).reply (encRandSFEFamilyState n))
      (fun a => RandSFEFamilyState.inputWith wIn eval (idx a) (.input (val a)) (s a)) := by
  have hb := encRandSFEFamilyState_base_polyTime n hs
  have ht := encRandSFEFamilyState_tape_polyTime n hs
  have hin : ComputableInPolyTime (fun a => SFEInput.input (val a)) encIn
      sfeFamilyInputPort.query := ((optionSome encBits).comp hval).of_enc_eq fun _ => rfl
  have hb' := ((SFEFamilyState.computable_inputWith n hwIn (eval := fun _ _ _ => [])
    (fun _ => const [])).comp ((hidx.prod hin).prod hb)).snd'
  have hall := computable_sfe_allSubmitted (encSFEFamilyState_sfe_polyTime n hb)
  have hall' := computable_sfe_allSubmitted (encSFEFamilyState_sfe_polyTime n hb')
  have hmk := (const (encOut := (sfeFamilyPartyPort n).reply) none).prod
    (encRandSFEFamilyState_mk_polyTime n (hb'.comp (fst encIn encBits)) (snd encIn encBits))
  have hsamp := (ComputableInPolyTime.uniformBits (length_bits.comp ht)).map_with
    (f := fun a r => ((none : Option (SFEOutput (List Bool))),
      ({ base := (s a).base.submit wIn (idx a) (val a), tape := r } : RandSFEFamilyState n))) hmk
  have hpure := ((const (encOut := (sfeFamilyPartyPort n).reply) none).prod
    (encRandSFEFamilyState_mk_polyTime n hb' ht)).isPPTOn
  exact IsPPTOn.cond (by realize_ppt) hsamp hpure

private theorem computable_randCircuitEval {n : ℕ} [NeZero n] {wIn wRand wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)}
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) (i : Fin n) :
    ComputableInPolyTime
      (fun ((κ, tape), x) => randCircuitEval n (wIn κ) (wRand κ) (wOut κ) (C κ) tape x i)
      (encProd (encProd encUnary encBits) (encFinFn n encBits)) encBits := by
  have hpair := fst (encProd encUnary encBits) (encFinFn n encBits)
  have hκ := hpair.fst'
  have hx := snd (encProd encUnary encBits) (encFinFn n encBits)
  have heval := Cslib.Complexity.computableInPolyTime_evalCircuitOutputs (hC.comp hκ)
    ((bitsFlatten (ofFn_finFn hx)).bitsAppend hpair.snd')
  have hw := (computable_wOut_of_code n hC).comp hκ
  exact (bitsTakeWithInput (bitsDropWithInput heval (unary_mul' (const i.val) hw)) hw).of_enc_eq
    fun ⟨⟨_, _⟩, _⟩ => rfl

private theorem computable_randSFE_query {n : ℕ} [NeZero n] {α : Type} {encIn : α ↪ List Bool}
    {eval : ℕ → List Bool → (Fin n → List Bool) → Fin n → List Bool}
    (heval : ∀ i, ComputableInPolyTime (fun ((κ, tape), x) => eval κ tape x i)
      (encProd (encProd encUnary encBits) (encFinFn n encBits)) encBits)
    {s : α → RandSFEFamilyState n} {idx : α → Fin n}
    (hs : ComputableInPolyTime s encIn (encRandSFEFamilyState n))
    (hidx : ComputableInPolyTime idx encIn (encFinEnum (Fin n))) :
    ComputableInPolyTime
      (fun a => (s a).base.sfe.partyOutput (eval (s a).base.secParam (s a).tape) (idx a))
      encIn (sfeFamilyPartyPort n).reply := by
  have hb := encRandSFEFamilyState_base_polyTime n hs
  have ht := encSFEFamilyState_sfe_polyTime n hb
  have hins := encSFEBitsState_inputs_polyTime n ht
  have hx := finFn fun j => (optionGetD encBits).comp
    (((finFn_apply (encSilentOption encBits) j).comp hins).prod (const []))
  have harg := ((encSFEFamilyState_secParam_polyTime n hb).prod
    (encRandSFEFamilyState_tape_polyTime n hs)).prod hx
  have hev := hidx.finite_cases fun i => (heval i).comp harg
  have hdel := computable_bitString_apply (encSFEBitsState_delivered_polyTime n ht) hidx
  have hout := (optionSome (encSilentOption encBits)).comp ((optionSome encBits).comp hev)
  refine (hdel.ite' ((computable_sfe_allSubmitted ht).ite' hout (const none))
    ((encSFEBitsState_aborted_polyTime n ht).ite' (const (some none)) (const none))).of_enc_eq
    fun a => ?_
  dsimp only [SFEState.partyOutput, SFEState.eval?]
  by_cases hsome : ∀ j : Fin n, ((s a).base.sfe.inputs j).isSome
  · rw [dite_eq_left hsome, (SFEState.allSubmitted_eq_true _).mpr hsome]
    simp only [Option.get_eq_getD (fallback := [])]
    split_ifs <;> rfl
  · rw [dite_eq_right hsome,
      Bool.eq_false_iff.mpr fun h => hsome ((SFEState.allSubmitted_eq_true _).mp h)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rfl

/-- `RandSFEFamilyState.inputWith` is strict PPT in the binary codecs of the party port and of the
state whenever `wIn` and every party's evaluation map `eval` are polynomial-time computable. -/
theorem RandSFEFamilyState.isPPTOn_inputWith (n : ℕ) [NeZero n] {wIn : ℕ → ℕ}
    {eval : ℕ → List Bool → (Fin n → List Bool) → Fin n → List Bool}
    (hwIn : ComputableInPolyTime wIn encUnary encNat)
    (heval : ∀ i, ComputableInPolyTime (fun ((κ, tape), x) => eval κ tape x i)
      (encProd (encProd encUnary encBits) (encFinFn n encBits)) encBits) :
    IsPPTOn (encProd (sfeFamilyPartyPort n).query (encRandSFEFamilyState n))
      (encProd (sfeFamilyPartyPort n).reply (encRandSFEFamilyState n))
      (fun ((i, x), s) => RandSFEFamilyState.inputWith wIn eval i x s) := by
  let encIn := encProd (sfeFamilyPartyPort n).query (encRandSFEFamilyState n)
  have hq : ComputableInPolyTime Prod.fst encIn
      (encProd (encFinEnum (Fin n)) sfeFamilyInputPort.query) := by realize_ppt
  have hs : ComputableInPolyTime Prod.snd encIn (encRandSFEFamilyState n) := by realize_ppt
  have hopt : ComputableInPolyTime (fun ((_, x), _) => sfeInputEquiv (List Bool) x)
      encIn (encSilentOption encBits) := hq.snd'.of_enc_eq fun _ => rfl
  have hquery := ((computable_randSFE_query heval hs hq.fst').prod hs).isPPTOn
  have hsub := isPPTOn_randSFE_input_submit hwIn eval hs hq.fst'
    (val := fun ((_, x), _) => (sfeInputEquiv (List Bool) x).getD []) (by realize_ppt)
  refine (IsPPTOn.cond hopt.optionIsSome hsub hquery).congr fun ⟨⟨i, x⟩, s⟩ => ?_
  cases x <;> rfl

/-- Party activations of `fsfeRandCircuitFamily` are strict PPT in the binary codecs of the party
port and of the state. Unary computability of `wOut` is derived from `hC`. -/
theorem RandSFEFamilyState.isPPTOn_input (n : ℕ) [NeZero n] {wIn wRand wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)}
    (hwIn : ComputableInPolyTime wIn encUnary encNat)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    IsPPTOn (encProd (sfeFamilyPartyPort n).query (encRandSFEFamilyState n))
      (encProd (sfeFamilyPartyPort n).reply (encRandSFEFamilyState n))
      (fun p : (Fin n × SFEInput (List Bool)) × RandSFEFamilyState n =>
        RandSFEFamilyState.input wIn wRand wOut C p.1.1 p.1.2 p.2) :=
  (RandSFEFamilyState.isPPTOn_inputWith n hwIn (computable_randCircuitEval hC)).congr
    fun ⟨⟨_, _⟩, _⟩ => rfl

private theorem computable_randSFEFamilyState_backdoor (n : ℕ) [NeZero n] :
    ComputableInPolyTime
      (fun p : SFEBackdoor n × RandSFEFamilyState n => RandSFEFamilyState.backdoor p.1 p.2)
      (encProd (sfeBackPort n).query (encRandSFEFamilyState n))
      (encProd (sfeBackPort n).reply (encRandSFEFamilyState n)) := by
  have hs := snd (sfeBackPort n).query (encRandSFEFamilyState n)
  have hstep := (computable_sfeFamilyState_backdoor n).comp
    ((fst _ _).prod (encRandSFEFamilyState_base_polyTime n hs))
  exact hstep.fst'.prod
    (encRandSFEFamilyState_mk_polyTime n hstep.snd' (encRandSFEFamilyState_tape_polyTime n hs))

end PolyTime

/-! ### State growth and strict PPT -/

private theorem length_encRandSFEFamilyState (n : ℕ) (s : RandSFEFamilyState n) :
    (encRandSFEFamilyState n s).length =
      2 * (encSFEFamilyState n s.base).length + 1 + s.tape.length := by
  simp only [encRandSFEFamilyState_apply, encRandSFEFamilyStateFields, length_encProd,
    encBits_apply]

private theorem length_encRandSFEFamilyState_inputWith_le {n : ℕ} [NeZero n] (wIn : ℕ → ℕ)
    (eval : ℕ → List Bool → (Fin n → List Bool) → Fin n → List Bool)
    (q : Fin n × SFEInput (List Bool)) (s : RandSFEFamilyState n) :
    ∀ r ∈ (RandSFEFamilyState.inputWith wIn eval q.1 q.2 s).eval.support,
      (encRandSFEFamilyState n r.2).length ≤
        (encRandSFEFamilyState n s).length + 8 * ((sfeFamilyPartyPort n).query q).length := by
  rcases q with ⟨i, (v | _)⟩ <;> intro r hr
  · have hb : (encSFEFamilyState n (s.base.submit wIn i v)).length ≤
        (encSFEFamilyState n s.base).length +
          4 * ((sfeFamilyPartyPort n).query (i, .input v)).length :=
      length_encSFEFamilyState_inputWith_le wIn (fun _ _ _ => []) (i, .input v) s.base
    dsimp only [RandSFEFamilyState.inputWith] at hr
    split_ifs at hr
    · rw [ProbComp.eval_map, BitString.eval_uniformBits, PMF.mem_support_map_iff] at hr
      obtain ⟨t, ht, rfl⟩ := hr
      have ht' := BitString.length_of_mem_support_uniformList ht
      simp only [length_encRandSFEFamilyState]
      omega
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
      simp only [length_encRandSFEFamilyState]
      omega
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
    exact Nat.le_add_right _ _

/-- Every `RandSFEFamilyState`-based ideal functionality whose party step is
`RandSFEFamilyState.inputWith wIn eval` (initializing the `false`-filled placeholder tape of length
`wRand κ` and delegating backdoors to `RandSFEFamilyState.backdoor`) is uniform strict PPT over
`(sfeFamilyPartyPort n, sfeBackPort n)` whenever `wIn` is computable in polynomial time from unary
`κ` to binary `encNat`, `wRand` is computable in polynomial time from unary `κ` to unary `encUnary`,
and every party's evaluation map `eval` is computable in polynomial time. -/
theorem RandSFEFamilyState.isPPT_of_inputWith (n : ℕ) [NeZero n] {wIn wRand : ℕ → ℕ}
    {eval : ℕ → List Bool → (Fin n → List Bool) → Fin n → List Bool}
    (hwIn : ComputableInPolyTime wIn encUnary encNat)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (heval : ∀ i, ComputableInPolyTime (fun ((κ, tape), x) => eval κ tape x i)
      (encProd (encProd encUnary encBits) (encFinFn n encBits)) encBits) :
    IdealFunctionality.IsPPT
      { State := RandSFEFamilyState n
        init := fun κ _ =>
          pure { base := { secParam := κ }, tape := List.replicate (wRand κ) false }
        onInput := fun i x s => RandSFEFamilyState.inputWith wIn eval i x s
        onBackdoor := fun q s => pure (RandSFEFamilyState.backdoor q s) }
      (sfeFamilyPartyPort n) (sfeBackPort n) := by
  let party := sfeFamilyPartyPort n
  let dec := randSFEFamilyStateDecoder n
  have hκ := ComputableInPolyTime.fst encUnary (encFinite (Finset (Fin n)))
  have hinit : ComputableInPolyTime (fun p : ℕ × Finset (Fin n) =>
      ({ base := { secParam := p.1 }, tape := List.replicate (wRand p.1) false } :
        RandSFEFamilyState n)) (encProd encUnary (encFinite (Finset (Fin n))))
      (encRandSFEFamilyState n) :=
    encRandSFEFamilyState_mk_polyTime n
      (encSFEFamilyState_mk_polyTime n hκ (.const ({} : SFEState n (List Bool))))
      (by realize_ppt)
  have hdec := (party.queryDecoder.computableInPolyTime.comp (.fst encBits encBits)).prod
    (dec.computableInPolyTime.comp (.snd encBits encBits))
  exact ⟨{
    stateCodec := WordCodec.ofDecoder dec
    init := isPPTOn_iff_encoded.mp hinit.isPPTOn
    onInput := ((RandSFEFamilyState.isPPTOn_inputWith n hwIn heval).map
      (f := fun r => (party.reply r.1, encRandSFEFamilyState n r.2))
      (.of_eq fun _ => rfl)).preprocess hdec
    onBackdoor := IdealFunctionality.wordStep_isPPTOn dec
      (fun p : SFEBackdoor n × RandSFEFamilyState n => RandSFEFamilyState.backdoor p.1 p.2)
      (fun q s => pure (RandSFEFamilyState.backdoor q s)) (fun _ _ => rfl)
      (computable_randSFEFamilyState_backdoor n)
    normalize := dec.computableInPolyTime.encoding_comp
    growth := fun req => 8 * (party.query (party.queryDecoder.decode req)).length
    growth_poly := (PolyBounded.const 8).mul
      party.queryDecoder.computableInPolyTime.polyBounded_length
    preserve_onInput := fun _ (s : RandSFEFamilyState n) result hres =>
      length_encRandSFEFamilyState_inputWith_le wIn eval _ s result hres
    preserve_onBackdoor := fun _ (s : RandSFEFamilyState n) result hres => by
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := result)).mp hres
      refine Nat.le_add_right_of_le (le_of_eq ?_)
      change (encRandSFEFamilyState n _).length = (encRandSFEFamilyState n s).length
      simp only [length_encRandSFEFamilyState, RandSFEFamilyState.backdoor,
        length_encSFEFamilyState_backdoor] }⟩

/-- `fsfeRandCircuitFamily` is uniform strict PPT for every fixed `n ≥ 1` and every uniform circuit
family with polynomial-time computable input and tape widths. -/
theorem fsfeRandCircuitFamily_isPPT (n : ℕ) [NeZero n] {wIn wRand wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encNat)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (fsfeRandCircuitFamily n wIn wRand wOut C).IsPPT (sfeFamilyPartyPort n) (sfeBackPort n) :=
  RandSFEFamilyState.isPPT_of_inputWith n hwIn hwRand (computable_randCircuitEval hC)

/-! ### Reply bound -/

private theorem length_party_reply_randSFE_input_le {n : ℕ} [NeZero n] (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (i : Fin n) (x : SFEInput (List Bool)) (s : RandSFEFamilyState n) :
    ∀ r ∈ (RandSFEFamilyState.input wIn wRand wOut C i x s).eval.support,
      ((sfeFamilyPartyPort n).reply r.1).length ≤ wOut s.base.secParam + 2 ∧
        r.2.base.secParam = s.base.secParam := by
  intro r hr
  rw [length_sfeFamilyPartyPort_reply]
  cases x with
  | input v =>
    have hsec : (s.base.submit wIn i v).secParam = s.base.secParam := by
      dsimp only [SFEFamilyState.submit, SFEFamilyState.inputWith]
      split_ifs <;> rfl
    dsimp only [RandSFEFamilyState.input, RandSFEFamilyState.inputWith] at hr
    split_ifs at hr
    · rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hr
      obtain ⟨t, _, rfl⟩ := hr
      exact ⟨Nat.zero_le _, hsec⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
      exact ⟨Nat.zero_le _, hsec⟩
  | query =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
    refine ⟨?_, rfl⟩
    dsimp only [SFEState.partyOutput, SFEState.eval?]
    split_ifs <;> simp [length_randCircuitEval]

/-- Every reply of an execution of `fsfeRandCircuitFamily` is polynomially bounded, for every
corruption set and every environment. The outputs are the only replies that grow with `κ`, so a
polynomial bound on `wOut` suffices. -/
theorem fsfeRandCircuitFamily_replyCap (n : ℕ) [NeZero n] {wIn wRand wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (hwOut : PolynomiallyBounded wOut) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n))) :
    Computational.ReplyCap
      (fun κ set => corruptRouter set
        ((fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol κ set))
      WordInterface.empty (sfeFamilyPartyPort n) (sfeFamilyIdealNetPort n) Cset Z := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hwOut
  let cap : EnvParam → ℕ := fun e => max (c * (e.secParam + 1) ^ d + 2) (4 * n + 8) + 1
  refine ⟨cap, by realize_ppt [cap], fun e _ oracle sO s0 hs0 => ?_⟩
  have hs0' : s0 = (⟨{ secParam := e.secParam }, List.replicate (wRand e.secParam) false⟩ :
      RandSFEFamilyState n) :=
    (PMF.mem_support_pure_iff _ _).mp hs0
  have hcap : max (wOut e.secParam + 2) (4 * n + 8) + 1 ≤ cap e := by
    have hle := hcd e.secParam
    dsimp only [cap]
    omega
  refine RepliesFitOn.of_inv _ _ _ _ _
    (fun s : RandSFEFamilyState n => s.base.secParam = e.secParam)
    (fun q s y hs hy => ?_) oracle _ s0 (by rw [hs0']) sO
  have hy' := mem_closeEval_of_mem_lowerWith_empty hy
  have hparty (i : Fin n) (x : SFEInput (List Bool)) :=
    length_party_reply_randSFE_input_le wIn wRand wOut C i x s
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
  · erw [closeEval_corruptRouter_inl] at hy'
    split_ifs at hy' with hi
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy'
      exact ⟨Nat.zero_le _, hs⟩
    · have h := hparty i x y ((congrArg (y ∈ PMF.support ·) (Machine.closeEval_sample _)).mp hy')
      refine ⟨h.1.trans ?_, h.2.trans hs⟩
      rw [hs]
      omega
  · by_cases hi : i ∈ Cset
    · erw [closeEval_corruptRouter_inr_inl_mem _ _ hi, PMF.mem_support_map_iff] at hy'
      obtain ⟨r, hr, rfl⟩ := hy'
      have h := hparty i x r ((congrArg (r ∈ PMF.support ·) (Machine.closeEval_sample _)).mp hr)
      refine ⟨?_, h.2.trans hs⟩
      have h1 := h.1
      rw [hs] at h1
      change (encSum (sfeFamilyPartyPort n).reply (sfeBackPort n).reply (Sum.inl r.1)).length ≤ _
      enc_len
    · erw [closeEval_corruptRouter_inr_inl_notMem _ _ hi] at hy'
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy'
      refine ⟨?_, hs⟩
      change (encSum (sfeFamilyPartyPort n).reply (sfeBackPort n).reply (Sum.inl none)).length ≤ _
      enc_len [length_sfeFamilyPartyPort_reply]
  · erw [closeEval_corruptRouter_inr_inr, PMF.mem_support_map_iff] at hy'
    obtain ⟨r, hr, rfl⟩ := hy'
    have h := (congrArg (r ∈ PMF.support ·) (Machine.closeEval_sample _)).mp hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp h
    refine ⟨?_, hs⟩
    have hb := length_sfeBackPort_reply_le n (RandSFEFamilyState.backdoor bq s).1
    change (encSum (sfeFamilyPartyPort n).reply (sfeBackPort n).reply (Sum.inr _)).length ≤ _
    enc_len

end Cslib.Crypto.Protocols.UC
