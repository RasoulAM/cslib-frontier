/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2CircuitFamilyOfBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfBitOT
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwineConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Tactic.RealizePPT

/-!
# Secure Evaluation of Polynomial-Time Functions over Oblivious Transfer

Original library step toward `#1212`, `#5285`, and `#10521`. The circuit-family results of
`MaliciousGMW2CircuitFamilyOfBitOT`, `MaliciousGMWCircuitFamilyOfBitOT`, and
`MaliciousGMW.CircuitFamily.Realize` evaluate a given uniform family of Boolean circuits. This
module removes the circuit from the ideal functionality: `fsfePolyTime n wIn wOut F` evaluates a
function `F : ℕ × List Bool → List Bool` directly, and every `F` computable in polynomial time from
`(1^κ, x₀ ‖ ⋯ ‖ xₙ₋₁)` is handled, by compiling `F` with
`Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily`.

## Functionality box (textbook style)

```text
+---------------------------------------------------------------------------------+
| Ideal Functionality fsfePolyTime n wIn wOut F                                   |
| Parties: i : Fin n. Static Cset routed externally via corruptRouter Cset.       |
| Init:    secParam := kappa, sfe := {} (inputs := none, delivered := false,      |
|          aborted := false).                                                     |
+---------------------------------------------------------------------------------+
| Party i -- SFEInput.input val / query  (val : List Bool):                       |
|   input val: if val.length = wIn secParam and sfe.inputs i = none,              |
|                set sfe.inputs i := some val; else no-op. Return none.           |
|   query:     if delivered i, return y_i (none if some input is missing), where  |
|                y_i[j] := F(secParam, x_0 || ... || x_(n-1))[i * wOut secParam   |
|                + j] for j < wOut secParam (false past the end of F's output);   |
|              else if aborted, return aborted; else return none.                 |
| Backdoor -- SFEBackdoor.query / deliver i / abort:                              |
|   status / selective delivery / abort, exactly as in fsfeCircuitFamily.         |
+---------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Equality holds for executions, not for the two functionalities

`fsfeCircuitFamily n wIn wOut C` and `fsfePolyTime n wIn wOut F` have the same state type but are
different functionalities, even when `C` computes `F`: in a state that records an input of the wrong
length, `circuitFamilyEval` misaligns the wires of `C` and need not return the padded output of `F`.
No execution reaches such a state, because both functionalities reject wrong-length inputs.
`eval_exec_fsfeCircuitFamily_eq_fsfePolyTime` therefore proves equality of output laws, for every
adversary, environment, corruption set, security parameter, and auxiliary input. Strict PPT
constrains every state, so `fsfePolyTime_isPPT` instantiates the shared
`SFEFamilyState.isPPT_of_inputWith` certificate in `MaliciousGMW.CircuitFamily` rather than
transporting `fsfeCircuitFamily_isPPT`.

## Model boundary

The three existential theorems quantify over every `F`, `wIn`, and `wOut` with the stated uniform
polynomial-time certificates. The circuit family `C` is chosen from `F` alone, before the control
port, adversary, corruption set, environment, and auxiliary-input sampler. They inherit the
boundaries of the theorems they instantiate.

* **Deterministic functions, constant party count (`#1212`, `#5285`).** `F` is deterministic, and
  `n` is a fixed constant rather than a function of `κ`. Randomized functionalities and a party
  count `n(κ)` are not treated.
* **Synchronous barriers (`#1212`).** The two bit-OT protocols keep monolithic `finalizeWire`
  activations, which read every honest party's state, and abort gated on a nonempty corruption set.
  Their theorems carry the suffix `_of_syncBarrier` and are steps toward, not proofs of,
  completeness of oblivious transfer.
* **Subroutines (`#1212`).** The two-party protocol calls only ideal `fot Bool`, in both directions,
  with authenticated channels modeled inline. The `n`-party protocol also calls only ideal
  `fot Bool`, but it relies on a non-equivocating authenticated broadcast that is modeled
  *implicitly*, as shared public transcripts. It makes no calls to a broadcast functionality, so
  nothing is claimed here about realizing its broadcast by a protocol such as Dolev–Strong.
* **Adversaries and environments (`#5293`, `#10521`).** Over bit OT, adversaries are strict PPT and
  `SteadyAdversaryAdmissible`, and environments are strict PPT with `HasPolyRequestCost`. The
  conclusions are neither `Computational.Realizes` nor `Computational.BoundedEmulation`. Over ideal
  `fAuthGMWWord`, both of these hold, with error `0`.
* **UC model.** Static corruption, one session, and pull-based binary word ports. No equivalence
  with interactive Turing machine UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.polyTimeSFEEval`: party `i`'s padded block of `F` on the concatenated
  inputs.
* `Cslib.Crypto.Protocols.UC.fsfePolyTime`: ideal secure evaluation of `F` with abort.

## Main results

* `Cslib.Crypto.Protocols.UC.circuitFamilyEval_eq_polyTimeSFEEval`,
  `Cslib.Crypto.Protocols.UC.eval_exec_fsfeCircuitFamily_eq_fsfePolyTime`,
  `Cslib.Crypto.Protocols.UC.exists_circuitFamily_eval_exec_eq_fsfePolyTime`: a circuit family
  computing `F` gives the same executions, and a uniform one exists.
* `Cslib.Crypto.Protocols.UC.computable_polyTimeSFEEval`,
  `Cslib.Crypto.Protocols.UC.fsfePolyTime_isPPT`: polynomial-time evaluation and uniform strict PPT
  of the functionality.
* `Cslib.Crypto.Protocols.UC.exists_maliciousGMW2OfBitOT_emulatesOn_fsfePolyTime_of_syncBarrier`:
  two parties over ideal bit OT.
* `Cslib.Crypto.Protocols.UC.exists_maliciousGMWOfBitOT_emulatesOn_fsfePolyTime_of_syncBarrier`: `n`
  parties over ideal bit OT with implicit broadcast.
* `Cslib.Crypto.Protocols.UC.exists_maliciousGMW_boundedEmulation_fsfePolyTime`: `n` parties over
  ideal `fAuthGMWWord`, with error `0`.

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5: background on secure evaluation of polynomial-time functions by circuits.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3:
  the ideal functionality with abort adapted by `fsfe` and `fsfeCircuitFamily`.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: context for the UC
  execution model.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Ideal functionality -/

/-- Party `i`'s output when the `n` parties evaluate `F` on inputs `x`: bit `j < wOut` is bit
`i * wOut + j` of `F (x 0 ‖ ⋯ ‖ x (n - 1))`, or `false` past the end of `F`'s output. This is the
block layout of `circuitFamilyEval`. -/
@[expose] def polyTimeSFEEval (n wOut : ℕ) (F : List Bool → List Bool)
    (x : Fin n → List Bool) (i : Fin n) : List Bool :=
  List.ofFn fun j : Fin wOut => (F (List.ofFn x).flatten).getD (i.val * wOut + j.val) false

/-- Ideal `n`-party secure evaluation with abort of the function `F`, where `F (κ, x₀ ‖ ⋯ ‖ xₙ₋₁)`
lists the parties' `wOut κ`-bit outputs in order (see `polyTimeSFEEval` for padding). It captures
`κ` at `init`, accepts only inputs of `wIn κ` bits, and handles delivery and abort as in
`fsfeCircuitFamily`. The definition mentions no circuit and no computability assumption. -/
@[expose] def fsfePolyTime (n : ℕ) (wIn wOut : ℕ → ℕ) (F : ℕ × List Bool → List Bool) :
    IdealFunctionality n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) where
  State := SFEFamilyState n
  init κ _ := pure { secParam := κ }
  onInput i x s := pure (SFEFamilyState.inputWith wIn
    (fun κ => polyTimeSFEEval n (wOut κ) fun u => F (κ, u)) i x s)
  onBackdoor q s := pure (SFEFamilyState.backdoor q s)

/-! ### Agreement with the circuit-family functionality -/

/-- A circuit whose output bits are the padded bits of `F` gives every party the same output as
`polyTimeSFEEval`, on inputs of the declared width. -/
theorem circuitFamilyEval_eq_polyTimeSFEEval {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {F : List Bool → List Bool}
    (hC : ∀ x j, C.eval Boolean.interpretation x j = (F (List.ofFn x)).getD j.val false)
    {x : Fin n → List Bool} (hx : ∀ j, (x j).length = wIn) (i : Fin n) :
    circuitFamilyEval n wIn wOut C x i = polyTimeSFEEval n wOut F x i := by
  rw [circuitFamilyEval_eq_of_length n wIn wOut C hx]
  refine congrArg List.ofFn (funext fun j => ?_)
  rw [MPC.circuitFunctionality, BitString.block_apply, hC, BitString.ofFn_blocksEquiv_symm]
  simp only [BitString.ofFn_ofList (hx _), finProdFinEquiv_apply_val]
  rw [Nat.add_comm, Nat.mul_comm]

/-- At security parameter `κ`, if the circuit `C κ` computes the padded output bits of `F (κ, ·)`,
then `fsfeCircuitFamily` for `C` and `fsfePolyTime` for `F` have the same output law in every
execution at `κ`, regardless of circuits at `κ' ≠ κ`. No computability is assumed, and the
adversary and environment are arbitrary. The two functionalities themselves differ on unreachable
states that record inputs of the wrong length. -/
theorem eval_exec_fsfeCircuitFamily_eq_fsfePolyTime {n : ℕ} {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hC : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (z : List Bool) :
    (exec (fsfeCircuitFamily n wIn wOut C).toProtocol A Cset Z κ z).eval =
      (exec (fsfePolyTime n wIn wOut F).toProtocol A Cset Z κ z).eval := by
  have hstep (i x) {s : SFEFamilyState n} (hs : s.Valid wIn κ) :
      SFEFamilyState.input wIn wOut C i x s = SFEFamilyState.inputWith wIn
        (fun κ' => polyTimeSFEEval n (wOut κ') fun u => F (κ', u)) i x s :=
    SFEFamilyState.inputWith_congr (fun _ hx => circuitFamilyEval_eq_polyTimeSFEEval hC hx) i x hs
  refine eval_exec_eq_of_kernel (π₁ := (fsfeCircuitFamily n wIn wOut C).toProtocol)
    (π₂ := (fsfePolyTime n wIn wOut F).toProtocol) A Cset Z κ z
    (fun s : SFEFamilyState n => s.Valid wIn κ)
    (fun s : SFEFamilyState n => (PMF.pure s : PMF (SFEFamilyState n))) ?_ ?_ ?_ ?_
  · exact PMF.pure_bind _ _
  · intro s hs
    obtain rfl : s = ({ secParam := κ } : SFEFamilyState n) := (PMF.mem_support_pure_iff _ _).mp hs
    exact ⟨rfl, fun _ _ h => nomatch h⟩
  · rintro (⟨i, x⟩ | q) (s : SFEFamilyState n) hs
    · change ((PMF.pure (SFEFamilyState.input wIn wOut C i x s)).bind fun y =>
        (PMF.pure y.2).map (y.1, ·)) = (PMF.pure s).bind fun s₂ =>
          PMF.pure (SFEFamilyState.inputWith wIn _ i x s₂)
      rw [PMF.pure_bind, PMF.pure_bind, PMF.pure_map, hstep i x hs]
    · change ((PMF.pure (SFEFamilyState.backdoor q s)).bind fun y =>
        (PMF.pure y.2).map (y.1, ·)) = (PMF.pure s).bind fun s₂ =>
          PMF.pure (SFEFamilyState.backdoor q s₂)
      rw [PMF.pure_bind, PMF.pure_bind, PMF.pure_map]
  · rintro (⟨i, x⟩ | q) (s : SFEFamilyState n) hs y hy
    · obtain rfl : y = SFEFamilyState.input wIn wOut C i x s :=
        (PMF.mem_support_pure_iff _ _).mp hy
      rw [hstep i x hs]
      exact hs.inputWith _ i x
    · obtain rfl : y = SFEFamilyState.backdoor q s := (PMF.mem_support_pure_iff _ _).mp hy
      exact hs.backdoor q

/-! ### Uniform strict PPT -/

section PolyTime

open ComputableInPolyTime

private theorem ofFn_getD_eq_take (l : List Bool) (a m : ℕ) :
    (List.ofFn fun j : Fin m => l.getD (a + j) false) =
      (l.drop a ++ List.replicate m false).take m := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  rw [List.length_ofFn] at hj
  by_cases h : a + j < l.length
  · simp [h, Nat.lt_sub_iff_add_lt, Nat.add_comm j a]
  · simp [List.getElem_append, h, Nat.lt_sub_iff_add_lt, Nat.add_comm j a]

/-- For a polynomial-time `F` and a unary-computable output width, each party's output is computable
in polynomial time from `κ` and the table of inputs. -/
theorem computable_polyTimeSFEEval {n : ℕ} {wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) (i : Fin n) :
    ComputableInPolyTime (fun p : ℕ × (Fin n → List Bool) =>
        polyTimeSFEEval n (wOut p.1) (fun u => F (p.1, u)) p.2 i)
      (encProd encUnary (encFinFn n encBits)) encBits := by
  have hκ := fst encUnary (encFinFn n encBits)
  have hw := hwOut.comp hκ
  have hy := hF.comp (hκ.prod (bitsFlatten (ofFn_finFn (snd encUnary (encFinFn n encBits)))))
  exact (bitsTakeWithInput (bitsAppend (bitsDropWithInput hy
    (by realize_ppt : ComputableInPolyTime (fun p : ℕ × (Fin n → List Bool) => i.val * wOut p.1)
      (encProd encUnary (encFinFn n encBits)) encUnary))
    ((bitsReplicate false).comp hw)) hw).of_enc_eq fun _ => ofFn_getD_eq_take _ _ _

/-- For every fixed `n ≥ 1`, `fsfePolyTime n wIn wOut F` is uniform strict PPT over the word ports
of `fsfeCircuitFamily` whenever `F` is computable in polynomial time from `(1^κ, x)` and the widths
are computable in polynomial time from `1^κ` (static-corruption, pull-based word-port model; not ITM
UC [Canetti2020]). -/
theorem fsfePolyTime_isPPT (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    {F : ℕ × List Bool → List Bool} (hwIn : ComputableInPolyTime wIn encUnary encNat)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    (fsfePolyTime n wIn wOut F).IsPPT (sfeFamilyPartyPort n) (sfeBackPort n) :=
  SFEFamilyState.isPPT_of_inputWith n hwIn fun i => computable_polyTimeSFEEval hwOut hF i

end PolyTime

/-! ### Transport of execution caps, output laws and witnesses -/

private theorem repliesFitOn_of_pure_step {ιI ιE α State : Type} {I : ιI → Type}
    {E : ιE → Type} {iI : WordInterface I} {iE : WordInterface E} {b L : ℕ} {m : Machine I E}
    {init' : ProbComp m.State} {handle' : (q : ιE) → StateT m.State (ProbOracleComp I) (E q)}
    {inv : m.State → Prop}
    (step : ∀ q s, inv s →
      ∃ y, (m.handle q).run s = pure y ∧ (handle' q).run s = pure y ∧ inv y.2)
    {oracle : iI.Channel × List Bool → StateT State PMF (List Bool)}
    {prog : ProbOracleComp E α} {s0 : m.State} {s : State}
    (h : RepliesFitOn m iI iE b L oracle prog s0 s) (hs0 : inv s0) :
    RepliesFitOn ⟨m.State, init', handle'⟩ iI iE b L oracle prog s0 s := by
  induction h with
  | pure a st t => exact RepliesFitOn.pure (m := ⟨m.State, init', handle'⟩) a st t
  | coin _ ih => exact .coin fun a => ih a hs0
  | @query q cont st t fits _ ih =>
    obtain ⟨y, hy₁, hy₂, hinv⟩ := step q st hs0
    refine .query (fun x hx => fits x ?_) fun x hx => ih x ?_ ?_
    · rwa [hy₁, ← hy₂]
    · rwa [hy₁, ← hy₂]
    · rw [hy₂] at hx
      have hxy := WordInterface.eq_of_mem_lowerWith_pure
        (ProbOracleComp.mem_support_of_mem oracle hx)
      exact (congrArg (fun p => inv p.2) hxy).mpr hinv

section Transport

variable {n : ℕ} [NeZero n] {wIn wOut : ℕ → ℕ}
  {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
  {F : ℕ × List Bool → List Bool}
  {NetQ NetR AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}

private theorem execCap_fsfePolyTime
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR} {Cset : Finset (Fin n)}
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (h : Computational.ExecCap (sfeFamilyPartyPort n) (sfeBackPort n) ctl
      (fsfeCircuitFamily n wIn wOut C).toProtocol S Cset Z) :
    Computational.ExecCap (sfeFamilyPartyPort n) (sfeBackPort n) ctl
      (fsfePolyTime n wIn wOut F).toProtocol S Cset Z := by
  obtain ⟨hA, cap, hcap, hfits⟩ := h
  refine ⟨hA, cap, hcap, fun e _ oracle sO s0 hs0 => ?_⟩
  have step (q) (s : SFEFamilyState n) (hs : s.Valid wIn e.secParam) :
      ∃ y : _ × SFEFamilyState n,
        ((corruptRouter Cset ((fsfeCircuitFamily n wIn wOut C).toProtocol e.secParam
          Cset)).handle q).run s = pure y ∧
        ((corruptRouter Cset ((fsfePolyTime n wIn wOut F).toProtocol e.secParam
          Cset)).handle q).run s = pure y ∧ y.2.Valid wIn e.secParam := by
    have hstep (i x) :
        SFEFamilyState.input wIn wOut C i x s = SFEFamilyState.inputWith wIn
          (fun κ => polyTimeSFEEval n (wOut κ) fun u => F (κ, u)) i x s :=
      SFEFamilyState.inputWith_congr
        (fun _ hx => circuitFamilyEval_eq_polyTimeSFEEval (hC e.secParam) hx) i x hs
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
    · by_cases hi : i ∈ Cset
      · simp only [corruptRouter_handle_inl_of_mem _ _ hi]
        exact ⟨_, rfl, rfl, hs⟩
      · simp only [corruptRouter_handle_inl_of_notMem _ _ hi]
        refine ⟨SFEFamilyState.input wIn wOut C i x s, rfl, ?_, ?_⟩ <;>
          rw [hstep i x]
        exacts [rfl, hs.inputWith _ i x]
    · by_cases hi : i ∈ Cset
      · simp only [corruptRouter_handle_inr_inl_of_mem _ _ hi]
        refine ⟨(.inl (SFEFamilyState.input wIn wOut C i x s).1,
          (SFEFamilyState.input wIn wOut C i x s).2), rfl, ?_, ?_⟩ <;>
          rw [hstep i x]
        exacts [rfl, hs.inputWith _ i x]
      · simp only [corruptRouter_handle_inr_inl_of_notMem _ _ hi]
        exact ⟨_, rfl, rfl, hs⟩
    · exact ⟨_, rfl, rfl, hs.backdoor q⟩
  refine repliesFitOn_of_pure_step step (hfits e _ oracle sO s0 hs0) ?_
  obtain rfl : s0 = ({ secParam := e.secParam } : SFEFamilyState n) :=
    (PMF.mem_support_pure_iff _ _).mp hs0
  exact ⟨rfl, fun _ _ h => nomatch h⟩

private theorem witness_fsfePolyTime
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {p : Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool)) NetQ NetR AdvQ AdvR}
    {π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NetQ NetR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool)) NetQ NetR AdvQ AdvR}
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR}
    (w : Computational.Witness (sfeFamilyPartyPort n) ctl p
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl) π
      (fsfeCircuitFamily n wIn wOut C).toProtocol A S) :
    Computational.Witness (sfeFamilyPartyPort n) ctl p
      (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl
        (fsfePolyTime n wIn wOut F).toProtocol) π
      (fsfePolyTime n wIn wOut F).toProtocol A S where
  eligible := w.eligible
  carry Cset Z hZ := (w.carry Cset Z hZ).imp_right (execCap_fsfePolyTime hC)
  close Cset Z hZ := (w.close Cset Z hZ).trans (Computational.Close.of_eval_eq
    (fun κ => eval_exec_fsfeCircuitFamily_eq_fsfePolyTime κ (hC κ) S Cset Z))

omit [NeZero n] in
private theorem concreteWitness_fsfePolyTime
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {Res₁ Res₂ : Type*}
    {p : Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      NetQ NetR AdvQ AdvR Res₁}
    {t : Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR Res₂}
    {π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NetQ NetR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool)) NetQ NetR AdvQ AdvR}
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR}
    {Φ : ℕ → Res₁ → Res₂} {ε : ℕ → Res₁ → ℝ≥0}
    (w : Computational.ConcreteWitness p t π (fsfeCircuitFamily n wIn wOut C).toProtocol A S Φ ε) :
    Computational.ConcreteWitness p t π (fsfePolyTime n wIn wOut F).toProtocol A S Φ ε :=
  ⟨w.eligible, w.carry, fun κ r Cset Z draw h => by
    simpa only [Computational.sampled, eval_exec_fsfeCircuitFamily_eq_fsfePolyTime κ (hC κ)] using
      w.bound κ r Cset Z draw h⟩

end Transport

/-! ### Protocols for polynomial-time functions -/

section Protocols

variable {wIn wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}

/-- Every polynomial-time `F` with unary-computable widths has a uniform polynomial-time family `C`
of De Morgan circuits that computes the padded output bits of `F` and for which `fsfeCircuitFamily`
has the same execution output laws as `fsfePolyTime`. This holds for every `n`, including `n = 0`.
-/
theorem exists_circuitFamily_eval_exec_eq_fsfePolyTime (n : ℕ)
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ),
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      ∀ {AdvQ AdvR : Type}
        (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
          (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR) (Cset : Finset (Fin n))
        (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
        (κ : ℕ) (z : List Bool),
        (exec (fsfeCircuitFamily n wIn wOut C).toProtocol A Cset Z κ z).eval =
          (exec (fsfePolyTime n wIn wOut F).toProtocol A Cset Z κ z).eval := by
  obtain ⟨C, hcode, hC⟩ := Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily
    (by realize_ppt : ComputableInPolyTime (fun κ => n * wIn κ) encUnary encUnary)
    (by realize_ppt : ComputableInPolyTime (fun κ => n * wOut κ) encUnary encUnary) hF
  exact ⟨C, hcode, hC, fun A Cset Z κ =>
    eval_exec_fsfeCircuitFamily_eq_fsfePolyTime κ (hC κ) A Cset Z⟩

/-- **Two-party step toward `#1212` and `#5285`** under the module's model boundary (synchronous
barrier, ideal `fot Bool` with inline authenticated channels, static corruption, one session,
`SteadyAdversaryAdmissible` adversaries `#5293`, `HasPolyRequestCost` environments `#10521`; neither
`Computational.Realizes` nor `Computational.BoundedEmulation` nor ITM UC [Canetti2020]).

For every polynomial-time `F` with unary-computable widths there is a uniform circuit family `C`
such that `maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C`, whose only ideal subroutine is bit
OT,

1. is uniform strict PPT;
2. has a negligible error `maliciousGMW2CircuitFamilyOfBitOTErr` at every polynomial call schedule;
3. is simulated against `dummyAdversary` by `maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C`;
4. emulates `fsfePolyTime 2 wIn wOut F` into its `Computational.Profile.execCut` target, over every
   control port and for every static corruption set;
5. meets, for every eligible adversary, the call-indexed error bound of item 2 (this concrete bound
   uses the uncapped target `maliciousGMWCircuitFamilyCallTarget`); and
6. has strict-PPT output laws for the untruncated real and simulated executions. -/
theorem exists_maliciousGMW2OfBitOT_emulatesOn_fsfePolyTime_of_syncBarrier
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ),
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C).IsPPT (sfeFamilyPartyPort 2)
        maliciousGMW2CircuitFamilyOfBitOTCompNetPort ∧
      (∀ q, PolynomiallyBounded q →
        Negligible fun κ => maliciousGMW2CircuitFamilyOfBitOTErr wIn wOut C κ (q κ)) ∧
      Computational.Witness (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfBitOTRealNetPort
        (maliciousGMW2CircuitFamilyOfBitOTExecCutSource
          maliciousGMW2CircuitFamilyOfBitOTRealNetPort)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2)
          maliciousGMW2CircuitFamilyOfBitOTRealNetPort (fsfePolyTime 2 wIn wOut F).toProtocol)
        (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C)
        (fsfePolyTime 2 wIn wOut F).toProtocol
        (dummyAdversary 2 _ _) (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) ∧
      ∀ {Q R : Type} (control : WordPort Q R),
        Computational.EmulatesOn (sfeFamilyPartyPort 2) control
          (maliciousGMW2CircuitFamilyOfBitOTExecCutSource control)
          (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) control
            (fsfePolyTime 2 wIn wOut F).toProtocol)
          (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C)
          (fsfePolyTime 2 wIn wOut F).toProtocol ∧
        ∀ A, (maliciousGMW2CircuitFamilyOfBitOTExecCutSource control).Eligible control A →
          Computational.ConcreteWitness (maliciousGMW2CircuitFamilyOfBitOTCallSource control)
            (maliciousGMWCircuitFamilyCallTarget 2 control)
            (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C)
            (fsfePolyTime 2 wIn wOut F).toProtocol A
            (compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A) (fun _ q => q)
            (maliciousGMW2CircuitFamilyOfBitOTErr wIn wOut C) ∧
          ∀ Cset Z, (maliciousGMW2CircuitFamilyOfBitOTExecCutSource control).Tests
              (sfeFamilyPartyPort 2) control A Cset Z →
            IsPPT encBool (fun κ z =>
              exec (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C) A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec (fsfePolyTime 2 wIn wOut F).toProtocol
              (compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfePolyTime 2 hwIn hwOut hF
  exact ⟨C, hcode, maliciousGMW2CircuitFamilyProtocolOfBitOT_isPPT C hwIn hcode,
    fun q hq => negligible_maliciousGMW2CircuitFamilyOfBitOTErr C
      (polynomiallyBounded_gmwCircuitFamilyCap 2 hwIn hcode) hq,
    witness_fsfePolyTime hC
      (maliciousGMW2CircuitFamilyOfBitOT_execCut_dummy_witness_of_syncBarrier C hwIn hcode),
    fun control => ⟨fun A hA => ⟨_, witness_fsfePolyTime hC
      (maliciousGMW2CircuitFamilyOfBitOT_execCut_witness_of_syncBarrier C hwIn hcode control hA)⟩,
    fun A hA => ⟨concreteWitness_fsfePolyTime hC
      (maliciousGMW2CircuitFamilyOfBitOT_concreteWitness_of_syncBarrier C hwIn hcode control hA),
    fun Cset Z hZ => ⟨isPPT_real_exec_maliciousGMW2CircuitFamilyOfBitOT_execCut C hwIn hcode
        hA.1 hA.2.requestCostBounded Cset hZ.1 hZ.2,
      (isPPT_ideal_exec_maliciousGMW2CircuitFamilyOfBitOT_execCut C hwIn hcode control hA Cset
        hZ).congr (hexec _ Cset Z)⟩⟩⟩⟩

/-- **`n`-party step toward `#1212` and `#5285`** under the module's model boundary (synchronous
barriers, ideal `fot Bool` with inline authenticated channels, non-equivocating broadcast modeled
implicitly by shared transcripts rather than by a broadcast functionality, static corruption, one
session, `SteadyAdversaryAdmissible` adversaries `#5293`, `HasPolyRequestCost` environments
`#10521`; neither `Computational.Realizes` nor `Computational.BoundedEmulation` nor ITM UC
[Canetti2020]).

For every fixed `n ≥ 1` and every polynomial-time `F` with unary-computable widths there is a
uniform circuit family `C` such that `maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C` has the
six properties of `exists_maliciousGMW2OfBitOT_emulatesOn_fsfePolyTime_of_syncBarrier`, now for
`fsfePolyTime n wIn wOut F` and every corruption set `Cset : Finset (Fin n)`. -/
theorem exists_maliciousGMWOfBitOT_emulatesOn_fsfePolyTime_of_syncBarrier (n : ℕ) [NeZero n]
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ),
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C).IsPPT (sfeFamilyPartyPort n)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
          (authGMWOfBitOTRealNetPort n)) ∧
      (∀ q, PolynomiallyBounded q →
        Negligible fun κ => maliciousGMWCircuitFamilyOfBitOTErr n wIn wOut C κ (q κ)) ∧
      Computational.Witness (sfeFamilyPartyPort n) (maliciousGMWCircuitFamilyOfBitOTRealNetPort n)
        (maliciousGMWCircuitFamilyOfBitOTExecCutSource n
          (maliciousGMWCircuitFamilyOfBitOTRealNetPort n))
        (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n)
          (maliciousGMWCircuitFamilyOfBitOTRealNetPort n) (fsfePolyTime n wIn wOut F).toProtocol)
        (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C)
        (fsfePolyTime n wIn wOut F).toProtocol
        (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C) ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          (maliciousGMWCircuitFamilyOfBitOTExecCutSource n ctl)
          (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl
            (fsfePolyTime n wIn wOut F).toProtocol)
          (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C)
          (fsfePolyTime n wIn wOut F).toProtocol ∧
        ∀ A, (maliciousGMWCircuitFamilyOfBitOTExecCutSource n ctl).Eligible ctl A →
          Computational.ConcreteWitness (maliciousGMWCircuitFamilyOfBitOTCallSource n ctl)
            (maliciousGMWCircuitFamilyCallTarget n ctl)
            (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C)
            (fsfePolyTime n wIn wOut F).toProtocol A
            (compSim (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C) A) (fun _ q => q)
            (maliciousGMWCircuitFamilyOfBitOTErr n wIn wOut C) ∧
          ∀ Cset Z, (maliciousGMWCircuitFamilyOfBitOTExecCutSource n ctl).Tests
              (sfeFamilyPartyPort n) ctl A Cset Z →
            IsPPT encBool (fun κ z =>
              exec (maliciousGMWCircuitFamilyProtocolOfBitOT n wIn wOut C) A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec (fsfePolyTime n wIn wOut F).toProtocol
              (compSim (maliciousGMWCircuitFamilySimOfBitOT n wIn wOut C) A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfePolyTime n hwIn hwOut hF
  exact ⟨C, hcode, maliciousGMWCircuitFamilyProtocolOfBitOT_isPPT n C hwIn hcode,
    fun q hq => negligible_maliciousGMWCircuitFamilyOfBitOTErr n C
      (polynomiallyBounded_gmwCircuitFamilyCap n hwIn hcode) hq,
    witness_fsfePolyTime hC
      (maliciousGMWCircuitFamilyOfBitOT_execCut_dummy_witness_of_syncBarrier n C hwIn hcode),
    fun ctl => ⟨fun A hA => ⟨_, witness_fsfePolyTime hC
      (maliciousGMWCircuitFamilyOfBitOT_execCut_admissible_witness_of_syncBarrier n C hwIn hcode
        ctl hA)⟩,
    fun A hA => ⟨concreteWitness_fsfePolyTime hC
      (maliciousGMWCircuitFamilyOfBitOT_concreteWitness_of_syncBarrier n C hwIn hcode ctl hA),
    fun Cset Z hZ => ⟨isPPT_real_exec_maliciousGMWCircuitFamilyOfBitOT_of_cost n C hwIn hcode
        hA.1 hA.2.requestCostBounded Cset hZ.1 hZ.2,
      (isPPT_ideal_exec_maliciousGMWCircuitFamilyOfBitOT_of_cost n C hwIn hcode hA.1
        hA.2.requestCostBounded Cset hZ.1 hZ.2).congr (hexec _ Cset Z)⟩⟩⟩⟩

/-- **`n`-party step over ideal authenticated GMW** (`#1212`, `#5285`, `#10521`; static corruption,
one session, pull-based word ports, not ITM UC [Canetti2020]): for every fixed `n ≥ 1` and every
polynomial-time `F` with unary-computable widths there is a uniform circuit family `C` such that
`maliciousGMWCircuitFamilyProtocol n wIn wOut C`, over ideal `fAuthGMWWord`, has exactly the output
law of `fsfePolyTime n wIn wOut F` with the simulator
`compSim (maliciousGMWCircuitFamilySim n wIn wOut C) A`, for every (possibly unbounded) adversary
and environment. Hence it satisfies `Computational.BoundedEmulation` and `Computational.Realizes`
with no steadiness or request-cost restriction, and the untruncated executions of admitted tests
have strict-PPT output laws. -/
theorem exists_maliciousGMW_boundedEmulation_fsfePolyTime (n : ℕ) [NeZero n]
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ),
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ {AdvQ AdvR : Type}
        (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
          (GMWAuthComposeNetQ n) (GMWAuthComposeNetR n) AdvQ AdvR) (Cset : Finset (Fin n))
        (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
        (κ : ℕ) (z : List Bool),
        (exec (maliciousGMWCircuitFamilyProtocol n wIn wOut C) A Cset Z κ z).eval =
          (exec (fsfePolyTime n wIn wOut F).toProtocol
            (compSim (maliciousGMWCircuitFamilySim n wIn wOut C) A) Cset Z κ z).eval) ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        Computational.BoundedEmulation (sfeFamilyPartyPort n) ctl
          (gmwAuthComposeNetPort n) (sfeBackPort n)
          (maliciousGMWCircuitFamilyProtocol n wIn wOut C)
          (fsfePolyTime n wIn wOut F).toProtocol ∧
        Computational.Realizes (maliciousGMWCircuitFamilyProtocol n wIn wOut C)
          (fsfePolyTime n wIn wOut F) (sfeFamilyPartyPort n) ctl
          (gmwAuthComposeNetPort n) (sfeBackPort n) ∧
        ∀ A, (maliciousGMWCircuitFamilyExecCutSource n wIn wOut C ctl).Eligible ctl A →
          ∀ Cset Z, (maliciousGMWCircuitFamilyExecCutSource n wIn wOut C ctl).Tests
              (sfeFamilyPartyPort n) ctl A Cset Z →
            IsPPT encBool (fun κ z =>
              exec (maliciousGMWCircuitFamilyProtocol n wIn wOut C) A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec (fsfePolyTime n wIn wOut F).toProtocol
              (compSim (maliciousGMWCircuitFamilySim n wIn wOut C) A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfePolyTime n hwIn hwOut hF
  refine ⟨C, hcode, fun A Cset Z κ z =>
    (eval_exec_maliciousGMWCircuitFamily_compSim_eq n wIn wOut C A Cset Z κ z).trans
      (hexec _ Cset Z κ z), fun ctl => ⟨?_, ?_, fun A hA Cset Z hZ =>
    ⟨isPPT_real_exec_maliciousGMWCircuitFamily n C hwIn hcode ctl hA Cset hZ,
      (isPPT_ideal_exec_maliciousGMWCircuitFamily n C hwIn hcode ctl hA Cset hZ).congr
        (hexec _ Cset Z)⟩⟩⟩
  · have h := maliciousGMWCircuitFamily_boundedEmulation n C hwIn hcode ctl
    exact ⟨h.routing, h.real, (fsfePolyTime_isPPT n
      (ComputableInPolyTime.unary_to_binary.comp hwIn) hwOut hF).toProtocol, fun A hA =>
        ⟨_, witness_fsfePolyTime hC
          (maliciousGMWCircuitFamily_execCut_witness n C hwIn hcode ctl hA)⟩⟩
  · obtain ⟨hπ, hem⟩ := Computational.Realizes.iff_emulatesOn.mp
      (maliciousGMWCircuitFamily_computationallyRealizes n C hwIn hcode ctl)
    exact Computational.Realizes.iff_emulatesOn.mpr
      ⟨hπ, (Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl) hexec).mp hem⟩

end Protocols

end Cslib.Crypto.Protocols.UC
