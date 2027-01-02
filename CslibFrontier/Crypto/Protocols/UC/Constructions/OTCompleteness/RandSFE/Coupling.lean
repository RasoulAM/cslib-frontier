/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Operation
import CslibFrontier.Probability.BitString.List.Xor
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Randomized SFE from Deterministic SFE: Coupling the Tape Shares

Fix an honest party `i₀`. The real functionality evaluates the circuit on the XOR of all tape
shares, while the ideal one draws the tape itself when the last input arrives. Both are compared
with a state `RandSFEGhost`, which holds the state of the ideal functionality and the share of every
accepted submission. The state of the real functionality is recovered from it by drawing the share
of `i₀` (`RandSFEGhost.tapePosterior`):

* uniformly while some input is missing, and
* as the XOR of the ideal tape with the other shares once all inputs are present.

This conditional distribution commutes with every effect of an activation
(`RandSFEGhost.bind_tapePosterior_realStep`), because XOR with a fixed word preserves the uniform
distribution. No party other than `i₀` needs to be honest.

## Main definitions

* `Cslib.Crypto.Protocols.UC.RandSFEGhost`, `Cslib.Crypto.Protocols.UC.RandSFEGhost.step`,
  `Cslib.Crypto.Protocols.UC.RandSFEGhost.Valid`: comparison states, their steps, and their
  invariant.
* `Cslib.Crypto.Protocols.UC.randSFEDetInput`: party activations of the real functionality.
* `Cslib.Crypto.Protocols.UC.RandSFEGhost.toReal`,
  `Cslib.Crypto.Protocols.UC.RandSFEGhost.otherTapes`,
  `Cslib.Crypto.Protocols.UC.RandSFEGhost.tapePosterior`: the real state for a given share of `i₀`,
  and the distribution of that share.
* `Cslib.Crypto.Protocols.UC.RandSFEOp.Admissible`: the adversary does not choose the share of
  `i₀`.

## Main results

* `Cslib.Crypto.Protocols.UC.RandSFEGhost.eval_step_ideal`: forgetting the shares gives the ideal
  functionality.
* `Cslib.Crypto.Protocols.UC.RandSFEGhost.detInput_query_toReal`: polls agree pointwise on the
  support of `RandSFEGhost.tapePosterior`.
* `Cslib.Crypto.Protocols.UC.RandSFEGhost.bind_tapePosterior_realStep`: the coupling is preserved.
* `Cslib.Crypto.Protocols.UC.RandSFEGhost.valid_step`: the invariant is preserved.

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640): the coin-sharing reduction for private
  (semi-honest) computation. The coupling is an original
  library argument.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability RandSFEOp

/-- Comparison state: the ideal functionality and the recorded shares. -/
structure RandSFEGhost (n : ℕ) : Type where
  /-- State of the ideal functionality. -/
  ideal : RandSFEFamilyState n
  /-- Recorded shares of the tape. -/
  ghost : Fin n → List Bool

open RandSFEGhost

section Ghost

variable {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))

/-- An effect on the comparison state: the ideal functionality, with the share of every
accepted submission recorded. -/
@[expose] def RandSFEGhost.step (κ : ℕ) (op : RandSFEOp n) (g : RandSFEGhost n) :
    ProbComp (Reply n × RandSFEGhost n) :=
  match op with
  | .noop => pure (.inl none, g)
  | .submit i x t => do
    let r ← t.elim (BitString.uniformBits (wRand κ)) pure
    let y ← RandSFEFamilyState.input wIn wRand wOut C i (.input x) g.ideal
    pure (.inl none, ⟨y.2, if x.length = wIn g.ideal.base.secParam ∧
      g.ideal.base.sfe.inputs i = none then Function.update g.ghost i r else g.ghost⟩)
  | .poll i => do
    let y ← RandSFEFamilyState.input wIn wRand wOut C i .query g.ideal
    pure (.inl y.1, ⟨y.2, g.ghost⟩)
  | .back q => pure (.inr (RandSFEFamilyState.backdoor q g.ideal).1,
      ⟨(RandSFEFamilyState.backdoor q g.ideal).2, g.ghost⟩)

/-- Party activation of the real functionality `fsfeCircuitFamily` for `xorRandCircuit`. -/
abbrev randSFEDetInput (i : Fin n) (x : SFEInput (List Bool)) (s : SFEFamilyState n) :
    Option (SFEOutput (List Bool)) × SFEFamilyState n :=
  SFEFamilyState.input (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C) i x s

/-- Forgetting the recorded shares gives the ideal functionality. -/
theorem RandSFEGhost.eval_step_ideal (κ : ℕ) (op : RandSFEOp n) (g : RandSFEGhost n) :
    (step wIn wRand wOut C κ op g).eval.map (fun y => (y.1, y.2.ideal)) =
      idealStep (fun i x s => (RandSFEFamilyState.input wIn wRand wOut C i x s).eval)
        RandSFEFamilyState.backdoor op g.ideal := by
  cases op with
  | noop => exact PMF.pure_map _ _
  | submit i x t =>
    simp only [step, idealStep, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_map]
    exact (PMF.bind_const _ _).trans rfl
  | poll i =>
    simp only [step, idealStep, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_map]
    rfl
  | back q => exact PMF.pure_map _ _

/-- The real state in which the inputs carry the recorded shares, and `r` is the share of
`i₀`. -/
@[expose] def RandSFEGhost.toReal (i₀ : Fin n) (g : RandSFEGhost n) (r : List Bool) :
    SFEFamilyState n where
  secParam := g.ideal.base.secParam
  sfe :=
    { inputs := fun i => (g.ideal.base.sfe.inputs i).map (· ++ Function.update g.ghost i₀ r i)
      delivered := g.ideal.base.sfe.delivered
      aborted := g.ideal.base.sfe.aborted }

/-- XOR of the recorded shares of all parties except `i₀`. -/
@[expose] def RandSFEGhost.otherTapes (b : ℕ) (i₀ : Fin n) (gh : Fin n → List Bool) : List Bool :=
  BitString.listXor b (List.ofFn (Function.update gh i₀ []))

/-- Distribution of the share of `i₀` given a comparison state. -/
@[expose] noncomputable def RandSFEGhost.tapePosterior (b : ℕ) (i₀ : Fin n) (g : RandSFEGhost n) :
    PMF (List Bool) :=
  if g.ideal.base.sfe.allSubmitted then
    PMF.pure (BitString.listXor b [g.ideal.tape, otherTapes b i₀ g.ghost])
  else BitString.uniformList b

/-- Replacing `i₀`'s share with `r` reduces the XOR of all shares to `r ⊕ otherTapes b i₀ gh`. -/
theorem listXor_update (b : ℕ) (i₀ : Fin n) (gh : Fin n → List Bool) (r : List Bool) :
    BitString.listXor b (List.ofFn (Function.update gh i₀ r)) =
      BitString.listXor b [r, otherTapes b i₀ gh] := by
  have hsum (v : List Bool) : ∑ i, BitString.ofList b (Function.update gh i₀ v i) =
      BitString.ofList b v + ∑ i ∈ Finset.univ \ {i₀}, BitString.ofList b (gh i) := by
    rw [← Finset.sum_update_of_mem (Finset.mem_univ i₀)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Function.apply_update (fun _ => BitString.ofList b)]
  have h0 : BitString.ofList b [] = 0 := rfl
  rw [otherTapes, BitString.listXor_pair, BitString.listXor_eq_ofFn_sum,
    BitString.listXor_eq_ofFn_sum, BitString.ofList_ofFn, hsum, hsum, h0, zero_add]

private theorem eval_randSFEDrawTape (b : ℕ) (tape : Option (List Bool)) :
    (tape.elim (BitString.uniformBits b) pure).eval = randSFETapeLaw b tape := by
  cases tape <;> simp [randSFETapeLaw]

/-- If the share of `i₀` is the XOR of the tape `t` with the other shares, then all shares XOR to
`t`. -/
theorem listXor_posterior (b : ℕ) (i₀ : Fin n) (gh : Fin n → List Bool) {t : List Bool}
    (ht : t.length = b) :
    BitString.listXor b (List.ofFn (Function.update gh i₀
      (BitString.listXor b [t, otherTapes b i₀ gh]))) = t := by
  rw [listXor_update, BitString.listXor_pair_comm b t,
    BitString.listXor_pair_comm b _ (otherTapes b i₀ gh),
    BitString.listXor_pair_self_left_of_length _ ht]

/-- Length invariant of the reachable comparison states, extending `SFEFamilyState.Valid`. -/
structure RandSFEGhost.Valid (κ : ℕ) (i₀ : Fin n) (g : RandSFEGhost n) : Prop where
  /-- The underlying deterministic state has security parameter `κ` and width-`wIn κ` inputs. -/
  base : g.ideal.base.Valid wIn κ
  /-- The ideal tape has its full length. -/
  tape_length : g.ideal.tape.length = wRand κ
  /-- Recorded shares of accepted submissions have the tape width. -/
  ghost_length : ∀ i, i ≠ i₀ → (g.ideal.base.sfe.inputs i).isSome → (g.ghost i).length = wRand κ

/-- A poll of the real state answers as a poll of the ideal state, for every share of `i₀` in the
support of `RandSFEGhost.tapePosterior`. -/
theorem RandSFEGhost.detInput_query_toReal {κ : ℕ} {i₀ : Fin n} {g : RandSFEGhost n}
    (hg : g.Valid wIn wRand κ i₀) {r : List Bool}
    (hr : r ∈ (tapePosterior (wRand κ) i₀ g).support) (i : Fin n) :
    (randSFEDetInput wIn wRand wOut C i .query (toReal i₀ g r)).1 =
      g.ideal.base.sfe.partyOutput (randCircuitEval n (wIn g.ideal.base.secParam)
        (wRand g.ideal.base.secParam) (wOut g.ideal.base.secParam) (C g.ideal.base.secParam)
          g.ideal.tape) i := by
  obtain ⟨⟨hsec, hin⟩, htape, hgh⟩ := hg
  subst hsec
  dsimp only [randSFEDetInput, SFEFamilyState.input, SFEFamilyState.inputWith, SFEState.partyOutput,
    toReal]
  split_ifs with hd ha
  · refine congrArg (Option.map _) ?_
    dsimp only [SFEState.eval?]
    by_cases hall : ∀ j : Fin n, (g.ideal.base.sfe.inputs j).isSome
    · have hall' : ∀ j : Fin n, ((g.ideal.base.sfe.inputs j).map
          (· ++ Function.update g.ghost i₀ r j)).isSome := fun j => by
        simpa only [Option.isSome_map] using hall j
      rw [dite_eq_left hall, dite_eq_left hall']
      refine congrArg some (funext fun k => ?_)
      rw [tapePosterior, ite_eq_left ((SFEState.allSubmitted_eq_true _).mpr hall)] at hr
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
      simp only [Option.get_map]
      refine (circuitFamilyEval_xorRandCircuit n wIn wRand wOut C g.ideal.base.secParam
        (x := fun j => (g.ideal.base.sfe.inputs j).get (hall j)) (fun j => hin j _ (by simp))
        (fun j => ?_) k).trans ?_
      · by_cases hj : j = i₀
        · subst hj
          simp
        · rw [Function.update_of_ne hj]
          exact hgh j hj (hall j)
      · rw [listXor_posterior _ _ _ htape]
    · have hall' : ¬ ∀ j : Fin n, ((g.ideal.base.sfe.inputs j).map
          (· ++ Function.update g.ghost i₀ r j)).isSome := fun h => hall fun j => by
        simpa only [Option.isSome_map] using h j
      rw [dite_eq_right hall, dite_eq_right hall']
  · rfl
  · rfl

/-- The share chosen in a submission has the tape width and does not belong to `i₀`. -/
@[expose] def RandSFEOp.Admissible (b : ℕ) (i₀ : Fin n) : RandSFEOp n → Prop
  | .submit i _ (some r) => r.length = b ∧ i ≠ i₀
  | _ => True

private theorem length_of_mem_randSFETapeLaw {b : ℕ} {i₀ i : Fin n} {x : List Bool}
    {t : Option (List Bool)} (h : (RandSFEOp.submit i x t).Admissible b i₀) {r : List Bool}
    (hr : r ∈ (randSFETapeLaw b t).support) : r.length = b := by
  cases t with
  | none => exact BitString.length_of_mem_support_uniformList hr
  | some r' =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
    exact h.1

private theorem detInput_input_rejected (i : Fin n) {x ri : List Bool} (s : SFEFamilyState n)
    (hri : ri.length = wRand s.secParam)
    (hrej : ¬(x.length = wIn s.secParam ∧ s.sfe.inputs i = none)) :
    (randSFEDetInput wIn wRand wOut C i (.input (x ++ ri)) s).2 = s := by
  simp only [randSFEDetInput, SFEFamilyState.input, SFEFamilyState.inputWith, SFEState.input,
    List.length_append, hri, Nat.add_right_cancel_iff, Option.isNone_iff_eq_none]
  split_ifs with h1 h2
  · exact absurd ⟨h1, h2⟩ hrej
  all_goals rfl

private theorem detInput_input_accepted (i₀ i : Fin n) {x ri : List Bool} (g : RandSFEGhost n)
    (r t : List Bool) (hri : ri.length = wRand g.ideal.base.secParam)
    (hx : x.length = wIn g.ideal.base.secParam) (hi : g.ideal.base.sfe.inputs i = none) :
    (randSFEDetInput wIn wRand wOut C i (.input (x ++ ri)) (toReal i₀ g r)).2 =
      toReal i₀ ⟨⟨g.ideal.base.submit wIn i x, t⟩, Function.update g.ghost i ri⟩
        (if i = i₀ then ri else r) := by
  simp only [randSFEDetInput, SFEFamilyState.input, SFEFamilyState.inputWith, SFEState.input,
    SFEFamilyState.submit, toReal, List.length_append, hri, hx, Option.isNone_map,
    Option.isNone_iff_eq_none.mpr hi, ↓reduceIte]
  congr 2
  funext j
  by_cases hj : j = i <;> by_cases h0 : j = i₀ <;> subst_vars <;>
    simp_all [Function.update_apply, eq_comm]

/-- Whether or not a submission completes the inputs, the share of `i₀` is uniform after it: if it
completes them, the ideal tape is fresh, and XOR with the other shares preserves uniformity. -/
private theorem bind_input_posterior {κ : ℕ} {i₀ i : Fin n} {x : List Bool} {g : RandSFEGhost n}
    (hg : g.Valid wIn wRand κ i₀) (hnot : g.ideal.base.sfe.allSubmitted = false)
    (gh : Fin n → List Bool) :
    ((RandSFEFamilyState.input wIn wRand wOut C i (.input x) g.ideal).eval.bind fun y =>
      (tapePosterior (wRand κ) i₀ ⟨y.2, gh⟩).map fun r =>
        ((Sum.inl none : Reply n), toReal i₀ ⟨y.2, gh⟩ r)) =
      (BitString.uniformList (wRand κ)).map fun r => (Sum.inl none,
        toReal i₀ ⟨⟨g.ideal.base.submit wIn i x, g.ideal.tape⟩, gh⟩ r) := by
  dsimp only [RandSFEFamilyState.input, RandSFEFamilyState.inputWith]
  rw [hnot, Bool.not_false, Bool.true_and]
  by_cases hall : (g.ideal.base.submit wIn i x).sfe.allSubmitted = true
  · rw [ite_eq_left hall, ProbComp.eval_map, BitString.eval_uniformBits, hg.tape_length,
      PMF.bind_map]
    simp only [Function.comp_def, tapePosterior, hall, ↓reduceIte, PMF.pure_map]
    exact BitString.uniformList_bind_listXor_left _ (otherTapes (wRand κ) i₀ gh) fun r =>
      PMF.pure (Sum.inl none, toReal i₀ ⟨⟨g.ideal.base.submit wIn i x, g.ideal.tape⟩, gh⟩ r)
  · rw [ite_eq_right hall, ProbComp.eval_pure, PMF.pure_bind]
    simp only [tapePosterior, hall, Bool.false_eq_true, ↓reduceIte]

private theorem input_rejected {i : Fin n} {x : List Bool} (s : RandSFEFamilyState n)
    (hrej : ¬(x.length = wIn s.base.secParam ∧ s.base.sfe.inputs i = none)) :
    RandSFEFamilyState.input wIn wRand wOut C i (.input x) s = pure (none, s) := by
  have hb : s.base.submit wIn i x = s.base := by
    dsimp only [SFEFamilyState.submit, SFEFamilyState.inputWith, SFEState.input]
    split_ifs with h1 h2
    · exact absurd ⟨h1, Option.isNone_iff_eq_none.mp h2⟩ hrej
    · rfl
    · rfl
  simp only [RandSFEFamilyState.input, RandSFEFamilyState.inputWith, hb, Bool.not_and_self,
    Bool.false_eq_true, ↓reduceIte]

private theorem bind_uniform_submit_accepted {κ : ℕ} {i₀ i : Fin n} {x : List Bool}
    {t : Option (List Bool)} {g : RandSFEGhost n} (hg : g.Valid wIn wRand κ i₀)
    (hop : (RandSFEOp.submit i x t).Admissible (wRand κ) i₀)
    (hx : x.length = wIn g.ideal.base.secParam) (hi : g.ideal.base.sfe.inputs i = none) :
    ((BitString.uniformList (wRand κ)).bind fun r => (randSFETapeLaw (wRand κ) t).bind fun ri =>
      PMF.pure ((Sum.inl none : Reply n),
        (randSFEDetInput wIn wRand wOut C i (.input (x ++ ri)) (toReal i₀ g r)).2)) =
      (randSFETapeLaw (wRand κ) t).bind fun ri => (BitString.uniformList (wRand κ)).map fun r =>
        (Sum.inl none, toReal i₀ ⟨⟨g.ideal.base.submit wIn i x, g.ideal.tape⟩,
          Function.update g.ghost i ri⟩ r) := by
  let s' : RandSFEFamilyState n := ⟨g.ideal.base.submit wIn i x, g.ideal.tape⟩
  have hstep (r : List Bool) := Probability.PMF.bind_congr_on_support (randSFETapeLaw (wRand κ) t)
    (fun ri => PMF.pure ((Sum.inl none : Reply n),
      (randSFEDetInput wIn wRand wOut C i (.input (x ++ ri)) (toReal i₀ g r)).2))
    (fun ri => PMF.pure (Sum.inl none,
      toReal i₀ ⟨s', Function.update g.ghost i ri⟩ (if i = i₀ then ri else r))) fun ri hri => by
      rw [detInput_input_accepted wIn wRand wOut C i₀ i g r g.ideal.tape
        ((length_of_mem_randSFETapeLaw hop hri).trans (congrArg wRand hg.base.secParam_eq.symm))
        hx hi]
  simp only [hstep]
  by_cases h0 : i = i₀
  · subst h0
    cases t with
    | some _ => exact absurd rfl hop.2
    | none =>
      have hR (st : RandSFEFamilyState n) (ri r : List Bool) :
          toReal i ⟨st, Function.update g.ghost i ri⟩ r = toReal i ⟨st, g.ghost⟩ r := by
        simp only [toReal, Function.update_idem]
      simp only [↓reduceIte, hR, randSFETapeLaw, Option.elim_none, PMF.bind_const]
      rfl
  · simp only [h0, ↓reduceIte]
    exact PMF.bind_comm _ _ _

private theorem bind_tapePosterior_submit {κ : ℕ} {i₀ i : Fin n} {x : List Bool}
    {t : Option (List Bool)} {g : RandSFEGhost n} (hg : g.Valid wIn wRand κ i₀)
    (hop : (RandSFEOp.submit i x t).Admissible (wRand κ) i₀) :
    ((tapePosterior (wRand κ) i₀ g).bind fun r =>
      realStep (randSFEDetInput wIn wRand wOut C) SFEFamilyState.backdoor (wRand κ) (.submit i x t)
        (toReal i₀ g r)) =
      (step wIn wRand wOut C κ (.submit i x t) g).eval.bind fun y =>
        (tapePosterior (wRand κ) i₀ y.2).map fun r => (y.1, toReal i₀ y.2 r) := by
  simp only [realStep, step, ProbComp.eval_bind, ProbComp.eval_pure, eval_randSFEDrawTape,
    PMF.bind_bind, PMF.pure_bind]
  by_cases hacc : x.length = wIn g.ideal.base.secParam ∧ g.ideal.base.sfe.inputs i = none
  · have hnot : g.ideal.base.sfe.allSubmitted = false := Bool.eq_false_iff.mpr fun h => by
      simpa [hacc.2] using (SFEState.allSubmitted_eq_true _).mp h i
    have hpost : tapePosterior (wRand κ) i₀ g = BitString.uniformList (wRand κ) := by
      simp only [tapePosterior, hnot, Bool.false_eq_true, ↓reduceIte]
    simp only [hacc, and_self, ↓reduceIte, bind_input_posterior wIn wRand wOut C hg hnot, hpost]
    exact bind_uniform_submit_accepted wIn wRand wOut C hg hop hacc.1 hacc.2
  · simp only [hacc, ↓reduceIte, input_rejected wIn wRand wOut C g.ideal hacc, ProbComp.eval_pure,
      PMF.pure_bind, PMF.bind_const]
    refine congrArg (PMF.bind _) (funext fun r => (Probability.PMF.bind_congr_on_support _ _
      (fun _ => PMF.pure (Sum.inl none, toReal i₀ g r)) fun ri hri => ?_).trans
        (PMF.bind_const _ _))
    exact congrArg (fun s => PMF.pure ((Sum.inl none : Reply n), s))
      (detInput_input_rejected wIn wRand wOut C i (toReal i₀ g r)
        ((length_of_mem_randSFETapeLaw hop hri).trans (congrArg wRand hg.base.secParam_eq.symm))
        fun h => hacc ⟨h.1, Option.map_eq_none_iff.mp h.2⟩)

private theorem inputs_backdoor (q : SFEBackdoor n) (s : RandSFEFamilyState n) :
    (RandSFEFamilyState.backdoor q s).2.base.sfe.inputs = s.base.sfe.inputs := by
  cases q with
  | query | abort => rfl
  | deliver i =>
    dsimp only [RandSFEFamilyState.backdoor, SFEFamilyState.backdoor, SFEState.backdoor]
    split_ifs <;> rfl

/-- `RandSFEGhost.tapePosterior` commutes with every effect of an activation. -/
theorem RandSFEGhost.bind_tapePosterior_realStep {κ : ℕ} {i₀ : Fin n} {op : RandSFEOp n}
    {g : RandSFEGhost n} (hg : g.Valid wIn wRand κ i₀) (hop : op.Admissible (wRand κ) i₀) :
    ((tapePosterior (wRand κ) i₀ g).bind fun r =>
      realStep (randSFEDetInput wIn wRand wOut C) SFEFamilyState.backdoor (wRand κ) op
        (toReal i₀ g r)) =
      (step wIn wRand wOut C κ op g).eval.bind fun y =>
        (tapePosterior (wRand κ) i₀ y.2).map fun r => (y.1, toReal i₀ y.2 r) := by
  cases op with
  | noop =>
    simp only [step, realStep, ProbComp.eval_pure, PMF.pure_bind]
    rfl
  | submit _ _ _ => exact bind_tapePosterior_submit wIn wRand wOut C hg hop
  | poll _ =>
    simp only [step, RandSFEFamilyState.input, RandSFEFamilyState.inputWith, pure_bind,
      ProbComp.eval_pure, PMF.pure_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    dsimp only [realStep]
    rw [detInput_query_toReal wIn wRand wOut C hg hr]
    rfl
  | back q =>
    have hb (r : List Bool) : SFEFamilyState.backdoor q (toReal i₀ g r) =
        ((RandSFEFamilyState.backdoor q g.ideal).1,
          toReal i₀ ⟨(RandSFEFamilyState.backdoor q g.ideal).2, g.ghost⟩ r) := by
      cases q <;> simp only [RandSFEFamilyState.backdoor, SFEFamilyState.backdoor,
        SFEState.backdoor, SFEState.status, SFEState.allSubmitted, toReal, Option.isSome_map,
        Bool.and_eq_true, decide_eq_true_eq]
      split_ifs <;> rfl
    have hpost : tapePosterior (wRand κ) i₀ ⟨(RandSFEFamilyState.backdoor q g.ideal).2, g.ghost⟩ =
        tapePosterior (wRand κ) i₀ g := by
      simp only [tapePosterior, SFEState.allSubmitted, inputs_backdoor]
      rfl
    simp only [step, ProbComp.eval_pure, PMF.pure_bind, hpost, realStep, hb]
    rfl

/-- Every effect preserves the length invariant. -/
theorem RandSFEGhost.valid_step {κ : ℕ} {i₀ : Fin n} {op : RandSFEOp n}
    {g : RandSFEGhost n} (hg : g.Valid wIn wRand κ i₀) (hop : op.Admissible (wRand κ) i₀)
    {y : Reply n × RandSFEGhost n}
    (hy : y ∈ (step wIn wRand wOut C κ op g).eval.support) : y.2.Valid wIn wRand κ i₀ := by
  cases op with
  | noop | poll _ =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact hg
  | back q =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact ⟨hg.base.backdoor q, hg.tape_length,
      fun i h0 h => hg.ghost_length i h0 (inputs_backdoor q g.ideal ▸ h)⟩
  | submit i x t =>
    supp_cases hy [step, eval_randSFEDrawTape] with ⟨r, hr, y', hy', rfl⟩
    have hrlen := length_of_mem_randSFETapeLaw hop hr
    by_cases hacc : x.length = wIn g.ideal.base.secParam ∧ g.ideal.base.sfe.inputs i = none
    · have hbase : y'.2.base = g.ideal.base.submit wIn i x ∧ y'.2.tape.length = wRand κ := by
        dsimp only [RandSFEFamilyState.input, RandSFEFamilyState.inputWith] at hy'
        split_ifs at hy'
        · rw [ProbComp.eval_map, BitString.eval_uniformBits, PMF.mem_support_map_iff] at hy'
          obtain ⟨t', ht', rfl⟩ := hy'
          exact ⟨rfl, (BitString.length_of_mem_support_uniformList ht').trans hg.tape_length⟩
        · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy'
          exact ⟨rfl, hg.tape_length⟩
      have hinputs : (g.ideal.base.submit wIn i x).sfe.inputs =
          Function.update g.ideal.base.sfe.inputs i (some x) := by
        simp [SFEFamilyState.submit, SFEState.input, hacc]
      simp only [hacc, and_self, ↓reduceIte]
      refine ⟨hbase.1 ▸ hg.base.inputWith (fun _ _ _ => []) i (.input x), hbase.2,
        fun j h0 hj => ?_⟩
      rw [hbase.1, hinputs] at hj
      change (Function.update g.ghost i r j).length = _
      by_cases hji : j = i
      · subst hji
        rwa [Function.update_self]
      · rw [Function.update_of_ne hji] at hj ⊢
        exact hg.ghost_length j h0 hj
    · rw [input_rejected wIn wRand wOut C g.ideal hacc] at hy'
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy'
      simp only [hacc, ↓reduceIte]
      exact hg

end Ghost

end Cslib.Crypto.Protocols.UC
