/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Encoding.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PCP.TwoProverGame.Doubled
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.PolyTime

/-!
# Sentinel-bit fixed-length answer framing for two-prover games

Normal-form verifiers (`Cslib.Complexity.MIPStar.NormalFormVerifier`) operate on variable-length
bitstring answers of length at most `T` (`Cslib.Complexity.MIPStar.BoundedAns T`), whereas landed
`Cslib.Complexity.GameVerifier.game`
(`CslibFrontier/Computability/Complexity/Classes/MIPStar/Defs.lean`) uses fixed-length bitstrings
`Fin B → Bool`. This module bridges the two answer alphabets without changing entangled game
value.

An answer `u : List Bool` of length at most `T` is framed into a fixed length `T + 1` (or any
length `B ≥ T + 1` via `B - 1`) by prepending `false` padding followed by a leading sentinel bit
`true`:
`sentinelFrame T u = List.replicate (T - u.length) false ++ true :: u`.
Unframing (`sentinelUnframe`) strips leading `false` bits and strips the leading `true` sentinel,
returning `none` exclusively on all-`false` strings. Both framing and unframing are certified
`ComputableInPolyTime` (`@[fun_prop]`).

For any partial-decoder answer embedding (`Cslib.PCP.TwoProverGame.embedAnswers`) admitting right
inverses on both sides, post-processing POVMs via `Cslib.Quantum.POVM.map` proves exact
invariance of `TwoProverGame.quantumValue` (`Cslib.PCP.TwoProverGame.quantumValue_embedAnswers_eq`).
Instantiating this lemma yields exact entangled-value preservation for sentinel-framed games
(`Cslib.Complexity.MIPStar.quantumValue_sentinelFramed_eq`) and for answer-bound widening when
long answers are rejected (`Cslib.Complexity.MIPStar.quantumValue_widenBoundedAns_eq`).

## Main definitions

* `Cslib.Complexity.MIPStar.BoundedAns`: bitstrings of length at most `T`, with `Fintype` and
  `DecidableEq` instances.
* `Cslib.Complexity.MIPStar.sentinelFrame`, `Cslib.Complexity.MIPStar.sentinelUnframe`,
  `Cslib.Complexity.MIPStar.sentinelUnframeBounded`, `Cslib.Complexity.MIPStar.sentinelFrameFin`:
  sentinel-bit fixed-length framing and unframing.
* `Cslib.PCP.TwoProverGame.embedAnswers`: lifting a game to larger answer alphabets via partial
  decoders (rejecting malformed answers).
* `Cslib.Complexity.MIPStar.sentinelFramedGame`: sentinel-framed fixed-length game on
  `Fin B → Bool`.

## Main results

* `Cslib.Complexity.MIPStar.sentinelUnframe_sentinelFrame`,
  `Cslib.Complexity.MIPStar.sentinelFrame_sentinelUnframe`,
  `Cslib.Complexity.MIPStar.sentinelUnframeBounded_ofFn_sentinelFrameFin`: exact round-trip and
  malformed-input characterization.
* `Cslib.Complexity.MIPStar.computableInPolyTime_sentinelFrame`,
  `Cslib.Complexity.MIPStar.computableInPolyTime_sentinelUnframe`: polynomial-time `@[fun_prop]`
  certificates.
* `Cslib.PCP.TwoProverGame.quantumValue_embedAnswers_eq`: exact `quantumValue` invariance under
  retractable partial-decoder answer embeddings.
* `Cslib.Complexity.MIPStar.quantumValue_sentinelFramed_eq`,
  `Cslib.Complexity.MIPStar.hasPerfectPCC_sentinelFramed`: exact `quantumValue` and
  `HasPerfectPCC` preservation under sentinel framing for any `B ≥ T + 1`.
* `Cslib.Complexity.MIPStar.quantumValue_widenBoundedAns_eq`: exact `quantumValue` invariance
  under widening `T₁ ≤ T₂` when answers longer than `T₁` are rejected.

## References

* [Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, *MIP* = RE*
  (arXiv:2001.04383v4)][JNVWY2020], §5.3-§5.4.
* Architectural bridge between variable-length normal-form answers and fixed-length `GameVerifier`
  answers informed by Thomas Vidick, `https://github.com/vidick/MIPRE-formalization` (commit
  `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0; architectural reference only, no code
  copied).
* Direct `CslibFrontier` dependencies authored by Christian Reitwiessner
  (`Encodings/Option`, `Encodings/Unary`), Devon Tuma, Josha Dekker, Kexing Ying, and Renfei Zhou
  (`Probability/PMF/Event`), and Jonathan Katz (`Foundations/Data/List/OfFnGetD`) in
  `https://github.com/cslib-community/cslib-frontier` (Apache-2.0).
-/

public section

namespace Cslib.PCP

open Cslib.Quantum

namespace TwoProverGame

private noncomputable def mapStrategyAnswers {X Y A B A' B' ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B']
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y A B ι κ) (fA : A → A') (fB : B → B') :
    QuantumStrategy X Y A' B' ι κ where
  state := S.state
  norm_state := S.norm_state
  alice x := (S.alice x).map fA
  bob y := (S.bob y).map fB

private theorem answers_mapStrategyAnswers {X Y A B A' B' ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B']
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y A B ι κ) (fA : A → A') (fB : B → B') (x : X) (y : Y) :
    (mapStrategyAnswers S fA fB).answers x y = (S.answers x y).map (Prod.map fA fB) := by
  simp only [QuantumStrategy.answers, mapStrategyAnswers, POVM.kronecker_map, POVM.measure_map]

variable {X Y A B A' B' : Type*}

/-- Lift a game `G : TwoProverGame X Y A B` to larger answer alphabets `A'`, `B'` via partial
decoders `decA : A' → Option A` and `decB : B' → Option B`, rejecting whenever either answer fails
to decode. -/
@[expose] def embedAnswers (G : TwoProverGame X Y A B) (decA : A' → Option A)
    (decB : B' → Option B) :
    TwoProverGame X Y A' B' where
  questions := G.questions
  accepts x y a' b' :=
    match decA a', decB b' with
    | some a, some b => G.accepts x y a b
    | _, _ => False

/-- The question distribution of `G.embedAnswers decA decB` is `G.questions`. -/
@[simp, scoped grind =]
theorem embedAnswers_questions (G : TwoProverGame X Y A B) (decA : A' → Option A)
    (decB : B' → Option B) : (G.embedAnswers decA decB).questions = G.questions := by
  unfold embedAnswers
  rfl

private theorem answersWinProb_map_le {G₁ : TwoProverGame X Y A B} {G₂ : TwoProverGame X Y A' B'}
    (hq : G₁.questions = G₂.questions) (fA : A → A') (fB : B → B')
    (hacc : ∀ x y a b, G₁.accepts x y a b → G₂.accepts x y (fA a) (fB b))
    (ans : X → Y → PMF (A × B)) :
    G₁.answersWinProb ans ≤ G₂.answersWinProb (fun x y => (ans x y).map (Prod.map fA fB)) := by
  unfold answersWinProb SeededGame.answersWinProb
  dsimp only [toSeeded, id]
  rw [hq]
  let g : (X × Y) × A × B → (X × Y) × A' × B' := fun z => (z.1, Prod.map fA fB z.2)
  have hbind : (G₂.questions.bind fun q =>
      ((ans q.1 q.2).map (Prod.map fA fB)).map fun ab => (q, ab)) =
      (G₂.questions.bind fun q => (ans q.1 q.2).map fun ab => (q, ab)).map g := by
    rw [PMF.map_bind]
    refine congrArg (PMF.bind G₂.questions) (funext fun q => ?_)
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  rw [hbind, PMF.toOuterMeasure_map_apply]
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
  refine MeasureTheory.OuterMeasure.mono _ ?_
  rintro ⟨⟨x, y⟩, a, b⟩ hab
  exact hacc x y a b hab

private theorem quantumValue_embedAnswers_le_empty {G : TwoProverGame X Y A B} [Fintype A]
    [Fintype B] [Fintype A'] [Fintype B'] {decA : A' → Option A} {decB : B' → Option B}
    (h : IsEmpty A ∨ IsEmpty B) :
    (G.embedAnswers decA decB).quantumValue ≤ G.quantumValue := by
  refine ((G.embedAnswers decA decB).quantumValue_le G.quantumValue_nonneg fun S => ?_)
  have h0 : (G.embedAnswers decA decB).quantumWinProb S = 0 := by
    have hfalse : ∀ x y a' b', ¬ (G.embedAnswers decA decB).accepts x y a' b' := by
      intro x y a' b'
      rcases h with hA | hB
      · cases ha : decA a' with
        | none => simp [embedAnswers]
        | some a => exact hA.elim a
      · cases hb : decB b' with
        | none => simp [embedAnswers]
        | some b => exact hB.elim b
    have hset : {z | (G.embedAnswers decA decB).AcceptsRound z} = ∅ := by
      ext ⟨⟨x, y⟩, a', b'⟩
      simp [acceptsRound_eq, hfalse x y a' b']
    rw [quantumWinProb, answersWinProb_eq, hset]
    simp
  rw [h0]
  exact G.quantumValue_nonneg

/-- **Answer-embedding value invariance:** lifting a game along partial decoders `(decA, decB)`
that admit right inverses `(encA, encB)` preserves `TwoProverGame.quantumValue` identically. -/
theorem quantumValue_embedAnswers_eq (G : TwoProverGame X Y A B) [Fintype A] [Fintype B]
    [Fintype A'] [Fintype B'] (decA : A' → Option A) (decB : B' → Option B)
    (encA : A → A') (encB : B → B')
    (hA : ∀ a, decA (encA a) = some a) (hB : ∀ b, decB (encB b) = some b) :
    (G.embedAnswers decA decB).quantumValue = G.quantumValue := by
  classical
  refine le_antisymm ?_ ?_
  · by_cases hne : Nonempty A ∧ Nonempty B
    · obtain ⟨⟨a₀⟩, ⟨b₀⟩⟩ := hne
      let fA : A' → A := fun a' => (decA a').getD a₀
      let fB : B' → B := fun b' => (decB b').getD b₀
      refine (G.embedAnswers decA decB).quantumValue_le G.quantumValue_nonneg fun S => ?_
      have hle : (G.embedAnswers decA decB).quantumWinProb S ≤
          G.quantumWinProb (mapStrategyAnswers S fA fB) := by
        rw [quantumWinProb, quantumWinProb]
        have hEq : (mapStrategyAnswers S fA fB).answers =
            fun x y => (S.answers x y).map (Prod.map fA fB) :=
          funext₂ (answers_mapStrategyAnswers S fA fB)
        rw [hEq]
        refine answersWinProb_map_le (G₁ := G.embedAnswers decA decB) (G₂ := G)
          (G.embedAnswers_questions decA decB) fA fB (fun x y a' b' hab => ?_) S.answers
        simp only [embedAnswers] at hab
        cases hda : decA a' <;> cases hdb : decB b' <;> simp_all [fA, fB]
      exact hle.trans (G.quantumWinProb_le_quantumValue _)
    · rw [not_and_or, not_nonempty_iff, not_nonempty_iff] at hne
      exact quantumValue_embedAnswers_le_empty hne
  · refine G.quantumValue_le (G.embedAnswers decA decB).quantumValue_nonneg fun S => ?_
    have hle : G.quantumWinProb S ≤ (G.embedAnswers decA decB).quantumWinProb
        (mapStrategyAnswers S encA encB) := by
      rw [quantumWinProb, quantumWinProb]
      have hEq : (mapStrategyAnswers S encA encB).answers =
          fun x y => (S.answers x y).map (Prod.map encA encB) :=
        funext₂ (answers_mapStrategyAnswers S encA encB)
      rw [hEq]
      refine answersWinProb_map_le (G₁ := G) (G₂ := G.embedAnswers decA decB)
        (G.embedAnswers_questions decA decB).symm encA encB (fun x y a b hab => ?_) S.answers
      simpa [embedAnswers, hA a, hB b] using hab
    exact hle.trans ((G.embedAnswers decA decB).quantumWinProb_le_quantumValue _)

end TwoProverGame

end Cslib.PCP

namespace Cslib.Complexity.MIPStar

open Cslib.PCP Turing.MultiTapeTM

/-! ## Bounded-length answers and sentinel-bit framing -/

/-- Variable-length bitstring answers of length at most `T`. -/
abbrev BoundedAns (T : ℕ) : Type := {u : List Bool // u.length ≤ T}

/-- Frame a bitstring `u` into fixed length `T + 1` (when `u.length ≤ T`) by prepending
`T - u.length` `false` padding bits followed by a sentinel `true` bit and `u`. -/
@[expose] def sentinelFrame (T : ℕ) (u : List Bool) : List Bool :=
  List.replicate (T - u.length) false ++ true :: u

/-- Unframe a sentinel-framed bitstring by stripping leading `false` bits and the leading `true`
sentinel; returns `none` iff the input contains no `true` bit. -/
@[expose] def sentinelUnframe (w : List Bool) : Option (List Bool) :=
  match w.dropWhile (! ·) with
  | true :: u => some u
  | _ => none

/-- Length of `sentinelFrame T u` when `u.length ≤ T`. -/
@[scoped grind =]
theorem length_sentinelFrame {T : ℕ} {u : List Bool} (hu : u.length ≤ T) :
    (sentinelFrame T u).length = T + 1 := by
  simp only [sentinelFrame, List.length_append, List.length_replicate, List.length_cons]
  omega

/-- `sentinelUnframe` on the empty word returns `none`. -/
@[simp, scoped grind =]
theorem sentinelUnframe_nil : sentinelUnframe [] = none := rfl

/-- `sentinelUnframe` strips a leading `true` sentinel immediately. -/
@[simp, scoped grind =]
theorem sentinelUnframe_cons_true (u : List Bool) : sentinelUnframe (true :: u) = some u := rfl

/-- `sentinelUnframe` skips a leading `false` padding bit. -/
@[simp, scoped grind =]
theorem sentinelUnframe_cons_false (w : List Bool) :
    sentinelUnframe (false :: w) = sentinelUnframe w := rfl

/-- `sentinelUnframe` rejects any all-`false` string. -/
@[simp, scoped grind =]
theorem sentinelUnframe_replicate_false (k : ℕ) :
    sentinelUnframe (List.replicate k false) = none := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [List.replicate_succ, sentinelUnframe_cons_false] using ih

/-- `sentinelUnframe` is a left inverse of `sentinelFrame T` for every `T` and `u`. -/
@[simp, scoped grind =]
theorem sentinelUnframe_sentinelFrame (T : ℕ) (u : List Bool) :
    sentinelUnframe (sentinelFrame T u) = some u := by
  unfold sentinelFrame
  induction (T - u.length) with
  | zero => rfl
  | succ k ih =>
    simpa only [List.replicate_succ, List.cons_append, sentinelUnframe_cons_false] using ih

/-- Any length-`(T + 1)` string that unframes to `some u` satisfies `u.length ≤ T` and equals
`sentinelFrame T u`. -/
theorem sentinelFrame_sentinelUnframe {T : ℕ} {w u : List Bool}
    (hw : sentinelUnframe w = some u) (hlen : w.length = T + 1) :
    u.length ≤ T ∧ sentinelFrame T u = w := by
  induction w generalizing T with
  | nil => simp at hw
  | cons b ws ih =>
    cases b
    · rw [sentinelUnframe_cons_false] at hw
      cases T with
      | zero =>
        simp only [List.length_cons, Nat.add_eq_right] at hlen
        rw [List.length_eq_zero_iff.mp hlen] at hw
        simp at hw
      | succ T' =>
        have hlen' : ws.length = T' + 1 := by simpa using hlen
        obtain ⟨hle, hframe⟩ := ih hw hlen'
        refine ⟨by omega, ?_⟩
        rw [sentinelFrame, show T' + 1 - u.length = (T' - u.length) + 1 by omega,
          List.replicate_succ, List.cons_append]
        exact congrArg (false :: ·) hframe
    · rw [sentinelUnframe_cons_true, Option.some.injEq] at hw
      subst hw
      have hlen' : ws.length = T := by simpa using hlen
      exact ⟨hlen'.le, by simp [sentinelFrame, hlen']⟩

/-- Bounded sentinel unframing: unframes `w` and checks that the payload has length at most `T`. -/
@[expose] def sentinelUnframeBounded (T : ℕ) (w : List Bool) : Option (BoundedAns T) :=
  match sentinelUnframe w with
  | some u => if h : u.length ≤ T then some ⟨u, h⟩ else none
  | none => none

/-- Fixed-length `Fin B → Bool` encoding of a `BoundedAns T` (round-trips when `T + 1 ≤ B`). -/
@[expose] def sentinelFrameFin (T B : ℕ) (u : BoundedAns T) : Fin B → Bool :=
  let w := sentinelFrame (B - 1) u.val
  fun i => w.getD i false

/-- `List.ofFn (sentinelFrameFin T B u)` recovers `sentinelFrame (B - 1) u.val` for `T + 1 ≤ B`. -/
@[simp, scoped grind =]
theorem ofFn_sentinelFrameFin {T B : ℕ} (hTB : T + 1 ≤ B) (u : BoundedAns T) :
    List.ofFn (sentinelFrameFin T B u) = sentinelFrame (B - 1) u.val :=
  List.ofFn_getD_eq_of_length false (by
    rw [length_sentinelFrame (Nat.le_trans u.property (Nat.le_sub_one_of_lt hTB))]
    omega)

/-- `sentinelUnframeBounded T` is a left inverse of `List.ofFn ∘ sentinelFrameFin T B`. -/
@[scoped grind =]
theorem sentinelUnframeBounded_ofFn_sentinelFrameFin {T B : ℕ} (hTB : T + 1 ≤ B)
    (u : BoundedAns T) :
    sentinelUnframeBounded T (List.ofFn (sentinelFrameFin T B u)) = some u := by
  simp [sentinelUnframeBounded, ofFn_sentinelFrameFin hTB, u.property]

/-- `Fintype` instance for `BoundedAns T` induced by sentinel framing into `Fin (T + 1) → Bool`. -/
instance instFintypeBoundedAns (T : ℕ) : Fintype (BoundedAns T) :=
  Fintype.ofEquiv {w : Fin (T + 1) → Bool // (sentinelUnframe (List.ofFn w)).isSome = true}
    { toFun := fun w =>
        let u := (sentinelUnframe (List.ofFn w.val)).get (by simpa using w.property)
        ⟨u, (sentinelFrame_sentinelUnframe (Option.some_get _).symm List.length_ofFn).1⟩
      invFun := fun u => ⟨sentinelFrameFin T (T + 1) u, by
        simp only [ofFn_sentinelFrameFin le_rfl, sentinelUnframe_sentinelFrame, Option.isSome_some]⟩
      left_inv := fun w => by
        apply Subtype.ext
        have hsome : sentinelUnframe (List.ofFn w.val) =
            some ((sentinelUnframe (List.ofFn w.val)).get (by simpa using w.property)) :=
          (Option.some_get _).symm
        have hframe := (sentinelFrame_sentinelUnframe hsome List.length_ofFn).2
        funext i
        simp only [sentinelFrameFin, Nat.add_sub_cancel, hframe]
        rw [List.getD_ofFn_eq_dite]
        simp [i.isLt]
      right_inv := fun u => by
        apply Subtype.ext
        simp only [ofFn_sentinelFrameFin le_rfl, sentinelUnframe_sentinelFrame, Option.get_some] }

/-- `Nonempty` instance for `BoundedAns T` witnessed by the empty bitstring `[]`. -/
instance instNonemptyBoundedAns (T : ℕ) : Nonempty (BoundedAns T) :=
  ⟨⟨[], Nat.zero_le T⟩⟩

/-! ## Polynomial-time certificates for sentinel framing and unframing -/

/-- `sentinelFrame` is computable in polynomial time when the bound is in unary. -/
@[fun_prop]
theorem computableInPolyTime_sentinelFrame {α : Type} {enc : α ↪ List Bool}
    {T : α → ℕ} {u : α → List Bool}
    (hT : ComputableInPolyTime T enc encUnary)
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun a => sentinelFrame (T a) (u a)) enc encBits := by
  unfold sentinelFrame
  polytime

private def unframeStep (st : Bool × List Bool) (b : Bool) : Bool × List Bool :=
  if st.1 then (true, st.2 ++ [b]) else if b then (true, []) else (false, [])

private theorem foldl_unframeStep_true (acc w : List Bool) :
    w.foldl unframeStep (true, acc) = (true, acc ++ w) := by
  induction w generalizing acc with
  | nil => simp
  | cons b ws ih =>
    simp only [List.foldl_cons, unframeStep, ↓reduceIte, ih, List.append_assoc,
      List.singleton_append]

private theorem sentinelUnframe_eq_foldl (w : List Bool) :
    sentinelUnframe w =
      let st := w.foldl unframeStep (false, [])
      if st.1 then some st.2 else none := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
    cases b
    · simpa only [sentinelUnframe_cons_false, List.foldl_cons, unframeStep, Bool.false_eq_true,
        ↓reduceIte] using ih
    · simp only [sentinelUnframe_cons_true, List.foldl_cons, unframeStep, Bool.false_eq_true,
        ↓reduceIte, ↓reduceIte, foldl_unframeStep_true, List.nil_append]

private theorem computableInPolyTime_sentinelUnframe_id :
    ComputableInPolyTime sentinelUnframe encBits (encSilentOption encBits) := by
  have hstep : ComputableInPolyTime (fun p : (Bool × List Bool) × Bool => unframeStep p.1 p.2)
      (encProd (encProd encBool encBits) encBool) (encProd encBool encBits) := by
    unfold unframeStep
    polytime
  have hfold : ComputableInPolyTime (fun w : List Bool => w.foldl unframeStep (false, []))
      encBits (encProd encBool encBits) :=
    ComputableInPolyTime.foldl_of_bounded_growth (encA := encBool) (encL := encBits)
      (encB := encProd encBool encBits)
      (list := id) (init := fun _ => (false, [])) (step := unframeStep)
      ComputableInPolyTime.id' (ComputableInPolyTime.const _) hstep (growth := 1) fun st b => by
        simp only [unframeStep, length_encProd, encBits_apply]
        cases st.1 <;> cases b <;> simp <;> omega
  have hpost : ComputableInPolyTime
      (fun st : Bool × List Bool => if st.1 then some st.2 else (none : Option (List Bool)))
      (encProd encBool encBits) (encSilentOption encBits) := by
    polytime
  exact (hpost.comp hfold).of_enc_eq fun w => congrArg (encSilentOption encBits)
    (sentinelUnframe_eq_foldl w)

/-- `sentinelUnframe` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_sentinelUnframe {α : Type} {enc : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => sentinelUnframe (w a)) enc (encSilentOption encBits) :=
  computableInPolyTime_sentinelUnframe_id.comp hw

/-! ## Sentinel-framed games and answer-bound widening -/

/-- The fixed-length sentinel-framed version of a bounded-answer game `G`, accepting fixed-length
`Fin B → Bool` answers iff both unframe to answers of length at most `T` accepted by `G`. -/
@[expose] def sentinelFramedGame {X Y : Type*} (T B : ℕ)
    (G : TwoProverGame X Y (BoundedAns T) (BoundedAns T)) :
    TwoProverGame X Y (Fin B → Bool) (Fin B → Bool) :=
  G.embedAnswers (fun u => sentinelUnframeBounded T (List.ofFn u))
    (fun v => sentinelUnframeBounded T (List.ofFn v))

/-- **Sentinel-bit fixed-length answer framing preserves `quantumValue` identically** for every
fixed answer length `B ≥ T + 1`. -/
@[scoped grind =]
theorem quantumValue_sentinelFramed_eq {X Y : Type*} {T B : ℕ} (hTB : T + 1 ≤ B)
    (G : TwoProverGame X Y (BoundedAns T) (BoundedAns T)) :
    (sentinelFramedGame T B G).quantumValue = G.quantumValue :=
  G.quantumValue_embedAnswers_eq
    (fun u => sentinelUnframeBounded T (List.ofFn u))
    (fun v => sentinelUnframeBounded T (List.ofFn v))
    (sentinelFrameFin T B) (sentinelFrameFin T B)
    (sentinelUnframeBounded_ofFn_sentinelFrameFin hTB)
    (sentinelUnframeBounded_ofFn_sentinelFrameFin hTB)

/-- Sentinel framing preserves `HasPerfectPCC` whenever `T + 1 ≤ B`. -/
theorem hasPerfectPCC_sentinelFramed {X : Type*} {T B : ℕ} (hTB : T + 1 ≤ B)
    {G : TwoProverGame X X (BoundedAns T) (BoundedAns T)} (h : G.HasPerfectPCC) :
    (sentinelFramedGame T B G).HasPerfectPCC :=
  h.mapAnswers (sentinelFrameFin T B) rfl fun _ _ _ a b hab => by
    simp only [sentinelFramedGame, TwoProverGame.embedAnswers,
      sentinelUnframeBounded_ofFn_sentinelFrameFin hTB]
    exact hab

/-- **Answer-bound widening invariance:** if a game on `BoundedAns T₂` (`T₁ ≤ T₂`) rejects all
answers longer than `T₁` and agrees with `G₁` on answers of length at most `T₁`, then the two
games have the same entangled value. -/
theorem quantumValue_widenBoundedAns_eq {X Y : Type*} {T₁ T₂ : ℕ} (hle : T₁ ≤ T₂)
    (G₁ : TwoProverGame X Y (BoundedAns T₁) (BoundedAns T₁))
    (G₂ : TwoProverGame X Y (BoundedAns T₂) (BoundedAns T₂))
    (hq : G₂.questions = G₁.questions)
    (hacc : ∀ x y (a b : BoundedAns T₁),
      G₂.accepts x y ⟨a.val, a.property.trans hle⟩ ⟨b.val, b.property.trans hle⟩ ↔
        G₁.accepts x y a b)
    (hrej : ∀ x y (a b : BoundedAns T₂),
      T₁ < a.val.length ∨ T₁ < b.val.length → ¬ G₂.accepts x y a b) :
    G₂.quantumValue = G₁.quantumValue := by
  let dec : BoundedAns T₂ → Option (BoundedAns T₁) :=
    fun u => if h : u.val.length ≤ T₁ then some ⟨u.val, h⟩ else none
  let enc : BoundedAns T₁ → BoundedAns T₂ := fun u => ⟨u.val, u.property.trans hle⟩
  have hG2 : G₂ = G₁.embedAnswers dec dec := by
    cases G₁ with | mk q₁ a₁ =>
    cases G₂ with | mk q₂ a₂ =>
    dsimp only at hq hacc hrej
    subst hq
    congr 1
    funext x y u v
    apply propext
    dsimp only [TwoProverGame.embedAnswers, dec]
    split_ifs with hu hv
    · exact hacc x y ⟨u.val, hu⟩ ⟨v.val, hv⟩
    · exact ⟨fun h => (hrej x y u v (Or.inr (Nat.lt_of_not_ge hv)) h).elim, False.elim⟩
    · exact ⟨fun h => (hrej x y u v (Or.inl (Nat.lt_of_not_ge hu)) h).elim, False.elim⟩
    · exact ⟨fun h => (hrej x y u v (Or.inl (Nat.lt_of_not_ge hu)) h).elim, False.elim⟩
  rw [hG2]
  exact G₁.quantumValue_embedAnswers_eq dec dec enc enc
    (fun u => by simp [dec, enc, u.property]) (fun v => by simp [dec, enc, v.property])

/-! ## Non-vacuity and malformed-input boundary witnesses -/

private example :
    sentinelUnframe (sentinelFrame 3 [true, false]) = some [true, false] ∧
      (sentinelFrame 3 [true, false]).length = 4 ∧
      sentinelUnframe [false, false, false, false] = none := by
  decide

private example :
    let G : TwoProverGame Unit Unit (BoundedAns 1) (BoundedAns 1) :=
      { questions := PMF.pure ((), ())
        accepts := fun _ _ a b => a.val = [true] ∧ b.val = [] }
    (sentinelFramedGame 1 3 G).quantumValue = 1 ∧ (sentinelFramedGame 1 3 G).HasPerfectPCC := by
  intro G
  have hG : G.HasPerfectPCC :=
    TwoProverGame.HasPerfectPCC.of_deterministic
      (fun _ => ⟨[true], le_rfl⟩) (fun _ => ⟨[], Nat.zero_le 1⟩) fun _ _ _ => ⟨rfl, rfl⟩
  have hF := hasPerfectPCC_sentinelFramed (B := 3) (by decide) hG
  exact ⟨by rw [quantumValue_sentinelFramed_eq (by decide), hG.quantumValue_eq_one], hF⟩

-- Cross-module `HasPerfectPCC` intro/elim and `PCCStrategy` projections without `import all`.
private example {X A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (G : TwoProverGame X X A A) (G' : TwoProverGame X X B B)
    (f : A → B) (hq : G'.questions = G.questions) (h : G.HasPerfectPCC) :
    ∃ S : G.PCCStrategy,
      G.HasPerfectPCC ∧
      S.toQuantumStrategy.state = Cslib.Quantum.maxEntangled (Fin S.dim) ∧
      (∀ q, S.toQuantumStrategy.alice q = S.meas q) ∧
      (∀ q, S.toQuantumStrategy.bob q = (S.meas q).transpose) ∧
      (S.mapAnswers f hq).dim = S.dim ∧
      (∀ q, (S.mapAnswers f hq).meas q = (S.meas q).map f) := by
  obtain ⟨S, hS⟩ := (TwoProverGame.hasPerfectPCC_iff G).mp h
  obtain ⟨_, _⟩ := h.exists_pccStrategy
  exact ⟨S, TwoProverGame.HasPerfectPCC.of_pccStrategy S hS, S.toQuantumStrategy_state,
    S.toQuantumStrategy_alice, S.toQuantumStrategy_bob, S.mapAnswers_dim f hq,
    S.mapAnswers_meas f hq⟩

end Cslib.Complexity.MIPStar
