/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BoundedQuery
public import CslibFrontier.Computability.Complexity.Classes.Selective
import CslibFrontier.Computability.Complexity.Classes.Oracle.ClockedMachine
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Selective.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.ListOracle
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Tactic.PolyTime

/-!
# Positive Turing reductions to P-selective languages

A positive oracle program's accepted language can only grow when the oracle language grows.
For a P-selective binary oracle, any positive polynomial-time Turing reduction can be replaced
by one that either decides directly or asks one membership question and returns its answer.
Both the clock and the query bound are uniform in the oracle. If the target has both a member
and a nonmember, these two words can replace the direct decisions, giving a many-one reduction.

The proof uses Eisenstat's simulation. With `S(q)` the words the selector picks over `q`, answer
each simulated request `q` by whether the original program rejects against `S(q)`. After an
accepting simulation take a selector loser of the yes-queries; after a rejecting simulation take
a selector winner of the no-queries. If the relevant list is empty, the simulation's answer
already holds against every oracle.

## Main definitions

* `Cslib.Complexity.IsPositiveOracleProgram`: acceptance is monotone under oracle inclusion.
* `Cslib.Complexity.PolyTimePositiveTuringReducible`: positive adaptive reductions of binary
  languages using the usual deterministic oracle-program certificate.

## Main results

* `Cslib.Complexity.PolyTimePositiveTuringReducible.exists_one_query`: there is a positive
  reduction to the same target using at most one query under every oracle.
* `Cslib.Complexity.PolyTimePositiveTuringReducible.mem_PWithOracleQueries`: the native
  bounded-query class consequence.
* `Cslib.Complexity.PolyTimePositiveTuringReducible.polyTimeReducible_of_nontrivial`: the
  many-one form when the target has a member and a nonmember.
* `Cslib.Complexity.PolyTimePositiveTuringReducible.mem_PSel`: the source is itself P-selective.

## References

* [H. Buhrman, L. Torenvliet, and P. van Emde Boas, *Twenty Questions to a
  P-Selector* (1993)][BuhrmanTorenvlietVanEmdeBoas1993], original publication;
  [author-hosted revision][BuhrmanTorenvlietVanEmdeBoas1995], Theorem 1 and its proof.
* [D. Eisenstat, *Simpler proofs of the power of one query to a p-selective set*][Eisenstat2005],
  Theorem 4, pp. 2–3.
-/

public section

namespace Cslib.Complexity

open Probability _root_.Turing _root_.Turing.MultiTapeTM

/-- Enlarging the oracle language cannot turn an accepting run of `program` into a rejection. -/
@[expose] def IsPositiveOracleProgram {α : Type} (program : α → WordQueryComp Unit Bool) : Prop :=
  Monotone fun O : Set (List Bool) =>
    {x | OracleComp.interpret (m := Id) (languageOracle O) (program x) = true}

/-- A positive polynomial-time Turing reduction of binary languages is a single deterministic
oracle program with a uniform polynomial clock, positive under inclusion of all oracle languages,
that decides `A` when run against `B`. -/
@[expose] def PolyTimePositiveTuringReducible (A B : Set (List Bool)) : Prop :=
  ∃ program : List Bool → WordQueryComp Unit Bool,
    IsOraclePolyTimeOn encBits encBool program ∧ IsPositiveOracleProgram program ∧
      ∀ x, x ∈ A ↔ OracleComp.interpret (m := Id) (languageOracle B) (program x) = true

/-- The words picked over `q`, including `q` itself, using this order of the selector arguments. -/
private def selectorUpper (g : List Bool × List Bool → Bool) (q w : List Bool) : Bool :=
  decide ((if g (q, w) then q else w) = w)

private theorem selectorUpper_subset {B : Set (List Bool)} {g : List Bool × List Bool → Bool}
    (hsel : ∀ q w, q ∈ B ∨ w ∈ B → (if g (q, w) then q else w) ∈ B)
    {q : List Bool} (hq : q ∈ B) : {w | selectorUpper g q w = true} ⊆ B := by
  intro w hw
  have heq : (if g (q, w) then q else w) = w := of_decide_eq_true hw
  exact heq ▸ hsel q w (.inl hq)

private theorem subset_selectorUpper {B : Set (List Bool)} {g : List Bool × List Bool → Bool}
    (hsel : ∀ q w, q ∈ B ∨ w ∈ B → (if g (q, w) then q else w) ∈ B)
    {q : List Bool} (hq : q ∉ B) : B ⊆ {w | selectorUpper g q w = true} := by
  intro w hw
  have hpick := hsel q w (.inr hw)
  change decide ((if g (q, w) then q else w) = w) = true
  apply decide_eq_true
  by_cases hb : g (q, w) = true
  · exact (hq (by simpa only [ite_eq_left hb] using hpick)).elim
  · exact ite_eq_right hb

private def replayAccept (M : ClockedOracleMachine) (answer : List Bool → Bool)
    (x : List Bool) : Bool :=
  decide (M.machine.replayOutput x
    (M.machine.oracleReplies answer (M.clock x.length) x) = [true])

private theorem computableInPolyTime_clock (M : ClockedOracleMachine) :
    ComputableInPolyTime (fun x : List Bool => M.clock x.length) encBits encUnary := by
  polytime [ClockedOracleMachine.clock]

open Classical in
private theorem replayAccept_eq (M : ClockedOracleMachine)
    {program : List Bool → WordQueryComp Unit Bool}
    (hM : ∀ x answer, OracleComp.interpret (m := Id) answer (M.run x) =
      encBool (OracleComp.interpret (m := Id) answer (program x)))
    {O : Set (List Bool)} {answer : List Bool → Bool} (x : List Bool)
    (ha : ∀ q, answer q = decide (q ∈ O)) :
    replayAccept M answer x = OracleComp.interpret (m := Id) (languageOracle O) (program x) := by
  have hhandler : (fun q : Unit × List Bool => [answer q.2]) = languageOracle O := by
    funext q
    rw [ha, languageOracle_apply]
  unfold replayAccept
  rw [M.machine.replayOutput_oracleReplies, hhandler]
  have hr := hM x (languageOracle O)
  unfold ClockedOracleMachine.run at hr
  rw [hr]
  cases OracleComp.interpret (m := Id) (languageOracle O) (program x) <;> rfl

/-- Padding bits at non-query instructions do not contribute a word to either list. -/
private def transcriptQueries (M : ClockedOracleMachine) (x t : List Bool) (b : Bool) :
    List (List Bool) :=
  ((List.range t.length).filter fun i =>
      (M.machine.pendingQuery (M.machine.replayPrefix x t i)).isSome && (t.getD i false == b)).map
    fun i => M.machine.pendingRequest (M.machine.replayPrefix x t i)

private theorem mem_transcriptQueries {M : ClockedOracleMachine} {x t q : List Bool} {b : Bool} :
    q ∈ transcriptQueries M x t b ↔ ∃ i < t.length,
      (M.machine.pendingQuery (M.machine.replayPrefix x t i)).isSome = true ∧
      t.getD i false = b ∧ M.machine.pendingRequest (M.machine.replayPrefix x t i) = q := by
  simp only [transcriptQueries, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
    beq_iff_eq, and_assoc]

private theorem computableInPolyTime_transcriptQueries (M : ClockedOracleMachine) :
    ComputableInPolyTime (fun p : (List Bool × List Bool) × Bool =>
      transcriptQueries M p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encBits) encBool) (encList encBits) := by
  let e := encProd encBits encBits
  have hp := ComputableInPolyTime.fst e encBool
  have hfst := ComputableInPolyTime.fst (encProd e encBool) encUnary
  have hsnd := ComputableInPolyTime.snd (encProd e encBool) encUnary
  have ht := (ComputableInPolyTime.snd encBits encBits).comp hp
  have hargs := (hp.comp hfst).prod hsnd
  have hbit := ComputableInPolyTime.bitsGetDWithInput (ht.comp hfst) hsnd false
  have htest := (M.machine.replayPrefix_isQuery_pt.comp hargs).bool_and'
    (hbit.beq ((ComputableInPolyTime.snd e encBool).comp hfst))
  exact ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.filterWithInput
      (ComputableInPolyTime.range.comp (.length_bits_comp ht)) htest)
    (M.machine.replayPrefix_pendingRequest_pt.comp hargs)

-- A local step, a query to the empty word, a halting step, and one halted instruction.
private example :
    let M : ClockedOracleMachine :=
      { tapes := 0, states := 3, clockCoeff := 4, clockDegree := 0
        machine :=
          { initial := 0
            tr := fun s _ _ _ _ =>
              if s = 1 then .query () 2
              else .step
                { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
                  state := if s = 0 then some 1 else none }
                (fun _ => none) (fun _ => 0) } }
    let t := M.machine.oracleReplies (fun _ => false) (M.clock 0) []
    t = [false, false, false, false] ∧
      transcriptQueries M [] (t.take 1) false = [] ∧
      transcriptQueries M [] (t.take 2) false = [[]] ∧
      transcriptQueries M [] t false = [[]] := by
  decide

private theorem mem_canonicalQueries {M : ClockedOracleMachine} {x q : List Bool}
    {answer : List Bool → Bool} {b : Bool} :
    let t := M.machine.oracleReplies answer (M.clock x.length) x
    q ∈ transcriptQueries M x t b ↔ answer q = b ∧ ∃ i < M.clock x.length,
      (M.machine.pendingQuery (M.machine.replayPrefix x t i)).isSome = true ∧
      M.machine.pendingRequest (M.machine.replayPrefix x t i) = q := by
  let t := M.machine.oracleReplies answer (M.clock x.length) x
  change q ∈ transcriptQueries M x t b ↔ answer q = b ∧ _
  have hlen : t.length = M.clock x.length := M.machine.length_oracleReplies ..
  rw [mem_transcriptQueries, hlen]
  constructor
  · rintro ⟨i, hi, hq, hb, rfl⟩
    have he := M.machine.getD_oracleReplies answer (M.clock x.length) x i hi
    rw [ite_eq_left hq] at he
    exact ⟨he.symm.trans hb, i, hi, hq, rfl⟩
  · rintro ⟨hb, i, hi, hq, rfl⟩
    have he := M.machine.getD_oracleReplies answer (M.clock x.length) x i hi
    rw [ite_eq_left hq] at he
    exact ⟨i, hi, hq, he.trans hb, rfl⟩

open Classical in
/-- Replay against the recorded yes-list or the complement of the no-list follows the same path. -/
private theorem replayAccept_recorded (M : ClockedOracleMachine) (answer : List Bool → Bool)
    (x : List Bool) (b : Bool) :
    let t := M.machine.oracleReplies answer (M.clock x.length) x
    let O : Set (List Bool) := {q | q ∈ transcriptQueries M x t b ↔ b = true}
    replayAccept M (fun q => @decide (q ∈ O) (Classical.propDecidable _)) x =
      replayAccept M answer x := by
  dsimp only [replayAccept]
  let t := M.machine.oracleReplies answer (M.clock x.length) x
  let O : Set (List Bool) := {q | q ∈ transcriptQueries M x t b ↔ b = true}
  refine congrArg (fun bits => decide (M.machine.replayOutput x bits = [true])) ?_
  symm
  refine M.machine.oracleReplies_congr_of_visited x fun i hi hq => ?_
  let q := M.machine.pendingRequest (M.machine.replayPrefix x t i)
  apply Bool.eq_iff_iff.mpr
  change answer q = true ↔ @decide (q ∈ O) (Classical.propDecidable _) = true
  rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
  change answer q = true ↔ ((q ∈ transcriptQueries M x t b) ↔ b = true)
  have hmem := mem_canonicalQueries (M := M) (x := x) (q := q) (answer := answer) (b := b)
  rw [show q ∈ transcriptQueries M x t b ↔ answer q = b from
    ⟨fun h => (hmem.mp h).1, fun h => hmem.mpr ⟨h, i, hi, hq, rfl⟩⟩]
  cases b <;> cases answer q <;> simp

/-- The action of the new reduction: a direct decision (left), or one positive query (right). -/
private def oneQueryAction (g : List Bool × List Bool → Bool) (b : Bool) (qs : List (List Bool)) :
    Bool ⊕ List Bool :=
  if qs.isEmpty then .inl b
  else .inr (if b then selectorLoser g (qs.headD []) qs.tail
    else selectorWinner g (qs.headD []) qs.tail)

private theorem computableInPolyTime_oneQueryAction {g : List Bool × List Bool → Bool}
    (hg : ComputableInPolyTime g (encProd encBits encBits) encBool) :
    ComputableInPolyTime (fun p : Bool × List (List Bool) => oneQueryAction g p.1 p.2)
      (encProd encBool (encList encBits)) (encSum encBool encBits) := by
  let e := encProd encBool (encList encBits)
  have hqs : ComputableInPolyTime (fun p : Bool × List (List Bool) => p.2) e (encList encBits) :=
    .snd _ _
  have hh := ComputableInPolyTime.listHeadDWithInput hqs (.const [])
  have ht := (ComputableInPolyTime.listTail encBits).comp hqs
  have hw := computableInPolyTime_selectorWinner hg hh ht
  have hl := computableInPolyTime_selectorLoser hg hh ht
  exact ((ComputableInPolyTime.listIsEmpty' encBits).comp hqs).ite'
    ((ComputableInPolyTime.sumInl encBool encBits).comp (.fst _ _))
    ((ComputableInPolyTime.sumInr encBool encBits).comp
      ((ComputableInPolyTime.fst encBool (encList encBits)).ite' hl hw))

private theorem acceptance_matches_recorded_iff {B : Set (List Bool)}
    {g : List Bool × List Bool → Bool}
    (hsel : ∀ q w, q ∈ B ∨ w ∈ B → (if g (q, w) then q else w) ∈ B)
    {Accept : Set (List Bool) → Prop} (hmono : Monotone Accept)
    (b : Bool) (qs : List (List Bool))
    (hpath : Accept {q | q ∈ qs ↔ b = true} ↔ b = true)
    (hquery : ∀ q ∈ qs, Accept {w | selectorUpper g q w = true} ↔ b = false) :
    (Accept B ↔ b = true) ↔ ∀ q ∈ qs, q ∈ B ↔ b = true := by
  classical
  cases b with
  | false =>
    simp only [Bool.false_eq_true, iff_false] at hpath ⊢
    refine ⟨fun h q hq hmem => h (hmono (selectorUpper_subset hsel hmem)
      ((hquery q hq).mpr rfl)), fun h haccept => ?_⟩
    have hsub : B ⊆ {q | q ∉ qs} := fun q hq hmem => h q hmem hq
    exact hpath (hmono hsub haccept)
  | true =>
    simp only [eq_self, iff_true] at hpath ⊢
    refine ⟨fun h q hq => ?_, fun h => ?_⟩
    · by_contra hn
      exact Bool.false_ne_true ((hquery q hq).mp (hmono (subset_selectorUpper hsel hn) h)).symm
    · have hsub : {q | q ∈ qs} ⊆ B := fun q hq => h q hq
      exact hmono hsub hpath

private theorem oneQueryAction_correct {B : Set (List Bool)} {g : List Bool × List Bool → Bool}
    (hsel : ∀ q w, q ∈ B ∨ w ∈ B → (if g (q, w) then q else w) ∈ B)
    {Accept : Set (List Bool) → Prop} (hmono : Monotone Accept)
    (b : Bool) (qs : List (List Bool))
    (hpath : Accept {q | q ∈ qs ↔ b = true} ↔ b = true)
    (hquery : ∀ q ∈ qs, Accept {w | selectorUpper g q w = true} ↔ b = false) :
    Sum.elim (· = true) (· ∈ B) (oneQueryAction g b qs) ↔ Accept B := by
  classical
  have hmatch := acceptance_matches_recorded_iff hsel hmono b qs hpath hquery
  cases qs with
  | nil =>
    change b = true ↔ Accept B
    exact (hmatch.mpr fun _ hq => (List.not_mem_nil hq).elim).symm
  | cons q qs =>
    cases b with
    | false =>
      change selectorWinner g q qs ∈ B ↔ Accept B
      rw [selectorWinner_mem_iff hsel]
      simpa only [Bool.false_eq_true, iff_false, not_forall, not_imp, not_not, exists_prop]
        using (not_congr hmatch).symm
    | true =>
      change selectorLoser g q qs ∈ B ↔ Accept B
      rw [selectorLoser_mem_iff hsel]
      simpa only [eq_self, iff_true] using hmatch.symm

open Classical in
private theorem exists_oneQueryAction {A B : Set (List Bool)}
    (h : PolyTimePositiveTuringReducible A B) (hB : B ∈ PSel encBits) :
    ∃ action : List Bool → Bool ⊕ List Bool,
      ComputableInPolyTime action encBits (encSum encBool encBits) ∧
        ∀ x, x ∈ A ↔ Sum.elim (· = true) (· ∈ B) (action x) := by
  obtain ⟨program, hcert, hpos, hA⟩ := h
  obtain ⟨M, hM⟩ := ClockedOracleMachine.exists_run_eq hcert.isOraclePPTOn
  obtain ⟨g, hg, hsel⟩ := mem_PSel_iff_bool.mp hB
  let answer (x q : List Bool) := !replayAccept M (selectorUpper g q) x
  let transcript (x : List Bool) := M.machine.oracleReplies (answer x) (M.clock x.length) x
  let result (x : List Bool) := replayAccept M (answer x) x
  let queries (x : List Bool) := transcriptQueries M x (transcript x) (result x)
  have hu : ComputableInPolyTime (fun p : List Bool × List Bool => selectorUpper g p.1 p.2)
      (encProd encBits encBits) encBool :=
    (hg.ite' (.fst _ _) (.snd _ _)).decide_eq' (.snd _ _)
  have hc := computableInPolyTime_clock M
  have ha : ComputableInPolyTime (fun p : List Bool × List Bool => answer p.1 p.2)
      (encProd encBits encBits) encBool :=
    ComputableInPolyTime.bool_not.comp
      (M.machine.computableInPolyTime_replayAccept
        (g := fun p : List Bool × List Bool => selectorUpper g p.2)
        (T := fun p => M.clock p.1.length) (input := Prod.fst)
        (by polytime) (.fst _ _) (hc.comp (.fst _ _)))
  have ht : ComputableInPolyTime transcript encBits encBits :=
    M.machine.computableInPolyTime_oracleReplies (g := answer) ha .id' hc
  have hr := M.machine.computableInPolyTime_replayOutput.decide_eq'
    (ComputableInPolyTime.const [true])
  have hfinish := (computableInPolyTime_oneQueryAction hg).comp
    ((ComputableInPolyTime.snd _ _).prod (computableInPolyTime_transcriptQueries M))
  refine ⟨fun x =>
      let t := transcript x
      let b := decide (M.machine.replayOutput x t = [true])
      oneQueryAction g b (transcriptQueries M x t b),
    (hfinish.comp (ComputableInPolyTime.id'.prod hr)).comp (ComputableInPolyTime.id'.prod ht),
    fun x => (hA x).trans ?_⟩
  refine (oneQueryAction_correct hsel
    (Accept := fun O => OracleComp.interpret (m := Id) (languageOracle O) (program x) = true)
    (fun _ _ hle hx => hpos hle hx) (result x) (queries x) ?_ ?_).symm
  · let O : Set (List Bool) := {q | q ∈ queries x ↔ result x = true}
    change OracleComp.interpret (m := Id) (languageOracle O) (program x) = true ↔ result x = true
    rw [← replayAccept_eq M hM (O := O) x
      (answer := fun q => @decide (q ∈ O) (Classical.propDecidable _)) (fun _ => rfl)]
    exact Bool.eq_iff_iff.mp (replayAccept_recorded M (answer x) x (result x))
  · intro q hq
    have hb : answer x q = result x :=
      ((mem_canonicalQueries (M := M) (x := x) (answer := answer x)).mp hq).1
    have hreplay := replayAccept_eq M hM (O := {w | selectorUpper g q w = true}) x
      (answer := selectorUpper g q)
      (fun w => Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, Set.mem_ofPred_eq]))
    dsimp only [answer] at hb
    rw [hreplay] at hb
    rw [← hb]
    cases OracleComp.interpret (m := Id) (languageOracle {w | selectorUpper g q w = true})
      (program x) <;> simp

private def runOneQuery : Bool ⊕ List Bool → WordQueryComp Unit Bool :=
  Sum.elim pure queryBit

private theorem isOraclePolyTimeOn_runOneQuery :
    IsOraclePolyTimeOn (encSum encBool encBits) encBool runOneQuery := by
  let e := encSum encBool encBits
  have hid : ComputableInPolyTime (fun p : Bool ⊕ List Bool => p) e e := .id'
  have hl := ComputableInPolyTime.sumGetLeft? hid
  have hr := ComputableInPolyTime.sumGetRight? hid
  have ht : ComputableInPolyTime (fun p : Bool ⊕ List Bool => p.getLeft?.isSome) e encBool :=
    (ComputableInPolyTime.of_finite Option.isSome).comp hl
  have hb := ComputableInPolyTime.optionGetDWithInput hl (.const false)
  have hq := ComputableInPolyTime.optionGetDWithInput hr (.const [])
  refine (IsOraclePPTOn.isOraclePolyTimeOn
    ((IsOraclePPTOn.cond (output := encBool) ht
      (hb.isOraclePPTOn (Operation := Unit)) (isOraclePPTOn_queryBit hq)).congr ?_))
  rintro (b | q) State oracle s <;> rfl

private theorem queriesWith_runOneQuery (O : Set (List Bool)) (action : Bool ⊕ List Bool) :
    (OracleComp.queriesWith (languageOracle O) (runOneQuery action)).length ≤ 1 := by
  cases action <;> simp [runOneQuery]

open Classical in
private theorem interpret_runOneQuery (O : Set (List Bool)) (action : Bool ⊕ List Bool) :
    OracleComp.interpret (m := Id) (languageOracle O) (runOneQuery action) = true ↔
      Sum.elim (· = true) (· ∈ O) action := by
  cases action with
  | inl b => rfl
  | inr q =>
    change (OracleComp.interpret (m := Id) (languageOracle O) (queryBit q) = true) ↔ q ∈ O
    rw [interpret_queryBit, decide_eq_true_eq]

/-- **Positive adaptive reductions to a P-selective binary language use at most one query.**
The constructed program has one polynomial clock, is positive over all language oracles and
makes at most one request under any of them, including when `B` is empty or universal.
Correctness is against `B`, not against arbitrary replacements for `B`.
[Buhrman–Torenvliet–van Emde Boas][BuhrmanTorenvlietVanEmdeBoas1995], Theorem 1 (proof);
[Eisenstat][Eisenstat2005], Theorem 4. -/
theorem PolyTimePositiveTuringReducible.exists_one_query {A B : Set (List Bool)}
    (h : PolyTimePositiveTuringReducible A B) (hB : B ∈ PSel encBits) :
    ∃ program : List Bool → WordQueryComp Unit Bool,
      IsOraclePolyTimeOn encBits encBool program ∧ IsPositiveOracleProgram program ∧
        (∀ x, x ∈ A ↔ OracleComp.interpret (m := Id) (languageOracle B) (program x) = true) ∧
        ∀ O x, (OracleComp.queriesWith (languageOracle O) (program x)).length ≤ 1 := by
  obtain ⟨action, ha, hA⟩ := exists_oneQueryAction h hB
  refine ⟨fun x => runOneQuery (action x), isOraclePolyTimeOn_runOneQuery.preprocess ha, ?_,
    fun x => (hA x).trans (interpret_runOneQuery B _).symm,
    fun O x => queriesWith_runOneQuery O (action x)⟩
  intro O O' hOO' x hx
  change OracleComp.interpret (m := Id) (languageOracle O) (runOneQuery (action x)) = true at hx
  change OracleComp.interpret (m := Id) (languageOracle O') (runOneQuery (action x)) = true
  rw [interpret_runOneQuery] at hx ⊢
  generalize action x = choice at hx ⊢
  cases choice with
  | inl b => exact hx
  | inr q => exact hOO' hx

/-- The positive collapse gives membership in the native deterministic bounded-query class. -/
theorem PolyTimePositiveTuringReducible.mem_PWithOracleQueries {A B : Set (List Bool)}
    (h : PolyTimePositiveTuringReducible A B) (hB : B ∈ PSel encBits) :
    A ∈ PWithOracleQueries B (fun _ => 1) encBits := by
  obtain ⟨program, hcert, _, hA, hq⟩ := h.exists_one_query hB
  exact ⟨_, .of_program hcert.isOraclePPTOn (fun x => ⟨rfl, hq B x⟩), hA⟩

/-- **Many-one form of the positive collapse.** A fixed yes-word and no-word of the target
replace direct decisions. Without both, the at-most-one-query form still holds. -/
theorem PolyTimePositiveTuringReducible.polyTimeReducible_of_nontrivial {A B : Set (List Bool)}
    (h : PolyTimePositiveTuringReducible A B) (hB : B ∈ PSel encBits)
    (hy : B.Nonempty) (hn : Bᶜ.Nonempty) : PolyTimeReducible encBits encBits A B := by
  obtain ⟨y, hy⟩ := hy
  obtain ⟨n, hn⟩ := hn
  obtain ⟨action, ha, hA⟩ := exists_oneQueryAction h hB
  let convert : Bool → List Bool := fun b => if b then y else n
  have hc : ComputableInPolyTime convert encBool encBits :=
    ComputableInPolyTime.id'.ite' (.const y) (.const n)
  refine ⟨fun x => Sum.elim convert id (action x),
    (ComputableInPolyTime.sumElim hc .id').comp ha, fun x => (hA x).trans ?_⟩
  change n ∉ B at hn
  change Sum.elim (· = true) (· ∈ B) (action x) ↔ Sum.elim convert id (action x) ∈ B
  cases action x with
  | inl b =>
    cases b with
    | false => exact ⟨fun h => (Bool.false_ne_true h).elim, fun h => (hn h).elim⟩
    | true => exact ⟨fun _ => hy, fun _ => rfl⟩
  | inr q => rfl

open Classical in
/-- **Downward closure.** A binary language positively Turing reducible to a P-selective
language is P-selective, including with an empty or universal target. -/
theorem PolyTimePositiveTuringReducible.mem_PSel {A B : Set (List Bool)}
    (h : PolyTimePositiveTuringReducible A B) (hB : B ∈ PSel encBits) : A ∈ PSel encBits := by
  by_cases hp : B ∈ P encBits
  · apply P_subset_PSel
    rw [← PWithOracle_eq_P hp encBits]
    exact PWithOracleQueries_subset_PWithOracle (h.mem_PWithOracleQueries hB)
  have hy : B.Nonempty := by
    by_contra he
    have hBempty : B = ∅ := Set.eq_empty_of_forall_notMem fun x hx => he ⟨x, hx⟩
    exact hp (hBempty.symm ▸ empty_mem_P)
  have hn : Bᶜ.Nonempty := by
    by_contra hu
    have he : B = Set.univ := Set.eq_univ_of_forall fun x => by
      by_contra hx
      exact hu ⟨x, hx⟩
    exact hp (he.symm ▸ univ_mem_P)
  exact (h.polyTimeReducible_of_nontrivial hB hy hn).mem_PSel hB

private example :
    (Set.univ : Set (List Bool)) ∈ PWithOracleQueries ∅ (fun _ => 1) encBits ∧
      ¬ PolyTimeReducible encBits encBits (Set.univ : Set (List Bool)) ∅ := by
  constructor
  · have hA : PolyTimePositiveTuringReducible Set.univ ∅ :=
      ⟨fun _ => pure true, (ComputableInPolyTime.const true).isOraclePolyTimeOn,
        fun _ _ _ _ h => h, fun _ => ⟨fun _ => rfl, fun _ => Set.mem_univ _⟩⟩
    exact hA.mem_PWithOracleQueries (P_subset_PSel empty_mem_P)
  · rintro ⟨_, _, hf⟩
    exact (hf []).mp (Set.mem_univ _)

end Cslib.Complexity
