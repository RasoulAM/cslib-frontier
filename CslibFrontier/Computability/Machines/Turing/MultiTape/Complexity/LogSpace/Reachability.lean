/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Reachability.BreadthFirst
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Configurations
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Breadth-first search through the views of a nondeterministic machine

A nondeterministic machine accepts exactly when an accepting view
(`Turing.MultiTapeNTM.acceptingView`: halted, with output `[true]`) is reachable from its initial
view (`Turing.MultiTapeNTM.accepts_iff_reflTransGen_viewStep`). Breadth-first search through the
views (`Cslib.Reachability.search`, along `Turing.MultiTapeNTM.viewSucc`) finds exactly the
reachable views once it has run for as many rounds as there are
(`Turing.MultiTapeNTM.mem_search_iff`). Under a logarithmic space bound there are polynomially
many (`Turing.MultiTapeNTM.length_le_of_nodup_reachable`), so a polynomial number of rounds
suffices, each round is polynomial-time in the views found so far, and these are polynomially
many views of linear size. The search is therefore polynomial-time
(`Turing.MultiTapeNTM.exists_computableInPolyTime_search`): reachability in the configuration
graph, which has polynomially many vertices [Sipser, Section 8.4][Sipser2013]. The search run
until no new view appears, under any space bound, is
`Turing.MultiTapeNTM.reachableViews`.

## Main definitions

* `Turing.MultiTapeNTM.viewSucc`: the views a running view steps to.
* `Turing.MultiTapeNTM.acceptingView`: the test for a halted view with output `[true]`.

## Main results

* `Turing.MultiTapeNTM.reflTransGen_viewSucc_iff`: the successor lists give the reachable views.
* `Turing.MultiTapeNTM.mem_search_iff`: enough rounds find exactly the reachable views.
* `Turing.MultiTapeNTM.computableInPolyTime_viewSucc`,
  `Turing.MultiTapeNTM.computableInPolyTime_acceptingView`,
  `Turing.MultiTapeNTM.computableInPolyTime_initView`: the successors, the accepting test and the
  initial view in polynomial time.
* `Turing.MultiTapeTM.ComputableInPolyTime.expandWith`,
  `Turing.MultiTapeTM.ComputableInPolyTime.expand`: a (parameterized) round in polynomial time.
* `Turing.MultiTapeNTM.length_encList_search_le`: under any space bound, the views found by any
  number of rounds are few and short.
* `Turing.MultiTapeNTM.exists_computableInPolyTime_search`: under a logarithmic space bound,
  enough rounds of breadth-first search find their views in polynomial time.

## References

* [M. Sipser, *Introduction to the Theory of Computation*, Section 8.4][Sipser2013]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 4.1][AroraBarak09]
-/

@[expose] public section

open Cslib.Turing

namespace Turing.MultiTapeNTM

open MultiTapeTM

variable {k : ℕ} {State : Type} [Finite State] (ntm : MultiTapeNTM k Bool State)

/-- The views a view steps to, other than itself: none for a halted view, and for a running view
the summarized results of the actions its transition relation permits. -/
noncomputable def viewSucc (finite : FiniteCfg k Bool State) : List (FiniteCfg k Bool State) :=
  match finite.state with
  | none => []
  | some state => (ntm.actions state finite.inputSymbol finite.workTapeSymbols).map
      fun action => (finite.step action).summarizeOutput

/-- An accepting view: halted, with output `[true]`. -/
def acceptingView (finite : FiniteCfg k Bool State) : Bool :=
  decide (finite.state = none) && decide (finite.output = [true])

variable {ntm}

/-- A view steps to each of its successors. -/
theorem viewStep_of_mem_viewSucc {finite next : FiniteCfg k Bool State}
    (h : next ∈ ntm.viewSucc finite) : ntm.ViewStep finite next := by
  unfold viewSucc at h
  unfold ViewStep
  rcases hs : finite.state with _ | state
  · simp [hs] at h
  · simpa only [hs, List.mem_map, mem_actions, eq_comm] using h

/-- **The successor lists give the reachable views**: a halted view steps only to itself, which
adds nothing to reachability. -/
theorem reflTransGen_viewSucc_iff {finite next : FiniteCfg k Bool State} :
    Relation.ReflTransGen (fun a b => b ∈ ntm.viewSucc a) finite next ↔
      Relation.ReflTransGen ntm.ViewStep finite next := by
  refine ⟨Relation.ReflTransGen.mono (fun _ _ => viewStep_of_mem_viewSucc) _ _, fun h => ?_⟩
  induction h with
  | refl => exact .refl
  | @tail view next _ hstep ih =>
    unfold ViewStep at hstep
    rcases hs : view.state with _ | state
    · simp only [hs] at hstep
      exact hstep ▸ ih
    · simp only [hs] at hstep
      obtain ⟨action, htr, rfl⟩ := hstep
      refine ih.tail ?_
      simp only [viewSucc, hs, List.mem_map, mem_actions]
      exact ⟨action, htr, rfl⟩

open scoped Classical in
/-- **Enough rounds find every reachable view**: under a space bound `s`, breadth-first search
for at least `viewCountBound k State n s` rounds finds exactly the views reachable
from the initial view. -/
theorem mem_search_iff {input : List Bool} {s rounds : ℕ} (hs : ntm.RunsInSpace input s)
    (hrounds : viewCountBound k State input.length s ≤ rounds)
    {finite : FiniteCfg k Bool State} :
    finite ∈ Cslib.Reachability.search ntm.viewSucc rounds (ntm.initView input) ↔
      Relation.ReflTransGen ntm.ViewStep (ntm.initView input) finite := by
  rw [Cslib.Reachability.mem_search_iff (fun views hnodup hreach =>
    length_le_of_nodup_reachable hs hnodup fun f hf =>
      reflTransGen_viewSucc_iff.mp (hreach f hf)) hrounds, reflTransGen_viewSucc_iff]

end Turing.MultiTapeNTM

/-! ### Breadth-first search in polynomial time -/

namespace Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} [DecidableEq α] {enc : α ↪ List Bool}

/-- Appending an element unless it is already in the list is polynomial-time. -/
theorem insertNew : ComputableInPolyTime
    (fun p : List α × α => Cslib.Reachability.insertNew p.1 p.2) (encProd (encList enc) enc)
    (encList enc) := by
  polytime [Cslib.Reachability.insertNew]

/-- **A parameterized round of breadth-first search is polynomial-time** when the successor list
function is polynomial-time in the parameter and current element. -/
theorem expandWith {γ : Type} {encG : γ ↪ List Bool} {succ : γ → α → List α}
    (hsucc : ComputableInPolyTime (fun p : γ × α => succ p.1 p.2) (encProd encG enc)
      (encList enc)) :
    ComputableInPolyTime (fun p : γ × List α => Cslib.Reachability.expand (succ p.1) p.2)
      (encProd encG (encList enc)) (encList enc) := by
  have hlist : ComputableInPolyTime (fun p : γ × List α => p.2.flatMap (succ p.1))
      (encProd encG (encList enc)) (encList enc) :=
    flatMapWithInput (snd encG (encList enc)) (by polytime)
  refine foldlWithInput_of_bounded_growth
    (step := fun _ acc a => Cslib.Reachability.insertNew acc a) (snd encG (encList enc))
    ⟨hlist, by polytime [Cslib.Reachability.insertNew], inferInstance, inferInstance⟩
    (growth := fun p => 2 * (encList enc (p.2.flatMap (succ p.1))).length + 1)
    ⟨by growth_poly [hlist], fun _ _ a ha => ?_⟩
  unfold Cslib.Reachability.insertNew
  split_ifs
  · omega
  · have := SizedListEncoding.length_elem_le (encA := enc) (encL := encList enc) _ a ha
    enc_len [encList_append, List.append_nil]

/-- **A round of breadth-first search is polynomial-time** when the successors are: the found
elements and their successors are at most polynomially many and long. -/
theorem expand {succ : α → List α} (hsucc : ComputableInPolyTime succ enc (encList enc)) :
    ComputableInPolyTime (Cslib.Reachability.expand succ) (encList enc) (encList enc) := by
  have hexp : ComputableInPolyTime
      (fun p : Unit × List α => Cslib.Reachability.expand succ p.2)
      (encProd encUnit (encList enc)) (encList enc) :=
    expandWith (encG := encUnit) (succ := fun _ => succ) (by polytime)
  exact hexp.comp (g := fun found : List α => ((), found)) (by polytime)

end Turing.MultiTapeTM.ComputableInPolyTime

namespace Turing.MultiTapeNTM

open MultiTapeTM

variable {k : ℕ} {State : Type} [Finite State] {ntm : MultiTapeNTM k Bool State}

/-- **The successors of a view are polynomial-time.** -/
theorem computableInPolyTime_viewSucc :
    ComputableInPolyTime ntm.viewSucc encFiniteCfg (encList encFiniteCfg) := by
  classical
  let branch (tag : Option State × Option Bool × (Fin k → Option Bool))
      (finite : FiniteCfg k Bool State) : List (FiniteCfg k Bool State) :=
    match tag.1 with
    | none => []
    | some state => (ntm.actions state tag.2.1 tag.2.2).map
        fun action => (finite.step action).summarizeOutput
  change ComputableInPolyTime
    (fun finite => branch (finite.state, finite.inputSymbol, finite.workTapeSymbols) finite)
    encFiniteCfg (encList encFiniteCfg)
  refine ComputableInPolyTime.finite_cases
    (tagEncoding := encProd (encFinite _) (encProd (encFinEnum _) (encFinEnum _))) (by polytime) ?_
  rintro ⟨_ | state, symbol, work⟩
  · exact ComputableInPolyTime.const []
  · exact ComputableInPolyTime.mapConst _ fun action _ => by polytime

/-- **The accepting test is polynomial-time.** -/
theorem computableInPolyTime_acceptingView :
    ComputableInPolyTime (acceptingView (k := k) (State := State)) encFiniteCfg encBool :=
  .bool_and'
    ((ComputableInPolyTime.of_finite fun s : Option State => decide (s = none)).comp
      (g := FiniteCfg.state) (by polytime))
    (.decide_eq' (encB := encBits) (by polytime) (by polytime))

/-- The initial view of an encoded instance is polynomial-time. -/
theorem computableInPolyTime_initView {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun a => ntm.initView (enc a)) enc encFiniteCfg :=
  ComputableInPolyTime.finiteCfg_init
    (ComputableInPolyTime.of_eq (encIn := enc) (encOut := encBits) (f := fun a => enc a)
      fun _ => rfl) ntm.q₀

open scoped Classical in
/-- **Breadth-first search finds few short views**: under a space bound `s`, any number of rounds
of the search from the initial view finds at most `viewCountBound k State n s` views, each
encoded within `2 * viewLengthBound + 1` bits. -/
theorem length_encList_search_le {input : List Bool} {s : ℕ} (hs : ntm.RunsInSpace input s)
    (rounds : ℕ) :
    (encList encFiniteCfg (Cslib.Reachability.search ntm.viewSucc rounds
      (ntm.initView input))).length ≤
        viewCountBound k State input.length s *
          (2 * viewLengthBound k State input.length s + 1) := by
  have hreach (finite) (hf : finite ∈ Cslib.Reachability.search ntm.viewSucc rounds
      (ntm.initView input)) : Relation.ReflTransGen ntm.ViewStep (ntm.initView input) finite :=
    reflTransGen_viewSucc_iff.mp (Cslib.Reachability.reflTransGen_of_mem_search hf)
  exact (length_encList_le encFiniteCfg _ fun finite hf =>
    length_encFiniteCfg_le hs (hreach finite hf)).trans <| Nat.mul_le_mul_right _
      (length_le_of_nodup_reachable hs (Cslib.Reachability.nodup_search rounds _) hreach)

open scoped Classical in
/-- **Breadth-first search within logarithmic space is polynomial-time.** If every computation
prefix of `ntm` on every encoded instance `enc a` stays within space `c * (Nat.log2 n + 1)`, then
for some polynomial number of rounds, at least the bound of `Turing.MultiTapeNTM.mem_search_iff`,
the list of views found by breadth-first search from the initial view is polynomial-time in the
encoded instance. -/
theorem exists_computableInPolyTime_search {α : Type} {enc : α ↪ List Bool} {c : ℕ}
    (hs : ∀ a, ntm.RunsInSpace (enc a) (c * (Nat.log2 (enc a).length + 1))) :
    ∃ rounds : α → ℕ, (∀ a, viewCountBound k State (enc a).length
        (c * (Nat.log2 (enc a).length + 1)) ≤ rounds a) ∧
      ComputableInPolyTime (fun a => Cslib.Reachability.search ntm.viewSucc (rounds a)
        (ntm.initView (enc a))) enc (encList encFiniteCfg) := by
  set rounds : α → ℕ := fun a => polyClock (logSpaceClockExponent k State c) (enc a).length
  refine ⟨rounds, fun _ => viewCountBound_log_le_polyClock k State c _, ?_⟩
  -- the number of rounds in unary
  have hcount : ComputableInPolyTime rounds enc encUnary := by polytime [rounds, polyClock]
  -- the found views are polynomially many, each of linear length
  set bound : α → ℕ := fun a => rounds a *
    (2 * viewLengthBound k State (enc a).length (c * (Nat.log2 (enc a).length + 1)) + 1)
  have hbound : PolyBounded (fun a => (enc a).length) bound := by
    simp only [bound, rounds, polyClock, viewLengthBound, Nat.log2_eq_log_two]
    growth_poly
  exact ComputableInPolyTime.iterate hcount
    (ComputableInPolyTime.cons' (computableInPolyTime_initView enc)
      (ComputableInPolyTime.const []))
    (ComputableInPolyTime.expand computableInPolyTime_viewSucc) hbound fun a i _ =>
      (length_encList_search_le (hs a) i).trans
        (Nat.mul_le_mul_right _ (viewCountBound_log_le_polyClock k State c _))

end Turing.MultiTapeNTM
