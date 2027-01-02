/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Ladner.Basic
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.CourseOfValues
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Data.Set.Finite.List

/-!
# Priority diagonalization over stages

A finite-injury-free priority scheduler parameterized by a stage-readiness predicate
`ready : ℕ → ℕ → Bool`, shared by the `P`-bi-immune construction
(`CslibFrontier.Computability.Complexity.Classes.Immune.Construction`) and the `P`-bi-immune,
`P`-incompressible construction
(`CslibFrontier.Computability.Complexity.Classes.Immune.CoreSize`).

At stage `n`, requirement `e` is *eligible* (`Cslib.Complexity.PriorityDiagonal.Eligible`) when
`e < n`, no earlier stage executed `e`, and `ready e n = true`. The least eligible requirement `e`,
if any, acts (`Cslib.Complexity.PriorityDiagonal.act` returns `e + 1`); otherwise `0` is recorded.
Each requirement acts at most once (`Cslib.Complexity.PriorityDiagonal.eq_of_act_eq_succ`), and any
requirement ready at infinitely many stages eventually acts
(`Cslib.Complexity.PriorityDiagonal.exists_act_eq_succ`). When `ready` is polynomial-time in unary,
so are the stage table and action sequence.

## Main definitions

* `Cslib.Complexity.PriorityDiagonal.actStep`, `Cslib.Complexity.PriorityDiagonal.table`,
  `Cslib.Complexity.PriorityDiagonal.act`: the requirement acting at each stage.
* `Cslib.Complexity.PriorityDiagonal.Eligible`: eligibility of a requirement at a stage.

## Main results

* `Cslib.Complexity.PriorityDiagonal.act_eq_succ_iff`,
  `Cslib.Complexity.PriorityDiagonal.act_eq_zero_iff`: the least eligible requirement acts.
* `Cslib.Complexity.PriorityDiagonal.eq_of_act_eq_succ`: each requirement acts at most once.
* `Cslib.Complexity.PriorityDiagonal.exists_act_eq_succ`: a requirement ready at infinitely many
  stages eventually acts.
* `Cslib.Complexity.PriorityDiagonal.computableInPolyTime_table`,
  `Cslib.Complexity.PriorityDiagonal.computableInPolyTime_act`: polynomial-time computability in
  the unary stage index.
* `Cslib.Complexity.PriorityDiagonal.computableInPolyTime_actWithInput`: the same scheduler
  with readiness that may also depend on a captured input.
* `Cslib.Complexity.PriorityDiagonal.exists_act_mem_of_P`: when slot `m * i + r` tracks acceptance
  of `word n` by indexed machine `i` within `n` steps, every infinite `P`-set is witnessed by some
  acting requirement `m * i + r`.
-/

public section

namespace Cslib.Complexity.PriorityDiagonal

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Ladner
open Cslib.ForMathlib.List (courseOfValues courseOfValuesVal courseOfValues_succ
  courseOfValues_eq length_courseOfValues)

/-! ### Stage table and actions -/

/-- The action at stage `T.length`, from the table `T` of earlier actions: `e + 1` for the least
ready requirement `e < T.length` that has not acted before, or `0`. -/
def actStep (ready : ℕ → ℕ → Bool) (T : List ℕ) : ℕ :=
  ((List.range T.length).find? fun e => !(T.any fun a => a == e + 1) && ready e T.length).elim
    0 (· + 1)

/-- The table of actions at the first `n` stages. -/
def table (ready : ℕ → ℕ → Bool) (n : ℕ) : List ℕ := courseOfValues (actStep ready) n

/-- The action at stage `n`: `e + 1` if requirement `e` acts, `0` if none does. -/
def act (ready : ℕ → ℕ → Bool) (n : ℕ) : ℕ := actStep ready (table ready n)

theorem table_succ (ready : ℕ → ℕ → Bool) (n : ℕ) :
    table ready (n + 1) = table ready n ++ [act ready n] := by
  rw [table, courseOfValues_succ]
  rfl

theorem table_eq (ready : ℕ → ℕ → Bool) (n : ℕ) :
    table ready n = (List.range n).map (act ready) :=
  courseOfValues_eq (actStep ready) n

@[simp]
theorem length_table (ready : ℕ → ℕ → Bool) (n : ℕ) : (table ready n).length = n :=
  length_courseOfValues (actStep ready) n

theorem actStep_le (ready : ℕ → ℕ → Bool) (T : List ℕ) : actStep ready T ≤ T.length := by
  unfold actStep
  cases h : (List.range T.length).find? _ with
  | none => simp
  | some e =>
    have := List.mem_range.mp (List.mem_of_find?_eq_some h)
    simp only [Option.elim_some]
    omega

theorem act_le (ready : ℕ → ℕ → Bool) (n : ℕ) : act ready n ≤ n := by
  have := actStep_le ready (table ready n)
  rwa [length_table] at this

/-- An action only depends on readiness of the requirements scanned up to that stage. -/
theorem act_congr {ready ready' : ℕ → ℕ → Bool} {n : ℕ}
    (h : ∀ k ≤ n, ∀ e < k, ready e k = ready' e k) :
    act ready n = act ready' n := by
  have hstep (T : List ℕ) (hT : T.length ≤ n) : actStep ready T = actStep ready' T := by
    unfold actStep
    apply congrArg (fun o : Option ℕ => o.elim 0 (· + 1))
    refine List.find?_congr rfl fun e he => ?_
    rw [h _ hT e (List.mem_range.mp he)]
  have htable : table ready n = table ready' n := by
    unfold table
    refine Cslib.ForMathlib.List.courseOfValues_congr fun k hk => hstep _ ?_
    rw [length_courseOfValues]
    exact hk.le
  unfold act
  rw [← htable]
  exact hstep _ (by simp only [length_table, le_refl])

/-! ### Scheduling specification -/

/-- Requirement `e` is eligible at stage `n`: `e < n`, it has not acted before, and it is ready at
stage `n`. -/
def Eligible (ready : ℕ → ℕ → Bool) (e n : ℕ) : Prop :=
  e < n ∧ (∀ m < n, act ready m ≠ e + 1) ∧ ready e n = true

/-- A ready requirement within the scan that has not acted yet is eligible. -/
theorem Eligible.intro {ready : ℕ → ℕ → Bool} {e n : ℕ} (he : e < n)
    (hprevious : ∀ m < n, act ready m ≠ e + 1) (hready : ready e n = true) :
    Eligible ready e n := ⟨he, hprevious, hready⟩

private theorem eligible_iff {ready : ℕ → ℕ → Bool} {e n : ℕ} :
    Eligible ready e n ↔ e ∈ List.range n ∧
      (!((table ready n).any fun a => a == e + 1) && ready e n) = true := by
  simp [Eligible, table_eq]

/-- **The least eligible requirement acts.** -/
theorem act_eq_succ_iff {ready : ℕ → ℕ → Bool} {n e : ℕ} :
    act ready n = e + 1 ↔ Eligible ready e n ∧ ∀ e' < e, ¬ Eligible ready e' n := by
  rw [act, actStep, length_table]
  cases h : (List.range n).find?
      (fun e => !((table ready n).any fun a => a == e + 1) && ready e n) with
  | none =>
    rw [List.find?_eq_none] at h
    simp only [Option.elim_none, Nat.zero_ne_add_one, false_iff, not_and]
    intro he
    exact absurd (eligible_iff.mp he).2 (h e (eligible_iff.mp he).1)
  | some e₀ =>
    obtain ⟨hp, k, hk, hki, hmin⟩ := List.find?_eq_some_iff_getElem.mp h
    rw [List.getElem_range] at hki
    subst hki
    simp only [Option.elim_some, Nat.add_right_cancel_iff]
    have he₀ : Eligible ready k n := eligible_iff.mpr ⟨List.mem_of_find?_eq_some h, hp⟩
    have hmin' : ∀ e' < k, ¬ Eligible ready e' n := fun e' he' hel => by
      have := hmin e' he'
      simp [List.getElem_range, (eligible_iff.mp hel).2] at this
    refine ⟨fun h => h ▸ ⟨he₀, hmin'⟩, fun ⟨he, hmin''⟩ => ?_⟩
    exact le_antisymm (not_lt.mp (hmin' e · he)) (not_lt.mp (hmin'' k · he₀))

/-- **No requirement acts exactly when none is eligible.** -/
theorem act_eq_zero_iff {ready : ℕ → ℕ → Bool} {n : ℕ} :
    act ready n = 0 ↔ ∀ e, ¬ Eligible ready e n := by
  constructor
  · intro h e he
    classical
    have hex : ∃ e, Eligible ready e n := ⟨e, he⟩
    have := act_eq_succ_iff.mpr ⟨Nat.find_spec hex, fun e' h' => Nat.find_min hex h'⟩
    omega
  · intro h
    rcases hn : act ready n with _ | e
    · rfl
    · exact absurd (act_eq_succ_iff.mp hn).1 (h e)

/-- **Each requirement acts at most once.** -/
theorem eq_of_act_eq_succ {ready : ℕ → ℕ → Bool} {m n e : ℕ}
    (hm : act ready m = e + 1) (hn : act ready n = e + 1) : m = n := by
  rcases lt_trichotomy m n with h | h | h
  · exact absurd hm ((act_eq_succ_iff.mp hn).1.2.1 m h)
  · exact h
  · exact absurd hn ((act_eq_succ_iff.mp hm).1.2.1 n h)

/-- A requirement that acts at stage `n` is ready at stage `n`. -/
theorem ready_of_act_eq_succ {ready : ℕ → ℕ → Bool} {n e : ℕ} (hn : act ready n = e + 1) :
    ready e n = true :=
  (act_eq_succ_iff.mp hn).1.2.2

/-- **A requirement that is ready at infinitely many stages eventually acts**: past the finitely
many actions of smaller requirements, it is the least eligible requirement. -/
theorem exists_act_eq_succ {ready : ℕ → ℕ → Bool} {e : ℕ}
    (h : ∀ N, ∃ n ≥ N, ready e n = true) : ∃ n, act ready n = e + 1 := by
  by_contra hne
  simp only [not_exists] at hne
  have hfin : {n | ∃ e' < e, act ready n = e' + 1}.Finite := by
    refine ((Finset.finite_toSet (Finset.range e)).biUnion fun e' _ =>
      Set.Subsingleton.finite (s := {n | act ready n = e' + 1})
        fun _ hm _ hn => eq_of_act_eq_succ hm hn).subset ?_
    rintro n ⟨e', he', hact⟩
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr he')) hact
  obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
  obtain ⟨n, hn, hacc⟩ := h (N₀ + e + 1)
  have hel : Eligible ready e n := ⟨by omega, fun m _ => hne m, hacc⟩
  rcases hact : act ready n with _ | e'
  · exact act_eq_zero_iff.mp hact e hel
  · have hle : e' ≤ e := by
      by_contra hlt
      exact (act_eq_succ_iff.mp hact).2 e (by omega) hel
    rcases hle.lt_or_eq with hlt | rfl
    · have := hN₀ ⟨e', hlt, hact⟩
      omega
    · exact hne n hact

/-! ### Polynomial-time computability in unary -/

open ComputableInPolyTime in
private theorem computableInPolyTime_actStepWithInput {α : Type} {enc : α ↪ List Bool}
    {ready : α → ℕ → ℕ → Bool}
    (hready : ComputableInPolyTime (fun p : α × (ℕ × ℕ) => ready p.1 p.2.1 p.2.2)
      (encProd enc (encProd encUnary encUnary)) encBool) :
    ComputableInPolyTime (fun p : α × List ℕ => actStep (ready p.1) p.2)
      (encProd enc (encList encUnary)) encUnary := by
  unfold actStep
  let encInput := encProd enc (encList encUnary)
  let encTest := encProd encInput encUnary
  have hhistory := snd enc (encList encUnary)
  have hstage := (length_list encUnary).comp hhistory
  have hctx := fst encInput encUnary
  have hindex := snd encInput encUnary
  have hprevious := anyWithInput
    (test := fun (q : (α × List ℕ) × ℕ) a => a == q.2 + 1) (hhistory.comp hctx)
    (beq (snd encTest encUnary) ((unary_add' hindex (const 1)).comp (fst encTest encUnary)))
  have hreadyTest := hready.comp (((fst enc (encList encUnary)).comp hctx).prod
    (hindex.prod (hstage.comp hctx)))
  have hfind := findWithInput
    (test := fun (p : α × List ℕ) e => !(p.2.any fun a => a == e + 1) && ready p.1 e p.2.length)
    (range.comp hstage)
    (bool_and.comp ((bool_not.comp hprevious).prod hreadyTest))
  exact optionElimWithInput (body := fun _ e => e + 1)
    hfind (const 0) (unary_add' (snd encInput encUnary) (const 1))

/-- The scheduler is polynomial-time with an input-dependent stopping stage and readiness test.
The stage and requirement indices are in unary. Every entry at stage `i` is at most `i`, so a
prefix of length `j ≤ count x` has encoded size at most `j * (2 * count x + 1)`. -/
theorem computableInPolyTime_actWithInput {α : Type} {enc : α ↪ List Bool}
    {ready : α → ℕ → ℕ → Bool} {count : α → ℕ}
    (hcount : ComputableInPolyTime count enc encUnary)
    (hready : ComputableInPolyTime (fun p : α × (ℕ × ℕ) => ready p.1 p.2.1 p.2.2)
      (encProd enc (encProd encUnary encUnary)) encBool) :
    ComputableInPolyTime (fun x => act (ready x) (count x)) enc encUnary := by
  have hstep := computableInPolyTime_actStepWithInput hready
  have htable : ComputableInPolyTime (fun x => table (ready x) (count x)) enc (encList encUnary) :=
    .courseOfValuesWithInput (step := fun x => actStep (ready x))
      hcount hstep (elemBound := count) hcount.polyBounded
      fun x i hi => by
        change (encUnary (act (ready x) i)).length ≤ count x
        simpa only [encUnary_apply, List.length_replicate] using (act_le (ready x) i).trans hi.le
  exact hstep.comp (ComputableInPolyTime.id'.prod htable)

private theorem computableInPolyTime_actStep {ready : ℕ → ℕ → Bool}
    (hready : ComputableInPolyTime (fun p : ℕ × ℕ => ready p.1 p.2)
      (encProd encUnary encUnary) encBool) :
    ComputableInPolyTime (actStep ready) (encList encUnary) encUnary := by
  have hparam : ComputableInPolyTime (fun p : Bool × (ℕ × ℕ) => ready p.2.1 p.2.2)
      (encProd encBool (encProd encUnary encUnary)) encBool :=
    hready.comp (.snd _ _)
  exact (computableInPolyTime_actStepWithInput (ready := fun _ => ready) hparam).comp
    ((ComputableInPolyTime.const false).prod .id')

/-- **The tables of actions are polynomial-time** in their length, in unary. -/
theorem computableInPolyTime_table {ready : ℕ → ℕ → Bool}
    (hready : ComputableInPolyTime (fun p : ℕ × ℕ => ready p.1 p.2)
      (encProd encUnary encUnary) encBool) :
    ComputableInPolyTime (table ready) encUnary (encList encUnary) :=
  .courseOfValues (computableInPolyTime_actStep hready) .id fun _ i hi => by
    have hact : courseOfValuesVal (actStep ready) i = act ready i := rfl
    simpa only [encUnary_apply, List.length_replicate, hact] using (act_le ready i).trans hi.le

/-- **The actions are polynomial-time** in the stage, in unary. -/
theorem computableInPolyTime_act {ready : ℕ → ℕ → Bool}
    (hready : ComputableInPolyTime (fun p : ℕ × ℕ => ready p.1 p.2)
      (encProd encUnary encUnary) encBool) :
    ComputableInPolyTime (act ready) encUnary encUnary := by
  have h₁ := computableInPolyTime_actStep hready
  have h₂ := computableInPolyTime_table hready
  unfold act
  fun_prop

/-! ### Diagonalizing against infinite `P`-sets -/

/-- **Every infinite problem in `P` is witnessed by an acting requirement slot**: if requirement
`m * i + r` becomes ready at stage `n` exactly when indexed machine `i` accepts `word n` within `n`
steps, then for every infinite `B ∈ P encBits`, some `m * i + r` acts at a stage whose word lies in
`B`. -/
theorem exists_act_mem_of_P {ready : ℕ → ℕ → Bool} {m r : ℕ}
    (hslot : ∀ i n, ready (m * i + r) n = decide (runIndexed i (word n) n = ([eBit true], true)))
    {B : Set (List Bool)} (hB : B ∈ P encBits) (hinf : B.Infinite) :
    ∃ i n, word n ∈ B ∧ act ready n = m * i + r + 1 := by
  obtain ⟨f, ⟨t, _, ht, -, k, State, _, tm, htm⟩, hf⟩ := mem_P.mp hB
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  have hrun (x : List Bool) : (tm.runFrom (tm.initCfg x) (t x.length)).Halted ∧
      (tm.runFrom (tm.initCfg x) (t x.length)).output = [f x] :=
    ComputesInTimeAndSpace.runFrom_of_le (htm x) le_rfl
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (PolynomiallyBounded.eventually_lt_two_pow ht)
  obtain ⟨i, -, hdesc⟩ := exists_index_ge (desc eS eBit tm) 0
  have hinfty : ∀ N, ∃ n ≥ N, ready (m * i + r) n = true := by
    intro N
    obtain ⟨w, hwB, hw⟩ := (hinf.sdiff (List.finite_length_lt Bool (max L N + 1))).nonempty
    simp only [Set.mem_ofPred_eq, not_lt] at hw
    have hidx := word_index w ▸ two_pow_length_word_le (index w)
    have hlt := hL w.length (by omega)
    have hN : N < 2 ^ w.length :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    refine ⟨index w, by omega, ?_⟩
    rw [hslot, decide_eq_true_iff, runIndexed, hdesc, word_index,
      universal_desc_of_halted eS tm (t := fun x => t x.length) hrun (by omega), (hf w).mp hwB]
  obtain ⟨n, hn⟩ := exists_act_eq_succ hinfty
  refine ⟨i, n, ?_, hn⟩
  have hacc := (act_eq_succ_iff.mp hn).1.2.2
  rw [hslot, decide_eq_true_iff, runIndexed, hdesc, universal_desc] at hacc
  obtain ⟨hout, hst⟩ := Prod.mk.inj hacc
  have hhalt : (tm.runFrom (tm.initCfg (word n)) n).state = none :=
    Option.isNone_iff_eq_none.mp hst
  obtain ⟨hhalt', hout'⟩ := hrun (word n)
  have heq : tm.runFrom (tm.initCfg (word n)) n =
      tm.runFrom (tm.initCfg (word n)) (t (word n).length) :=
    (le_total n (t (word n).length)).elim
      (fun hle => (MultiTapeTM.runFrom_eq_of_halt tm _ hle hhalt).symm)
      (fun hle => MultiTapeTM.runFrom_eq_of_halt tm _ hle hhalt')
  rw [heq, hout', List.map_singleton, List.singleton_inj] at hout
  exact (hf _).mpr (eBit.injective hout)

end Cslib.Complexity.PriorityDiagonal
