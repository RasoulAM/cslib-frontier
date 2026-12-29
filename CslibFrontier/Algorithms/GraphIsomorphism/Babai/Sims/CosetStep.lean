/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Contracts
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.PermRep
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.Construct
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.Ops
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.Table
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.GroupTheory.Perm.StringIso

import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Finite.Perm
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Coset BFS Step and `iterateWhile` Trampoline Interface

This module is an **intermediate prerequisite step** toward Babai's quasipolynomial graph
isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]). It certifies `Turing.MultiTapeTM.ComputableInPolyTime` for the
left-coset BFS primitives in `Sims.Ops` (`cosetCovered`, `cosetVisit`, `cosetInit`, `cosetStep`,
and unary-bounded `cosetRepsBounded`) and packages a generator-capped `CosetTrampoline` state
record (`encCosetTrampoline`) ready for `exists_computableInTimeAndSpace_iterateWhile` and the
downstream DFS stack trampoline:

* **Single BFS expansion step (`computableInPolyTime_cosetStep`):** certifies `cosetStep b TK G st`
  in polynomial time via `ComputableInPolyTime.foldlWith_of_bounded_growth`, using `PermSizeBound`
  from `PermRep` to bound every generated candidate `g.comp r` uniformly in
  `(encPermGroupGen G).length`.
* **Unary-bounded enumeration (`computableInPolyTime_cosetRepsBounded`):** certifies
  `cosetRepsBounded G K bound` (with `bound` in `encUnary`) via
  `ComputableInPolyTime.iterateWith_of_bounded_growth` and the unconditional per-step encoded-size
  growth lemma `cosetStep_enc_length_le`.
* **`iterateWhile`-ready trampoline (`CosetTrampoline`, `encCosetTrampoline`,
  `cosetTrampolineInit`, `cosetTrampolineStep`, `cosetTrampolineFin`):** initializes the ambient
  group via `generate G` so the Schreier-Sims cap `group.gens.length ≤ group.deg ^ 2` holds
  unconditionally at initialization and is preserved across every step
  (`cosetTrampolineInit_gens_length_le`, `cosetTrampolineStep_gens_length_le`). Terminates in at
  most `[G : K]` rounds to `none` (whose `encSilentOption` word is `[]`), returning an exact
  `Cslib.GroupTheory.StringIso.IsLeftTransversal` (`cosetRepsBounded_generate_isLeftTransversal`,
  `cosetTrampoline_trajectory_spec`) with explicit polynomial space growth along the trajectory.

## Main definitions

* `Cslib.Algorithms.GraphIsomorphism.Babai.Sims.cosetStepSlack`: per-BFS-step additive
  encoded-length growth bound for `cosetStep`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Sims.CosetTrampoline`, `encCosetTrampoline`,
  `CosetTrampoline.init`, `CosetTrampoline.step`: self-contained coset-BFS trampoline state record,
  framed `Turing.MultiTapeTM` encoding, generator-capped initializer, and single-step BFS updater.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Sims.cosetTrampolineInit`, `cosetTrampolineStep`,
  `cosetTrampolineFin`: `Option CosetTrampoline` initializer, single-step `iterateWhile` transition
  halting at `none`, and transversal extractor.

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.Sims.computableInPolyTime_cosetCovered`,
  `computableInPolyTime_cosetVisit`, `computableInPolyTime_cosetInit`,
  `computableInPolyTime_cosetStep`, `computableInPolyTime_cosetRepsBounded`: polynomial-time
  certificates for all coset-BFS operations in `Sims.Ops`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Sims.cosetStep_enc_length_le`: unconditional additive
  encoded-size growth bound for one `cosetStep` expansion in terms of `cosetStepSlack`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Sims.computableInPolyTime_cosetTrampoline_init`,
  `computableInPolyTime_cosetTrampoline_step`, `computableInPolyTime_cosetTrampolineInit`,
  `computableInPolyTime_cosetTrampolineStep`, `computableInPolyTime_cosetTrampolineFin`:
  polynomial-time certificates for the `CosetTrampoline` primitives and `iterateWhile` wrapper.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Sims.CosetTrampoline.init_gens_length_le`,
  `cosetTrampolineInit_gens_length_le`, `cosetTrampolineStep_gens_length_le`,
  `cosetRepsBounded_generate_isLeftTransversal`, `cosetTrampoline_trajectory_spec`,
  `exists_computableInTimeAndSpace_cosetTrampoline`: generator-cap preservation, transversal
  correctness, exact trajectory halting, and direct `exists_computableInTimeAndSpace_iterateWhile`
  instantiation.

## References

* Native `Turing.MultiTapeTM` complexity certification and `iterateWhile` trampoline packaging for
  the left-coset BFS algorithm in `Sims.Ops` (which adapts Troy Lee's Apache-2.0 Lean 4
  formalization [Lee2026GraphIso], `https://github.com/troyjlee/graph-iso-lean`, license:
  Apache-2.0, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`,
  lean/GraphIso/Sims/Cosets.lean; no external code is copied in this module).
* [Babai2017GraphIsomorphism]: bounded-index coset enumeration and generator-capped group recursion
  (`https://github.com/cslib-community/cslib-frontier/issues/23324`).
* [DixonMortimer1996]: left transversals and coset enumeration in permutation groups.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai.Sims

open Equiv Turing.MultiTapeTM ComputableInPolyTime Cslib.GroupTheory

/-! ### 1. Polynomial-time certificates for coset BFS primitives -/

section Primitives

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- `cosetCovered` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_cosetCovered {b : γ → BaseOrder} {TK : γ → SimsTable}
    {reps : γ → List FinPerm} {x : γ → FinPerm}
    (hb : ComputableInPolyTime b encIn encBaseOrder)
    (hTK : ComputableInPolyTime TK encIn encSimsTable)
    (hreps : ComputableInPolyTime reps encIn (encList encFinPerm))
    (hx : ComputableInPolyTime x encIn encFinPerm) :
    ComputableInPolyTime (fun a => cosetCovered (b a) (TK a) (reps a) (x a)) encIn encBool := by
  polytime [cosetCovered]

/-- `cosetVisit` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_cosetVisit {b : γ → BaseOrder} {TK : γ → SimsTable}
    {r : γ → FinPerm} {st : γ → CosetSearchState} {g : γ → FinPerm}
    (hb : ComputableInPolyTime b encIn encBaseOrder)
    (hTK : ComputableInPolyTime TK encIn encSimsTable)
    (hr : ComputableInPolyTime r encIn encFinPerm)
    (hst : ComputableInPolyTime st encIn encCosetSearchState)
    (hg : ComputableInPolyTime g encIn encFinPerm) :
    ComputableInPolyTime (fun a => cosetVisit (b a) (TK a) (r a) (st a) (g a))
      encIn encCosetSearchState := by
  polytime [cosetVisit]

/-- `cosetInit` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_cosetInit {n : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun a => cosetInit (n a)) encIn encCosetSearchState := by
  polytime [cosetInit]

end Primitives

/-! ### 2. Single BFS step (`cosetStep`) and unary-bounded enumeration (`cosetRepsBounded`) -/

private theorem cosetVisit_enc_length_le {M : ℕ} (b : BaseOrder) (TK : SimsTable)
    (r : FinPerm) (st : CosetSearchState) {g : FinPerm} (hg : PermSizeBound M g) :
    (encCosetSearchState (cosetVisit b TK r st g)).length ≤
      (encCosetSearchState st).length + 3 * (2 * (2 * M + 1 + M * (2 * M + 1)) + 1) := by
  have hc : (encFinPerm (g.comp r)).length ≤ 2 * M + 1 + M * (2 * M + 1) :=
    (hg.comp r).enc_length_le
  dsimp only [cosetVisit]
  split_ifs
  · omega
  · enc_len [encCosetSearchState_apply, encCosetSearchStateFields]

private theorem foldl_cosetVisit_enc_length_le {M : ℕ} (b : BaseOrder) (TK : SimsTable)
    (r : FinPerm) :
    ∀ (l : List FinPerm) (_ : ∀ g ∈ l, PermSizeBound M g) (acc : CosetSearchState),
      (encCosetSearchState (l.foldl (cosetVisit b TK r) acc)).length ≤
        (encCosetSearchState acc).length +
          l.length * (3 * (2 * (2 * M + 1 + M * (2 * M + 1)) + 1))
  | [], _, acc => by simp only [List.foldl_nil, List.length_nil, zero_mul, Nat.add_zero, le_refl]
  | g :: l, hl, acc => by
    rw [List.foldl_cons, List.length_cons]
    have h1 := cosetVisit_enc_length_le b TK r acc (hl g List.mem_cons_self)
    have h2 := foldl_cosetVisit_enc_length_le b TK r l
      (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')) (cosetVisit b TK r acc g)
    have hmul : (l.length + 1) * (3 * (2 * (2 * M + 1 + M * (2 * M + 1)) + 1)) =
        l.length * (3 * (2 * (2 * M + 1 + M * (2 * M + 1)) + 1)) +
          3 * (2 * (2 * M + 1 + M * (2 * M + 1)) + 1) := by ring
    omega

/-- Per-BFS-step additive encoded-length growth bound for `cosetStep` on ambient group `G`:
`G.gens.length * (3 * (2 * P + 1))`, where `P = 2 * L + 1 + L * (2 * L + 1)` and
`L = (encPermGroupGen G).length`. -/
@[expose] def cosetStepSlack (G : PermGroupGen) : ℕ :=
  let L := (encPermGroupGen G).length
  let P := 2 * L + 1 + L * (2 * L + 1)
  G.gens.length * (3 * (2 * P + 1))

/-- **Unconditional per-step encoded-size growth bound** for `cosetStep`: one BFS expansion adds
at most `cosetStepSlack G` bits. -/
theorem cosetStep_enc_length_le (b : BaseOrder) (TK : SimsTable) (G : PermGroupGen)
    (st : CosetSearchState) :
    (encCosetSearchState (cosetStep b TK G st)).length ≤
      (encCosetSearchState st).length + cosetStepSlack G := by
  rcases st with ⟨reps, _ | ⟨r, rest⟩⟩
  · simp only [cosetStep, Nat.le_add_right]
  · simp only [cosetStep]
    have hfold := foldl_cosetVisit_enc_length_le b TK r G.gens
      (fun g hg => PermSizeBound.of_mem_permGroupGen hg) ⟨reps, rest⟩
    have hpop : (encCosetSearchState ⟨reps, rest⟩).length ≤
        (encCosetSearchState ⟨reps, r :: rest⟩).length := by
      enc_len [encCosetSearchState_apply, encCosetSearchStateFields]
    exact hfold.trans (Nat.add_le_add_right hpop _)

private structure CosetVisitParam where
  base : BaseOrder
  tableK : SimsTable
  rep : FinPerm

private enc_structure encCosetVisitParam : CosetVisitParam where
  base : encBaseOrder,
  tableK : encSimsTable,
  rep : encFinPerm

private structure CosetStepInput where
  base : BaseOrder
  tableK : SimsTable
  group : PermGroupGen
  state : CosetSearchState

private enc_structure encCosetStepInput : CosetStepInput where
  base : encBaseOrder,
  tableK : encSimsTable,
  group : encPermGroupGen,
  state : encCosetSearchState

private theorem computableInPolyTime_cosetStep_raw :
    ComputableInPolyTime
      (fun inp : CosetStepInput => cosetStep inp.base inp.tableK inp.group inp.state)
      encCosetStepInput encCosetSearchState := by
  have hpar : ComputableInPolyTime
      (fun inp : CosetStepInput =>
        CosetVisitParam.mk inp.base inp.tableK (inp.state.queue.headD default))
      encCosetStepInput encCosetVisitParam := by polytime
  have hlist : ComputableInPolyTime (fun inp : CosetStepInput => inp.group.gens)
      encCosetStepInput (encList encFinPerm) := by polytime
  have hinit : ComputableInPolyTime
      (fun inp : CosetStepInput => CosetSearchState.mk inp.state.reps inp.state.queue.tail)
      encCosetStepInput encCosetSearchState := by polytime
  have hvisit : ComputableInPolyTime
      (fun p : (CosetVisitParam × CosetSearchState) × FinPerm =>
        cosetVisit p.1.1.base p.1.1.tableK p.1.1.rep p.1.2 p.2)
      (encProd (encProd encCosetVisitParam encCosetSearchState) encFinPerm)
      encCosetSearchState := by polytime
  have hexpand : ComputableInPolyTime
      (fun inp : CosetStepInput =>
        inp.group.gens.foldl (cosetVisit inp.base inp.tableK (inp.state.queue.headD default))
          ⟨inp.state.reps, inp.state.queue.tail⟩)
      encCosetStepInput encCosetSearchState :=
    foldlWith_of_bounded_growth
      (par := fun inp : CosetStepInput =>
        CosetVisitParam.mk inp.base inp.tableK (inp.state.queue.headD default))
      (list := fun inp : CosetStepInput => inp.group.gens)
      (init := fun inp : CosetStepInput => CosetSearchState.mk inp.state.reps inp.state.queue.tail)
      (step := fun p st g => cosetVisit p.base p.tableK p.rep st g)
      hpar hlist hinit hvisit
      (growth := fun inp =>
        let L := (encPermGroupGen inp.group).length
        3 * (2 * (2 * L + 1 + L * (2 * L + 1)) + 1))
      (by growth_poly)
      (fun inp st g hg => cosetVisit_enc_length_le inp.base inp.tableK
        (inp.state.queue.headD default) st (PermSizeBound.of_mem_permGroupGen hg))
  have hemp : ComputableInPolyTime (fun inp : CosetStepInput => inp.state.queue.isEmpty)
      encCosetStepInput encBool := by polytime
  exact (hemp.ite' (encCosetStepInput_state_polyTime id') hexpand).of_enc_eq fun inp => by
    unfold cosetStep
    cases inp.state.queue <;> rfl

/-- `cosetStep` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_cosetStep {γ : Type} {encIn : γ ↪ List Bool}
    {b : γ → BaseOrder} {TK : γ → SimsTable} {G : γ → PermGroupGen}
    {st : γ → CosetSearchState}
    (hb : ComputableInPolyTime b encIn encBaseOrder)
    (hTK : ComputableInPolyTime TK encIn encSimsTable)
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (hst : ComputableInPolyTime st encIn encCosetSearchState) :
    ComputableInPolyTime (fun a => cosetStep (b a) (TK a) (G a) (st a))
      encIn encCosetSearchState :=
  computableInPolyTime_cosetStep_raw.comp (encCosetStepInput_mk_polyTime hb hTK hG hst)

private structure CosetLoopParam where
  base : BaseOrder
  tableK : SimsTable
  group : PermGroupGen

private enc_structure encCosetLoopParam : CosetLoopParam where
  base : encBaseOrder,
  tableK : encSimsTable,
  group : encPermGroupGen

private structure CosetBoundedInput where
  group : PermGroupGen
  subgroup : PermGroupGen
  bound : ℕ

private enc_structure encCosetBoundedInput : CosetBoundedInput where
  group : encPermGroupGen,
  subgroup : encPermGroupGen,
  bound : encUnary

private theorem computableInPolyTime_cosetRepsBounded_raw :
    ComputableInPolyTime
      (fun inp : CosetBoundedInput => cosetRepsBounded inp.group inp.subgroup inp.bound)
      encCosetBoundedInput (encList encFinPerm) := by
  have hpar : ComputableInPolyTime
      (fun inp : CosetBoundedInput =>
        let b := BaseOrder.standard inp.group.deg
        CosetLoopParam.mk b (buildTable b inp.subgroup) inp.group)
      encCosetBoundedInput encCosetLoopParam := by polytime
  have hstep : ComputableInPolyTime
      (fun p : CosetLoopParam × CosetSearchState => cosetStep p.1.base p.1.tableK p.1.group p.2)
      (encProd encCosetLoopParam encCosetSearchState) encCosetSearchState := by fun_prop
  have hiter : ComputableInPolyTime
      (fun inp : CosetBoundedInput =>
        let b := BaseOrder.standard inp.group.deg
        (cosetStep b (buildTable b inp.subgroup) inp.group)^[inp.bound] (cosetInit inp.group.deg))
      encCosetBoundedInput encCosetSearchState :=
    iterateWith_of_bounded_growth
      (par := fun inp : CosetBoundedInput =>
        let b := BaseOrder.standard inp.group.deg
        CosetLoopParam.mk b (buildTable b inp.subgroup) inp.group)
      (count := fun inp : CosetBoundedInput => inp.bound)
      (init := fun inp : CosetBoundedInput => cosetInit inp.group.deg)
      (step := fun p st => cosetStep p.base p.tableK p.group st)
      hpar (by fun_prop) (by fun_prop) hstep
      (growth := fun inp => cosetStepSlack inp.group)
      (by dsimp only [cosetStepSlack]; growth_poly)
      (fun inp st => cosetStep_enc_length_le _ _ inp.group st)
  exact (encCosetSearchState_reps_polyTime hiter).of_enc_eq fun inp => by
    rw [cosetRepsBounded_eq_iterate]

/-- `cosetRepsBounded` is computable in polynomial time when the BFS step bound `bound` is
encoded in unary (`encUnary`). -/
@[fun_prop] theorem computableInPolyTime_cosetRepsBounded {γ : Type} {encIn : γ ↪ List Bool}
    {G K : γ → PermGroupGen} {bound : γ → ℕ}
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (hK : ComputableInPolyTime K encIn encPermGroupGen)
    (hbound : ComputableInPolyTime bound encIn encUnary) :
    ComputableInPolyTime (fun a => cosetRepsBounded (G a) (K a) (bound a))
      encIn (encList encFinPerm) :=
  computableInPolyTime_cosetRepsBounded_raw.comp (encCosetBoundedInput_mk_polyTime hG hK hbound)

/-! ### 3. Generator-capped `iterateWhile` coset trampoline -/

/-- Self-contained coset-BFS trampoline state carrying the base order, subgroup table `TK`,
generator-capped ambient group `group`, and current `CosetSearchState`. Ready to be embedded as a
frame or state in `Turing.MultiTapeTM.exists_computableInTimeAndSpace_iterateWhile`. -/
@[ext] structure CosetTrampoline where
  /-- Standard base order for the domain degree. -/
  base : BaseOrder
  /-- Schreier-Sims table for the subgroup `K`. -/
  tableK : SimsTable
  /-- Ambient group generators (compressed via `generate` so `gens.length ≤ deg ^ 2`). -/
  group : PermGroupGen
  /-- Current BFS coset-search state (`reps` and `queue`). -/
  search : CosetSearchState
  deriving DecidableEq, Repr, Inhabited

/-- Framed `Turing.MultiTapeTM` encoding of `CosetTrampoline`. -/
enc_structure encCosetTrampoline : CosetTrampoline where
  base : encBaseOrder,
  tableK : encSimsTable,
  group : encPermGroupGen,
  search : encCosetSearchState

/-- Non-optional initial `CosetTrampoline` state for `K ≤ G`, compressing `G` via `generate G` so
the quadratic generator-count cap `group.gens.length ≤ group.deg ^ 2` holds unconditionally. -/
@[expose] def CosetTrampoline.init (G K : PermGroupGen) : CosetTrampoline :=
  let b := BaseOrder.standard G.deg
  ⟨b, buildTable b K, generate G, cosetInit G.deg⟩

/-- Advance a `CosetTrampoline` state by one `cosetStep` BFS expansion while keeping `base`,
`tableK`, and `group` fixed. -/
@[expose] def CosetTrampoline.step (s : CosetTrampoline) : CosetTrampoline :=
  ⟨s.base, s.tableK, s.group, cosetStep s.base s.tableK s.group s.search⟩

/-- Initialize the coset trampoline for `K ≤ G`, compressing `G` via `generate G` so the quadratic
generator-count cap `group.gens.length ≤ group.deg ^ 2` holds unconditionally. -/
@[expose] def cosetTrampolineInit (G K : PermGroupGen) : Option CosetTrampoline :=
  some (CosetTrampoline.init G K)

/-- One `iterateWhile`-compatible coset-BFS step: returns `none` (whose `encSilentOption` word is
`[]`) once `search.queue` is empty, and advances `s` via `CosetTrampoline.step` otherwise. -/
@[expose] def cosetTrampolineStep : Option CosetTrampoline → Option CosetTrampoline
  | none => none
  | some s => if s.search.queue.isEmpty then none else some s.step

/-- Extract the enumerated left-coset representatives from a terminal `Option CosetTrampoline`. -/
@[expose] def cosetTrampolineFin : Option CosetTrampoline → List FinPerm
  | none => []
  | some s => s.search.reps

/-- `CosetTrampoline.init` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_cosetTrampoline_init {γ : Type} {encIn : γ ↪ List Bool}
    {G K : γ → PermGroupGen}
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (hK : ComputableInPolyTime K encIn encPermGroupGen) :
    ComputableInPolyTime (fun a => CosetTrampoline.init (G a) (K a))
      encIn encCosetTrampoline := by
  polytime [CosetTrampoline.init]

/-- `CosetTrampoline.step` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_cosetTrampoline_step {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → CosetTrampoline} (hs : ComputableInPolyTime s encIn encCosetTrampoline) :
    ComputableInPolyTime (fun a => (s a).step) encIn encCosetTrampoline := by
  polytime [CosetTrampoline.step]

/-- `cosetTrampolineInit` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_cosetTrampolineInit {γ : Type} {encIn : γ ↪ List Bool}
    {G K : γ → PermGroupGen}
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (hK : ComputableInPolyTime K encIn encPermGroupGen) :
    ComputableInPolyTime (fun a => cosetTrampolineInit (G a) (K a))
      encIn (encSilentOption encCosetTrampoline) :=
  (optionSome encCosetTrampoline).comp (computableInPolyTime_cosetTrampoline_init hG hK)

/-- `cosetTrampolineStep` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_cosetTrampolineStep {γ : Type} {encIn : γ ↪ List Bool}
    {o : γ → Option CosetTrampoline}
    (ho : ComputableInPolyTime o encIn (encSilentOption encCosetTrampoline)) :
    ComputableInPolyTime (fun a => cosetTrampolineStep (o a))
      encIn (encSilentOption encCosetTrampoline) := by
  have hbody : ComputableInPolyTime
      (fun p : γ × CosetTrampoline =>
        if p.2.search.queue.isEmpty then (none : Option CosetTrampoline) else some p.2.step)
      (encProd encIn encCosetTrampoline) (encSilentOption encCosetTrampoline) := by
    have hemp : ComputableInPolyTime
        (fun p : γ × CosetTrampoline => p.2.search.queue.isEmpty)
        (encProd encIn encCosetTrampoline) encBool :=
      (listIsEmpty' encFinPerm).comp (by fun_prop)
    exact hemp.ite' (const none) ((optionSome encCosetTrampoline).comp (by fun_prop))
  exact (optionElimWithInput ho (const none) hbody).of_enc_eq fun a => by
    cases o a <;> rfl

/-- `cosetTrampolineFin` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_cosetTrampolineFin {γ : Type} {encIn : γ ↪ List Bool}
    {o : γ → Option CosetTrampoline}
    (ho : ComputableInPolyTime o encIn (encSilentOption encCosetTrampoline)) :
    ComputableInPolyTime (fun a => cosetTrampolineFin (o a)) encIn (encList encFinPerm) := by
  have hbody : ComputableInPolyTime (fun p : γ × CosetTrampoline => p.2.search.reps)
      (encProd encIn encCosetTrampoline) (encList encFinPerm) := by fun_prop
  exact (optionElimWithInput ho (const []) hbody).of_enc_eq fun a => by
    cases o a <;> rfl

/-- `CosetTrampoline.init` establishes the Schreier-Sims generator-count cap
`group.gens.length ≤ group.deg ^ 2` unconditionally. -/
theorem CosetTrampoline.init_gens_length_le (G K : PermGroupGen) :
    (CosetTrampoline.init G K).group.gens.length ≤ (CosetTrampoline.init G K).group.deg ^ 2 := by
  simpa only [CosetTrampoline.init, generate_deg] using generate_gens_length_le G

/-- `cosetTrampolineInit` establishes the Schreier-Sims generator-count cap
`s.group.gens.length ≤ s.group.deg ^ 2` unconditionally. -/
theorem cosetTrampolineInit_gens_length_le (G K : PermGroupGen) {s : CosetTrampoline}
    (hs : cosetTrampolineInit G K = some s) : s.group.gens.length ≤ s.group.deg ^ 2 := by
  cases hs
  exact CosetTrampoline.init_gens_length_le G K

/-- `cosetTrampolineStep` preserves the Schreier-Sims generator-count cap
`s.group.gens.length ≤ s.group.deg ^ 2`. -/
theorem cosetTrampolineStep_gens_length_le {s s' : CosetTrampoline}
    (hcap : s.group.gens.length ≤ s.group.deg ^ 2)
    (hstep : cosetTrampolineStep (some s) = some s') : s'.group.gens.length ≤ s'.group.deg ^ 2 := by
  simp only [cosetTrampolineStep] at hstep
  split_ifs at hstep
  cases hstep
  exact hcap

private theorem iterate_cosetTrampolineStep_eq {b : BaseOrder} {TK : SimsTable} {G : PermGroupGen}
    {st : CosetSearchState} :
    ∀ t : ℕ, (∀ i < t, ((cosetStep b TK G)^[i] st).queue ≠ []) →
      cosetTrampolineStep^[t] (some ⟨b, TK, G, st⟩) =
        some ⟨b, TK, G, (cosetStep b TK G)^[t] st⟩
  | 0, _ => rfl
  | t + 1, hne => by
    rw [Function.iterate_succ_apply',
      iterate_cosetTrampolineStep_eq t (fun i hi => hne i (Nat.lt_succ_of_lt hi))]
    have hq : ((cosetStep b TK G)^[t] st).queue ≠ [] := hne t (Nat.lt_succ_self t)
    have hemp : ((cosetStep b TK G)^[t] st).queue.isEmpty = false := by
      cases h : ((cosetStep b TK G)^[t] st).queue with
      | nil => exact absurd h hq
      | cons _ _ => rfl
    simp only [cosetTrampolineStep, CosetTrampoline.step, hemp, Bool.false_eq_true, ↓reduceIte,
      Function.iterate_succ_apply']

private theorem iterate_cosetStep_enc_length_le (b : BaseOrder) (TK : SimsTable)
    (G : PermGroupGen) (st : CosetSearchState) (t : ℕ) :
    (encCosetSearchState ((cosetStep b TK G)^[t] st)).length ≤
      (encCosetSearchState st).length + t * cosetStepSlack G := by
  induction t with
  | zero => simp only [Function.iterate_zero, id_eq, zero_mul, Nat.add_zero, le_refl]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hstep := cosetStep_enc_length_le b TK G ((cosetStep b TK G)^[t] st)
    have hmul : (t + 1) * cosetStepSlack G = t * cosetStepSlack G + cosetStepSlack G := by ring
    omega

/-- `cosetRepsBounded (generate G) K bound` returns an exact `StringIso.IsLeftTransversal` of
`K` in `G` whenever `[G : K] ≤ bound`, using the generator-capped strong generating set
`generate G`. -/
theorem cosetRepsBounded_generate_isLeftTransversal {n : ℕ} {G K : PermGroupGen} {bound : ℕ}
    (hG_deg : G.deg = n) (hG : G.Valid) (hK_deg : K.deg = n) (hK : K.Valid)
    (hle : K.toSubgroupAt hK_deg hK ≤ G.toSubgroupAt hG_deg hG)
    (hbound : Nat.card (G.toSubgroupAt hG_deg hG) / Nat.card (K.toSubgroupAt hK_deg hK) ≤ bound) :
    StringIso.IsLeftTransversal (G.toSubgroupAt hG_deg hG) (K.toSubgroupAt hK_deg hK)
      fun i : Fin (cosetRepsBounded (generate G) K bound).length =>
        ((cosetRepsBounded (generate G) K bound)[i.val]).toPermAt
          (cosetRepsBounded_valid ((generate_deg G).trans hG_deg) (generate_valid hG) _
            (List.getElem_mem i.isLt)).1
          (cosetRepsBounded_valid ((generate_deg G).trans hG_deg) (generate_valid hG) _
            (List.getElem_mem i.isLt)).2 := by
  have hgen := toSubgroupAt_generate hG_deg hG
  have htr := cosetRepsBounded_isLeftTransversal ((generate_deg G).trans hG_deg)
    (generate_valid hG) hK_deg hK (hgen.symm ▸ hle) (hgen.symm ▸ hbound)
  rwa [hgen] at htr

/-- **Trajectory specification of `CosetTrampoline` for `iterateWhile`:** for valid `G`, `K` of
degree `n` with `K ≤ G` and index `I = [G : K]`, the trampoline halts cleanly in `r ≤ I` rounds
with `encSilentOption encCosetTrampoline (cosetTrampolineStep^[r + 1] init) = []`, preserves the
`≤ deg ^ 2` generator cap and explicit additive space bound at every round `t ≤ r`, and outputs
`cosetRepsBounded (generate G) K m` for every `m ≥ r` (in particular,
`cosetRepsBounded (generate G) K I` and `cosetReps (generate G) K`). -/
theorem cosetTrampoline_trajectory_spec {n : ℕ} {G K : PermGroupGen}
    (hG_deg : G.deg = n) (hG : G.Valid) (hK_deg : K.deg = n) (hK : K.Valid)
    (hle : K.toSubgroupAt hK_deg hK ≤ G.toSubgroupAt hG_deg hG) :
    let idx := Nat.card (G.toSubgroupAt hG_deg hG) / Nat.card (K.toSubgroupAt hK_deg hK)
    let init := cosetTrampolineInit G K
    let G' := generate G
    ∃ r ≤ idx,
      (∀ t < r, encSilentOption encCosetTrampoline (cosetTrampolineStep^[t + 1] init) ≠ []) ∧
      encSilentOption encCosetTrampoline (cosetTrampolineStep^[r + 1] init) = [] ∧
      (∀ t ≤ r, ∃ s, cosetTrampolineStep^[t] init = some s ∧
        s.group.gens.length ≤ s.group.deg ^ 2 ∧
        (encSilentOption encCosetTrampoline (some s)).length ≤
          (encSilentOption encCosetTrampoline init).length + idx * cosetStepSlack G') ∧
      ∀ m, r ≤ m →
        cosetTrampolineFin (cosetTrampolineStep^[r] init) = cosetRepsBounded G' K m := by
  classical
  dsimp only
  set idx := Nat.card (G.toSubgroupAt hG_deg hG) / Nat.card (K.toSubgroupAt hK_deg hK)
  set G' := generate G
  set b := BaseOrder.standard G.deg
  set TK := buildTable b K
  have hG'_deg : G'.deg = n := (generate_deg G).trans hG_deg
  have hG'_valid : G'.Valid := generate_valid hG
  have hgen : G'.toSubgroupAt hG'_deg hG'_valid = G.toSubgroupAt hG_deg hG :=
    toSubgroupAt_generate hG_deg hG
  have hTK : Complete b (K.toSubgroupAt hK_deg hK) TK :=
    complete_build ((BaseOrder.standard_deg G.deg).trans hG_deg) (BaseOrder.standard_valid G.deg)
      hK_deg hK
  have hpot : cosetPot (Nat.card (G'.toSubgroupAt hG'_deg hG'_valid) /
      Nat.card (K.toSubgroupAt hK_deg hK)) (cosetInit G.deg) ≤ idx := by
    have hpos : 1 ≤ idx := Nat.div_pos (Subgroup.card_le_of_le hle) Nat.card_pos
    rw [hgen]
    simp only [cosetPot, cosetInit, List.length_singleton]
    omega
  have hinit_inv : CosetSearchInv G' hG'_deg hG'_valid (K.toSubgroupAt hK_deg hK)
      (cosetInit G.deg) := by
    simpa only [G', generate_deg] using cosetInit_inv hG'_deg hG'_valid (K.toSubgroupAt hK_deg hK)
  have hnil_idx : ((cosetStep b TK G')^[idx] (cosetInit G.deg)).queue = [] :=
    (iterate_cosetStep_spec hG'_deg hG'_valid hTK (hgen.symm ▸ hle) idx _ hinit_inv hpot).2
  have hex : ∃ t, ((cosetStep b TK G')^[t] (cosetInit G.deg)).queue = [] := ⟨idx, hnil_idx⟩
  let r := Nat.find hex
  have hr_nil : ((cosetStep b TK G')^[r] (cosetInit G.deg)).queue = [] := Nat.find_spec hex
  have hr_le : r ≤ idx := Nat.find_min' hex hnil_idx
  have hr_min : ∀ i < r, ((cosetStep b TK G')^[i] (cosetInit G.deg)).queue ≠ [] :=
    fun i hi => Nat.find_min hex hi
  have htraj : ∀ t ≤ r, cosetTrampolineStep^[t] (cosetTrampolineInit G K) =
      some ⟨b, TK, G', (cosetStep b TK G')^[t] (cosetInit G.deg)⟩ := fun t ht =>
    iterate_cosetTrampolineStep_eq t fun i hi => hr_min i (lt_of_lt_of_le hi ht)
  refine ⟨r, hr_le, fun t ht => ?_, ?_, fun t ht => ?_, fun m hm => ?_⟩
  · rw [htraj (t + 1) ht, encSilentOption_some]
    exact List.cons_ne_nil _ _
  · rw [Function.iterate_succ_apply', htraj r le_rfl]
    simp only [cosetTrampolineStep, hr_nil, List.isEmpty_nil, ↓reduceIte, encSilentOption_none]
  · refine ⟨⟨b, TK, G', (cosetStep b TK G')^[t] (cosetInit G.deg)⟩, htraj t ht,
      by simpa only [G', generate_deg] using generate_gens_length_le G, ?_⟩
    have hstep := (iterate_cosetStep_enc_length_le b TK G' (cosetInit G.deg) t).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (ht.trans hr_le)) _)
    change (encSilentOption encCosetTrampoline (some ⟨b, TK, G', _⟩)).length ≤
      (encSilentOption encCosetTrampoline (some ⟨b, TK, G', cosetInit G.deg⟩)).length + _
    enc_len [encCosetTrampoline_apply, encCosetTrampolineFields]
  · rw [htraj r le_rfl, cosetTrampolineFin, cosetRepsBounded_eq_iterate]
    have hfix : cosetStep b TK G' ((cosetStep b TK G')^[r] (cosetInit G.deg)) =
        (cosetStep b TK G')^[r] (cosetInit G.deg) := by
      simp only [cosetStep, hr_nil]
    have heq : (cosetStep b TK G')^[m] (cosetInit G.deg) =
        (cosetStep b TK G')^[r] (cosetInit G.deg) := by
      rw [show m = (m - r) + r by omega, Function.iterate_add_apply,
        Function.iterate_fixed hfix]
    simp only [b, TK, G', generate_deg] at heq ⊢
    exact congrArg CosetSearchState.reps heq.symm

/-- **Direct `iterateWhile` certification of generator-capped coset enumeration:** for any
polynomial-time family of valid subgroup pairs `K a ≤ G a`, `cosetTrampoline` computes the exact
left transversal `cosetReps (generate (G a)) (K a)` via
`Turing.MultiTapeTM.exists_computableInTimeAndSpace_iterateWhile` in time and space polynomial in
the subgroup index `idx a = [G a : K a]` and the input encoding length `(encIn a).length`,
without requiring `idx a` as an input. -/
theorem exists_computableInTimeAndSpace_cosetTrampoline {α : Type} {encIn : α ↪ List Bool}
    {G K : α → PermGroupGen}
    (hG_pt : ComputableInPolyTime G encIn encPermGroupGen)
    (hK_pt : ComputableInPolyTime K encIn encPermGroupGen)
    (hG_valid : ∀ a, (G a).Valid)
    (hK_deg : ∀ a, (K a).deg = (G a).deg)
    (hK_valid : ∀ a, (K a).Valid)
    (hle : ∀ a, (K a).toSubgroupAt (hK_deg a) (hK_valid a) ≤
      (G a).toSubgroupAt rfl (hG_valid a)) :
    let idx := fun a =>
      Nat.card ((G a).toSubgroupAt rfl (hG_valid a)) /
        Nat.card ((K a).toSubgroupAt (hK_deg a) (hK_valid a))
    ∃ c d, ComputableInTimeAndSpace
      (fun a => cosetReps (generate (G a)) (K a))
      encIn (encList encFinPerm)
      (fun a => c * (idx a + 1) ^ d * ((encIn a).length + 1) ^ d)
      (fun a => c * (idx a + 1) ^ d * ((encIn a).length + 1) ^ d) := by
  intro idx
  choose r hr_le hr_ne hr_nil hr_traj hr_fin using fun a =>
    cosetTrampoline_trajectory_spec (G := G a) (K := K a) rfl (hG_valid a)
      (hK_deg a) (hK_valid a) (hle a)
  let l (a : α) : ℕ :=
    (encSilentOption encCosetTrampoline (cosetTrampolineInit (G a) (K a))).length +
      idx a * cosetStepSlack (generate (G a))
  have hinit_pt : ComputableInPolyTime (fun a => cosetTrampolineInit (G a) (K a))
      encIn (encSilentOption encCosetTrampoline) := by fun_prop
  obtain ⟨c₀, d₀, hcomp⟩ := exists_computableInTimeAndSpace_iterateWhile hinit_pt
    (by fun_prop : ComputableInPolyTime cosetTrampolineStep _ _)
    (by fun_prop : ComputableInPolyTime cosetTrampolineFin _ _) (r := r) (l := l)
    (fun a t ht => by obtain ⟨s, hs, -, hlen⟩ := hr_traj a t ht; exact hs ▸ hlen)
    hr_ne hr_nil
  have hgen_pt : ComputableInPolyTime (fun a => generate (G a)) encIn encPermGroupGen := by
    fun_prop
  have hbase_poly : PolyBounded (fun a => (encIn a).length)
      (fun a => (encSilentOption encCosetTrampoline (cosetTrampolineInit (G a) (K a))).length +
        cosetStepSlack (generate (G a)) + (encIn a).length + 1) := by
    dsimp only [cosetStepSlack]; growth_poly
  obtain ⟨c₁, d₁, hc₁⟩ := hbase_poly.exists_le
  let D := (d₁ + 1) * d₀ + 1
  let C := c₀ * c₁ ^ d₀
  have htime (a : α) :
      c₀ * (r a + 1) * (l a + (encIn a).length + 1) ^ d₀ ≤
        C * (idx a + 1) ^ D * ((encIn a).length + 1) ^ D := by
    have hl_le : l a + (encIn a).length + 1 ≤ c₁ * (idx a + 1) * ((encIn a).length + 1) ^ d₁ :=
      ((by dsimp only [l]; nlinarith : l a + (encIn a).length + 1 ≤ (idx a + 1) * _).trans
        (Nat.mul_le_mul_left _ (hc₁ a))).trans_eq (by ring)
    have hN : (l a + (encIn a).length + 1) ^ d₀ ≤
        c₁ ^ d₀ * (idx a + 1) ^ d₀ * ((encIn a).length + 1) ^ (d₁ * d₀) :=
      (Nat.pow_le_pow_left hl_le d₀).trans_eq (by rw [mul_pow, mul_pow, ← pow_mul])
    have hidx : (idx a + 1) * (idx a + 1) ^ d₀ ≤ (idx a + 1) ^ D :=
      (pow_succ' (idx a + 1) d₀).symm ▸
        Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [D]; nlinarith)
    have hlen : ((encIn a).length + 1) ^ (d₁ * d₀) ≤ ((encIn a).length + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [D]; nlinarith)
    exact ((Nat.mul_le_mul (Nat.mul_le_mul_left c₀ (Nat.add_le_add_right (hr_le a) 1)) hN).trans_eq
      (by dsimp only [C]; ring)).trans (Nat.mul_le_mul (Nat.mul_le_mul_left C hidx) hlen)
  rw [show (fun a => cosetTrampolineFin
      (cosetTrampolineStep^[r a] (cosetTrampolineInit (G a) (K a)))) =
      (fun a => cosetReps (generate (G a)) (K a)) from funext fun a => by
    have htop := Subgroup.card_le_of_le (le_top : (G a).toSubgroupAt rfl (hG_valid a) ≤ ⊤)
    rw [Subgroup.card_top, Nat.card_perm, Nat.card_eq_fintype_card (α := Fin _),
      Fintype.card_fin] at htop
    rw [cosetReps_eq_bounded, generate_deg]
    exact hr_fin a _ ((hr_le a).trans ((Nat.div_le_self _ _).trans htop))] at hcomp
  exact ⟨C, D, ComputableInTimeAndSpace.mono hcomp htime fun a =>
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right c₀ (Nat.succ_pos _))).trans (htime a)⟩

end Cslib.Algorithms.GraphIsomorphism.Babai.Sims
