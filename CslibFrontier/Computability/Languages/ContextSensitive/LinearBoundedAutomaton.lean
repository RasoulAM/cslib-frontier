/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Machines.Turing.MultiTape.Space.Basic
public import Mathlib.Computability.Language
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Nondeterministic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Linear-bounded automata

A linear-bounded automaton (LBA) is defined as a bounded specialization of Frontier's native
nondeterministic multi-tape Turing machine `Turing.MultiTapeNTM` with one work tape, finite tape
alphabet and finite control, explicit left and right endmarkers framing every input word, and an
explicit linear bound `spaceCoeff * w.length + spaceConst` on visited work-tape cells
(`Turing.MultiTapeNTM.RunsInSpace`) [Mateescu and Salomaa][MateescuSalomaa1997].

An input `w : List T` is presented on the read-only input tape framed by the distinct endmarkers
`leftEnd` and `rightEnd` (neither in the range of `embed : T ↪ Symbol`) as
`leftEnd :: w.map embed ++ [rightEnd]`. Acceptance follows `Turing.MultiTapeNTM`: some
computation path ends halted (`state = none`) with output `[acceptSymbol]`.

## Main definitions

* `Cslib.LinearBoundedAutomaton`: a finite-alphabet, finite-state 1-work-tape `Turing.MultiTapeNTM`
  with explicit input endmarkers and an explicit linear `RunsInSpace` bound.
* `Cslib.LinearBoundedAutomaton.framedInput`: the endmarked input word
  `leftEnd :: w.map embed ++ [rightEnd]`.
* `Cslib.LinearBoundedAutomaton.Accepts`, `Cslib.LinearBoundedAutomaton.language`: nondeterministic
  acceptance and recognized language.
* `Cslib.LinearBoundedAutomaton.reindex`: pull back an LBA along an input-alphabet embedding.
* `Cslib.Language.IsLinearBounded`: languages recognized by a linear-bounded automaton.

## Main results

* `Cslib.LinearBoundedAutomaton.finiteInput`: the input alphabet of any LBA is finite.
* `Cslib.LinearBoundedAutomaton.mem_reindex_language_iff`: reindexing preserves language membership.
* `Cslib.LinearBoundedAutomaton.accepts_iff_exists_running`: acceptance is witnessed by a running
  step path terminating at a halted configuration with output `[acceptSymbol]`.

## References

* [A. Mateescu and A. Salomaa, *Aspects of Classical Language Theory*,
  Handbook of Formal Languages, Vol. 1, Ch. 4][MateescuSalomaa1997]
-/

public section

namespace Cslib

open _root_.Turing

/-- A linear-bounded automaton over input alphabet `T`: a finite-alphabet, finite-state 1-work-tape
nondeterministic Turing machine (`Turing.MultiTapeNTM 1`) reading the endmarked input
`leftEnd :: w.map embed ++ [rightEnd]` and obeying an explicit linear work-tape space bound
`spaceCoeff * w.length + spaceConst` along every computation prefix. -/
structure LinearBoundedAutomaton (T : Type*) where
  /-- The finite tape alphabet. -/
  Symbol : Type
  /-- Finiteness of the tape alphabet. -/
  finiteSymbol : Finite Symbol
  /-- The finite control state type. -/
  State : Type
  /-- Finiteness of the control state type. -/
  finiteState : Finite State
  /-- Embedding of input terminals into the tape alphabet. -/
  embed : T ↪ Symbol
  /-- Left input endmarker. -/
  leftEnd : Symbol
  /-- Right input endmarker. -/
  rightEnd : Symbol
  /-- The left and right endmarkers are distinct. -/
  leftEnd_ne_rightEnd : leftEnd ≠ rightEnd
  /-- The left endmarker is not an embedded input symbol. -/
  leftEnd_notMem_range : leftEnd ∉ Set.range embed
  /-- The right endmarker is not an embedded input symbol. -/
  rightEnd_notMem_range : rightEnd ∉ Set.range embed
  /-- Output symbol marking acceptance. -/
  acceptSymbol : Symbol
  /-- The underlying 1-work-tape nondeterministic Turing machine. -/
  ntm : MultiTapeNTM 1 Symbol State
  /-- Linear tape-bound slope. -/
  spaceCoeff : ℕ
  /-- Linear tape-bound additive constant. -/
  spaceConst : ℕ
  /-- Every computation prefix on the endmarked input visits at most
  `spaceCoeff * w.length + spaceConst` work-tape cells. -/
  runsInLinearSpace : ∀ w : List T,
    ntm.RunsInSpace (leftEnd :: w.map embed ++ [rightEnd]) (spaceCoeff * w.length + spaceConst)

namespace LinearBoundedAutomaton

variable {T : Type*} (M : LinearBoundedAutomaton T)

/-- The endmarked input word `¢ w $` placed on the read-only input tape. -/
@[expose] def framedInput (w : List T) : List M.Symbol :=
  M.leftEnd :: w.map M.embed ++ [M.rightEnd]

@[simp]
theorem length_framedInput (w : List T) : (M.framedInput w).length = w.length + 2 := by
  simp [framedInput]

/-- `M` accepts `w` when some computation path on `M.framedInput w` ends halted with output
`[M.acceptSymbol]`. -/
@[expose] def Accepts (w : List T) : Prop :=
  ∃ p : M.ntm.ComputationPath (M.framedInput w), p.last.Halted ∧ p.last.output = [M.acceptSymbol]

/-- The language recognized by `M`. -/
@[expose] def language : Language T :=
  {w | M.Accepts w}

@[simp]
theorem mem_language_iff {w : List T} : w ∈ M.language ↔ M.Accepts w := Iff.rfl

/-- Because `embed : T ↪ M.Symbol` injects into a finite tape alphabet, `T` is finite. -/
theorem finiteInput (M : LinearBoundedAutomaton T) : Finite T :=
  haveI : Finite M.Symbol := M.finiteSymbol
  Finite.of_injective M.embed M.embed.injective

/-- Acceptance is equivalent to the existence of a running step series from the initial
configuration to a halted configuration with output `[M.acceptSymbol]`. -/
theorem accepts_iff_exists_running {w : List T} :
    M.Accepts w ↔
      ∃ q : RelSeries (M.ntm.runningStepRel (M.framedInput w)),
        q.head = M.ntm.initCfg (M.framedInput w) ∧ q.last.Halted ∧
          q.last.output = [M.acceptSymbol] := by
  constructor
  · rintro ⟨p, hhalt, hout⟩
    obtain ⟨q, hhead, hlast, -, -⟩ := MultiTapeNTM.RunPath.exists_running p.toRunPath hhalt
    exact ⟨q, hhead.trans p.head_eq, hlast ▸ hhalt, hlast ▸ hout⟩
  · rintro ⟨q, hhead, hhalt, hout⟩
    let p : M.ntm.RunPath (M.framedInput w) :=
      ⟨q.length, q.toFun, fun i => (q.step i).2⟩
    exact ⟨⟨p, hhead⟩, hhalt, hout⟩

/-- Pull back a linear-bounded automaton along an embedding of input alphabets. -/
@[expose] def reindex {T₁ T₂ : Type*} (e : T₁ ↪ T₂) (M : LinearBoundedAutomaton T₂) :
    LinearBoundedAutomaton T₁ where
  Symbol := M.Symbol
  finiteSymbol := M.finiteSymbol
  State := M.State
  finiteState := M.finiteState
  embed := e.trans M.embed
  leftEnd := M.leftEnd
  rightEnd := M.rightEnd
  leftEnd_ne_rightEnd := M.leftEnd_ne_rightEnd
  leftEnd_notMem_range := fun ⟨a, ha⟩ => M.leftEnd_notMem_range ⟨e a, ha⟩
  rightEnd_notMem_range := fun ⟨a, ha⟩ => M.rightEnd_notMem_range ⟨e a, ha⟩
  acceptSymbol := M.acceptSymbol
  ntm := M.ntm
  spaceCoeff := M.spaceCoeff
  spaceConst := M.spaceConst
  runsInLinearSpace := fun w => by
    have h := M.runsInLinearSpace (w.map e)
    simpa [List.map_map] using h

@[simp]
theorem reindex_framedInput {T₁ T₂ : Type*} (e : T₁ ↪ T₂) (M : LinearBoundedAutomaton T₂)
    (w : List T₁) : (M.reindex e).framedInput w = M.framedInput (w.map e) := by
  simp only [framedInput, reindex, List.map_map]
  rfl

/-- Reindexing an LBA along an embedding `e : T₁ ↪ T₂` recognizes the preimage of `M.language`. -/
theorem mem_reindex_language_iff {T₁ T₂ : Type*} (e : T₁ ↪ T₂) (M : LinearBoundedAutomaton T₂)
    {w : List T₁} : w ∈ (M.reindex e).language ↔ w.map e ∈ M.language := by
  simp only [mem_language_iff, Accepts]
  rw [reindex_framedInput]
  rfl

end LinearBoundedAutomaton

namespace Language

/-- The class of languages recognized by a linear-bounded automaton. -/
@[expose] def IsLinearBounded {T : Type*} (L : Language T) : Prop :=
  ∃ M : LinearBoundedAutomaton T, M.language = L

end Language

/-! ### Non-vacuity and input-reading witness -/

open LinearBoundedAutomaton in
/-- An input-reading LBA over `Bool` recognizing `{w | w.head? = some true}` using 1 work-tape
cell. -/
private example :
    Language.IsLinearBounded ({w : List Bool | w.head? = some true} : Language Bool) := by
  let a1 : Action 1 (Fin 4) Bool := ⟨.pos, fun _ => (none, .zero), none, some true⟩
  let a2 : Action 1 (Fin 4) Bool := ⟨.zero, fun _ => (none, .zero), some 0, none⟩
  let M : LinearBoundedAutomaton Bool := {
    Symbol := Fin 4, finiteSymbol := inferInstance, State := Bool, finiteState := inferInstance
    embed := ⟨fun b => if b then 3 else 2, fun a b => by cases a <;> cases b <;> decide⟩
    leftEnd := 0, rightEnd := 1, acceptSymbol := 0, spaceCoeff := 0, spaceConst := 1
    leftEnd_ne_rightEnd := by decide
    leftEnd_notMem_range := by rintro ⟨_ | _, h⟩ <;> exact absurd h (by decide)
    rightEnd_notMem_range := by rintro ⟨_ | _, h⟩ <;> exact absurd h (by decide)
    ntm := ⟨false, fun q inp _ act => (q = false ∧ act = a1) ∨ (q = true ∧ inp = some 3 ∧ act = a2)⟩
    runsInLinearSpace := fun w p => by
      have hpos : ∀ i : Fin (p.length + 1), (p.toRunPath i).workTapePos 0 = 0 :=
        Fin.induction (congrArg (·.workTapePos 0) p.head_eq) fun i ih => by
          have hs : MultiTapeNTM.Step _ _ _ := p.toRunPath.step i
          rcases hst : (p.toRunPath i.castSucc).state with _ | _
          · exact (MultiTapeNTM.step_of_halt hst).mp hs ▸ ih
          · simp only [MultiTapeNTM.Step, hst] at hs
            rcases hs with ⟨_, ⟨-, rfl⟩ | ⟨-, -, rfl⟩, hn⟩ <;> simp [hn, Action.apply, a1, a2, ih]
      exact (MultiTapeNTM.RunPath.space_le_sum_card p.toRunPath (S := fun _ => {0})
        fun _ ⟨i, hi⟩ k => Fin.eq_zero k ▸ hi ▸ Finset.mem_singleton.mpr (hpos i)).trans (by simp)
  }
  refine ⟨M, Set.ext fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨p, hhalt, _⟩
    have hfl := M.length_framedInput w
    refine (Fin.induction (motive := fun i =>
        ((p.toRunPath i).state = some false → (p.toRunPath i).inputPos.val = 1) ∧
        ((p.toRunPath i).state = some true → (p.toRunPath i).inputPos.val = 2) ∧
        ((p.toRunPath i).state = none → w.head? = some true))
      (by simp [show p.toRunPath 0 = _ from p.head_eq, MultiTapeNTM.initCfg, Cfg.init, M])
      (fun i ih => by
        have hs : MultiTapeNTM.Step _ _ _ := p.toRunPath.step i
        rcases hst : (p.toRunPath i.castSucc).state with _ | _
        · exact (MultiTapeNTM.step_of_halt hst).mp hs ▸ ih
        · simp only [MultiTapeNTM.Step, hst] at hs
          obtain ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, hinp, rfl⟩, hn⟩ := hs
          · refine ⟨by simp [hn, Action.apply, a1], fun _ => ?_, by simp [hn, Action.apply, a1]⟩
            rw [hn, Action.apply,
              moveInputPos_pos_of_ne_right _ (ne_of_eq_of_ne (ih.1 hst) (by omega))]
            exact congrArg (· + 1) (ih.1 hst)
          · rw [inputSymbolInner 1 (ih.2.1 hst) (by omega)] at hinp
            rcases w with _ | ⟨_ | _, _⟩
            · simp [framedInput, M] at hinp
            · exact absurd (by simpa [framedInput, M] using hinp) (by decide)
            · exact ⟨by simp [hn, Action.apply, a2], by simp [hn, Action.apply, a2], fun _ => rfl⟩)
      (Fin.last _)).2.2 hhalt
  · intro hhead
    obtain ⟨bs, rfl⟩ : ∃ bs, w = true :: bs := by rcases w with _ | ⟨_ | _, bs⟩ <;> simp_all
    let x := M.framedInput (true :: bs)
    have hlen : x.length = (true :: bs).length + 2 := M.length_framedInput _
    exact ⟨⟨((RelSeries.singleton (M.ntm.stepRel x) (M.ntm.initCfg x)).snoc _
        ⟨a1, Or.inl ⟨rfl, rfl⟩, rfl⟩).snoc _ ⟨a2, Or.inr ⟨rfl, by
          rw [inputSymbolInner 1 (by simp [a1, Action.apply, moveInputPos, MultiTapeNTM.initCfg,
            Cfg.init, SignType.cast, Nat.mod_eq_of_lt (show 1 < x.length + 2 by omega),
            show (2 : ℕ) < x.length + 2 by omega]) (by omega)]
          rfl, rfl⟩, rfl⟩,
        (RelSeries.head_snoc _ _ _).trans (RelSeries.head_snoc _ _ _)⟩,
      by simp [a2, Action.apply, Cfg.Halted],
      by simp [a2, a1, Action.apply, MultiTapeNTM.initCfg, Cfg.init, M]⟩

end Cslib
