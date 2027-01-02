/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Multidigraph.Connectivity
import Mathlib.Tactic.FinCases

/-!
# Shared four-vertex, five-arc two-commodity routing DAG

This module defines the four-vertex (`0 = s_0`, `1 = s_1`, `2 = u`, `3 = t`), five-arc simple
directed acyclic network shared by the atomic selfish routing counterexamples in
[Roughgarden2007Routing], Chapter 18:

* Exercise 18.8(b) (`CslibFrontier.GameTheory.Congestion.CapacityAugmentation`): unweighted atomic
  counterexample to `2r` capacity augmentation (`112 > 100`), with latencies `80, 0, x^4, 0, 17`.
* Exercise 18.9 (`CslibFrontier.GameTheory.Congestion.AtomicSplittable`): two-commodity affine
  atomic splittable player-splitting paradox (`64/25 > 124/49`), with latencies `x, 0, 2x, 0, 2`.

Each commodity `k : Fin 2` has origin `source k` (`s_0 = 0` or `s_1 = 1`) and common sink
`sink = 3`, with two simple `source k`-`sink` directed paths: a direct arc (`s_0 -> t` or
`s_1 -> t`) and a two-arc path through the shared hub `u = 2` (`s_k -> u -> t`).

## Main definitions

* `Cslib.GameTheory.FiveArcNetwork.src`, `Cslib.GameTheory.FiveArcNetwork.tgt`: endpoints of the
  five directed arcs (`0 : s_0 -> t`, `1 : s_0 -> u`, `2 : u -> t`, `3 : s_1 -> u`, `4 : s_1 -> t`).
* `Cslib.GameTheory.FiveArcNetwork.source`, `Cslib.GameTheory.FiveArcNetwork.sink`: commodity
  origins (`0 ↦ 0`, `1 ↦ 1`) and common sink (`3`).
* `Cslib.GameTheory.FiveArcNetwork.pathArcs`: ordered arc list of each commodity's two simple
  directed paths (`(0, false) ↦ [0]`, `(0, true) ↦ [1, 2]`, `(1, false) ↦ [3, 2]`,
  `(1, true) ↦ [4]`).
* `Cslib.GameTheory.FiveArcNetwork.dipathEquiv`: explicit equivalence between `Bool` and the
  subtype of all simple `source k`-`sink` directed paths (`Multidigraph.IsDipath`).

## Main results

* `Cslib.GameTheory.FiveArcNetwork.arc_injective`: no parallel arcs (simple directed graph).
* `Cslib.GameTheory.FiveArcNetwork.src_lt_tgt`: strict topological order (acyclic).
* `Cslib.GameTheory.FiveArcNetwork.isDipath_pathArcs`: every `pathArcs k b` is a legal simple
  `source k`-`sink` directed path.
* `Cslib.GameTheory.FiveArcNetwork.isDipath_iff`: exact `Multidigraph.IsDipath` enumeration by
  `pathArcs k`.

## References

* [Roughgarden2007Routing]
-/

public section

namespace Cslib.GameTheory.FiveArcNetwork

/-- Source vertex of each arc in the four-vertex (`0 = s_0`, `1 = s_1`, `2 = u`, `3 = t`),
five-arc simple directed acyclic network: `0 : s_0 -> t`, `1 : s_0 -> u`, `2 : u -> t`,
`3 : s_1 -> u`, `4 : s_1 -> t`. -/
@[expose] def src : Fin 5 → Fin 4
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 1
  | 4 => 1

/-- Target vertex of each arc in the four-vertex, five-arc simple directed acyclic network:
arcs `0, 2, 4` enter sink `3 = t` while feeder arcs `1, 3` enter hub `2 = u`. -/
@[expose] def tgt : Fin 5 → Fin 4
  | 0 => 3
  | 1 => 2
  | 2 => 3
  | 3 => 2
  | 4 => 3

/-- Origin vertex `s_k` of commodity `k : Fin 2` (`0 ↦ s_0 = 0`, `1 ↦ s_1 = 1`). -/
@[expose] def source : Fin 2 → Fin 4
  | 0 => 0
  | 1 => 1

/-- Common sink vertex `t = 3`. -/
@[expose] def sink : Fin 4 := 3

/-- Ordered arc list of commodity `k`'s two simple `source k`-`sink` directed paths:
commodity `0` has `false ↦ [0]` (`s_0 -> t`) and `true ↦ [1, 2]` (`s_0 -> u -> t`), while
commodity `1` has `false ↦ [3, 2]` (`s_1 -> u -> t`) and `true ↦ [4]` (`s_1 -> t`). -/
@[expose] def pathArcs (k : Fin 2) (b : Bool) : List (Fin 5) :=
  if k = 0 then if b then [1, 2] else [0] else if b then [4] else [3, 2]

/-- The five-arc network is simple (no two arcs share the same ordered endpoint pair). -/
theorem arc_injective : Function.Injective fun e => (src e, tgt e) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [src, tgt] at hab ⊢

/-- Every arc strictly increases vertex index, so the five-arc network is acyclic. -/
theorem src_lt_tgt (e : Fin 5) : src e < tgt e := by
  fin_cases e <;> decide

/-- Every choice `(k, b)` produces a legal simple `source k`-`sink` directed path. -/
theorem isDipath_pathArcs (k : Fin 2) (b : Bool) :
    Multidigraph.IsDipath src tgt (source k) sink (pathArcs k b) := by
  fin_cases k <;> cases b <;> decide

/-- Exact simple directed path characterization in the five-arc network: a list `q : List (Fin 5)`
is a simple `source k`-`sink` directed path (`Multidigraph.IsDipath`) if and only if it equals
`pathArcs k b` for a unique `b : Bool`. -/
theorem isDipath_iff (k : Fin 2) (q : List (Fin 5)) :
    Multidigraph.IsDipath src tgt (source k) sink q ↔
      ∃! b : Bool, pathArcs k b = q := by
  constructor
  · rintro ⟨hchain, _, hhd, hnil, hlast⟩
    rcases q with _ | ⟨a, rest⟩
    · have h := hnil rfl
      fin_cases k <;> simp [source, sink] at h
    · have ha : src a = source k := hhd a rfl
      rcases rest with _ | ⟨b, rest'⟩
      · have hta : tgt a = sink := hlast a rfl
        fin_cases k <;> fin_cases a <;> simp [src, tgt, source, sink] at ha hta
        · exact ⟨false, rfl, fun c hc => by cases c <;> simp [pathArcs] at hc ⊢⟩
        · exact ⟨true, rfl, fun c hc => by cases c <;> simp [pathArcs] at hc ⊢⟩
      · have hab : tgt a = src b := (List.isChain_cons_cons.1 hchain).1
        rcases rest' with _ | ⟨c, _⟩
        · have htb : tgt b = sink := hlast b rfl
          fin_cases k <;> fin_cases a <;> fin_cases b <;>
            simp [src, tgt, source, sink] at ha hab htb
          · exact ⟨true, rfl, fun d hd => by cases d <;> simp [pathArcs] at hd ⊢⟩
          · exact ⟨false, rfl, fun d hd => by cases d <;> simp [pathArcs] at hd ⊢⟩
        · have hbc : tgt b = src c :=
            (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 hchain).2).1
          fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [src, tgt] at hab hbc
  · rintro ⟨b, rfl, _⟩
    exact isDipath_pathArcs k b

/-- Explicit equivalence between `Bool` and all simple `source k`-`sink` directed paths in the
five-arc network, sending `b` to `⟨pathArcs k b, isDipath_pathArcs k b⟩`. -/
@[expose] def dipathEquiv (k : Fin 2) :
    Bool ≃ {q : List (Fin 5) // Multidigraph.IsDipath src tgt (source k) sink q} where
  toFun b := ⟨pathArcs k b, isDipath_pathArcs k b⟩
  invFun q :=
    match k, q.val with
    | 0, [0] => false
    | 0, _ => true
    | 1, [3, 2] => false
    | 1, _ => true
  left_inv b := by fin_cases k <;> cases b <;> rfl
  right_inv q := by
    obtain ⟨b, hb, _⟩ := (isDipath_iff k q.val).1 q.property
    apply Subtype.ext
    rcases q with ⟨q, _⟩
    dsimp only at hb ⊢
    subst hb
    fin_cases k <;> cases b <;> rfl

end Cslib.GameTheory.FiveArcNetwork
