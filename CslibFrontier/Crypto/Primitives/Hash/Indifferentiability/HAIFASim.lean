/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.HAIFABasic

import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Tactic.SuppCases

/-!
# HAIFA Indifferentiability: Two-Phase Coupling and Exact Birthday Bad-Event Bounds

This module defines the two-phase coupled execution (`haifaCoupledRun`) for HAIFA
indifferentiability, proves that its first marginal equals the ideal game
`(indiffLazyUniformRO, simHAIFA)` (`haifaCoupledRun_map_fst`), and proves exact birthday-style
collision bad-event bounds both globally (`haifaCoupledRun_bad_le`) and per salt
(`haifaCoupledRun_bad_salt_le`).

Structural invariants on good executions live in
`CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.HAIFAInv`. Both modules are imported
privately by `CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.HAIFA`.

## Scope

* **Information-theoretic / query-bounded model:** Coupling and bad-event bounds apply to
  arbitrary probabilistic distinguishers with no computational runtime assumptions.
* **Exact salt-and-counter bad event:** A fresh on-path `block i` query under salt `s` triggers
  the bad event only when its sampled output `y` matches the output of a prior `(s, block i)`
  entry or the chaining value of a prior `(s, i + 1)` entry. Because those two subsets of
  `table` are disjoint, the collision probability is at most `saltTableLen s table / |H|`,
  yielding `Q.choose 2 / |H|` globally and `(qSalt s).choose 2 / |H|` per salt.

## Main definitions

* `Cslib.Crypto.haifaWalkBlocks`, `Cslib.Crypto.haifaWalk`, `Cslib.Crypto.haifaTouched`,
  `Cslib.Crypto.haifaTouchedBool`: partial table walks and salt/counter collision predicate.
* `Cslib.Crypto.HAIFACoupledState`, `Cslib.Crypto.haifaPhase1Handler`,
  `Cslib.Crypto.haifaPhase2Steps`, `Cslib.Crypto.haifaPhase2All`, `Cslib.Crypto.haifaCoupledFrom`,
  `Cslib.Crypto.haifaCoupledRun`: two-phase coupled execution.

## Main results

* `Cslib.Crypto.haifaWalkBlocks_concat`: walk composition.
* `Cslib.Crypto.haifaTouchedBool_eq_true_iff`: boolean test matches `haifaTouched`.
* `Cslib.Crypto.haifaPhase1_P_support_cases`: support classification for Phase 1 `P`-queries.
* `Cslib.Crypto.haifaCoupledRun_map_fst`: coupled marginal matches `indiffIdealGame`.
* `Cslib.Crypto.haifaCoupledRun_bad_le`: global `Q.choose 2 / |H|` bad-event upper bound.
* `Cslib.Crypto.haifaCoupledRun_bad_salt_le`: per-salt `(qSalt s).choose 2 / |H|` bad-event bound.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability
open scoped ENNReal

/-! ### Partial table walks, salt/counter collision predicate, and coupled state -/

/-- Follow consecutive non-final block transitions under salt `s` from chaining value `h` and
block index `i` along recorded table `T`. -/
@[expose] def haifaWalkBlocks {H B S : Type} [DecidableEq H] [DecidableEq B] [DecidableEq S]
    {K : ℕ} (T : List (HAIFAQuery H B S K × H)) (s : S) :
    H → ℕ → List B → Option H
  | h, _, [] => some h
  | h, i, b :: bs =>
    if hi : i < K then
      (T.lookup ⟨h, b, s, .block ⟨i, hi⟩⟩).bind fun h' => haifaWalkBlocks T s h' (i + 1) bs
    else none

private theorem haifaWalkBlocks_append {H B S : Type} [DecidableEq H] [DecidableEq B]
    [DecidableEq S] {K : ℕ} (T : List (HAIFAQuery H B S K × H)) (s : S)
    (h : H) (i : ℕ) (a b : List B) :
    haifaWalkBlocks T s h i (a ++ b) =
      (haifaWalkBlocks T s h i a).bind fun h' => haifaWalkBlocks T s h' (i + a.length) b := by
  induction a generalizing h i with
  | nil => simp [haifaWalkBlocks]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, haifaWalkBlocks]
    split_ifs with hi
    · cases T.lookup ⟨h, x, s, .block ⟨i, hi⟩⟩ with
      | none => rfl
      | some h' => simpa [Nat.add_right_comm, Nat.add_assoc] using ih h' (i + 1)
    · rfl

theorem haifaWalkBlocks_concat {H B S : Type} [DecidableEq H] [DecidableEq B]
    [DecidableEq S] {K : ℕ} (T : List (HAIFAQuery H B S K × H)) (s : S)
    (h : H) (a : List B) (b : B) :
    haifaWalkBlocks T s h 0 (a ++ [b]) =
      if ha : a.length < K then
        (haifaWalkBlocks T s h 0 a).bind fun h' => T.lookup ⟨h', b, s, .block ⟨a.length, ha⟩⟩
      else none := by
  rw [haifaWalkBlocks_append]
  simp only [Nat.zero_add]
  split_ifs with ha
  · cases haifaWalkBlocks T s h 0 a <;> simp [haifaWalkBlocks, ha]
  · cases haifaWalkBlocks T s h 0 a <;> simp [haifaWalkBlocks, ha]

/-- Full HAIFA walk for `(s, m)` along recorded table `T`, including the finalization step. -/
@[expose] def haifaWalk {H B S : Type} [DecidableEq H] [DecidableEq B] [DecidableEq S]
    {K : ℕ} (T : List (HAIFAQuery H B S K × H)) (finalBlock : B) (s : S) (iv : H)
    (m : HAIFAMsg B K) : Option H :=
  (haifaWalkBlocks T s iv 0 m.val).bind fun h' =>
    T.lookup ⟨h', finalBlock, s, .final ⟨m.val.length, Nat.lt_succ_of_le m.property⟩⟩

/-- Salt- and counter-localized collision predicate for a fresh on-path `block i` output `y`:
`y` collides with either the output of a prior `(s, block i)` entry or the chaining value of a
prior `(s, ctr)` entry at counter value `i.val + 1`. -/
@[expose] def haifaTouched {H B S : Type} {K : ℕ}
    (T : List (HAIFAQuery H B S K × H)) (s : S) (i : Fin K) (y : H) : Prop :=
  ∃ e ∈ T, e.1.salt = s ∧
    ((e.1.ctr = .block i ∧ e.2 = y) ∨ (e.1.ctr.val = i.val + 1 ∧ e.1.cv = y))

/-- Decidable boolean test for `haifaTouched`. -/
@[expose] def haifaTouchedBool {H B S : Type} [DecidableEq H] [DecidableEq S] {K : ℕ}
    (T : List (HAIFAQuery H B S K × H)) (s : S) (i : Fin K) (y : H) : Bool :=
  T.any fun e =>
    decide (e.1.salt = s ∧
      ((e.1.ctr = .block i ∧ e.2 = y) ∨ (e.1.ctr.val = i.val + 1 ∧ e.1.cv = y)))

theorem haifaTouchedBool_eq_true_iff {H B S : Type} [DecidableEq H] [DecidableEq S] {K : ℕ}
    (T : List (HAIFAQuery H B S K × H)) (s : S) (i : Fin K) (y : H) :
    haifaTouchedBool T s i y = true ↔ haifaTouched T s i y := by
  simp [haifaTouchedBool, haifaTouched]

/-- Two-phase coupled state for HAIFA indifferentiability. -/
structure HAIFACoupledState (H B S : Type) (K : ℕ) where
  /-- Lazy cache for the ideal random oracle `F`. -/
  cacheF : List ((S × HAIFAMsg B K) × H)
  /-- Hash queries submitted by `D`, completed during Phase 2. -/
  hQueries : List (S × HAIFAMsg B K)
  /-- Recorded compression input-output pairs. -/
  table : List (HAIFAQuery H B S K × H)
  /-- Partial tree map assigning block prefixes to reachable `(salt, cv, count)` nodes. -/
  tree : S × H × Fin (K + 1) → Option (List B)
  /-- Global collision bad-event flag. -/
  bad : Bool
  /-- Per-salt collision bad-event flags. -/
  badSalt : S → Bool

/-- Initial coupled state mapping `(s, iv, 0)` to `[]` for every salt `s`. -/
@[expose] def haifaCoupledInit {H B S : Type} [DecidableEq H] {K : ℕ} (iv : H) :
    HAIFACoupledState H B S K :=
  ⟨[], [], [], fun (_, h, j) => if h = iv ∧ j.val = 0 then some [] else none,
    false, fun _ => false⟩

/-- Update `tree` after a fresh on-path `block i` call `p` returning `y`. -/
@[expose] def haifaUpdateTree {H B S : Type} [DecidableEq H] [DecidableEq S] {K : ℕ}
    (tree : S × H × Fin (K + 1) → Option (List B))
    (p : HAIFAQuery H B S K) (i : Fin K) (pref : List B) (y : H) :
    S × H × Fin (K + 1) → Option (List B) :=
  let nxt : S × H × Fin (K + 1) := (p.salt, y, ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
  match tree nxt with
  | some _ => tree
  | none => Function.update tree nxt (some (pref ++ [p.block]))

/-- Coupled state update after an uncached `H(sm)` query returning `z`. -/
@[expose] def haifaStepHMiss {H B S : Type} {K : ℕ}
    (st : HAIFACoupledState H B S K) (sm : S × HAIFAMsg B K) (z : H) :
    HAIFACoupledState H B S K :=
  { st with cacheF := (sm, z) :: st.cacheF, hQueries := sm :: st.hQueries }

/-- Coupled state update on a fresh leaf `final` call decoding to uncached `sm`. -/
@[expose] def haifaStepLeafMiss {H B S : Type} {K : ℕ}
    (st : HAIFACoupledState H B S K) (p : HAIFAQuery H B S K)
    (sm : S × HAIFAMsg B K) (y : H) : HAIFACoupledState H B S K :=
  { st with cacheF := (sm, y) :: st.cacheF, table := (p, y) :: st.table }

/-- Coupled state update on a fresh on-path `block i` call `p` returning `y`. -/
@[expose] def haifaStepBlockOnPath {H B S : Type} [DecidableEq H] [DecidableEq S] {K : ℕ}
    (st : HAIFACoupledState H B S K) (p : HAIFAQuery H B S K)
    (i : Fin K) (pref : List B) (y : H) : HAIFACoupledState H B S K :=
  let hit := haifaTouchedBool st.table p.salt i y
  { st with
    table := (p, y) :: st.table
    tree := haifaUpdateTree st.tree p i pref y
    bad := st.bad || hit
    badSalt := Function.update st.badSalt p.salt (st.badSalt p.salt || hit) }

/-- Coupled state update on a fresh off-path query `p` returning `y` (never sets `bad`). -/
@[expose] def haifaStepOffPath {H B S : Type} {K : ℕ}
    (st : HAIFACoupledState H B S K) (p : HAIFAQuery H B S K) (y : H) :
    HAIFACoupledState H B S K :=
  { st with table := (p, y) :: st.table }

/-! ### Coupled execution and ideal marginal -/

/-- Phase 1 coupled handler for HAIFA indifferentiability. -/
@[expose] noncomputable def haifaPhase1Handler {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    (finalBlock : B) :
    (q : ℕ ⊕ ((S × HAIFAMsg B K) ⊕ HAIFAQuery H B S K)) →
      StateT (HAIFACoupledState H B S K) PMF
        (probOracleSpec (IndiffSpec (S × HAIFAMsg B K) H (HAIFAQuery H B S K) H) q)
  | .inl n => StateT.lift (ProbComp.unifOracle n)
  | .inr (.inl sm) => fun st =>
      match st.cacheF.lookup sm with
      | some z => PMF.pure (z, { st with hQueries := sm :: st.hQueries })
      | none => (PMF.uniformOfFintype H).map fun z => (z, haifaStepHMiss st sm z)
  | .inr (.inr p) => fun st =>
      match st.table.lookup p with
      | some y => PMF.pure (y, st)
      | none =>
        match p.ctr with
        | .block i =>
          match st.tree (p.salt, p.cv, ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
          | some pref =>
            (PMF.uniformOfFintype H).map fun y => (y, haifaStepBlockOnPath st p i pref y)
          | none => (PMF.uniformOfFintype H).map fun y => (y, haifaStepOffPath st p y)
        | .final len =>
          if p.block = finalBlock then
            match st.tree (p.salt, p.cv, len) with
            | some pref =>
              if hlen : pref.length ≤ K then
                match st.cacheF.lookup (p.salt, ⟨pref, hlen⟩) with
                | some y => PMF.pure (y, { st with table := (p, y) :: st.table })
                | none =>
                  (PMF.uniformOfFintype H).map fun y =>
                    (y, haifaStepLeafMiss st p (p.salt, ⟨pref, hlen⟩) y)
              else (PMF.uniformOfFintype H).map fun y => (y, haifaStepOffPath st p y)
            | none => (PMF.uniformOfFintype H).map fun y => (y, haifaStepOffPath st p y)
          else (PMF.uniformOfFintype H).map fun y => (y, haifaStepOffPath st p y)

/-- Phase 2 completion of a HAIFA step list starting from chaining value `h` under salt `s`. -/
@[expose] noncomputable def haifaPhase2Steps {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    (finalBlock : B) (s : S) :
    H → List (B × HAIFACtr K) → StateT (HAIFACoupledState H B S K) PMF H
  | h, [] => pure h
  | h, (b, c) :: rest => do
    let h' ← haifaPhase1Handler finalBlock (.inr (.inr ⟨h, b, s, c⟩))
    haifaPhase2Steps finalBlock s h' rest

/-- Phase 2 completion of all recorded `H`-queries. -/
@[expose] noncomputable def haifaPhase2All {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    (iv : H) (finalBlock : B) :
    List (S × HAIFAMsg B K) → StateT (HAIFACoupledState H B S K) PMF Unit
  | [] => pure ()
  | (s, m) :: rest => do
    let _ ← haifaPhase2Steps finalBlock s iv (haifaEncode finalBlock m)
    haifaPhase2All iv finalBlock rest

/-- Two-phase coupled execution starting from state `st`. -/
@[expose] noncomputable def haifaCoupledFrom {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    (iv : H) (finalBlock : B)
    (D : IndiffDistinguisher (S × HAIFAMsg B K) H (HAIFAQuery H B S K) H)
    (st : HAIFACoupledState H B S K) : PMF (Bool × HAIFACoupledState H B S K) :=
  ((interpret (haifaPhase1Handler finalBlock) D).run st).bind fun (out, st₁) =>
    ((haifaPhase2All iv finalBlock st₁.hQueries).run st₁).map fun (_, st₂) => (out, st₂)

/-- Full two-phase coupled execution starting from `haifaCoupledInit iv`. -/
@[expose] noncomputable def haifaCoupledRun {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    (iv : H) (finalBlock : B)
    (D : IndiffDistinguisher (S × HAIFAMsg B K) H (HAIFAQuery H B S K) H) :
    PMF (Bool × HAIFACoupledState H B S K) :=
  haifaCoupledFrom iv finalBlock D (haifaCoupledInit iv)

/-! ### Phase 1 branch classification and ideal marginal -/

/-- Support classification for one Phase 1 compression query `p`. -/
theorem haifaPhase1_P_support_cases {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    {finalBlock : B} {p : HAIFAQuery H B S K}
    {st st' : HAIFACoupledState H B S K} {a : H}
    (hmem : (a, st') ∈ (haifaPhase1Handler finalBlock (.inr (.inr p)) st).support) :
    (st.table.lookup p = some a ∧ st' = st) ∨
    (st.table.lookup p = none ∧ ∃ i pref, p.ctr = .block i ∧
      st.tree (p.salt, p.cv, ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = some pref ∧
      st' = haifaStepBlockOnPath st p i pref a) ∨
    (st.table.lookup p = none ∧ ∃ (len : Fin (K + 1)) (pref : List B) (hlen : pref.length ≤ K),
      p.ctr = .final len ∧ p.block = finalBlock ∧ st.tree (p.salt, p.cv, len) = some pref ∧
      ((st.cacheF.lookup (p.salt, ⟨pref, hlen⟩) = some a ∧
          st' = { st with table := (p, a) :: st.table }) ∨
        (st.cacheF.lookup (p.salt, ⟨pref, hlen⟩) = none ∧
          st' = haifaStepLeafMiss st p (p.salt, ⟨pref, hlen⟩) a))) ∨
    (st.table.lookup p = none ∧ st' = haifaStepOffPath st p a ∧
      ((∃ i, p.ctr = .block i ∧
          st.tree (p.salt, p.cv, ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = none) ∨
        (∃ len, p.ctr = .final len ∧
          (p.block ≠ finalBlock ∨ st.tree (p.salt, p.cv, len) = none ∨
            ∃ pref, st.tree (p.salt, p.cv, len) = some pref ∧ ¬pref.length ≤ K)))) := by
  unfold haifaPhase1Handler at hmem
  cases hlu : st.table.lookup p with
  | some y =>
    simp only [hlu] at hmem
    supp_cases hmem
    exact Or.inl ⟨rfl, rfl⟩
  | none =>
    simp only [hlu] at hmem
    cases hctr : p.ctr with
    | block i =>
      simp only [hctr] at hmem
      cases htr : st.tree (p.salt, p.cv, ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
      | some pref =>
        simp only [htr] at hmem
        supp_cases hmem
        exact Or.inr (Or.inl ⟨rfl, i, pref, rfl, htr, rfl⟩)
      | none =>
        simp only [htr] at hmem
        supp_cases hmem
        exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inl ⟨i, rfl, htr⟩⟩))
    | final len =>
      simp only [hctr] at hmem
      by_cases hfb : p.block = finalBlock
      · simp only [hfb, ↓reduceIte] at hmem
        cases htr : st.tree (p.salt, p.cv, len) with
        | none =>
          simp only [htr] at hmem
          supp_cases hmem
          exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inr ⟨len, rfl, Or.inr (Or.inl htr)⟩⟩))
        | some pref =>
          simp only [htr] at hmem
          by_cases hlen : pref.length ≤ K
          · simp only [hlen, ↓reduceDIte] at hmem
            cases hcf : st.cacheF.lookup (p.salt, ⟨pref, hlen⟩) with
            | some y =>
              simp only [hcf] at hmem
              supp_cases hmem
              exact Or.inr (Or.inr (Or.inl ⟨rfl, len, pref, hlen, rfl, hfb, htr,
                Or.inl ⟨hcf, rfl⟩⟩))
            | none =>
              simp only [hcf] at hmem
              supp_cases hmem
              exact Or.inr (Or.inr (Or.inl ⟨rfl, len, pref, hlen, rfl, hfb, htr,
                Or.inr ⟨hcf, rfl⟩⟩))
          · simp only [hlen, ↓reduceDIte] at hmem
            supp_cases hmem
            exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl,
              Or.inr ⟨len, rfl, Or.inr (Or.inr ⟨pref, htr, hlen⟩)⟩⟩))
      · simp only [hfb, ↓reduceIte] at hmem
        supp_cases hmem
        exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inr ⟨len, rfl, Or.inl hfb⟩⟩))

private theorem haifaPhase1_map_ro {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq B] [DecidableEq S]
    (st : HAIFACoupledState H B S K) (sm : S × HAIFAMsg B K)
    (mkT : H → List (HAIFAQuery H B S K × H))
    (updHit updMiss : H → HAIFACoupledState H B S K)
    (hHit : ∀ y, (updHit y).cacheF = st.cacheF ∧ (updHit y).table = mkT y ∧
      (updHit y).tree = st.tree)
    (hMiss : ∀ y, (updMiss y).cacheF = (sm, y) :: st.cacheF ∧ (updMiss y).table = mkT y ∧
      (updMiss y).tree = st.tree) :
    ((match st.cacheF.lookup sm with
      | some y => PMF.pure (y, updHit y)
      | none => (PMF.uniformOfFintype H).map fun y => (y, updMiss y)).map
      fun x : H × HAIFACoupledState H B S K =>
        (x.1, (RandomOracle.ofList x.2.cacheF, HAIFASimState.mk x.2.table x.2.tree))) =
    (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) sm
      (RandomOracle.ofList st.cacheF)).map fun (r, f') =>
        (r, (f', HAIFASimState.mk (mkT r) st.tree)) := by
  cases hc : st.cacheF.lookup sm with
  | some z =>
    rw [RandomOracle.answer_of_some _ _ sm z hc]
    obtain ⟨h1, h2, h3⟩ := hHit z
    simp only [pmf_norm, h1, h2, h3]
  | none =>
    rw [RandomOracle.answer_of_none _ _ sm hc]
    simp only [pmf_norm]
    congr 1 with z : 1
    obtain ⟨h1, h2, h3⟩ := hMiss z
    rw [h1, h2, h3, RandomOracle.ofList_cons]

/-- The first marginal of `haifaCoupledRun` equals the ideal indifferentiability game. -/
theorem haifaCoupledRun_map_fst {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    (iv : H) (finalBlock : B)
    (D : IndiffDistinguisher (S × HAIFAMsg B K) H (HAIFAQuery H B S K) H) :
    (haifaCoupledRun iv finalBlock D).map Prod.fst =
      indiffIdealGame (indiffLazyUniformRO (S × HAIFAMsg B K) H) (simHAIFA iv finalBlock) D := by
  unfold haifaCoupledRun haifaCoupledFrom indiffIdealGame
  rw [indiffCoupledFrom_map_fst _ fun st₁ => (haifaPhase2All iv finalBlock st₁.hQueries).run st₁]
  simp only [indiffLazyUniformRO, pmf_norm]
  let phi (st : HAIFACoupledState H B S K) :=
    (RandomOracle.ofList st.cacheF, HAIFASimState.mk st.table st.tree)
  refine (PMF.map_comp (fun x : Bool × HAIFACoupledState H B S K => (x.1, phi x.2)) _
    Prod.fst).symm.trans (congrArg (PMF.map Prod.fst)
      (run_interpret_map_state _ _ phi (fun q st => ?_) D (haifaCoupledInit iv)))
  rcases q with n | (sm | p)
  · simp only [haifaPhase1Handler, indiffIdealHandler, sumHandler, StateT.lift, PMF.map, pmf_norm]
    rfl
  · unfold haifaPhase1Handler indiffIdealHandler
    dsimp only [sumHandler, indiffLazyUniformRO]
    exact haifaPhase1_map_ro st sm (fun _ => st.table)
      (fun _ => { st with hQueries := sm :: st.hQueries }) (haifaStepHMiss st sm)
      (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ => ⟨rfl, rfl, rfl⟩)
  · change
        (haifaPhase1Handler finalBlock (.inr (.inr p)) st).map
          (fun x => (x.1, (RandomOracle.ofList x.2.cacheF,
            HAIFASimState.mk x.2.table x.2.tree))) =
        ((interpret (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
          (RandomOracle.answer (fun _ => PMF.uniformOfFintype H)))
          ((simHAIFA iv finalBlock).sim p ⟨st.table, st.tree⟩)).run
            (RandomOracle.ofList st.cacheF)).map fun ((r, s'), f') => (r, (f', s'))
    unfold haifaPhase1Handler simHAIFA; dsimp only
    cases hlu : st.table.lookup p with
    | some y => simp [PMF.pure_map]
    | none =>
      cases hctr : p.ctr with
      | block i =>
        cases htr : st.tree (p.salt, p.cv, ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) <;>
          simp only [htr, haifaStepBlockOnPath, haifaStepOffPath, haifaUpdateTree,
            interp_norm, ProbComp.eval_uniform, pmf_norm] <;> rfl
      | final len =>
        by_cases hfb : p.block = finalBlock
        · simp only [hfb, ↓reduceIte]
          cases htr : st.tree (p.salt, p.cv, len) with
          | none =>
            simp only [haifaStepOffPath, interp_norm, ProbComp.eval_uniform, pmf_norm]
            rfl
          | some pref =>
            by_cases hlen : pref.length ≤ K
            · simp only [hlen, ↓reduceDIte, interp_norm, pmf_norm]
              simpa only [StateT.run, PMF.map, pmf_norm] using
                haifaPhase1_map_ro st (p.salt, ⟨pref, hlen⟩) (fun y => (p, y) :: st.table)
                  (fun y => { st with table := (p, y) :: st.table })
                  (haifaStepLeafMiss st p (p.salt, ⟨pref, hlen⟩))
                  (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ => ⟨rfl, rfl, rfl⟩)
            · simp only [hlen, ↓reduceDIte, haifaStepOffPath, interp_norm,
                ProbComp.eval_uniform, pmf_norm]
              rfl
        · simp only [hfb, ↓reduceIte, haifaStepOffPath, interp_norm,
            ProbComp.eval_uniform, pmf_norm]
          rfl

/-! ### Salt-bucket accounting and exact birthday bad-event bounds -/

/-- Number of recorded compression entries belonging to salt bucket `inBucket`. -/
private def haifaBucketLen {H B S : Type} {K : ℕ}
    (inBucket : S → Bool) (T : List (HAIFAQuery H B S K × H)) : ℕ :=
  (T.filter fun e => inBucket e.1.salt).length

/-- Hash-query compression cost restricted to salt bucket `inBucket`. -/
private def haifaBucketHCost {B S : Type} {K : ℕ}
    (inBucket : S → Bool) (sm : S × HAIFAMsg B K) : ℕ :=
  if inBucket sm.1 then sm.2.val.length + 1 else 0

/-- Distinguisher compression-call cost restricted to salt bucket `inBucket`. -/
private def haifaBucketCost {H B S : Type} {K : ℕ}
    (inBucket : S → Bool) : (S × HAIFAMsg B K) ⊕ HAIFAQuery H B S K → ℕ
  | .inl sm => haifaBucketHCost inBucket sm
  | .inr p => if inBucket p.salt then 1 else 0

private theorem haifaFilterMap_hitVal_le {H B S : Type} {K : ℕ}
    [DecidableEq S] (inBucket : S → Bool)
    (T : List (HAIFAQuery H B S K × H)) (s : S) (hs : inBucket s = true) (i : Fin K) :
    let hitVal : HAIFAQuery H B S K × H → Option H := fun e =>
      if e.1.salt = s ∧ e.1.ctr = .block i then some e.2
      else if e.1.salt = s ∧ e.1.ctr.val = i.val + 1 then some e.1.cv
      else none
    (T.filterMap hitVal).length ≤ haifaBucketLen inBucket T := by
  intro hitVal
  unfold haifaBucketLen
  induction T with
  | nil => simp
  | cons e rest ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    cases hhv : hitVal e with
    | none => cases inBucket e.1.salt <;> [exact ih; exact ih.trans (Nat.le_succ _)]
    | some v =>
      have hsalt : e.1.salt = s := by
        dsimp only [hitVal] at hhv
        split_ifs at hhv with h1 h2 <;> exact (by assumption : _ ∧ _).1
      simp [hsalt, hs, ih]

private theorem haifaTouched_bad_le {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq S]
    (inBucket : S → Bool) (T : List (HAIFAQuery H B S K × H))
    (s : S) (hs : inBucket s = true) (i : Fin K) :
    ((PMF.uniformOfFintype H).map fun y => (y, haifaTouchedBool T s i y)).toOuterMeasure
        {x | x.2 = true} ≤
      (haifaBucketLen inBucket T : ℝ≥0∞) * (Fintype.card H : ℝ≥0∞)⁻¹ := by
  classical
  rw [PMF.toOuterMeasure_map_apply, Probability.PMF.toOuterMeasure_uniformOfFintype]
  gcongr
  refine (Finset.card_le_card (t := (T.filterMap fun e =>
    if e.1.salt = s ∧ e.1.ctr = .block i then some e.2
    else if e.1.salt = s ∧ e.1.ctr.val = i.val + 1 then some e.1.cv else none).toFinset)
    fun y hy => ?_).trans
      ((List.toFinset_card_le _).trans (haifaFilterMap_hitVal_le inBucket T s hs i))
  obtain ⟨e, he, hsalt, ⟨hctr, rfl⟩ | ⟨hval, rfl⟩⟩ :=
    (haifaTouchedBool_eq_true_iff T s i y).mp (Finset.mem_filter.mp hy).2
  · exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨e, he, by simp [hsalt, hctr]⟩)
  · have hne : e.1.ctr ≠ .block i := fun h => by have : e.1.ctr.val = i.val := h ▸ rfl; omega
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨e, he, by simp [hsalt, hne, hval]⟩)

private theorem haifaMap_bad_eq_zero {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] (badFn : HAIFACoupledState H B S K → Bool)
    {F : H → HAIFACoupledState H B S K} (hF : ∀ y, badFn (F y) = false) :
    ((PMF.uniformOfFintype H).map fun y => (y, F y)).toOuterMeasure {x | badFn x.2 = true} = 0 := by
  rw [PMF.toOuterMeasure_map_apply]
  have hpre : (fun y : H => (y, F y)) ⁻¹' {x | badFn x.2 = true} = ∅ := by ext y; simp [hF y]
  rw [hpre]; simp

private theorem haifaPhase1_P_bad_bucket {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    (finalBlock : B) (inBucket : S → Bool) (badFn : HAIFACoupledState H B S K → Bool)
    (hbad_blk : ∀ st p i pref y, badFn st = false →
      (badFn (haifaStepBlockOnPath st p i pref y) = true →
        inBucket p.salt = true ∧ haifaTouchedBool st.table p.salt i y = true))
    (hbad_leaf : ∀ st p sm y, badFn st = false → badFn (haifaStepLeafMiss st p sm y) = false)
    (hbad_hit : ∀ st p y, badFn st = false →
      badFn { st with table := (p, y) :: st.table } = false)
    (hbad_off : ∀ st p y, badFn st = false → badFn (haifaStepOffPath st p y) = false)
    (p : HAIFAQuery H B S K) (st : HAIFACoupledState H B S K) (hs : badFn st = false) :
    (haifaPhase1Handler finalBlock (.inr (.inr p)) st).toOuterMeasure {x | badFn x.2 = true} ≤
      ((if inBucket p.salt then haifaBucketLen inBucket st.table else 0 : ℕ) : ℝ≥0∞) *
        (Fintype.card H : ℝ≥0∞)⁻¹ := by
  cases hlu : st.table.lookup p with
  | some y => simp [haifaPhase1Handler, hlu, hs, PMF.toOuterMeasure_pure_apply]
  | none =>
    cases hctr : p.ctr with
    | block i =>
      cases htr : st.tree (p.salt, p.cv, ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
      | none =>
        simp only [haifaPhase1Handler, hlu, hctr, htr, haifaMap_bad_eq_zero badFn
          (fun y => hbad_off st p y hs), zero_le]
      | some pref =>
        simp only [haifaPhase1Handler, hlu, hctr, htr]
        by_cases hps : inBucket p.salt = true
        · simp only [hps, ↓reduceIte]
          refine le_trans ?_ (haifaTouched_bad_le inBucket st.table p.salt hps i)
          rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
          exact (PMF.uniformOfFintype H).toOuterMeasure.mono fun y hy =>
            (hbad_blk st p i pref y hs hy).2
        · rw [haifaMap_bad_eq_zero badFn fun y => Bool.eq_false_iff.mpr fun h =>
            hps (hbad_blk st p i pref y hs h).1]
          exact zero_le
    | final len =>
      simp only [haifaPhase1Handler, hlu, hctr]
      by_cases hfb : p.block = finalBlock
      · simp only [hfb, ↓reduceIte]
        cases htr : st.tree (p.salt, p.cv, len) with
        | none => rw [haifaMap_bad_eq_zero badFn (fun y => hbad_off st p y hs)]; exact zero_le
        | some pref =>
          by_cases hlen : pref.length ≤ K
          · simp only [hlen, ↓reduceDIte]
            cases hcf : st.cacheF.lookup (p.salt, ⟨pref, hlen⟩) with
            | some y => simp [hbad_hit st p y hs, PMF.toOuterMeasure_pure_apply]
            | none =>
              rw [haifaMap_bad_eq_zero badFn (fun y => hbad_leaf st p _ y hs)]; exact zero_le
          · simp only [hlen, ↓reduceDIte]
            rw [haifaMap_bad_eq_zero badFn (fun y => hbad_off st p y hs)]; exact zero_le
      · simp only [hfb, ↓reduceIte]
        rw [haifaMap_bad_eq_zero badFn (fun y => hbad_off st p y hs)]; exact zero_le

private theorem haifaPhase1_P_grow_bucket {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    (finalBlock : B) (inBucket : S → Bool) (p : HAIFAQuery H B S K)
    (st : HAIFACoupledState H B S K) {x : H × HAIFACoupledState H B S K}
    (hx : x ∈ (haifaPhase1Handler finalBlock (.inr (.inr p)) st).support) :
    haifaBucketLen inBucket x.2.table ≤
        haifaBucketLen inBucket st.table + (if inBucket p.salt then 1 else 0) ∧
      x.2.hQueries = st.hQueries := by
  have hcons : ∀ y, haifaBucketLen inBucket ((p, y) :: st.table) =
      haifaBucketLen inBucket st.table + (if inBucket p.salt then 1 else 0) := by
    intro y; unfold haifaBucketLen
    cases hps : inBucket p.salt <;> simp [← hps]
  rcases x with ⟨a, st'⟩
  rcases haifaPhase1_P_support_cases hx with
    ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ |
      ⟨_, rfl, _⟩
  · exact ⟨Nat.le_add_right _ _, rfl⟩
  · exact ⟨(hcons a).le, rfl⟩
  · exact ⟨(hcons a).le, rfl⟩
  · exact ⟨(hcons a).le, rfl⟩
  · exact ⟨(hcons a).le, rfl⟩

private theorem choose_two_step (t n : ℕ) :
    t + ((t + 1 + n).choose 2 - (t + 1).choose 2) = (t + (n + 1)).choose 2 - t.choose 2 := by
  have h1 : (t + 1).choose 2 = t.choose 2 + t := by
    simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ t 1
  have h2 : t.choose 2 ≤ (t + 1).choose 2 := Nat.choose_le_choose 2 (Nat.le_succ t)
  have h3 : (t + 1).choose 2 ≤ (t + 1 + n).choose 2 := Nat.choose_le_choose 2 (Nat.le_add_right _ _)
  have h4 : t + 1 + n = t + (n + 1) := by omega
  rw [h4] at h3 ⊢
  omega

private theorem choose_two_sub_mono {a b : ℕ} (m : ℕ) (hab : a ≤ b) :
    (a + m).choose 2 - a.choose 2 ≤ (b + m).choose 2 - b.choose 2 := by
  induction m with
  | zero => simp
  | succ m' ih =>
    have ha1 := Nat.choose_le_choose 2 (Nat.le_add_right a m')
    have hb1 := Nat.choose_le_choose 2 (Nat.le_add_right b m')
    have hs1 : (a + (m' + 1)).choose 2 = (a + m').choose 2 + (a + m') := by
      rw [show a + (m' + 1) = a + m' + 1 by omega]
      simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ (a + m') 1
    have hs2 : (b + (m' + 1)).choose 2 = (b + m').choose 2 + (b + m') := by
      rw [show b + (m' + 1) = b + m' + 1 by omega]
      simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ (b + m') 1
    omega

private theorem haifaPhase2Steps_grow_bucket {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    (finalBlock : B) (inBucket : S → Bool) (s : S) (h : H) (steps : List (B × HAIFACtr K))
    (s0 : HAIFACoupledState H B S K) {y : H × HAIFACoupledState H B S K}
    (hy : y ∈ ((haifaPhase2Steps finalBlock s h steps).run s0).support) :
    haifaBucketLen inBucket y.2.table ≤
      haifaBucketLen inBucket s0.table + (if inBucket s then steps.length else 0) := by
  induction steps generalizing h s0 with
  | nil => supp_cases hy [haifaPhase2Steps, StateT.run_pure]; simp
  | cons bc tl ih =>
    supp_cases hy [haifaPhase2Steps, StateT.run_bind] with ⟨z, hz, hrest⟩
    have h1 := (haifaPhase1_P_grow_bucket finalBlock inBucket ⟨h, bc.1, s, bc.2⟩ s0 hz).1
    have h2 := ih z.1 z.2 hrest
    cases hsb : inBucket s <;> simp only [hsb, Bool.false_eq_true, ↓reduceIte,
      List.length_cons] at h1 h2 ⊢ <;> omega

private theorem choose_two_sub_add (t c L : ℕ) :
    ((t + c).choose 2 - t.choose 2) + ((t + c + L).choose 2 - (t + c).choose 2) =
      (t + (c + L)).choose 2 - t.choose 2 := by
  have h1 := Nat.choose_le_choose 2 (Nat.le_add_right t c)
  have h2 := Nat.choose_le_choose 2 (Nat.le_add_right (t + c) L)
  rw [← Nat.add_assoc]
  omega

private theorem haifaPhase2Steps_bad_bucket {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    (finalBlock : B) (inBucket : S → Bool) (badFn : HAIFACoupledState H B S K → Bool)
    (hP_bad : ∀ p st, badFn st = false →
      (haifaPhase1Handler finalBlock (.inr (.inr p)) st).toOuterMeasure {x | badFn x.2 = true} ≤
        ((if inBucket p.salt then haifaBucketLen inBucket st.table else 0 : ℕ) : ℝ≥0∞) *
          (Fintype.card H : ℝ≥0∞)⁻¹)
    (s : S) (h : H) (steps : List (B × HAIFACtr K))
    (st : HAIFACoupledState H B S K) (hs : badFn st = false) :
    let m := if inBucket s then steps.length else 0
    let t := haifaBucketLen inBucket st.table
    ((haifaPhase2Steps finalBlock s h steps).run st).toOuterMeasure {x | badFn x.2 = true} ≤
      ((t + m).choose 2 - t.choose 2 : ℕ) * (Fintype.card H : ℝ≥0∞)⁻¹ := by
  induction steps generalizing h st with
  | nil => simp [haifaPhase2Steps, StateT.run_pure, hs, PMF.toOuterMeasure_pure_apply]
  | cons bc rest ih =>
    simp only [haifaPhase2Steps, StateT.run_bind, PMF.monad_bind_eq_bind]
    refine (PMF.toOuterMeasure_bind_le_add _ _ {x | badFn x.2 = true} _ _
      fun y hy1 hy => (ih y.1 y.2 (Bool.eq_false_iff.mpr hy)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (choose_two_sub_mono _
          (haifaPhase1_P_grow_bucket finalBlock inBucket ⟨h, bc.1, s, bc.2⟩ st hy1).1))
          zero_le)).trans ((add_le_add (hP_bad ⟨h, bc.1, s, bc.2⟩ st hs) le_rfl).trans ?_)
    rw [← add_mul, ← Nat.cast_add]
    cases hsb : inBucket s
    · simp
    · simp only [↓reduceIte, List.length_cons, ← Nat.add_assoc, choose_two_step]; exact le_rfl

private theorem haifaPhase2All_bad_bucket {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    (iv : H) (finalBlock : B) (inBucket : S → Bool)
    (badFn : HAIFACoupledState H B S K → Bool)
    (hP_bad : ∀ p st, badFn st = false →
      (haifaPhase1Handler finalBlock (.inr (.inr p)) st).toOuterMeasure {x | badFn x.2 = true} ≤
        ((if inBucket p.salt then haifaBucketLen inBucket st.table else 0 : ℕ) : ℝ≥0∞) *
          (Fintype.card H : ℝ≥0∞)⁻¹)
    (ms : List (S × HAIFAMsg B K)) (st : HAIFACoupledState H B S K) (hs : badFn st = false) :
    let L := (ms.map (haifaBucketHCost inBucket)).sum
    let t := haifaBucketLen inBucket st.table
    ((haifaPhase2All iv finalBlock ms).run st).toOuterMeasure {x | badFn x.2 = true} ≤
      ((t + L).choose 2 - t.choose 2 : ℕ) * (Fintype.card H : ℝ≥0∞)⁻¹ := by
  induction ms generalizing st with
  | nil => simp [haifaPhase2All, StateT.run_pure, hs, PMF.toOuterMeasure_pure_apply]
  | cons sm rest ih =>
    simp only [haifaPhase2All, StateT.run_bind, PMF.monad_bind_eq_bind,
      List.map_cons, List.sum_cons]
    refine (PMF.toOuterMeasure_bind_le_add _ _ {x | badFn x.2 = true} _ _
      fun y hy1 hy => (ih y.2 (Bool.eq_false_iff.mpr hy)).trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (choose_two_sub_mono _ (by
          simpa [haifaBucketHCost, length_haifaEncode] using haifaPhase2Steps_grow_bucket
            finalBlock inBucket sm.1 iv (haifaEncode finalBlock sm.2) st hy1)))
        zero_le)).trans ((add_le_add (by
      simpa only [length_haifaEncode] using haifaPhase2Steps_bad_bucket finalBlock inBucket
        badFn hP_bad sm.1 iv (haifaEncode finalBlock sm.2) st hs) le_rfl).trans_eq ?_)
    rw [← add_mul, ← Nat.cast_add, choose_two_sub_add, haifaBucketHCost]

private theorem haifaCoupled_bad_bucket_le {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    (iv : H) (finalBlock : B) (inBucket : S → Bool)
    (badFn : HAIFACoupledState H B S K → Bool)
    (hH_bad : ∀ sm st, badFn st = false →
      (haifaPhase1Handler finalBlock (.inr (.inl sm)) st).toOuterMeasure {x | badFn x.2 = true} = 0)
    (hP_bad : ∀ p st, badFn st = false →
      (haifaPhase1Handler finalBlock (.inr (.inr p)) st).toOuterMeasure {x | badFn x.2 = true} ≤
        ((if inBucket p.salt then haifaBucketLen inBucket st.table else 0 : ℕ) : ℝ≥0∞) *
          (Fintype.card H : ℝ≥0∞)⁻¹)
    {D : IndiffDistinguisher (S × HAIFAMsg B K) H (HAIFAQuery H B S K) H} {Q : ℕ}
    (hQ : D.CostBounded (haifaBucketCost inBucket) Q)
    (st : HAIFACoupledState H B S K) (hs : badFn st = false) :
    let L := (st.hQueries.map (haifaBucketHCost inBucket)).sum
    let t := haifaBucketLen inBucket st.table
    (haifaCoupledFrom iv finalBlock D st).toOuterMeasure {x | badFn x.2 = true} ≤
      ((t + Q + L).choose 2 - t.choose 2 : ℕ) * (Fintype.card H : ℝ≥0∞)⁻¹ := by
  induction hQ generalizing st with
  | pure a Q =>
    simp only [haifaCoupledFrom, run_interpret_pure, pmf_norm, PMF.toOuterMeasure_map_apply]
    refine (haifaPhase2All_bad_bucket iv finalBlock inBucket badFn hP_bad
      st.hQueries st hs).trans ?_
    gcongr
    have h1 := Nat.choose_le_choose 2 (show haifaBucketLen inBucket st.table +
      (st.hQueries.map (haifaBucketHCost inBucket)).sum ≤
      haifaBucketLen inBucket st.table + Q +
        (st.hQueries.map (haifaBucketHCost inBucket)).sum by omega)
    omega
  | liftBind q cont a _ ih =>
    unfold haifaCoupledFrom
    simp only [run_interpret_bind, run_interpret_query, pmf_norm]
    set L := (st.hQueries.map (haifaBucketHCost inBucket)).sum
    set t := haifaBucketLen inBucket st.table
    rcases q with n | (sm | p)
    · simp only [haifaPhase1Handler, StateT.lift, Sum.elim_inl, Nat.add_zero, pmf_norm]
      exact (PMF.toOuterMeasure_bind_le_add (ProbComp.unifOracle n) _ ∅ _ _
        fun i _ _ => ih i st hs).trans_eq (by simp [L, t])
    · refine (PMF.toOuterMeasure_bind_le_add _ _ {x | badFn x.2 = true} _ _
        fun y hmem hy => ?_).trans_eq (by rw [hH_bad sm st hs, zero_add])
      have hhq : y.2.table = st.table ∧ y.2.hQueries = sm :: st.hQueries := by
        unfold haifaPhase1Handler at hmem
        cases hc : st.cacheF.lookup sm <;> simp only [hc] at hmem <;> supp_cases hmem <;>
          exact ⟨rfl, rfl⟩
      refine (ih y.1 y.2 (Bool.eq_false_iff.mpr hy)).trans_eq ?_
      rw [hhq.1, hhq.2, List.map_cons, List.sum_cons,
        show t + a + (haifaBucketHCost inBucket sm + L) =
          t + (a + Sum.elim (fun _ => 0) (haifaBucketCost inBucket) (.inr (.inl sm))) + L by
            simp only [Sum.elim_inr, haifaBucketCost]; omega]
    · set k := if inBucket p.salt then 1 else 0
      refine (PMF.toOuterMeasure_bind_le_add _ _ {x | badFn x.2 = true} _
        (((t + k + a + L).choose 2 - (t + k).choose 2 : ℕ) * (Fintype.card H : ℝ≥0∞)⁻¹)
        fun y hmem hy => ?_).trans ?_
      · obtain ⟨ht, hq⟩ := haifaPhase1_P_grow_bucket finalBlock inBucket p st hmem
        refine (ih y.1 y.2 (Bool.eq_false_iff.mpr hy)).trans ?_
        rw [hq]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by
          simpa [Nat.add_assoc] using choose_two_sub_mono (a + L) ht)) zero_le
      · refine (add_le_add (hP_bad p st hs) le_rfl).trans_eq ?_
        rw [← add_mul, ← Nat.cast_add]
        cases hps : inBucket p.salt
        · simp [k, haifaBucketCost, hps]
        · simp only [k, Sum.elim_inr, haifaBucketCost, hps, ↓reduceIte]
          rw [show t + 1 + a + L = t + 1 + (a + L) by omega,
            show t + (a + 1) + L = t + (a + L + 1) by omega, choose_two_step t (a + L)]

/-- Global birthday bad-event bound `Q.choose 2 / |H|` for `haifaCoupledRun`. -/
-- game-spelling: exempt[ennreal-in-signature] (internal helper; privately imported by HAIFA.lean)
theorem haifaCoupledRun_bad_le {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    (iv : H) (finalBlock : B)
    {D : IndiffDistinguisher (S × HAIFAMsg B K) H (HAIFAQuery H B S K) H} {Q : ℕ}
    (hQ : D.CostBounded haifaIndiffCost Q) :
    (haifaCoupledRun iv finalBlock D).toOuterMeasure {x | x.2.bad = true} ≤
      (Q.choose 2 : ℝ≥0∞) * (Fintype.card H : ℝ≥0∞)⁻¹ := by
  have hcost : D.CostBounded (haifaBucketCost fun _ => true) Q := by
    convert hQ using 1; funext q; cases q <;> rfl
  have h := haifaCoupled_bad_bucket_le iv finalBlock (fun _ => true) (·.bad)
    (fun sm st hs => by
      dsimp only [haifaPhase1Handler]
      cases st.cacheF.lookup sm with
      | some _ => simp [hs, PMF.toOuterMeasure_pure_apply]
      | none => exact haifaMap_bad_eq_zero (·.bad) fun z => by simp [haifaStepHMiss, hs])
    (haifaPhase1_P_bad_bucket finalBlock (fun _ => true) (·.bad)
      (fun st p i pref y hs h => by
        simp only [haifaStepBlockOnPath, hs, Bool.false_or] at h; exact ⟨rfl, h⟩)
      (fun _ _ _ _ hs => hs) (fun _ _ _ hs => hs) (fun _ _ _ hs => hs))
    hcost (haifaCoupledInit iv) rfl
  simpa [haifaCoupledRun, haifaCoupledInit, haifaBucketLen] using h

/-- Per-salt birthday bad-event bound `(qSalt s).choose 2 / |H|` for salt `s`. -/
-- game-spelling: exempt[ennreal-in-signature] (internal helper; privately imported by HAIFA.lean)
theorem haifaCoupledRun_bad_salt_le {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    (iv : H) (finalBlock : B) (s : S)
    {D : IndiffDistinguisher (S × HAIFAMsg B K) H (HAIFAQuery H B S K) H} {qS : ℕ}
    (hQ : D.CostBounded (haifaSaltCost s) qS) :
    (haifaCoupledRun iv finalBlock D).toOuterMeasure {x | x.2.badSalt s = true} ≤
      (qS.choose 2 : ℝ≥0∞) * (Fintype.card H : ℝ≥0∞)⁻¹ := by
  have hcost : D.CostBounded (haifaBucketCost fun s' => decide (s' = s)) qS := by
    convert hQ using 1
    funext q; cases q <;> simp [haifaBucketCost, haifaBucketHCost, haifaSaltCost]
  have h := haifaCoupled_bad_bucket_le iv finalBlock (fun s' => decide (s' = s)) (·.badSalt s)
    (fun sm st hs => by
      dsimp only [haifaPhase1Handler]
      cases st.cacheF.lookup sm with
      | some _ => simp [hs, PMF.toOuterMeasure_pure_apply]
      | none => exact haifaMap_bad_eq_zero (·.badSalt s) fun z => by simp [haifaStepHMiss, hs])
    (haifaPhase1_P_bad_bucket finalBlock (fun s' => decide (s' = s)) (·.badSalt s)
      (fun st p i pref y hs h => by
        dsimp only [haifaStepBlockOnPath] at h
        by_cases hps : p.salt = s
        · rw [hps, Function.update_self, hs, Bool.false_or] at h
          exact ⟨by simp [hps], by simpa [hps] using h⟩
        · simp [Function.update_of_ne (Ne.symm hps), hs] at h)
      (fun _ _ _ _ hs => hs) (fun _ _ _ hs => hs) (fun _ _ _ hs => hs))
    hcost (haifaCoupledInit iv) rfl
  simpa [haifaCoupledRun, haifaCoupledInit, haifaBucketLen] using h

private theorem haifaBadIff_step_blockOnPath {H B S : Type}
    [DecidableEq H] [DecidableEq S] {K : ℕ}
    {st : HAIFACoupledState H B S K} {p : HAIFAQuery H B S K}
    {i : Fin K} {pref : List B} {y : H}
    (hs : st.bad = true ↔ ∃ t, st.badSalt t = true) :
    (haifaStepBlockOnPath st p i pref y).bad = true ↔
      ∃ t, (haifaStepBlockOnPath st p i pref y).badSalt t = true := by
  simp only [haifaStepBlockOnPath, Bool.or_eq_true, hs]
  constructor
  · rintro (⟨t, ht⟩ | hh)
    · by_cases hts : t = p.salt
      · exact ⟨p.salt, by simp [hts ▸ ht]⟩
      · exact ⟨t, by simp [Function.update_of_ne hts, ht]⟩
    · exact ⟨p.salt, by simp [hh]⟩
  · rintro ⟨t, ht⟩
    by_cases hts : t = p.salt
    · subst hts; rw [Function.update_self, Bool.or_eq_true] at ht
      exact ht.elim (fun h => Or.inl ⟨p.salt, h⟩) Or.inr
    · simp only [Function.update_of_ne hts] at ht; exact Or.inl ⟨t, ht⟩

private theorem haifaPhase1_badIff_step {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    {finalBlock : B} (q : ℕ ⊕ ((S × HAIFAMsg B K) ⊕ HAIFAQuery H B S K))
    (s : HAIFACoupledState H B S K) (hs : s.bad = true ↔ ∃ t, s.badSalt t = true)
    (a : probOracleSpec (IndiffSpec (S × HAIFAMsg B K) H (HAIFAQuery H B S K) H) q)
    (s' : HAIFACoupledState H B S K)
    (hp : (a, s') ∈ (haifaPhase1Handler finalBlock q s).support) :
    s'.bad = true ↔ ∃ t, s'.badSalt t = true := by
  rcases q with n | (sm | p)
  · supp_cases hp [haifaPhase1Handler, StateT.lift]; exact hs
  · unfold haifaPhase1Handler at hp
    cases hc : s.cacheF.lookup sm <;> simp only [hc] at hp <;> supp_cases hp <;> exact hs
  · rcases haifaPhase1_P_support_cases hp with
      ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ |
        ⟨_, rfl, _⟩ <;> [exact hs; exact haifaBadIff_step_blockOnPath hs; exact hs; exact hs;
          exact hs]

/-- Every supported terminal state of `haifaCoupledRun` has `bad = true` iff some per-salt flag
`badSalt s = true`. -/
private theorem haifaCoupledRun_bad_iff_exists_salt {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    {iv : H} {finalBlock : B}
    (D : IndiffDistinguisher (S × HAIFAMsg B K) H (HAIFAQuery H B S K) H)
    {b : Bool} {st : HAIFACoupledState H B S K}
    (hmem : (b, st) ∈ (haifaCoupledRun iv finalBlock D).support) :
    st.bad = true ↔ ∃ s, st.badSalt s = true := by
  simp only [haifaCoupledRun, haifaCoupledFrom, PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
  obtain ⟨⟨out, st₁⟩, h1, ⟨_, st₂⟩, h2, rfl, rfl⟩ := hmem
  have hphase_s : ∀ s0 h0 steps (s : HAIFACoupledState H B S K) x,
      x ∈ ((haifaPhase2Steps finalBlock s0 h0 steps).run s).support →
      (s.bad = true ↔ ∃ t, s.badSalt t = true) →
      (x.2.bad = true ↔ ∃ t, x.2.badSalt t = true) := by
    intro s0 h0 steps s x hx hs
    induction steps generalizing h0 s with
    | nil => supp_cases hx [haifaPhase2Steps, StateT.run_pure]; exact hs
    | cons bc tl ih =>
      supp_cases hx [haifaPhase2Steps, StateT.run_bind] with ⟨y, hy, hrest⟩
      exact ih y.1 y.2 hrest (haifaPhase1_badIff_step (.inr (.inr _)) s hs y.1 y.2 hy)
  have hphase_all : ∀ ms (s : HAIFACoupledState H B S K) x,
      x ∈ ((haifaPhase2All iv finalBlock ms).run s).support →
      (s.bad = true ↔ ∃ t, s.badSalt t = true) →
      (x.2.bad = true ↔ ∃ t, x.2.badSalt t = true) := by
    intro ms s x hx hs
    induction ms generalizing s with
    | nil => supp_cases hx [haifaPhase2All, StateT.run_pure]; exact hs
    | cons sm tl ih =>
      supp_cases hx [haifaPhase2All, StateT.run_bind] with ⟨y, hy, hrest⟩
      exact ih y.2 hrest (hphase_s sm.1 iv _ s y hy hs)
  exact hphase_all st₁.hQueries st₁ ((), st₂) h2 (run_interpret_invariant
    (haifaPhase1Handler finalBlock) (fun s => s.bad = true ↔ ∃ t, s.badSalt t = true)
    (fun q s hs a s' hp => haifaPhase1_badIff_step q s hs a s' hp) D
    (haifaCoupledInit iv) (by simp [haifaCoupledInit]) out st₁ h1)

/-- Union bound reducing the global bad event to the sum of per-salt bad events. -/
theorem haifaCoupledRun_bad_le_sum_salts {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    [Fintype S] [DecidableEq S] (iv : H) (finalBlock : B)
    (D : IndiffDistinguisher (S × HAIFAMsg B K) H (HAIFAQuery H B S K) H) :
    (haifaCoupledRun iv finalBlock D).toOuterMeasure {x | x.2.bad = true} ≤
      ∑ s : S, (haifaCoupledRun iv finalBlock D).toOuterMeasure {x | x.2.badSalt s = true} := by
  rw [PMF.toOuterMeasure_apply]
  calc
    _ ≤ ∑' x, ∑ s : S, Set.indicator {y | y.2.badSalt s = true}
        (haifaCoupledRun iv finalBlock D) x := by
      refine tsum_le_tsum fun x => ?_
      by_cases hsupp : x ∈ (haifaCoupledRun iv finalBlock D).support
      · by_cases hb : x.2.bad = true
        · obtain ⟨s, hs⟩ := (haifaCoupledRun_bad_iff_exists_salt D hsupp).mp hb
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ s))
          simp [hb, hs]
        · simp [hb]
      · have h0 : haifaCoupledRun iv finalBlock D x = 0 :=
          (PMF.apply_eq_zero_iff _ _).mpr hsupp
        simp [Set.indicator, h0]
    _ = ∑ s : S, (haifaCoupledRun iv finalBlock D).toOuterMeasure
        {x | x.2.badSalt s = true} := by
      simp_rw [PMF.toOuterMeasure_apply]
      have hfin : ∀ (t : Finset S),
          (∑' x, ∑ s ∈ t, Set.indicator {y | y.2.badSalt s = true}
            (haifaCoupledRun iv finalBlock D) x) =
          ∑ s ∈ t, ∑' x, Set.indicator {y | y.2.badSalt s = true}
            (haifaCoupledRun iv finalBlock D) x := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp only [Finset.sum_insert ha, tsum_add, ih]
      exact hfin Finset.univ

end Cslib.Crypto
