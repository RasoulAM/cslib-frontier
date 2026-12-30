/-
Copyright (c) 2026 Sparsa Roychowdhury. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sparsa Roychowdhury
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.MPDA.WellNested
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Order.FixedPoints
public import CslibFrontier.Foundations.Relation.FiniteClosure
import CslibFrontier.Foundations.Order.FiniteFixedPoint
import CslibFrontier.Foundations.Data.List.ListsUpTo
import CslibFrontier.Foundations.Data.List.NodupFlatMap
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Computing well-nested reachability

The emptiness procedure for hole-bounded MPDAs, Algorithm 1 of
[AkshayGastinKrishnaRoychowdhury2020], starts from the set `WR` of pairs of control states joined
by a well-nested run, computed by Algorithm 2 (`WellNestedReach`, Appendix B). This file computes
`WR` for an MPDA with finitely many control states, letters and stack symbols and a decidable
transition relation.

`MPDA.wellNestedPairs M` iterates the closure rules of `MPDA.WellNestedReach` on finite sets of
pairs, as many times as there are pairs. Algorithm 2 alternates a transitive closure with a
push-pop step until nothing changes; any order of applying the rules reaches the same least fixed
point, and the number of iterations is not part of the statements here.

The file then defines the search of **repaired Algorithm 1** (`MPDA.isEmpty`). It differs from
the printed algorithm in two ways.
- `HSᵢ` is the reflexive-transitive closure of `AHSᵢ`, where line 9 of Algorithm 1 takes the
  transitive closure. This lets `AddPop` remove a hole whose last atomic segment is popped. It
  also lets `AddHole` open a hole `(i, s, s)` without taking a transition, even from a state with
  no push; such a hole is realized by the empty factor, while Definition 1 counts nonempty
  factors. It only uses up one of the `K` holes, and soundness allows the empty realization.
- The search starts from the states reached from an initial state by a well-nested run, not from
  the initial state alone (line 10).

Starting from the initial state alone is not complete: the module client test
`CslibFrontierTests.MPDA.Emptiness` defines this printed-start variant and checks a
counterexample.

## Main definitions

- `MPDA.wellNestedPairs`: the set `WR` of Algorithm 2, as a computable `Finset`.
- `MPDA.wellNestedPairsImpl`: dense-table early-stopping saturation backend for
  `MPDA.wellNestedPairs`.
- `MPDA.atomicHoles`, `MPDA.holeSegments`: the sets `AHSᵢ` and `HSᵢ` of Algorithm 1.
- `MPDA.isEmpty`: repaired Algorithm 1.

## Main results

- `MPDA.mem_wellNestedPairs`: `(s, s') ∈ WR` exactly when `MPDA.WellNestedReach M s s'`. With
  `MPDA.wellNestedReach_iff`, this is Lemma 1 of [AkshayGastinKrishnaRoychowdhury2020] for the
  computed set.
- `MPDA.wellNestedPairs_eq_wellNestedPairsImpl`: `@[csimp]` compiler replacement equating
  `MPDA.wellNestedPairs` with `MPDA.wellNestedPairsImpl`.
- `MPDA.card_explore_le`: when `2 ≤ n |S|²`, the search visits at most
  `|S| ^ (2 * K + 3) * n ^ (K + 1)` lists, matching the list count in the complexity paragraph
  after Theorem 1.
- `MPDA.card_successors_le`: each list has at most `n (|S|² + 2 |S|)` children under `AddHole`
  and `AddPop`.

## References

* [S. Akshay, P. Gastin, S. Krishna, S. Roychowdhury,
  *Revisiting Underapproximate Reachability for Multipushdown Systems*]
  [AkshayGastinKrishnaRoychowdhury2020]
-/

public section

namespace Cslib.Automata.MPDA

open Cslib.ForMathlib.Relation (reflTransGenFinset mem_reflTransGenFinset)
open Cslib.ForMathlib.List (mem_listsUpTo length_listsUpTo_le length_listsUpTo_lt_pow)

variable {n : ℕ} {State Symbol Γ : Type*}

/-! ## The closure rules of `WR` as a monotone map -/

/-- One application of the closure rules of `WellNestedReach` to a relation `R`: reflexive pairs,
a `nop` transition followed by `R`, and a push followed by `R`, a matching pop and `R`. -/
@[expose] def wellNestedRule (M : MPDA n State Symbol Γ) (R : Set (State × State)) :
    Set (State × State) :=
  {p | p.1 = p.2 ∨ (∃ a s₂, M.Tr p.1 (a, .nop) s₂ ∧ (s₂, p.2) ∈ R) ∨
    ∃ (a b : Symbol) (i : Fin n) (γ : Γ) (s₂ s₃ s₄ : State), M.Tr p.1 (a, .push i γ) s₂ ∧
      (s₂, s₃) ∈ R ∧ M.Tr s₃ (b, .pop i γ) s₄ ∧ (s₄, p.2) ∈ R}

/-- The closure rules of `WellNestedReach` as a monotone map on relations. -/
@[expose] def wellNestedRuleHom (M : MPDA n State Symbol Γ) :
    Set (State × State) →o Set (State × State) where
  toFun := M.wellNestedRule
  monotone' R R' hR p hp := by
    rcases hp with h | ⟨a, s₂, ht, hr⟩ | ⟨a, b, i, γ, s₂, s₃, s₄, h₁, h₂, h₃, h₄⟩
    · exact .inl h
    · exact .inr (.inl ⟨a, s₂, ht, hR hr⟩)
    · exact .inr (.inr ⟨a, b, i, γ, s₂, s₃, s₄, h₁, hR h₂, h₃, hR h₄⟩)

/-- The least fixed point of the closure rules is `WellNestedReach`. -/
theorem lfp_wellNestedRuleHom (M : MPDA n State Symbol Γ) :
    M.wellNestedRuleHom.lfp = {p | M.WellNestedReach p.1 p.2} := by
  apply le_antisymm
  · refine OrderHom.lfp_le _ ?_
    rintro ⟨s, s'⟩ ((rfl : s = s') | ⟨a, s₂, ht, hr⟩ | ⟨a, b, i, γ, s₂, s₃, s₄, h₁, h₂, h₃, h₄⟩)
    · exact .refl s
    · exact .nop ht hr
    · exact .pushPop h₁ h₂ h₃ h₄
  · rintro ⟨s, s'⟩ (h : M.WellNestedReach s s')
    induction h with
    | refl s =>
      rw [← OrderHom.map_lfp]
      exact .inl rfl
    | nop ht _ ih =>
      rw [← OrderHom.map_lfp]
      exact .inr (.inl ⟨_, _, ht, ih⟩)
    | pushPop h₁ _ h₃ _ ih ih' =>
      rw [← OrderHom.map_lfp]
      exact .inr (.inr ⟨_, _, _, _, _, _, _, h₁, ih, h₃, ih'⟩)

/-! ## Computing `WR` -/

section Compute

variable [Fintype State] [DecidableEq State] [Fintype Symbol] [Fintype Γ]
  (M : MPDA n State Symbol Γ) [∀ s μ s', Decidable (M.Tr s μ s')]

/-- One application of the closure rules of `WellNestedReach` to a finite relation. -/
@[expose] def wellNestedStep (R : Finset (State × State)) : Finset (State × State) :=
  Finset.univ.filter fun p => p.1 = p.2 ∨ (∃ a s₂, M.Tr p.1 (a, .nop) s₂ ∧ (s₂, p.2) ∈ R) ∨
    ∃ (a b : Symbol) (i : Fin n) (γ : Γ) (s₂ s₃ s₄ : State), M.Tr p.1 (a, .push i γ) s₂ ∧
      (s₂, s₃) ∈ R ∧ M.Tr s₃ (b, .pop i γ) s₄ ∧ (s₄, p.2) ∈ R

/-- The set `WR` of Algorithm 2 of [AkshayGastinKrishnaRoychowdhury2020]: the closure rules of
`WellNestedReach`, iterated from the empty relation once for each pair of control states. -/
@[expose] def wellNestedPairs : Finset (State × State) :=
  (M.wellNestedStep^[Fintype.card (State × State)]) ∅

theorem coe_wellNestedStep (R : Finset (State × State)) :
    (M.wellNestedStep R : Set (State × State)) = M.wellNestedRule R := by
  ext p
  simp [wellNestedStep, wellNestedRule]

theorem coe_iterate_wellNestedStep (k : ℕ) :
    ((M.wellNestedStep^[k] ∅ : Finset (State × State)) : Set (State × State)) =
      (M.wellNestedRuleHom^[k]) ⊥ := by
  have hcoe : Function.Semiconj (fun R : Finset (State × State) => (R : Set (State × State)))
      M.wellNestedStep M.wellNestedRuleHom := M.coe_wellNestedStep
  simpa only [Finset.coe_empty, Set.bot_eq_empty] using hcoe.iterate_right k ∅

/-- **Lemma 1 for the computed set**: `(s, s') ∈ WR` exactly when the MPDA has a well-nested run
from `s` to `s'` (`MPDA.wellNestedReach_iff`). -/
theorem mem_wellNestedPairs {s s' : State} :
    (s, s') ∈ M.wellNestedPairs ↔ M.WellNestedReach s s' := by
  rw [← Finset.mem_coe, wellNestedPairs, coe_iterate_wellNestedStep,
    OrderHom.iterate_card_bot_eq_lfp, lfp_wellNestedRuleHom]
  rfl

end Compute

/-! ### Compiled dense-table saturation for `WR` -/

section ComputeImpl

/-- Computable permutation-invariant eliminator for a `Finset`, exposing a list representative
whose multiset coercion equals `s.val`. -/
@[inline]
private def liftFinset {α β : Type*} (s : Finset α)
    (f : (l : List α) → (l : Multiset α) = s.val → β)
    (hf : ∀ l₁ l₂, l₁.Perm l₂ → ∀ h₁ h₂, f l₁ h₁ = f l₂ h₂) : β :=
  Quotient.hrecOn (motive := fun m => m = s.val → β) s.val f
    (fun l₁ l₂ hp => Function.hfunext (congrArg (· = s.val) (Quotient.sound hp))
      fun _ _ _ => heq_of_eq (hf l₁ l₂ hp _ _)) rfl

private theorem liftFinset_eq {α β : Type*} {s : Finset α}
    {f : (l : List α) → (l : Multiset α) = s.val → β} {hf} {b : β}
    (hb : ∀ l hm, f l hm = b) : liftFinset s f hf = b := by
  rcases s with ⟨⟨l⟩, _⟩
  exact hb l rfl

/-- Collect `f u v` over all pairs `(u, v) : Fin S × Fin S` satisfying `p u v`. -/
@[inline]
private def filterPairs {S : ℕ} {β : Type*} (p : Fin S → Fin S → Bool) (f : Fin S → Fin S → β) :
    List β :=
  (List.finRange S).flatMap fun u => ((List.finRange S).filter (p u)).map (f u)

/-- Linearly owned state for one early-stopping saturation round. -/
private structure RoundState (S : ℕ) where
  reach : Vector (Vector Bool S) S
  changed : Bool

/-- Pointwise implication order on dense reachability tables. -/
private abbrev rLe {S : ℕ} (r r' : Vector (Vector Bool S) S) : Prop :=
  ∀ u v : Fin S, r[u.val][v.val] = true → r'[u.val][v.val] = true

/-- Soundness invariant: every marked entry `(u, v)` is well-nested reachable. -/
private abbrev rSound {n : ℕ} {State Symbol Γ : Type*} (M : MPDA n State Symbol Γ)
    (states : Array State) (r : Vector (Vector Bool states.size) states.size) : Prop :=
  ∀ u v : Fin states.size, r[u.val][v.val] = true → M.WellNestedReach states[u.val] states[v.val]

/-- Relation on `State × State` represented by a dense reachability table. -/
private abbrev relOf {State : Type*} (states : Array State)
    (r : Vector (Vector Bool states.size) states.size) : Set (State × State) :=
  { p | ∃ u v : Fin states.size, r[u.val][v.val] = true ∧
    states[u.val] = p.1 ∧ states[v.val] = p.2 }

/-- Conditionally record `(u, v)` as reachable in-place, flagging whether `reach` grew. -/
@[inline]
private def condMark {S : ℕ} (c : Bool) (st : RoundState S) (u v : Fin S) : RoundState S :=
  if c then
    let ⟨reach, changed⟩ := st
    if reach[u.val][v.val] then ⟨reach, changed⟩
    else ⟨reach.modify u.val (fun row => row.set v.val true v.isLt), true⟩
  else st

private theorem condMark_iff {S : ℕ} (c : Bool) (st : RoundState S) (u v : Fin S) :
    (∀ a b : Fin S, (condMark c st u v).reach[a.val][b.val] = true ↔
      st.reach[a.val][b.val] = true ∨ (c = true ∧ a = u ∧ b = v)) ∧
    ((condMark c st u v).changed = false →
      st.changed = false ∧ (condMark c st u v).reach = st.reach) := by
  rcases st with ⟨reach, changed⟩
  cases c <;> dsimp only [condMark] <;> split_ifs <;> grind

private theorem foldl_iff {α : Type*} {S : ℕ} {step : RoundState S → α → RoundState S}
    {P : α → Fin S → Fin S → Prop} :
    ∀ (l : List α) (st : RoundState S),
      (∀ s x, x ∈ l →
        (∀ a b : Fin S, (step s x).reach[a.val][b.val] = true ↔
          s.reach[a.val][b.val] = true ∨ P x a b) ∧
        ((step s x).changed = false → s.changed = false ∧ (step s x).reach = s.reach)) →
      (∀ a b : Fin S, (l.foldl step st).reach[a.val][b.val] = true ↔
        st.reach[a.val][b.val] = true ∨ ∃ x ∈ l, P x a b) ∧
      ((l.foldl step st).changed = false →
        st.changed = false ∧ (l.foldl step st).reach = st.reach)
  | [], _, _ => ⟨fun _ _ => by simp, fun hc => ⟨hc, rfl⟩⟩
  | x :: xs, st, hstep =>
    have h₁ := hstep st x List.mem_cons_self
    have h₂ := foldl_iff xs (step st x) fun s y hy => hstep s y (List.mem_cons_of_mem x hy)
    ⟨fun a b => by grind [h₂.1 a b, h₁.1 a b],
      fun hc => ⟨(h₁.2 (h₂.2 hc).1).1, (h₂.2 hc).2.trans (h₁.2 (h₂.2 hc).1).2⟩⟩

/-- Matched push-pop pass across all active `(stack, symbol)` buckets reading `r`. -/
private def ppPass {S : ℕ}
    (ops : List (List (Fin S × Fin S) × List (Fin S × Fin S)))
    (r : Vector (Vector Bool S) S) (st : RoundState S) : RoundState S :=
  ops.foldl (fun a₁ op => op.1.foldl (fun a₂ pu =>
    op.2.foldl (fun s vq => condMark r[pu.2.val][vq.1.val] s pu.1 vq.2) a₂) a₁) st

/-- Middle transitive-closure step for fixed `k` reading `r`. -/
@[inline]
private def transUStep {S : ℕ} (r : Vector (Vector Bool S) S) (k : Fin S)
    (acc : RoundState S) (u : Fin S) : RoundState S :=
  if r[u.val][k.val] then
    Fin.foldl S (fun s v => condMark r[k.val][v.val] s u v) acc
  else acc

/-- Sparse transitive-closure pass reading `r`. -/
private def transPass {S : ℕ} (r : Vector (Vector Bool S) S) (st : RoundState S) : RoundState S :=
  Fin.foldl S (fun acc k => Fin.foldl S (transUStep r k) acc) st

/-- One early-stopping round of Algorithm 2: matched push-pop closure over active buckets followed
by sparse transitive closure. -/
@[inline]
private def satRound {S : ℕ}
    (ops : List (List (Fin S × Fin S) × List (Fin S × Fin S)))
    (r : Vector (Vector Bool S) S) : RoundState S :=
  let st₁ := ppPass ops r ⟨r, false⟩
  transPass st₁.reach st₁

/-- Early-stopping dense-table saturation loop implementing Algorithm 2. -/
private def satLoop {S : ℕ}
    (ops : List (List (Fin S × Fin S) × List (Fin S × Fin S))) :
    ℕ → Vector (Vector Bool S) S → Vector (Vector Bool S) S
  | 0, r => r
  | fuel + 1, r =>
    let st := satRound ops r
    if st.changed then satLoop ops fuel st.reach else st.reach

private theorem ppPass_iff {S : ℕ}
    (ops : List (List (Fin S × Fin S) × List (Fin S × Fin S)))
    (r : Vector (Vector Bool S) S) (st : RoundState S) :
    (∀ a b : Fin S, (ppPass ops r st).reach[a.val][b.val] = true ↔
      st.reach[a.val][b.val] = true ∨ ∃ op ∈ ops, ∃ pu ∈ op.1, ∃ vq ∈ op.2,
        r[pu.2.val][vq.1.val] = true ∧ a = pu.1 ∧ b = vq.2) ∧
    ((ppPass ops r st).changed = false →
      st.changed = false ∧ (ppPass ops r st).reach = st.reach) :=
  (fun h => ⟨fun a b => by simpa [ppPass] using h.1 a b, h.2⟩)
    (foldl_iff ops st fun s₁ op _ => foldl_iff op.1 s₁ fun s₂ pu _ =>
      foldl_iff op.2 s₂ fun s₃ vq _ => condMark_iff r[pu.2.val][vq.1.val] s₃ pu.1 vq.2)

private theorem transPass_iff {S : ℕ} (r : Vector (Vector Bool S) S) (st : RoundState S) :
    (∀ a b : Fin S, (transPass r st).reach[a.val][b.val] = true ↔
      st.reach[a.val][b.val] = true ∨
        ∃ k : Fin S, r[a.val][k.val] = true ∧ r[k.val][b.val] = true) ∧
    ((transPass r st).changed = false →
      st.changed = false ∧ (transPass r st).reach = st.reach) := by
  simp only [transPass, Fin.foldl_eq_finRange_foldl]
  have h := foldl_iff (step := fun acc k => (List.finRange S).foldl (transUStep r k) acc)
    (List.finRange S) st fun s₁ k _ => foldl_iff (step := transUStep r k)
      (P := fun u a b => a = u ∧ r[u.val][k.val] = true ∧ r[k.val][b.val] = true)
      (List.finRange S) s₁ fun s₂ u _ => by
        dsimp only [transUStep]
        split_ifs with huk
        · rw [Fin.foldl_eq_finRange_foldl]
          exact (fun h₃ => ⟨fun a b => by grind [h₃.1 a b], h₃.2⟩)
            (foldl_iff (List.finRange S) s₂ fun s₃ v _ => condMark_iff r[k.val][v.val] s₃ u v)
        · exact ⟨fun a b => by simp [huk], fun hc => ⟨hc, rfl⟩⟩
  exact ⟨fun a b => by simpa using h.1 a b, h.2⟩

/-- Check whether `M` has any transition from `s` to `s'` with stack operation `op`. -/
@[inline]
private def hasOp {n : ℕ} {State Symbol Γ : Type*}
    (M : MPDA n State Symbol Γ) [∀ s μ s', Decidable (M.Tr s μ s')]
    (syms : Array Symbol) (s : State) (op : Op n Γ) (s' : State) : Bool :=
  syms.any fun a => decide (M.Tr s (a, op) s')

/-- Collect all state-index pairs `(u, v)` with a transition performing `op`. -/
@[inline]
private def opPairs {n : ℕ} {State Symbol Γ : Type*}
    (M : MPDA n State Symbol Γ) [∀ s μ s', Decidable (M.Tr s μ s')]
    (states : Array State) (syms : Array Symbol) (op : Op n Γ) :
    List (Fin states.size × Fin states.size) :=
  filterPairs (fun u v => hasOp M syms states[u.val] op states[v.val]) Prod.mk

/-- Precompute active `(push-pairs, pop-pairs)` buckets across all stacks and stack symbols. -/
private def buildActiveOps {n : ℕ} {State Symbol Γ : Type*}
    (M : MPDA n State Symbol Γ) [∀ s μ s', Decidable (M.Tr s μ s')]
    (states : Array State) (syms : Array Symbol) (gammas : List Γ) :
    List (List (Fin states.size × Fin states.size) × List (Fin states.size × Fin states.size)) :=
  (List.finRange n).flatMap fun i =>
    gammas.filterMap fun γ =>
      let pushes := opPairs M states syms (.push i γ)
      if pushes.isEmpty then none
      else
        let pops := opPairs M states syms (.pop i γ)
        if pops.isEmpty then none else some (pushes, pops)

/-- Dense-table early-stopping saturation worker over materialized `State`, `Symbol`, and `Γ`. -/
private def wellNestedFromLists {n : ℕ} {State Symbol Γ : Type*}
    (M : MPDA n State Symbol Γ) [∀ s μ s', Decidable (M.Tr s μ s')]
    (states : Array State) (syms : Array Symbol) (gammas : List Γ)
    (hnd : states.toList.Nodup) : Finset (State × State) :=
  let r₀ : Vector (Vector Bool states.size) states.size := Vector.ofFn fun u =>
    Vector.ofFn fun v => decide (u = v) || hasOp M syms states[u.val] .nop states[v.val]
  let ops := buildActiveOps M states syms gammas
  let r := satLoop ops (states.size * states.size) r₀
  let out := filterPairs (fun u v => r[u.val][v.val]) fun u v => (states[u.val], states[v.val])
  ⟨(out : Multiset (State × State)), Multiset.coe_nodup.mpr <|
    List.nodup_flatMap_map (List.nodup_finRange _) (fun _ => (List.nodup_finRange _).filter _)
      fun _ _ _ _ h =>
        ⟨Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (by simpa using congrArg Prod.fst h)),
         Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (by simpa using congrArg Prod.snd h))⟩⟩

private theorem satLoop_rule {n : ℕ} {State Symbol Γ : Type*} {M : MPDA n State Symbol Γ}
    {states : Array State}
    {ops : List (List (Fin states.size × Fin states.size) ×
      List (Fin states.size × Fin states.size))}
    {r₀ : Vector (Vector Bool states.size) states.size}
    (hround : ∀ r, rSound M states r → rLe r₀ r →
      rSound M states (satRound ops r).reach ∧ rLe r (satRound ops r).reach ∧
      ((satRound ops r).changed = false → (satRound ops r).reach = r) ∧
      M.wellNestedRuleHom (relOf states r) ⊆ relOf states (satRound ops r).reach) :
    ∀ (fuel : ℕ) (r : Vector (Vector Bool states.size) states.size),
      rSound M states r → rLe r₀ r →
      rSound M states (satLoop ops fuel r) ∧
      (M.wellNestedRuleHom^[fuel]) (relOf states r) ⊆ relOf states (satLoop ops fuel r)
  | 0, _, hs, _ => ⟨hs, Set.Subset.rfl⟩
  | fuel + 1, r, hs, hm₀ => by
    obtain ⟨hs', hle', hstay, hstep⟩ := hround r hs hm₀
    dsimp only [satLoop]
    split_ifs with hchg
    · obtain ⟨hsf, hsub⟩ := satLoop_rule hround fuel _ hs' fun u v h => hle' u v (hm₀ u v h)
      exact ⟨hsf, (Function.iterate_succ_apply M.wellNestedRuleHom fuel _).symm ▸
        (M.wellNestedRuleHom.monotone.iterate fuel hstep).trans hsub⟩
    · have hreq := hstay (Bool.eq_false_iff.mpr hchg)
      exact ⟨hs', hreq.symm ▸ (M.wellNestedRuleHom.monotone.iterate (fuel + 1) fun p hp => by
        grind [lfp_wellNestedRuleHom]).trans
        ((Function.iterate_fixed M.wellNestedRuleHom.map_lfp _).le.trans
          (OrderHom.lfp_le _ (hstep.trans (by rw [hreq]))))⟩

private theorem wellNestedFromLists_eq {n : ℕ} {State Symbol Γ : Type*}
    [Fintype State] [DecidableEq State] [Fintype Symbol] [Fintype Γ]
    (M : MPDA n State Symbol Γ) [∀ s μ s', Decidable (M.Tr s μ s')]
    {states : Array State} {syms : Array Symbol} {gammas : List Γ}
    (hmS : (states.toList : Multiset State) = (Finset.univ : Finset State).val)
    (hmA : (syms.toList : Multiset Symbol) = (Finset.univ : Finset Symbol).val)
    (hmG : (gammas : Multiset Γ) = (Finset.univ : Finset Γ).val) :
    wellNestedFromLists M states syms gammas
      (Multiset.coe_nodup.mp (hmS.symm ▸ Finset.univ.nodup)) = M.wellNestedPairs := by
  ext ⟨s, s'⟩
  rw [mem_wellNestedPairs, wellNestedFromLists]
  extract_lets r₀ ops r out
  have hS (x : State) : ∃ u : Fin states.size, states[u.val] = x := by
    simp [Fin.exists_iff, ← Array.mem_iff_getElem, ← Array.mem_toList_iff, ← Multiset.mem_coe, hmS]
  have htr (x y op) : hasOp M syms x op y = true ↔ ∃ a, M.Tr x (a, op) y := by
    simp only [hasOp, ← Array.any_toList, List.any_eq_true, decide_eq_true_eq,
      ← Multiset.mem_coe, hmA, Finset.mem_val, Finset.mem_univ, true_and]
  have hopP (op u v) : (u, v) ∈ opPairs M states syms op ↔
      ∃ a, M.Tr states[u.val] (a, op) states[v.val] := by simp [opPairs, filterPairs, htr]
  have hops_mem (op) : op ∈ ops ↔ ∃ (i : Fin n) (γ : Γ),
      opPairs M states syms (.push i γ) ≠ [] ∧ opPairs M states syms (.pop i γ) ≠ [] ∧
      (opPairs M states syms (.push i γ), opPairs M states syms (.pop i γ)) = op := by
    simp [ops, buildActiveOps, Option.ite_none_left_eq_some, List.isEmpty_iff,
      (by simp [← Multiset.mem_coe, hmG] : ∀ γ, γ ∈ gammas)]
  have hs₀ : rSound M states r₀ := by grind [WellNestedReach.refl, WellNestedReach.nop]
  obtain ⟨hrs, hsub⟩ := satLoop_rule (r₀ := r₀) (ops := ops) (fun r₁ hs₁ hm₀ => by
    obtain ⟨hpp, hppS⟩ := ppPass_iff ops r₁ ⟨r₁, false⟩
    obtain ⟨htt, httS⟩ := transPass_iff _ (ppPass ops r₁ ⟨r₁, false⟩)
    have hsp : rSound M states (ppPass ops r₁ ⟨r₁, false⟩).reach := fun a b hab =>
      ((hpp a b).mp hab).elim (hs₁ a b) fun ⟨op, hop, _, hp, _, hq, hm, ha, hb⟩ =>
        let ⟨i, γ, _, _, he⟩ := (hops_mem op).mp hop
        ha ▸ hb ▸ .pushPop ((hopP (.push i γ) _ _).mp (by simpa [← he] using hp)).choose_spec
          (hs₁ _ _ hm) ((hopP (.pop i γ) _ _).mp (by simpa [← he] using hq)).choose_spec (.refl _)
    refine ⟨fun a b hab => ((htt a b).mp hab).elim (hsp a b) fun ⟨k, h₁, h₂⟩ =>
        let ⟨w₁, hw₁, hr₁⟩ := wellNestedReach_iff.mp (hsp a k h₁)
        let ⟨w₂, hw₂, hr₂⟩ := wellNestedReach_iff.mp (hsp k b h₂)
        wellNestedReach_iff.mpr ⟨w₁ ++ w₂, hw₁.append hw₂, hr₁.comp _ hr₂⟩,
      fun a b hr => (htt a b).mpr (.inl ((hpp a b).mpr (.inl hr))),
      fun hc => (httS hc).2.trans (hppS (httS hc).1).2, ?_⟩
    rintro ⟨x, y⟩ hxy
    obtain ⟨u₁, rfl⟩ := hS x
    rcases hxy with hxy | ⟨a, _, ht, u₂, v₂, hr₂, rfl, rfl⟩ |
      ⟨a, b, i, γ, _, _, _, hp, ⟨u₂, u₃, hr₂₃, rfl, rfl⟩, hq, ⟨u₄, u₅, hr₄₅, rfl, rfl⟩⟩
    · exact ⟨u₁, u₁, (htt _ _).mpr (.inl ((hpp _ _).mpr (.inl (hm₀ _ _ (by simp [r₀]))))), rfl, hxy⟩
    · exact ⟨u₁, v₂, by grind [satRound], rfl, rfl⟩
    · obtain ⟨hpu, hqv⟩ := And.intro ((hopP _ u₁ u₂).mpr ⟨a, hp⟩) ((hopP _ u₃ u₄).mpr ⟨b, hq⟩)
      exact ⟨u₁, u₅, (htt _ _).mpr (.inr ⟨u₄, (hpp _ _).mpr (.inr ⟨_, (hops_mem _).mpr
        ⟨i, γ, List.ne_nil_of_mem hpu, List.ne_nil_of_mem hqv, rfl⟩,
        _, hpu, _, hqv, hr₂₃, rfl, rfl⟩), (hpp _ _).mpr (.inl hr₄₅)⟩), rfl, rfl⟩)
    (states.size * states.size) r₀ hs₀ (fun _ _ h => h)
  have hlen : Fintype.card State = states.size := by simp [Fintype.card, Finset.card_def, ← hmS]
  exact (by simp [out, relOf, filterPairs] : (s, s') ∈ out ↔ (s, s') ∈ relOf states r).trans
    ⟨fun ⟨u, v, hr, _, _⟩ => by grind [hrs u v hr], fun h => hsub <|
      (M.wellNestedRuleHom.monotone.iterate _ bot_le) <| by
        simpa only [← hlen, ← Fintype.card_prod, OrderHom.iterate_card_bot_eq_lfp,
          lfp_wellNestedRuleHom, Set.mem_ofPred_eq] using h⟩

end ComputeImpl

/-- Dense-table early-stopping saturation implementation of `MPDA.wellNestedPairs`, implementing
Algorithm 2 of [AkshayGastinKrishnaRoychowdhury2020] over dense `Fin S` indices and active
`(stack, symbol)` push/pop buckets. -/
def wellNestedPairsImpl [Fintype State] [DecidableEq State] [Fintype Symbol] [Fintype Γ]
    (M : MPDA n State Symbol Γ) [∀ s μ s', Decidable (M.Tr s μ s')] : Finset (State × State) :=
  liftFinset (Finset.univ : Finset State)
    (fun sl hmS =>
      liftFinset (Finset.univ : Finset Symbol)
        (fun al hmA =>
          liftFinset (Finset.univ : Finset Γ)
            (fun gl _ => wellNestedFromLists M sl.toArray al.toArray gl
              (Multiset.coe_nodup.mp (by simpa [hmS] using Finset.univ.nodup)))
            (fun _ _ _ hm₁ hm₂ =>
              (wellNestedFromLists_eq M (by simpa using hmS) (by simpa using hmA) hm₁).trans
                (wellNestedFromLists_eq M (by simpa using hmS) (by simpa using hmA) hm₂).symm))
        (fun _ _ _ hm₁ hm₂ =>
          (liftFinset_eq fun _ hmG =>
            wellNestedFromLists_eq M (by simpa using hmS) (by simpa using hm₁) hmG).trans
            (liftFinset_eq fun _ hmG =>
              wellNestedFromLists_eq M (by simpa using hmS) (by simpa using hm₂) hmG).symm))
    (fun _ _ _ hm₁ hm₂ =>
      (liftFinset_eq fun _ hmA => liftFinset_eq fun _ hmG =>
        wellNestedFromLists_eq M (by simpa using hm₁) (by simpa using hmA) hmG).trans
        (liftFinset_eq fun _ hmA => liftFinset_eq fun _ hmG =>
          wellNestedFromLists_eq M (by simpa using hm₂) (by simpa using hmA) hmG).symm)

/-- Unconditional `@[csimp]` replacement of `MPDA.wellNestedPairs` by `MPDA.wellNestedPairsImpl`. -/
@[csimp] theorem wellNestedPairs_eq_wellNestedPairsImpl :
    @wellNestedPairs = @wellNestedPairsImpl := by
  funext n State Symbol Γ _ _ _ _ M _
  exact (liftFinset_eq fun _ hmS => liftFinset_eq fun _ hmA => liftFinset_eq fun _ hmG =>
    wellNestedFromLists_eq M (by simpa using hmS) (by simpa using hmA) hmG).symm

/-! ## Hole segments -/

/-- An atomic hole segment `(s, α, s')`: a push of `α` from `s`, followed by a well-nested run to
`s'`. The stack of the push is the index of the set `AHSᵢ` that contains the segment. -/
structure AtomicHole (State Γ : Type*) where
  /-- The state where the push starts. -/
  src : State
  /-- The pushed stack symbol. -/
  sym : Γ
  /-- The state where the well-nested run after the push ends. -/
  dst : State
  deriving DecidableEq

/-- Atomic hole segments are in bijection with the triples of their fields. -/
@[expose] def AtomicHole.equivProd (State Γ : Type*) : AtomicHole State Γ ≃ State × Γ × State where
  toFun h := (h.src, h.sym, h.dst)
  invFun := fun (s, γ, s') => ⟨s, γ, s'⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype State] [Fintype Γ] : Fintype (AtomicHole State Γ) :=
  Fintype.ofEquiv _ (AtomicHole.equivProd State Γ).symm

section Holes

variable [Fintype State] [DecidableEq State] [Fintype Symbol] [Fintype Γ]
  (M : MPDA n State Symbol Γ) [∀ s μ s', Decidable (M.Tr s μ s')]

/-- The atomic hole segments `AHSᵢ` of stack `i` (Algorithm 1, lines 5–8, of
[AkshayGastinKrishnaRoychowdhury2020]): the segments `(s, α, s')` such that a push of `α` on stack
`i` from `s`, followed by a well-nested run, reaches `s'`. -/
@[expose] def atomicHoles (i : Fin n) : Finset (AtomicHole State Γ) :=
  let wr := M.wellNestedPairs
  Finset.univ.filter fun h => ∃ (a : Symbol) (s₁ : State), M.Tr h.src (a, .push i h.sym) s₁ ∧
    (s₁, h.dst) ∈ wr

theorem mem_atomicHoles {i : Fin n} {s s' : State} {γ : Γ} :
    ⟨s, γ, s'⟩ ∈ M.atomicHoles i ↔
      ∃ (a : Symbol) (s₁ : State), M.Tr s (a, .push i γ) s₁ ∧ M.WellNestedReach s₁ s' := by
  simp [atomicHoles, mem_wellNestedPairs]

/-- An atomic hole segment is a push of `α` on stack `i` followed by a well-nested run. -/
theorem mem_atomicHoles_iff_mTr {i : Fin n} {s s' : State} {γ : Γ} :
    ⟨s, γ, s'⟩ ∈ M.atomicHoles i ↔ ∃ (a : Symbol) (w : List (Symbol × Op n Γ)),
      WellNested w ∧ M.MTr s ((a, .push i γ) :: w) s' := by
  rw [mem_atomicHoles]
  constructor
  · rintro ⟨a, s₁, ht, hw⟩
    obtain ⟨w, hw, hrun⟩ := wellNestedReach_iff.mp hw
    exact ⟨a, w, hw, .stepL ht hrun⟩
  · rintro ⟨a, w, hw, hrun⟩
    obtain ⟨s₁, ht, hrun⟩ := LTS.MTr.cons_iff.mp hrun
    exact ⟨a, s₁, ht, wellNestedReach_iff.mpr ⟨w, hw, hrun⟩⟩

/-- The hole segments `HSᵢ` of stack `i` (Algorithm 1, line 9): the reflexive-transitive closure of
the atomic hole segments, forgetting the pushed symbols. The source writes `TransitiveClosure`;
the closure must be reflexive, since `AddPop` (Algorithm 4) splits off the only atomic segment of
a hole through a triple `(i, s, s)`. Reflexivity also lets `AddHole` (Algorithm 3) open a hole
`(i, s, s)` without taking a transition, even from a state with no push; such a hole is realized
by the empty factor. -/
@[expose] def holeSegments [DecidableEq Γ] (i : Fin n) : Finset (State × State) :=
  let ahs := M.atomicHoles i
  reflTransGenFinset fun s s' => ∃ γ, ⟨s, γ, s'⟩ ∈ ahs

theorem mem_holeSegments [DecidableEq Γ] {i : Fin n} {s s' : State} :
    (s, s') ∈ M.holeSegments i ↔
      Relation.ReflTransGen (fun s s' => ∃ γ, ⟨s, γ, s'⟩ ∈ M.atomicHoles i) s s' :=
  mem_reflTransGenFinset _

end Holes

/-! ## Lists and the search -/

/-- A hole triple `(i, s, s')` of a list of the search: an open hole of stack `i`, abstracted by a
hole segment from `s` to `s'`. -/
structure HoleTriple (n : ℕ) (State : Type*) where
  /-- The stack of the hole. -/
  stack : Fin n
  /-- The state where the hole starts, the source of its first push. -/
  src : State
  /-- The state where the hole segment ends. -/
  dst : State
  deriving DecidableEq

/-- Hole triples are in bijection with the triples of their fields. -/
@[expose] def HoleTriple.equivProd (n : ℕ) (State : Type*) :
    HoleTriple n State ≃ Fin n × State × State where
  toFun h := (h.stack, h.src, h.dst)
  invFun := fun (i, s, s') => ⟨i, s, s'⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype State] : Fintype (HoleTriple n State) :=
  Fintype.ofEquiv _ (HoleTriple.equivProd n State).symm

/-- A list of the search of Algorithm 1 of [AkshayGastinKrishnaRoychowdhury2020]: the open hole
triples, oldest first, and the last control state. The source's lists also start with the initial
state, which the search does not need. -/
structure HoleList (n : ℕ) (State : Type*) where
  /-- The open hole triples, oldest first. -/
  holes : List (HoleTriple n State)
  /-- The last control state. -/
  last : State
  deriving DecidableEq

/-- Split a list of hole triples at its last triple of stack `i`, `l = pre ++ ⟨i, s, s'⟩ :: post`
where `post` has no triple of stack `i`: the result is `pre`, the endpoints `(s, s')` and `post`.
This is `lastHoleᵢ` of Algorithm 4. -/
@[expose] def splitLastHole (i : Fin n) :
    List (HoleTriple n State) → Option (List (HoleTriple n State) × (State × State) ×
      List (HoleTriple n State))
  | [] => none
  | h :: t =>
    match splitLastHole i t with
    | some (pre, x, post) => some (h :: pre, x, post)
    | none => if h.stack = i then some ([], (h.src, h.dst), t) else none

theorem splitLastHole_eq_some {i : Fin n} :
    ∀ {l pre post : List (HoleTriple n State)} {s s' : State},
      splitLastHole i l = some (pre, (s, s'), post) →
        l = pre ++ ⟨i, s, s'⟩ :: post ∧ ∀ h ∈ post, h.stack ≠ i
  | [], _, _, _, _, h => by simp [splitLastHole] at h
  | ⟨j, a, b⟩ :: t, pre, post, s, s', hs => by
    rcases ht : splitLastHole i t with _ | ⟨pre', ⟨x, x'⟩, post'⟩ <;>
      simp only [splitLastHole, ht, Option.some.injEq, Prod.mk.injEq] at hs
    · split_ifs at hs with hi
      obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := hs
      subst hi
      exact ⟨rfl, splitLastHole_none_of_mem ht⟩
    · obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := hs
      obtain ⟨rfl, hpost⟩ := splitLastHole_eq_some ht
      exact ⟨rfl, hpost⟩
where
  /-- If `splitLastHole` fails, no triple has stack `i`. -/
  splitLastHole_none_of_mem {i : Fin n} : ∀ {l : List (HoleTriple n State)},
      splitLastHole i l = none → ∀ h ∈ l, h.stack = i → False
    | [], _, _, hh, _ => by simp at hh
    | h :: t, hs, h', hh', hi => by
      rcases ht : splitLastHole i t with _ | ⟨pre', x', post'⟩ <;>
        simp only [splitLastHole, ht, reduceCtorEq] at hs
      split_ifs at hs with hhi
      rcases List.mem_cons.mp hh' with rfl | hh'
      · exact hhi hi
      · exact splitLastHole_none_of_mem ht h' hh' hi

section Search

variable [Fintype State] [DecidableEq State] [Fintype Symbol] [Fintype Γ] [DecidableEq Γ]
  (M : MPDA n State Symbol Γ) [∀ s μ s', Decidable (M.Tr s μ s')]

/-- `AddHoleᵢ` (Algorithm 3 of [AkshayGastinKrishnaRoychowdhury2020]): extend the list with a hole
segment of stack `i` that starts at its last state. Since `HSᵢ` is reflexive here, this includes
the empty hole `(i, s, s)` at the last state `s`, opened without a transition. -/
@[expose] def addHole (i : Fin n) (μ : HoleList n State) : Finset (HoleList n State) :=
  ((M.holeSegments i).filter fun p => p.1 = μ.last).image fun p =>
    ⟨μ.holes ++ [⟨i, p.1, p.2⟩], p.2⟩

/-- `AddPopᵢ` (Algorithm 4): a pop from stack `i` at the last state that matches the last pending
push of the last open hole `(i, s₁, s₃)` of stack `i`. The hole splits into a hole segment
`(i, s₁, s₂)` and an atomic hole segment `(s₂, α, s₃)` pushing `α`, the pop of `α` leads to `s'`,
and a well-nested run continues to `s''`. The hole shrinks to `(i, s₁, s₂)`; when `s₁ = s₂` it may
also be removed. Without an open hole of stack `i` there is no successor. -/
@[expose] def addPop (i : Fin n) (μ : HoleList n State) : Finset (HoleList n State) :=
  match splitLastHole i μ.holes with
  | none => ∅
  | some (pre, (s₁, s₃), post) =>
    let hs := M.holeSegments i
    let ahs := M.atomicHoles i
    let wr := M.wellNestedPairs
    let ok : State × Γ × State × State → Prop := fun (s₂, γ, s', s'') =>
      (s₁, s₂) ∈ hs ∧ ⟨s₂, γ, s₃⟩ ∈ ahs ∧ (∃ b, M.Tr μ.last (b, .pop i γ) s') ∧ (s', s'') ∈ wr
    (Finset.univ.filter ok).image (fun (s₂, _, _, s'') => ⟨pre ++ ⟨i, s₁, s₂⟩ :: post, s''⟩) ∪
      ((Finset.univ.filter fun t => ok t ∧ t.1 = s₁).image fun (_, _, _, s'') => ⟨pre ++ post, s''⟩)

/-- The children of a list in the search: holes while fewer than `K` are open, and pops. -/
@[expose] def successors (K : ℕ) (μ : HoleList n State) : Finset (HoleList n State) :=
  (if μ.holes.length < K then Finset.univ.biUnion fun i => M.addHole i μ else ∅) ∪
    Finset.univ.biUnion fun i => M.addPop i μ

/-- The worklist loop of Algorithm 1: add the new children of the lists to do, until there are
none, or the fuel runs out. -/
@[expose] def explore (K : ℕ) :
    ℕ → Finset (HoleList n State) → Finset (HoleList n State) → Finset (HoleList n State)
  | 0, visited, _ => visited
  | k + 1, visited, todo =>
    if todo = ∅ then visited else
      let new := todo.biUnion (M.successors K) \ visited
      explore K k (visited ∪ new) new

/-- The initial lists of the repaired search: a state reached from an initial state by a
well-nested run, and no holes. The search as printed starts from the initial state itself (line
10 of Algorithm 1), and so misses runs whose first hole push follows a nonempty well-nested
factor. -/
@[expose] def initialLists [DecidablePred (· ∈ M.start)] : Finset (HoleList n State) :=
  (Finset.univ.filter fun s => ∃ s₀, s₀ ∈ M.start ∧ (s₀, s) ∈ M.wellNestedPairs).image
    fun s => ⟨[], s⟩

/-- A bound on the number of lists with at most `K` holes, used as the fuel of the search. -/
@[expose] def listBound (n : ℕ) (State : Type*) [Fintype State] (K : ℕ) : ℕ :=
  (n * Fintype.card State ^ 2 + 1) ^ K * Fintype.card State + 1

/-- The search of Algorithm 1 from the lists `init`: `true` when no list reached without open
holes reaches an accepting state through a well-nested run. The source checks the initial state
before the loop (line 3) and each new list obtained by a pop (line 25); both checks are this
one. -/
@[expose] def isEmptyFrom [DecidablePred (· ∈ M.accept)] (init : Finset (HoleList n State))
    (K : ℕ) : Bool :=
  decide (¬∃ μ ∈ M.explore K (listBound n State K) init init,
    μ.holes = [] ∧ ∃ f ∈ (Finset.univ.filter (· ∈ M.accept)), (μ.last, f) ∈ M.wellNestedPairs)

/-- **Repaired Algorithm 1** of [AkshayGastinKrishnaRoychowdhury2020]. It differs from the
printed algorithm in two ways: the search starts from the states reached from an initial state by
a well-nested run (`initialLists`), not from the initial state alone; and `HSᵢ` is the
reflexive-transitive closure of `AHSᵢ` (`holeSegments`). -/
@[expose] def isEmpty [DecidablePred (· ∈ M.start)] [DecidablePred (· ∈ M.accept)] (K : ℕ) :
    Bool :=
  M.isEmptyFrom M.initialLists K

end Search

/-! ## The search computes the reachable lists -/

section Reach

variable [Fintype State] [DecidableEq State] [Fintype Symbol] [Fintype Γ] [DecidableEq Γ]
  (M : MPDA n State Symbol Γ) [∀ s μ s', Decidable (M.Tr s μ s')]

/-- The lists the search of Algorithm 1 reaches from the lists `init`: closed under
`successors`. -/
inductive Reachable (K : ℕ) (init : Finset (HoleList n State)) : HoleList n State → Prop where
  | init {μ : HoleList n State} : μ ∈ init → Reachable K init μ
  | step {μ ν : HoleList n State} : Reachable K init μ → ν ∈ M.successors K μ →
    Reachable K init ν

variable {M}

omit [DecidableEq Γ] in
theorem mem_initialLists [DecidablePred (· ∈ M.start)] {μ : HoleList n State} :
    μ ∈ M.initialLists ↔
      μ.holes = [] ∧ ∃ s₀ ∈ M.start, (s₀, μ.last) ∈ M.wellNestedPairs := by
  obtain ⟨holes, last⟩ := μ
  simp [initialLists, eq_comm, and_comm]

theorem length_holes_le_of_mem_successors {K : ℕ} {μ ν : HoleList n State}
    (hμ : μ.holes.length ≤ K) (hν : ν ∈ M.successors K μ) : ν.holes.length ≤ K := by
  simp only [successors, Finset.mem_union] at hν
  rcases hν with hν | hν
  · split_ifs at hν with hK
    · obtain ⟨i, -, hν⟩ := Finset.mem_biUnion.mp hν
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hν
      simp only [List.length_append, List.length_singleton]
      omega
    · simp at hν
  · obtain ⟨i, -, hν⟩ := Finset.mem_biUnion.mp hν
    unfold addPop at hν
    rcases hs : splitLastHole i μ.holes with _ | ⟨pre, ⟨s₁, s₃⟩, post⟩
    · simp [hs] at hν
    · obtain ⟨hl, -⟩ := splitLastHole_eq_some hs
      rw [hl] at hμ
      simp only [hs, Finset.mem_union, Finset.mem_image] at hν
      rcases hν with ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ <;>
        simp only [List.length_append, List.length_cons] at hμ ⊢ <;> omega

theorem Reachable.length_le {K : ℕ} {init : Finset (HoleList n State)}
    (hinit : ∀ μ ∈ init, μ.holes = []) {μ : HoleList n State} (h : M.Reachable K init μ) :
    μ.holes.length ≤ K := by
  induction h with
  | init hμ => simp [hinit _ hμ]
  | step _ hν ih => exact length_holes_le_of_mem_successors ih hν

/-- The lists with at most `K` holes, as a finite set. -/
private noncomputable def listsUpTo (n : ℕ) (State : Type*) [Fintype State] [DecidableEq State]
    (K : ℕ) : Finset (HoleList n State) :=
  ((ForMathlib.List.listsUpTo (Finset.univ : Finset (HoleTriple n State)).toList K).toFinset ×ˢ
    (Finset.univ : Finset State)).image fun p => ⟨p.1, p.2⟩

private theorem mem_listsUpTo_of_length_le {K : ℕ} {μ : HoleList n State}
    (h : μ.holes.length ≤ K) : μ ∈ listsUpTo n State K := by
  refine Finset.mem_image.mpr ⟨(μ.holes, μ.last), ?_, rfl⟩
  simp [mem_listsUpTo, h]

private theorem card_listsUpTo_le_length_mul (K : ℕ) :
    (listsUpTo n State K).card ≤
      (ForMathlib.List.listsUpTo (Finset.univ : Finset (HoleTriple n State)).toList K).length *
        Fintype.card State := by
  unfold listsUpTo
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_univ]
  exact Nat.mul_le_mul_right _ (List.toFinset_card_le _)

omit [DecidableEq State] in
private theorem length_toList_holeTriple :
    (Finset.univ : Finset (HoleTriple n State)).toList.length =
      n * Fintype.card State ^ 2 := by
  simp [Fintype.card_congr (HoleTriple.equivProd n State), Fintype.card_prod, pow_two]

private theorem card_listsUpTo_le (K : ℕ) :
    (listsUpTo n State K).card + 1 ≤ listBound n State K := by
  unfold listBound
  refine Nat.add_le_add_right
    ((card_listsUpTo_le_length_mul (n := n) (State := State) K).trans ?_) 1
  refine Nat.mul_le_mul_right _ ((length_listsUpTo_le _ _).trans ?_)
  rw [length_toList_holeTriple]

/-- A set of lists that contains the initial lists, is closed under `successors` and only contains
reachable lists is the set of reachable lists. -/
private theorem mem_iff_reachable_of_closed {K : ℕ} {init visited : Finset (HoleList n State)}
    (hreach : ∀ μ ∈ visited, M.Reachable K init μ) (hinit : init ⊆ visited)
    (hclosed : ∀ μ ∈ visited, M.successors K μ ⊆ visited) (μ : HoleList n State) :
    μ ∈ visited ↔ M.Reachable K init μ := by
  refine ⟨hreach μ, fun h => ?_⟩
  induction h with
  | init hμ => exact hinit hμ
  | step _ hν ih => exact hclosed _ ih hν

/-- The worklist loop returns the reachable lists, as long as the fuel exceeds the number of lists
that could still be added while work remains. -/
private theorem mem_explore_iff {K : ℕ} {init : Finset (HoleList n State)}
    (hinit₀ : ∀ μ ∈ init, μ.holes = []) (f : ℕ) :
    ∀ (visited todo : Finset (HoleList n State)),
      (∀ μ ∈ visited, M.Reachable K init μ) → todo ⊆ visited → init ⊆ visited →
      (∀ μ ∈ visited, μ ∉ todo → M.successors K μ ⊆ visited) →
      (todo.Nonempty → (listsUpTo n State K).card < f + visited.card) →
      ∀ μ, μ ∈ M.explore K f visited todo ↔ M.Reachable K init μ := by
  induction f with
  | zero =>
    intro visited todo hreach htodo hinit hclosed hfuel μ
    rcases Finset.eq_empty_or_nonempty todo with rfl | hne
    · exact mem_iff_reachable_of_closed hreach hinit
        (fun ν hν => hclosed ν hν (Finset.notMem_empty _)) μ
    · have hcard : visited.card ≤ (listsUpTo n State K).card := Finset.card_le_card
        fun ν hν => mem_listsUpTo_of_length_le ((hreach ν hν).length_le hinit₀)
      have := hfuel hne
      omega
  | succ f ih =>
    intro visited todo hreach htodo hinit hclosed hfuel μ
    unfold explore
    split_ifs with hempty
    · subst hempty
      exact mem_iff_reachable_of_closed hreach hinit
        (fun ν hν => hclosed ν hν (Finset.notMem_empty _)) μ
    · set new := todo.biUnion (M.successors K) \ visited with hnew
      refine ih (visited ∪ new) new ?_ Finset.subset_union_right
        (hinit.trans Finset.subset_union_left) ?_ ?_ μ
      · intro ν hν
        rcases Finset.mem_union.mp hν with hν | hν
        · exact hreach ν hν
        · obtain ⟨hν, -⟩ := Finset.mem_sdiff.mp hν
          obtain ⟨ρ, hρ, hν⟩ := Finset.mem_biUnion.mp hν
          exact .step (hreach ρ (htodo hρ)) hν
      · intro ρ hρ hρnew ν hν
        rcases Finset.mem_union.mp hρ with hρ | hρ
        · by_cases hρt : ρ ∈ todo
          · by_cases hνv : ν ∈ visited
            · exact Finset.mem_union_left _ hνv
            · exact Finset.mem_union_right _
                (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨ρ, hρt, hν⟩, hνv⟩)
          · exact Finset.mem_union_left _ (hclosed ρ hρ hρt hν)
        · exact absurd hρ hρnew
      · intro hne
        rw [Finset.card_union_of_disjoint Finset.disjoint_sdiff]
        have := hfuel (Finset.ne_empty_iff_nonempty.mp hempty)
        have hpos := hne.card_pos
        rw [hnew] at hpos
        omega

/-- The search of Algorithm 1 returns exactly the reachable lists: the fuel `listBound` is never
exhausted. -/
theorem mem_explore {K : ℕ} {init : Finset (HoleList n State)}
    (hinit : ∀ μ ∈ init, μ.holes = []) {μ : HoleList n State} :
    μ ∈ M.explore K (listBound n State K) init init ↔ M.Reachable K init μ := by
  refine mem_explore_iff hinit _ _ _ (fun ν hν => .init hν) subset_rfl subset_rfl
    (fun ν hν hνt => absurd hν hνt) (fun _ => ?_) μ
  · have := card_listsUpTo_le (n := n) (State := State) K
    omega

/-! ## The size of the search

The complexity paragraph after Theorem 1 of [AkshayGastinKrishnaRoychowdhury2020] (printed p. 10)
bounds the running time by the number of lists the search may generate, times the work per list.
Whenever `2 ≤ n |S|²`, there are fewer than
`|S| (n |S|²) ^ (K + 1) = |S| ^ (2 * K + 3) * n ^ (K + 1)` lists with at most `K` holes, so the
search visits at most `|S| ^ (2 * K + 3) * n ^ (K + 1)` lists; the printed bound can fail only in
the degenerate range `n |S|² ≤ 1` (for `n = |S| = 1` and `K ≥ 1`, there are `K + 1` lists with at
most `K` holes against the printed bound `1`, and for `n = 0`, `|S| ≥ 1`, and nonempty `init`, the
printed bound is `0`; it still holds when `n = |S| = 1, K = 0` or `|S| = 0`). Each list also has at
most `n (|S|² + 2 |S|)` children under `AddHole` and `AddPop`. -/

/-- **The number of lists of the search**: whenever `2 ≤ n * |S|²`, the search visits at most
`|S| ^ (2 * K + 3) * n ^ (K + 1)` lists, matching the list count in the complexity paragraph after
Theorem 1 of [AkshayGastinKrishnaRoychowdhury2020] (printed p. 10). The hypothesis
`2 ≤ n * |S|²` excludes only the degenerate range `n * |S|² ≤ 1` where the printed bound can fail
(for `n = |S| = 1` and `K ≥ 1`, there are `K + 1` lists with at most `K` holes against the printed
bound `1`; for `n = 0`, `|S| ≥ 1`, and nonempty `init`, the printed bound is `0`; it still holds
when `n = |S| = 1, K = 0` or `|S| = 0`). -/
theorem card_explore_le {K : ℕ} {init : Finset (HoleList n State)}
    (hinit : ∀ μ ∈ init, μ.holes = []) (h : 2 ≤ n * Fintype.card State ^ 2) :
    (M.explore K (listBound n State K) init init).card ≤
      Fintype.card State ^ (2 * K + 3) * n ^ (K + 1) := by
  have hsub : M.explore K (listBound n State K) init init ⊆ listsUpTo n State K := fun μ hμ =>
    mem_listsUpTo_of_length_le ((mem_explore hinit).mp hμ |>.length_le hinit)
  have hlt : (ForMathlib.List.listsUpTo (Finset.univ : Finset (HoleTriple n State)).toList K).length
      < (n * Fintype.card State ^ 2) ^ (K + 1) := by
    have hlen : 2 ≤ (Finset.univ : Finset (HoleTriple n State)).toList.length := by
      rwa [length_toList_holeTriple]
    simpa only [length_toList_holeTriple] using length_listsUpTo_lt_pow hlen K
  calc (M.explore K (listBound n State K) init init).card
      ≤ (listsUpTo n State K).card := Finset.card_le_card hsub
    _ ≤ (ForMathlib.List.listsUpTo (Finset.univ : Finset (HoleTriple n State)).toList K).length *
          Fintype.card State := card_listsUpTo_le_length_mul (n := n) (State := State) K
    _ ≤ (n * Fintype.card State ^ 2) ^ (K + 1) * Fintype.card State :=
          Nat.mul_le_mul_right _ hlt.le
    _ = Fintype.card State ^ (2 * K + 3) * n ^ (K + 1) := by
          rw [mul_pow, ← pow_mul, mul_assoc, ← pow_succ, mul_comm]
          have hexp : 2 * (K + 1) + 1 = 2 * K + 3 := by omega
          rw [hexp]

theorem card_addHole_le (i : Fin n) (μ : HoleList n State) :
    (M.addHole i μ).card ≤ Fintype.card State := by
  calc (M.addHole i μ).card
      ≤ (Finset.univ.image fun t : State => (⟨μ.holes ++ [⟨i, μ.last, t⟩], t⟩ :
          HoleList n State)).card := by
        refine Finset.card_le_card fun ν hν => ?_
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hν
        obtain ⟨-, hp⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, by rw [← hp]⟩
    _ ≤ Fintype.card State := Finset.card_image_le.trans (by rw [Finset.card_univ])

theorem card_addPop_le (i : Fin n) (μ : HoleList n State) :
    (M.addPop i μ).card ≤ Fintype.card State ^ 2 + Fintype.card State := by
  unfold addPop
  split
  · simp
  next pre s₁ s₃ post _ =>
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · calc _ ≤ (Finset.univ.image fun p : State × State =>
              (⟨pre ++ ⟨i, s₁, p.1⟩ :: post, p.2⟩ : HoleList n State)).card := by
            refine Finset.card_le_card fun ν hν => ?_
            obtain ⟨⟨s₂, γ, s', s''⟩, -, rfl⟩ := Finset.mem_image.mp hν
            exact Finset.mem_image.mpr ⟨(s₂, s''), Finset.mem_univ _, rfl⟩
        _ ≤ Fintype.card State ^ 2 := Finset.card_image_le.trans
            (by rw [Finset.card_univ, Fintype.card_prod, pow_two])
    · calc _ ≤ (Finset.univ.image fun s'' : State =>
              (⟨pre ++ post, s''⟩ : HoleList n State)).card := by
            refine Finset.card_le_card fun ν hν => ?_
            obtain ⟨⟨s₂, γ, s', s''⟩, -, rfl⟩ := Finset.mem_image.mp hν
            exact Finset.mem_image.mpr ⟨s'', Finset.mem_univ _, rfl⟩
        _ ≤ Fintype.card State := Finset.card_image_le.trans (by rw [Finset.card_univ])

/-- **The children of a list**: a list has at most `n (|S|² + 2 |S|)` children in the search. -/
theorem card_successors_le (K : ℕ) (μ : HoleList n State) :
    (M.successors K μ).card ≤
      n * (Fintype.card State ^ 2 + 2 * Fintype.card State) := by
  set c := Fintype.card State
  have hhole : (if μ.holes.length < K then Finset.univ.biUnion fun i => M.addHole i μ
      else ∅).card ≤ n * c := by
    split_ifs
    · simpa using Finset.card_biUnion_le_card_mul Finset.univ (fun i => M.addHole i μ) c
        fun i _ => M.card_addHole_le i μ
    · simp
  have hpop : (Finset.univ.biUnion fun i => M.addPop i μ).card ≤ n * (c ^ 2 + c) := by
    simpa using Finset.card_biUnion_le_card_mul Finset.univ (fun i => M.addPop i μ) (c ^ 2 + c)
      fun i _ => M.card_addPop_le i μ
  have heq : n * (c ^ 2 + 2 * c) = n * c + n * (c ^ 2 + c) := by
    rw [Nat.two_mul, ← Nat.add_assoc, Nat.mul_add n (c ^ 2 + c) c, Nat.add_comm]
  rw [heq]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hhole hpop)

end Reach

end Cslib.Automata.MPDA
