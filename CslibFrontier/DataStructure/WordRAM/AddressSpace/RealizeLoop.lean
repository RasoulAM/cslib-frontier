/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import CslibFrontier.Computability.WordRAM.Realization.Wire
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Realize
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.StoreTriple
public import Mathlib.Algebra.BigOperators.Fin
import CslibFrontier.Computability.WordRAM.AddressSpace.LiftReadOnly
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Computability.WordRAM.Realization.Structure
import CslibFrontier.Computability.WordRAM.Realization.SubSatProg

/-!
# Guarded While Loops and Bounded Range Folds for `Store.Realizes`

This module adds ghost-fueled `while` loops (`whileFuel`) and indexed accumulator folds
(`forRangeFold`, defined via `whileFuel`) over multi-port `Store.Prog` clients, together with
paired `StoreTriple` and safety induction rules, peak-frontier bounds, and uniform width-blind
`Store.Realizes` certificates.

The fuel function `fuel : δ × α → ℕ` in `Realizes.whileFuel` is never stored in a machine register,
so it may exceed `2 ^ w` (for example, when bounding recursive stack walkers whose worst-case step
count is exponential in depth). `Realizes.whileFuel` and `Realizes.whileFuel₀` are polymorphic in
the basis `B` and reuse `copyBank` lifted port-freely via `Code.ofCodeRegOnly` inside
`AddressSpace.Code.loop`. `Realizes.forRangeFold` and `Realizes.forRangeFold₀` run on `Basis.exact`
and remain valid at `w = 0` (where `Fits 0 n` forces `n = 0` and the loop exits before incrementing
the index). All definitions and results are original library infrastructure.

## Main definitions

* `Cslib.DataStructure.WordRAM.AddressSpace.Store.whileFuel`: ghost-fueled guarded loop over
  `Store.Prog`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.whileSafe`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.whileWork`: stepwise safety (including fuel
  sufficiency) and accumulated non-store work for `whileFuel`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.forRangeFold`: indexed accumulator fold over
  `0, 1, ..., n - 1`, implemented via `whileFuel`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.forRangeFoldSafe`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.forRangeFoldWork`: stepwise safety and accumulated
  non-store work for `forRangeFold`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.satSubProg`: guarded saturating subtraction
  `(a, b) ↦ a - b` on `Store.Prog`.

## Main results

* `Cslib.DataStructure.WordRAM.AddressSpace.Store.whileFuel_storeTriple`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.whileFuel_peak_le`: paired `whileSafe` and
  `StoreTriple` rule (with decreasing rank and cost potential) and peak-frontier bound.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.whileFuel`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.whileFuel₀`: general-work and zero-work
  (at least one store operation per safe iteration) realizations of `whileFuel`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.forRangeFold_storeTriple_sum`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.forRangeFold_storeTriple`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.forRangeFold_peak_le`: per-step and uniform-cost
  paired `StoreTriple` rules and peak-frontier bound for `forRangeFold`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.forRangeFoldWork_le_sum`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.forRangeFoldWork_le`: per-step and uniform upper
  bounds on `forRangeFoldWork` for callers of `Realizes.forRangeFold`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.forRangeFold`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.forRangeFold₀`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.Realizes.satSub`: general-work and zero-work
  exact-basis realizations of `forRangeFold` and `satSubProg`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.storeWire`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.storePureUnit`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.storePureConst`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.storeBind₀`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.storeCallWith`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.storeBranchLt`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.storeBranchEqConst`: generic zero-work
  `Store.Realizes` wiring, pure, sequencing, and branching combinators over `WordEncoding`.

## Implementation notes

Thin base-case, `StoreTriple`, and `satSubProg` helpers:
`Cslib.DataStructure.WordRAM.AddressSpace.Store.whileFuel_of_not` (immediate exit when the guard is
false), `Cslib.DataStructure.WordRAM.AddressSpace.Store.forRangeFoldWork_zero` (zero work for an
empty range), `Cslib.DataStructure.WordRAM.AddressSpace.Store.storeTriple_bind_same`
(single-footprint sequential `StoreTriple` bind),
`Cslib.DataStructure.WordRAM.AddressSpace.Store.storeTriple_bind_client`
(width-zero client-state `StoreTriple` bind),
`Cslib.DataStructure.WordRAM.AddressSpace.Store.post_of_storeTriple`
(width-zero postcondition extraction),
`Cslib.DataStructure.WordRAM.AddressSpace.Store.peak_bind_pure`
(trailing `pure ∘ f` preserves `peak`), and
`Cslib.DataStructure.WordRAM.AddressSpace.Store.satSubProg_eq`.
-/

public section

namespace Cslib.DataStructure.WordRAM.AddressSpace.Store

open Cslib.WordRAM
  (AddressSpaceSig AddressSpaceStore Basis Cond Fits copyBank copyBank_execBounded)
open Cslib.WordRAM.AddressSpace (Code CodeExecPeak Data)
open Cslib.WordRAM.Realization (WordEncoding Wire appendWords test)
open scoped BigOperators

universe u

/-! ## Ghost-fueled guarded loops -/

section WhileSource

variable {ι : Type u} {σ : AddressSpaceSig ι} {δ α : Type}
  (guard : δ → α → Prop) [∀ d a, Decidable (guard d a)]
  (body : δ × α → Prog σ α)

/-- Execute `body (d, a)` repeatedly while `guard d a` holds, stopping after at most `fuel`
iterations. The fuel bound is a ghost parameter and is never stored in a machine register by
`Realizes.whileFuel`. -/
@[expose] def whileFuel (d : δ) : ℕ → α → Prog σ α
  | 0, a => pure a
  | n + 1, a =>
    if guard d a then (body (d, a)).bind (whileFuel d n) else pure a

/-- Stepwise safety and fuel-sufficiency predicate for `whileFuel`: every executed iteration
satisfies `safe` along the width-`0` deterministic run, and `guard` is false before fuel runs
out. -/
@[expose] def whileSafe [DecidableEq ι]
    (safe : ℕ → δ × α → AddressSpaceStore ι → Prop) (w : ℕ) (d : δ) :
    ℕ → α → AddressSpaceStore ι → Prop
  | 0, a, _ => ¬guard d a
  | n + 1, a, s =>
    if guard d a then
      safe w (d, a) s ∧
        whileSafe safe w d n
          ((spec σ 0).clientResult s (body (d, a)))
          ((spec σ 0).clientState s (body (d, a)))
    else True

/-- Accumulated non-store work of `whileFuel`, charging `work (d, a) s + 1` per executed iteration
to cover loop-control and state-copy overhead. -/
@[expose] def whileWork [DecidableEq ι]
    (work : δ × α → AddressSpaceStore ι → ℕ) (d : δ) :
    ℕ → α → AddressSpaceStore ι → ℕ
  | 0, _, _ => 0
  | n + 1, a, s =>
    if guard d a then
      work (d, a) s +
        whileWork work d n
          ((spec σ 0).clientResult s (body (d, a)))
          ((spec σ 0).clientState s (body (d, a))) + 1
    else 0

/-- `whileFuel` returns `a` immediately at any fuel when `guard d a` is false. -/
theorem whileFuel_of_not (d : δ) (n : ℕ) (a : α) (hg : ¬guard d a) :
    whileFuel guard body d n a = pure a := by
  cases n with
  | zero => rfl
  | succ _ =>
    dsimp only [whileFuel]
    exact ite_eq_right hg

end WhileSource

private theorem clientState_frontier_le_peak {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {α : Type} (p : Prog σ α) (s : AddressSpaceStore ι) (t : ι) :
    ((spec σ 0).clientState s p t).frontier ≤ peak p s t := by
  induction p generalizing s with
  | pure _ => exact le_rfl
  | liftBind o k ih => exact (ih (step s o).2 (step s o).1).trans (Nat.le_max_right _ _)

/-- Trailing `pure ∘ f` preserves `peak`. -/
theorem peak_bind_pure {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {α β : Type} (p : Prog σ α) (f : α → β) (s : AddressSpaceStore ι) (q : ι) :
    peak (p >>= fun x => pure (f x)) s q = peak p s q := by
  change peak (p.bind fun x => pure (f x)) s q = peak p s q
  rw [peak_bind]
  exact Nat.max_eq_left (clientState_frontier_le_peak p s q)

/-- Fixed-footprint sequential `StoreTriple` composition. -/
theorem storeTriple_bind_same {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {α β : Type} {w : ℕ} {s : AddressSpaceStore ι} {p : Prog σ α} {q : α → Prog σ β}
    {c₁ c₂ c : ℕ} {F : StoreFootprint ι} {R : α → AddressSpaceStore ι → Prop}
    {Q : β → AddressSpaceStore ι → Prop}
    (hp : StoreTriple w s p c₁ F R)
    (hq : ∀ a s', R a s' → StoreTriple w s' (q a) c₂ F Q) (hc : c₁ + c₂ ≤ c) :
    StoreTriple w s (p >>= q) c F Q :=
  hp.bind hq (fun _ => Set.Subset.rfl) Set.Subset.rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl hc

/-- Sequential composition of `StoreTriple`s where the continuation starts from the width-zero
client state of the first `Unit`-returning stage. -/
theorem storeTriple_bind_client {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {α : Type} {w c₁ c₂ : ℕ} {s : AddressSpaceStore ι} {p₁ : Prog σ Unit} {p₂ : Prog σ α}
    {F : StoreFootprint ι} {Q₁ : Unit → AddressSpaceStore ι → Prop}
    {Q₂ : α → AddressSpaceStore ι → Prop}
    (h₁ : StoreTriple w s p₁ c₁ F Q₁)
    (h₂ : StoreTriple w ((spec σ 0).clientState s p₁) p₂ c₂ F Q₂) :
    StoreTriple w s (p₁ >>= fun _ => p₂) (c₁ + c₂) F Q₂ := by
  obtain ⟨hv₁, hc₁, hm₁, -⟩ := storeTriple_iff.mp h₁
  obtain ⟨hv₂, hc₂, hm₂, hq₂⟩ := storeTriple_iff.mp h₂
  rw [← clientState_width w p₁ s] at hv₂ hm₂ hq₂
  refine storeTriple_iff.mpr
    ⟨(validHistory_bind w p₁ (fun _ => p₂) s).mpr ⟨hv₁, hv₂⟩, ?_, ?_, ?_⟩
  · change cost (p₁.bind fun _ => p₂) s ≤ c₁ + c₂
    rw [cost_bind]
    exact Nat.add_le_add hc₁ hc₂
  · rw [StateTransitionSpec.clientState_bind]
    exact hm₁.trans hm₂
  · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind]
    exact hq₂

/-- Extract the width-zero postcondition from a `StoreTriple`. -/
theorem post_of_storeTriple {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {α : Type} {w c : ℕ} {s : AddressSpaceStore ι} {p : Prog σ α}
    {F : StoreFootprint ι} {P : α → AddressSpaceStore ι → Prop}
    (ht : StoreTriple (σ := σ) w s p c F P) :
    P ((spec σ 0).clientResult s p) ((spec σ 0).clientState s p) := by
  have hq := (storeTriple_iff.mp ht).2.2.2
  rw [clientResult_width, clientState_width] at hq
  exact hq

/-- Guarded saturating subtraction `(a, b) ↦ a - b` on `Store.Prog`. -/
@[expose] def satSubProg {ι : Type u} {σ : AddressSpaceSig ι} (x : ℕ × ℕ) : Prog σ ℕ :=
  if x.2 < x.1 then pure (x.1 - x.2) else pure 0

/-- Simplification of `satSubProg (a, b)` to `pure (a - b)`. -/
theorem satSubProg_eq {ι : Type u} {σ : AddressSpaceSig ι} (a b : ℕ) :
    satSubProg (σ := σ) (a, b) = pure (a - b) := by
  by_cases h : b < a
  · simp only [satSubProg, ite_eq_left h]
  · simp only [satSubProg, ite_eq_right h, Nat.sub_eq_zero_of_le (Nat.le_of_not_lt h)]

private theorem whileFuel_storeTriple_aux {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {δ α : Type} {guard : δ → α → Prop} [∀ d a, Decidable (guard d a)]
    {body : δ × α → Prog σ α} {safe : ℕ → δ × α → AddressSpaceStore ι → Prop}
    {w : ℕ} {F : StoreFootprint ι} {d : δ} {s₀ : AddressSpaceStore ι}
    (inv : α → AddressSpaceStore ι → Prop) (rank pot : α → AddressSpaceStore ι → ℕ)
    (hstep : ∀ a s, inv a s → ModifiesStore F s₀ s → guard d a →
      safe w (d, a) s ∧
        ∃ c, StoreTriple w s (body (d, a)) c F fun a' s' =>
          inv a' s' ∧ rank a' s' < rank a s ∧ c + pot a' s' ≤ pot a s) :
    ∀ (n : ℕ) {a : α} {s : AddressSpaceStore ι},
      inv a s → ModifiesStore F s₀ s → rank a s ≤ n →
      whileSafe guard body safe w d n a s ∧
        StoreTriple w s (whileFuel guard body d n a) (pot a s) F
          (fun a' s' => inv a' s' ∧ ¬guard d a') := by
  intro n
  induction n with
  | zero =>
    intro a s hi hm hrank
    have hg : ¬guard d a := by
      intro hg
      obtain ⟨_, c, htr⟩ := hstep a s hi hm hg
      obtain ⟨_, _, _, _, hlt, _⟩ := htr.exists_post
      omega
    exact ⟨hg, (StoreTriple.pure ⟨hi, hg⟩).mono (Nat.zero_le _)
      (fun _ => Set.Subset.rfl) Set.Subset.rfl fun _ _ _ h => h⟩
  | succ n ih =>
    intro a s hi hm hrank
    by_cases hg : guard d a
    · obtain ⟨hsafe, c, htr⟩ := hstep a s hi hm hg
      obtain ⟨hv₁, hc₁, hm₁, hi', hlt, hpot⟩ := storeTriple_iff.mp htr
      rw [clientState_width] at hm₁
      rw [clientResult_width, clientState_width] at hi' hlt hpot
      obtain ⟨hs₂, htr₂⟩ := ih hi' (hm.trans hm₁) (by omega)
      obtain ⟨hv₂, hc₂, hm₂, hQ⟩ := storeTriple_iff.mp htr₂
      refine ⟨?_, ?_⟩
      · dsimp only [whileSafe]
        rw [ite_eq_left hg]
        exact ⟨hsafe, hs₂⟩
      · dsimp only [whileFuel]
        rw [ite_eq_left hg]
        refine storeTriple_iff.mpr ⟨(validHistory_bind w (body (d, a)) _ s).mpr ⟨hv₁, ?_⟩,
          ?_, ?_, ?_⟩
        · rwa [clientState_width, clientResult_width]
        · rw [cost_bind]
          omega
        · rw [PFunctor.FreeM.bind_eq_bind, StateTransitionSpec.clientState_bind]
          rw [clientState_width w (body (d, a)) s, clientResult_width w (body (d, a)) s]
          exact hm₁.trans hm₂
        · rw [PFunctor.FreeM.bind_eq_bind, StateTransitionSpec.clientResult_bind,
            StateTransitionSpec.clientState_bind]
          rw [clientState_width w (body (d, a)) s, clientResult_width w (body (d, a)) s]
          exact hQ
    · refine ⟨?_, ?_⟩
      · dsimp only [whileSafe]
        rw [ite_eq_right hg]
        trivial
      · dsimp only [whileFuel]
        rw [ite_eq_right hg]
        exact (StoreTriple.pure ⟨hi, hg⟩).mono (Nat.zero_le _)
          (fun _ => Set.Subset.rfl) Set.Subset.rfl fun _ _ _ h => h

/-- Paired `whileSafe` and `StoreTriple` induction rule for `whileFuel` using a strictly decreasing
termination measure `rank` (at most the initial fuel `n`) and a non-increasing store-cost potential
`pot`. -/
theorem whileFuel_storeTriple {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {δ α : Type}
    {guard : δ → α → Prop} [∀ d a, Decidable (guard d a)]
    {body : δ × α → Prog σ α} {safe : ℕ → δ × α → AddressSpaceStore ι → Prop}
    {w n : ℕ} {F : StoreFootprint ι} {d : δ} {a₀ : α} {s₀ : AddressSpaceStore ι}
    {Q : α → AddressSpaceStore ι → Prop}
    (inv : α → AddressSpaceStore ι → Prop) (rank pot : α → AddressSpaceStore ι → ℕ)
    (h₀ : inv a₀ s₀) (hrank : rank a₀ s₀ ≤ n)
    (hstep : ∀ a s, inv a s → ModifiesStore F s₀ s → guard d a →
      safe w (d, a) s ∧
        ∃ c, StoreTriple w s (body (d, a)) c F fun a' s' =>
          inv a' s' ∧ rank a' s' < rank a s ∧ c + pot a' s' ≤ pot a s)
    (hpost : ∀ a s, inv a s → ModifiesStore F s₀ s → ¬guard d a → Q a s) :
    whileSafe guard body safe w d n a₀ s₀ ∧
      StoreTriple w s₀ (whileFuel guard body d n a₀) (pot a₀ s₀) F Q := by
  obtain ⟨hs, ht⟩ := whileFuel_storeTriple_aux inv rank pot hstep n h₀
    ⟨fun _ => rfl, fun _ _ => rfl, id, fun _ _ _ => rfl⟩ hrank
  exact ⟨hs, ht.mono le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl
    (fun a s hm ⟨hi, hg⟩ => hpost a s hi hm hg)⟩

/-- Pointwise peak-frontier bound for `whileFuel` from an invariant preserved along the width-`0`
run. -/
theorem whileFuel_peak_le {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {δ α : Type}
    {guard : δ → α → Prop} [∀ d a, Decidable (guard d a)]
    {body : δ × α → Prog σ α} {d : δ} {t : ι} {bound : ℕ}
    (inv : α → AddressSpaceStore ι → Prop)
    (hfr : ∀ a s, inv a s → (s t).frontier ≤ bound)
    (hstep : ∀ a s, inv a s → guard d a →
      peak (body (d, a)) s t ≤ bound ∧
        inv ((spec σ 0).clientResult s (body (d, a)))
          ((spec σ 0).clientState s (body (d, a)))) :
    ∀ (n : ℕ) {a : α} {s : AddressSpaceStore ι}, inv a s →
      peak (whileFuel guard body d n a) s t ≤ bound
  | 0, a, s, hi => hfr a s hi
  | n + 1, a, s, hi => by
    dsimp only [whileFuel]
    by_cases hg : guard d a
    · rw [ite_eq_left hg, peak_bind]
      obtain ⟨hpk, hi'⟩ := hstep a s hi hg
      exact Nat.max_le.mpr ⟨hpk, whileFuel_peak_le inv hfr hstep n hi'⟩
    · rw [ite_eq_right hg]
      exact hfr a s hi

private theorem whileWork_zero_le_cost_of_safe {ι : Type u} [DecidableEq ι]
    {σ : AddressSpaceSig ι} {δ α : Type}
    {guard : δ → α → Prop} [∀ d a, Decidable (guard d a)]
    {body : δ × α → Prog σ α} {safe : ℕ → δ × α → AddressSpaceStore ι → Prop}
    {w : ℕ} {d : δ} (hcost : ∀ x s, safe w x s → 1 ≤ cost (body x) s) :
    ∀ (n : ℕ) {a : α} {s : AddressSpaceStore ι},
      whileSafe guard body safe w d n a s →
      whileWork guard body (fun _ _ => 0) d n a s ≤ cost (whileFuel guard body d n a) s
  | 0, _, _, _ => Nat.zero_le _
  | n + 1, a, s, hs => by
    dsimp only [whileSafe, whileWork, whileFuel] at hs ⊢
    by_cases hg : guard d a
    · simp only [ite_eq_left hg] at hs ⊢
      rw [cost_bind]
      have h1 := hcost (d, a) s hs.1
      have ih := whileWork_zero_le_cost_of_safe hcost n hs.2
      omega
    · rw [ite_eq_right hg]
      exact Nat.zero_le _

private theorem whileWork_succ_le_two_mul {ι : Type u} [DecidableEq ι]
    {σ : AddressSpaceSig ι} {δ α : Type}
    {guard : δ → α → Prop} [∀ d a, Decidable (guard d a)]
    {body : δ × α → Prog σ α} (work : δ × α → AddressSpaceStore ι → ℕ) (d : δ) :
    ∀ (n : ℕ) (a : α) (s : AddressSpaceStore ι),
      whileWork guard body (fun x t => work x t + 1) d n a s ≤
        2 * whileWork guard body work d n a s
  | 0, _, _ => Nat.zero_le _
  | n + 1, a, s => by
    dsimp only [whileWork]
    by_cases hg : guard d a
    · simp only [ite_eq_left hg]
      have ih := whileWork_succ_le_two_mul (guard := guard) (body := body) work d n
        ((spec σ 0).clientResult s (body (d, a))) ((spec σ 0).clientState s (body (d, a)))
      omega
    · rw [ite_eq_right hg]
      exact Nat.zero_le _

/-! ## Native realization of `whileFuel` -/

private theorem copyBank_codeExecPeak {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {B : Basis} {r m : ℕ} (src dst : Fin m → Fin r) (idle : Fin r)
    (hi : Function.Injective dst) (hd : ∀ i j, src i ≠ dst j) (w : ℕ) (x : Data ι r) :
    ∃ y : Data ι r,
      CodeExecPeak (σ := σ) w (Code.ofCodeRegOnly (copyBank (B := B) src dst idle)) x
        (fun z pk => z = y ∧ ∀ t, pk t = (x.addressSpaces t).frontier) (m + 1) ∧
      y.addressSpaces = x.addressSpaces ∧
      (∀ i, y.regs (dst i) = x.regs (src i)) ∧
      ∀ j, (∀ i, dst i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, _, hout, hframe⟩ :=
    copyBank_execBounded (B := B) src dst idle hi hd w 0 ⟨x.regs, fun _ => 0⟩
  exact ⟨⟨y.regs, x.addressSpaces⟩,
    CodeExecPeak.of_execBounded_zero (σ := σ) (x := x) hy, rfl, hout, hframe⟩

private abbrev whileStateSlot {l n : ℕ} (i : Fin l) : Fin (l + (l + n) + 1) :=
  Fin.castAdd (l + n + 1) i

private abbrev whileBodySlot {l n : ℕ} (j : Fin (l + n + 1)) : Fin (l + (l + n) + 1) :=
  ⟨l + j.val, by omega⟩

private def whileSrc {r k l n : ℕ} (src : Fin (k + l) → Fin r)
    (tmp : Fin (l + (l + n) + 1) → Fin r) : Fin (k + l) → Fin r :=
  Fin.append (fun i : Fin k => src (Fin.castAdd l i)) (tmp ∘ whileStateSlot)

private def whileBody {ι : Type u} {σ : AddressSpaceSig ι} {B : Basis} {r k l n : ℕ}
    (emitB : (Fin (k + l) → Fin r) → (Fin (l + n + 1) → Fin r) → Code σ B r)
    (src : Fin (k + l) → Fin r) (tmp : Fin (l + (l + n) + 1) → Fin r) : Code σ B r :=
  .seq (emitB (whileSrc src tmp) (tmp ∘ whileBodySlot))
    (Code.ofCodeRegOnly
      (copyBank (fun i : Fin l => tmp (whileBodySlot (Fin.castAdd (n + 1) i)))
        (tmp ∘ whileStateSlot) (tmp (whileBodySlot (Fin.last (l + n))))))

private def whileEmit {ι : Type u} {σ : AddressSpaceSig ι} {B : Basis} {r k l n : ℕ}
    (cond : Cond (k + l))
    (emitB : (Fin (k + l) → Fin r) → (Fin (l + n + 1) → Fin r) → Code σ B r)
    (src : Fin (k + l) → Fin r) (tmp : Fin (l + (l + n) + 1) → Fin r) : Code σ B r :=
  .seq
    (Code.ofCodeRegOnly
      (copyBank (fun i : Fin l => src (Fin.natAdd k i))
        (tmp ∘ whileStateSlot) (tmp (whileBodySlot (Fin.last (l + n))))))
    (.loop (cond.rename (whileSrc src tmp)) (whileBody emitB src tmp))

private def WhileInv {ι : Type u} {r k l n : ℕ} {δ α : Type}
    (input : δ ↪ (Fin k → ℕ)) (output : α ↪ (Fin l → ℕ))
    (src : Fin (k + l) → Fin r) (tmp : Fin (l + (l + n) + 1) → Fin r)
    (w : ℕ) (d : δ) (a : α) (x₀ x : Data ι r) : Prop :=
  x.Bounded w ∧
    x.regs ∘ whileSrc src tmp = appendWords input output (d, a) ∧
    (∀ i : Fin l, x.regs (tmp (whileStateSlot i)) = output a i) ∧
    ∀ i, (∀ j, tmp j ≠ i) → x.regs i = x₀.regs i

private theorem whileBank_layout {r k l n : ℕ} {src : Fin (k + l) → Fin r}
    {tmp : Fin (l + (l + n) + 1) → Fin r}
    (hi : Function.Injective tmp) (hd : ∀ i j, src i ≠ tmp j) :
    Function.Injective (tmp ∘ whileStateSlot (l := l) (n := n)) ∧
      Function.Injective (tmp ∘ whileBodySlot (l := l) (n := n)) ∧
      (∀ i j, whileSrc src tmp i ≠ (tmp ∘ whileBodySlot) j) ∧
      (∀ (i : Fin l) (j : Fin l),
        tmp (whileBodySlot (Fin.castAdd (n + 1) i)) ≠ (tmp ∘ whileStateSlot) j) := by
  refine ⟨hi.comp fun _ _ h => Fin.ext (congrArg (Fin.val (n := l + (l + n) + 1)) h),
    hi.comp fun a b h => Fin.ext (by
      have hv := congrArg Fin.val h
      dsimp only [whileBodySlot] at hv
      omega),
    fun i j => Fin.addCases
      (fun a => by
        simpa only [whileSrc, Fin.append_left, Function.comp_apply] using
          hd (Fin.castAdd l a) (whileBodySlot j))
      (fun b => by
        simpa only [whileSrc, Fin.append_right, Function.comp_apply] using hi.ne fun h => by
          have hv := congrArg Fin.val h
          simp only [whileStateSlot, Fin.val_castAdd] at hv
          omega) i,
    fun i j => hi.ne fun h => by
      have hv := congrArg Fin.val h
      simp only [whileStateSlot, Fin.val_castAdd] at hv
      omega⟩

private theorem whileSrc_eq_append {r k l n : ℕ} {δ α : Type}
    (input : δ ↪ (Fin k → ℕ)) (output : α ↪ (Fin l → ℕ))
    {src : Fin (k + l) → Fin r} {tmp : Fin (l + (l + n) + 1) → Fin r}
    {d : δ} {a : α} {rx ry : Fin r → ℕ}
    (hleft : ∀ j : Fin k, ry (src (Fin.castAdd l j)) = rx (src (Fin.castAdd l j)))
    (hin_l : ∀ j : Fin k, rx (src (Fin.castAdd l j)) = input d j)
    (hright : ∀ j : Fin l, ry (tmp (whileStateSlot j)) = output a j) :
    ry ∘ whileSrc src tmp = appendWords input output (d, a) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [whileSrc, Fin.append_left, Function.comp_apply,
      Cslib.WordRAM.Realization.appendWords_castAdd] using (hleft j).trans (hin_l j)
  · simpa only [whileSrc, Fin.append_right, Function.comp_apply,
      Cslib.WordRAM.Realization.appendWords_natAdd] using hright j

private theorem whileBody_exec {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis}
    {r k l n C : ℕ} {δ α : Type} {body : δ × α → Prog σ α}
    {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safe : ℕ → δ × α → AddressSpaceStore ι → Prop}
    {work : δ × α → AddressSpaceStore ι → ℕ}
    {emitB : ∀ {r' : ℕ}, (Fin (k + l) → Fin r') → (Fin (l + n + 1) → Fin r') → Code σ B r'}
    (he : Realizes.Spec σ B body (appendWords input output) output safe work n C emitB)
    {src : Fin (k + l) → Fin r} {tmp : Fin (l + (l + n) + 1) → Fin r}
    (hi : Function.Injective tmp) (hd : ∀ i j, src i ≠ tmp j)
    {w : ℕ} {d : δ} {a : α} {x₀ x : Data ι r}
    (hinv : WhileInv input output src tmp w d a x₀ x)
    (hsafe : safe w (d, a) x.addressSpaces)
    (hv : (spec σ w).ValidHistory x.addressSpaces
      ((spec σ w).clientHistory x.addressSpaces (body (d, a)))) :
    ∃ y : Data ι r,
      CodeExecPeak w (whileBody (@emitB r) src tmp) x
        (fun z pk => z = y ∧ ∀ t, pk t ≤ peak (body (d, a)) x.addressSpaces t)
        (C * (cost (body (d, a)) x.addressSpaces + work (d, a) x.addressSpaces + 1) + (l + 1)) ∧
      y.addressSpaces = (spec σ w).clientState x.addressSpaces (body (d, a)) ∧
      WhileInv input output src tmp w d
        ((spec σ w).clientResult x.addressSpaces (body (d, a))) x₀ y := by
  obtain ⟨hstate_inj, hbody_inj, hdisj, hcopy_disj⟩ := whileBank_layout hi hd
  obtain ⟨-, hrun⟩ := he (whileSrc src tmp) (tmp ∘ whileBodySlot) hbody_inj hdisj
  obtain ⟨hxb, hsrc_eq, -, hframe₀⟩ := hinv
  obtain ⟨z, hz, hm, hout, hframe_z⟩ := hrun w (d, a) x hxb hsrc_eq hsafe hv
  obtain ⟨y, hy, hy_as, hy_dst, hy_frame⟩ := copyBank_codeExecPeak (σ := σ) (B := B)
    (fun i : Fin l => tmp (whileBodySlot (Fin.castAdd (n + 1) i)))
    (tmp ∘ whileStateSlot) (tmp (whileBodySlot (Fin.last (l + n))))
    hstate_inj hcopy_disj w z
  have hex : CodeExecPeak w (whileBody (@emitB r) src tmp) x
      (fun z pk => z = y ∧ ∀ t, pk t ≤ peak (body (d, a)) x.addressSpaces t) _ :=
    hz.seq fun z' pk₁ ⟨hz', hp₁⟩ => by
      subst hz'
      exact hy.mono (fun u pk₂ ⟨hu, hp₂⟩ => ⟨hu, fun t => Nat.max_le.mpr ⟨hp₁ t, by
        have hfr := clientState_frontier_le_peak (body (d, a)) x.addressSpaces t
        rw [← clientState_width w (body (d, a)) x.addressSpaces, ← hm] at hfr
        exact hp₂ t ▸ hfr⟩⟩) le_rfl
  obtain ⟨_, _, ⟨hy_eq, _⟩, hyb⟩ := (hex.post_bounded hxb).exists_post
  rw [hy_eq] at hyb
  refine ⟨y, hex, hy_as.trans hm, hyb, whileSrc_eq_append input output
    (fun j => (hy_frame _ fun b => (hd (Fin.castAdd l j) _).symm).trans
      (hframe_z _ fun b => (hd (Fin.castAdd l j) _).symm))
    (fun j => by simpa only [whileSrc, Fin.append_left, Function.comp_apply,
      Cslib.WordRAM.Realization.appendWords_castAdd] using congrFun hsrc_eq (Fin.castAdd l j))
    (fun j => (hy_dst j).trans (hout j)), fun i => (hy_dst i).trans (hout i),
    fun i htmp => ((hy_frame i fun j => htmp _).trans (hframe_z i fun j => htmp _)).trans
      (hframe₀ i htmp)⟩

private theorem whileLoop_step_bound (C l cb wb ct wt : ℕ) :
    C * (cb + wb + 1) + (l + 1) + (C + l + 3) * (ct + wt + 1) + 2 ≤
      (C + l + 3) * (cb + ct + (wb + wt + 1) + 1) := by
  have h3 : l + 3 ≤ (l + 3) * (cb + wb + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.add_pos_right _ Nat.one_pos)
  have h1 := (Nat.add_le_add_left h3 (C * (cb + wb + 1))).trans_eq
    (by rw [← Nat.add_mul, ← Nat.add_assoc])
  have h2 := (Nat.mul_add (C + l + 3) (cb + wb + 1) (ct + wt + 1)).symm.trans (congrArg
    ((C + l + 3) * ·) (show cb + wb + 1 + (ct + wt + 1) = cb + ct + (wb + wt + 1) + 1 by omega))
  omega

private theorem whileLoop_exit {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis}
    {r k l n : ℕ} (C : ℕ) {δ α : Type} {guard : δ → α → Prop}
    {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {cond : Cond (k + l)}
    (hguard : ∀ d a, guard d a ↔ test cond (appendWords input output (d, a)))
    (emitB : (Fin (k + l) → Fin r) → (Fin (l + n + 1) → Fin r) → Code σ B r)
    {src : Fin (k + l) → Fin r} {tmp : Fin (l + (l + n) + 1) → Fin r}
    {w : ℕ} {d : δ} {a : α} {x₀ x : Data ι r}
    (hinv : WhileInv input output src tmp w d a x₀ x) (hg : ¬guard d a) :
    CodeExecPeak w (.loop (cond.rename (whileSrc src tmp)) (whileBody emitB src tmp)) x
      (fun z pk => z = x ∧ ∀ t, pk t ≤ (x.addressSpaces t).frontier)
      ((C + l + 3) * (0 + 0 + 1)) := by
  have hnc : ¬(cond.rename (whileSrc src tmp)).Holds ⟨x.regs, fun _ => 0⟩ := by
    rw [Cslib.WordRAM.Realization.test_rename cond (whileSrc src tmp) ⟨x.regs, fun _ => 0⟩ _
      hinv.2.1]
    exact (hguard d a).not.mp hg
  exact (CodeExecPeak.loop_exit hnc ⟨rfl, fun _ => le_rfl⟩).mono_bound (by omega)

private theorem whileLoop_exec {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis}
    {r k l n C : ℕ} {δ α : Type}
    {guard : δ → α → Prop} [∀ d a, Decidable (guard d a)]
    {body : δ × α → Prog σ α}
    {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safe : ℕ → δ × α → AddressSpaceStore ι → Prop}
    {work : δ × α → AddressSpaceStore ι → ℕ}
    {cond : Cond (k + l)}
    (hguard : ∀ d a, guard d a ↔ test cond (appendWords input output (d, a)))
    {emitB : ∀ {r' : ℕ}, (Fin (k + l) → Fin r') → (Fin (l + n + 1) → Fin r') → Code σ B r'}
    (he : Realizes.Spec σ B body (appendWords input output) output safe work n C emitB)
    {src : Fin (k + l) → Fin r} {tmp : Fin (l + (l + n) + 1) → Fin r}
    (hi : Function.Injective tmp) (hd : ∀ i j, src i ≠ tmp j)
    {w : ℕ} {d : δ} {x₀ : Data ι r} :
    ∀ (m : ℕ) {a : α} {x : Data ι r},
      WhileInv input output src tmp w d a x₀ x →
      whileSafe guard body safe w d m a x.addressSpaces →
      (spec σ w).ValidHistory x.addressSpaces
        ((spec σ w).clientHistory x.addressSpaces (whileFuel guard body d m a)) →
      ∃ y : Data ι r,
        CodeExecPeak w (.loop (cond.rename (whileSrc src tmp)) (whileBody (@emitB r) src tmp)) x
          (fun z pk => z = y ∧ ∀ t, pk t ≤ peak (whileFuel guard body d m a) x.addressSpaces t)
          ((C + l + 3) * (cost (whileFuel guard body d m a) x.addressSpaces +
            whileWork guard body work d m a x.addressSpaces + 1)) ∧
        y.addressSpaces = (spec σ w).clientState x.addressSpaces (whileFuel guard body d m a) ∧
        WhileInv input output src tmp w d
          ((spec σ w).clientResult x.addressSpaces (whileFuel guard body d m a)) x₀ y := by
  intro m
  induction m with
  | zero => exact fun hinv hg _ => ⟨_, whileLoop_exit C hguard (@emitB r) hinv hg, rfl, hinv⟩
  | succ m ih =>
    intro a x hinv hsafe hv
    by_cases hg : guard d a
    · have hc : (cond.rename (whileSrc src tmp)).Holds ⟨x.regs, fun _ => 0⟩ := by
        rw [Cslib.WordRAM.Realization.test_rename cond (whileSrc src tmp) _ _ hinv.2.1]
        exact (hguard d a).mp hg
      simp only [whileSafe, ite_eq_left hg] at hsafe
      simp only [whileFuel, ite_eq_left hg] at hv ⊢
      obtain ⟨hv₁, hv₂⟩ := (validHistory_bind w (body (d, a)) _ x.addressSpaces).mp hv
      obtain ⟨z, hz, hm_z, hinv_z⟩ := whileBody_exec he hi hd hinv hsafe.1 hv₁
      have hsz : z.addressSpaces = (spec σ 0).clientState x.addressSpaces (body (d, a)) :=
        hm_z.trans (clientState_width w _ _)
      have haz := clientResult_width (σ := σ) w (body (d, a)) x.addressSpaces
      rw [haz] at hinv_z
      rw [← hsz] at hsafe
      rw [← hm_z, haz] at hv₂
      obtain ⟨y, hy, hm_y, hinv_y⟩ := ih hinv_z hsafe.2 hv₂
      refine ⟨y, CodeExecPeak.mono_bound (CodeExecPeak.loop_iter hc hz fun z' pk₁ ⟨hz', hp₁⟩ => by
          subst hz'
          exact hy.mono (fun u pk₂ ⟨hu, hp₂⟩ => ⟨hu, fun t => Nat.max_le.mpr ⟨(hp₁ t).trans
            (peak_bind (body (d, a)) _ _ t ▸ Nat.le_max_left _ _), (hp₂ t).trans (peak_bind
              (body (d, a)) _ _ t ▸ hsz ▸ Nat.le_max_right _ _)⟩⟩) le_rfl) ?_,
        by rw [PFunctor.FreeM.bind_eq_bind, StateTransitionSpec.clientState_bind, ← hm_z, haz]
           exact hm_y,
        by rw [PFunctor.FreeM.bind_eq_bind, StateTransitionSpec.clientResult_bind, ← hm_z, haz]
           exact hinv_y⟩
      dsimp only [whileWork]
      rw [ite_eq_left hg, cost_bind, ← hsz]
      exact whileLoop_step_bound C l _ _ _ _
    · dsimp only [whileFuel, whileWork]
      simp only [ite_eq_right hg]
      exact ⟨x, whileLoop_exit C hguard (@emitB r) hinv hg, rfl, hinv⟩

namespace Realizes

/-- Realize a ghost-fueled `whileFuel` loop over any basis `B`. The fuel function `fuel` is never
materialized in a register and may exceed `2 ^ w`; `whileSafe` ensures the loop exits before fuel
is exhausted. -/
theorem whileFuel {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis}
    {k l : ℕ} {δ α : Type}
    {guard : δ → α → Prop} [∀ d a, Decidable (guard d a)]
    {body : δ × α → Prog σ α}
    {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safe : ℕ → δ × α → AddressSpaceStore ι → Prop}
    {work : δ × α → AddressSpaceStore ι → ℕ}
    (cond : Cond (k + l))
    (hguard : ∀ d a, guard d a ↔ test cond (appendWords input output (d, a)))
    (fuel : δ × α → ℕ)
    (hbody : Realizes σ B body (appendWords input output) output safe work) :
    Realizes σ B (fun (d, a) => Store.whileFuel guard body d (fuel (d, a)) a)
      (appendWords input output) output
      (fun w (d, a) s => whileSafe guard body safe w d (fuel (d, a)) a s)
      (fun (d, a) s => whileWork guard body work d (fuel (d, a)) a s) := by
  obtain ⟨n, C, emitB, he⟩ := hbody
  refine ⟨l + n, C + 2 * l + 4, fun src tmp => whileEmit cond (@emitB _) src tmp,
    fun src tmp hi hd => ?_⟩
  obtain ⟨hstate_inj, hbody_inj, hdisj, -⟩ := whileBank_layout hi hd
  obtain ⟨hnw, -⟩ := he (whileSrc src tmp) (tmp ∘ whileBodySlot) hbody_inj hdisj
  refine ⟨?_, fun w (d, a) x hx hin hsafe hv => ?_⟩
  · simpa only [whileEmit, whileBody, Code.readsWidth_seq, Code.readsWidth_ofCodeRegOnly,
      Code.readsWidth_loop, Cslib.WordRAM.copyBank_not_readsWidth, false_or, or_false] using hnw
  · obtain ⟨z, hz, hz_as, hz_dst, hz_frame⟩ := copyBank_codeExecPeak (σ := σ) (B := B)
      (fun i : Fin l => src (Fin.natAdd k i)) (tmp ∘ whileStateSlot)
      (tmp (whileBodySlot (Fin.last (l + n)))) hstate_inj (fun _ _ => hd _ _) w x
    obtain ⟨_, _, ⟨hz_eq, _⟩, hzb⟩ := (hz.post_bounded hx).exists_post
    rw [hz_eq] at hzb
    have hst (i : Fin l) : z.regs (tmp (whileStateSlot i)) = output a i :=
      (hz_dst i).trans (by simpa only [Function.comp_apply,
        Cslib.WordRAM.Realization.appendWords_natAdd] using congrFun hin (Fin.natAdd k i))
    obtain ⟨y, hy, hm_y, hinv_y⟩ := whileLoop_exec hguard he hi hd (fuel (d, a))
      ⟨hzb, whileSrc_eq_append input output
        (fun j => hz_frame (src (Fin.castAdd l j)) fun b => (hd (Fin.castAdd l j) _).symm)
        (fun j => by simpa only [Function.comp_apply,
          Cslib.WordRAM.Realization.appendWords_castAdd] using congrFun hin (Fin.castAdd l j))
        hst, hst, fun i htmp => hz_frame i fun j => htmp _⟩ (hz_as.symm ▸ hsafe) (hz_as.symm ▸ hv)
    refine ⟨y, (CodeExecPeak.seq_eq_same hz (fun _ => hz_as ▸ le_rfl)
        (hz_as ▸ hy)).mono_bound ?_, hz_as ▸ hm_y, fun i => ?_, hinv_y.2.2.2⟩
    · dsimp only
      have hmul : C + 2 * l + 4 = (l + 1) + (C + l + 3) := by omega
      exact (Nat.add_le_add_right (Nat.le_mul_of_pos_right (l + 1)
        (Nat.add_pos_right _ Nat.one_pos)) _).trans_eq (by rw [← Nat.add_mul, ← hmul])
    · simpa only [hz_as] using hinv_y.2.2.1 i

/-- Zero-work realization of `whileFuel` when every safe iteration performs at least one store
operation, absorbing the per-iteration loop-control work into `Store.cost`. -/
theorem whileFuel₀ {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis}
    {k l : ℕ} {δ α : Type}
    {guard : δ → α → Prop} [∀ d a, Decidable (guard d a)]
    {body : δ × α → Prog σ α}
    {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safe : ℕ → δ × α → AddressSpaceStore ι → Prop}
    (cond : Cond (k + l))
    (hguard : ∀ d a, guard d a ↔ test cond (appendWords input output (d, a)))
    (fuel : δ × α → ℕ)
    (hbody : Realizes σ B body (appendWords input output) output safe (fun _ _ => 0))
    (hcost : ∀ w x s, safe w x s → 1 ≤ cost (body x) s) :
    Realizes σ B (fun (d, a) => Store.whileFuel guard body d (fuel (d, a)) a)
      (appendWords input output) output
      (fun w (d, a) s => whileSafe guard body safe w d (fuel (d, a)) a s)
      (fun _ _ => 0) := by
  obtain ⟨n, C, emit, he⟩ := Realizes.whileFuel cond hguard fuel hbody
  refine ⟨n, C * 2, emit, fun src tmp hi hd => ?_⟩
  obtain ⟨hnw, hrun⟩ := he src tmp hi hd
  refine ⟨hnw, fun w (d, a) x hx hin hsafe hv => ?_⟩
  obtain ⟨y, hy, hm, hout, hfr⟩ := hrun w (d, a) x hx hin hsafe hv
  refine ⟨y, hy.mono_bound ?_, hm, hout, hfr⟩
  have hw := whileWork_zero_le_cost_of_safe (hcost w) (fuel (d, a)) hsafe
  dsimp only
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left C (by omega)

end Realizes

/-! ## Bounded indexed accumulator folds via `whileFuel` -/

private abbrev forRangeFoldGuard {Env Acc : Type} (d : Env × ℕ) (st : ℕ × Acc) : Prop :=
  st.1 < d.2

private def forRangeFoldStep {ι : Type u} {σ : AddressSpaceSig ι} {Env Acc : Type}
    (body : (Env × ℕ) × Acc → Prog σ Acc) :
    (Env × ℕ) × (ℕ × Acc) → Prog σ (ℕ × Acc)
  | ((env, _), (i, acc)) => (body ((env, i), acc)).bind fun acc' => pure (i + 1, acc')

/-- Fold `body ((env, i), acc)` over `i = 0, 1, ..., n - 1` starting from `init`, implemented via
`whileFuel` with guard `i < n` and fuel `n`. -/
def forRangeFold {ι : Type u} {σ : AddressSpaceSig ι} {Env Acc : Type}
    (body : (Env × ℕ) × Acc → Prog σ Acc) (env : Env) (n : ℕ) (init : Acc) : Prog σ Acc :=
  (whileFuel forRangeFoldGuard (forRangeFoldStep body) (env, n) n (0, init)).bind
    fun st => pure st.2

/-- Stepwise safety predicate for `forRangeFold`, requiring `bodySafe w ((env, i), acc) s` at each
iteration `i < n` along the width-`0` deterministic run. -/
def forRangeFoldSafe {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {Env Acc : Type}
    (body : (Env × ℕ) × Acc → Prog σ Acc)
    (bodySafe : ℕ → (Env × ℕ) × Acc → AddressSpaceStore ι → Prop)
    (w : ℕ) (env : Env) (n : ℕ) (init : Acc) (s : AddressSpaceStore ι) : Prop :=
  whileSafe forRangeFoldGuard (forRangeFoldStep body)
    (fun w ((e, _), (i, acc)) t => bodySafe w ((e, i), acc) t) w (env, n) n (0, init) s

/-- Accumulated non-store work of `forRangeFold`, charging `bodyWork ((env, i), acc) s + 1` per
iteration `i < n`. -/
def forRangeFoldWork {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {Env Acc : Type}
    (body : (Env × ℕ) × Acc → Prog σ Acc)
    (bodyWork : (Env × ℕ) × Acc → AddressSpaceStore ι → ℕ)
    (env : Env) (n : ℕ) (init : Acc) (s : AddressSpaceStore ι) : ℕ :=
  whileWork forRangeFoldGuard (forRangeFoldStep body)
    (fun ((e, _), (i, acc)) t => bodyWork ((e, i), acc) t) (env, n) n (0, init) s

/-- Paired `forRangeFoldSafe` and `StoreTriple` rule for `forRangeFold` with an index-dependent
per-step store-cost budget `stepCost`. -/
theorem forRangeFold_storeTriple_sum {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Env Acc : Type} {body : (Env × ℕ) × Acc → Prog σ Acc}
    {bodySafe : ℕ → (Env × ℕ) × Acc → AddressSpaceStore ι → Prop}
    {w n : ℕ} {F : StoreFootprint ι} {env : Env} {init : Acc} {s₀ : AddressSpaceStore ι}
    {Q : Acc → AddressSpaceStore ι → Prop}
    (stepCost : ℕ → ℕ) (inv : ℕ → Acc → AddressSpaceStore ι → Prop)
    (h₀ : inv 0 init s₀)
    (hstep : ∀ k < n, ∀ acc s, inv k acc s → ModifiesStore F s₀ s →
      bodySafe w ((env, k), acc) s ∧
        StoreTriple w s (body ((env, k), acc)) (stepCost k) F (inv (k + 1)))
    (hpost : ∀ acc s, inv n acc s → ModifiesStore F s₀ s → Q acc s) :
    forRangeFoldSafe body bodySafe w env n init s₀ ∧
      StoreTriple w s₀ (forRangeFold body env n init)
        (∑ k ∈ Finset.range n, stepCost k) F Q := by
  let invW : ℕ × Acc → AddressSpaceStore ι → Prop := fun (i, acc) s => i ≤ n ∧ inv i acc s
  let rank : ℕ × Acc → AddressSpaceStore ι → ℕ := fun (i, _) _ => n - i
  let pot : ℕ × Acc → AddressSpaceStore ι → ℕ :=
    fun (i, _) _ => ∑ k ∈ Finset.range (n - i), stepCost (i + k)
  obtain ⟨hs, ht⟩ := whileFuel_storeTriple (guard := forRangeFoldGuard)
    (body := forRangeFoldStep body) (safe := fun w ((e, _), (i, acc)) t =>
      bodySafe w ((e, i), acc) t) (w := w) (n := n) (F := F) (d := (env, n))
    (a₀ := (0, init)) (s₀ := s₀) (Q := fun st s => Q st.2 s) invW rank pot
    ⟨Nat.zero_le n, h₀⟩ le_rfl (fun ⟨i, acc⟩ s ⟨hi_le, hi_inv⟩ hm hg => by
      obtain ⟨hsafe, htr⟩ := hstep i hg acc s hi_inv hm
      refine ⟨hsafe, stepCost i, htr.bind (q := fun acc' => pure (i + 1, acc'))
        (fun acc' s' hi' => (StoreTriple.pure ⟨⟨hg, hi'⟩, by
          dsimp only [rank]
          omega, ?_⟩).mono (Nat.zero_le _) (fun _ => Set.Subset.rfl) Set.Subset.rfl
          fun _ _ _ h => h)
        (fun _ => Set.Subset.rfl) Set.Subset.rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl
        (Nat.add_zero _).le⟩
      dsimp only [pot]
      obtain ⟨m, hm_eq⟩ : ∃ m, n - i = m + 1 := ⟨n - (i + 1), by omega⟩
      rw [hm_eq, Finset.sum_range_succ']
      have hm' : n - (i + 1) = m := by omega
      rw [hm']
      have hsum : ∑ k ∈ Finset.range m, stepCost (i + (k + 1)) =
          ∑ k ∈ Finset.range m, stepCost (i + 1 + k) :=
        Finset.sum_congr rfl fun k _ => congrArg stepCost (by omega)
      rw [hsum, Nat.add_zero i, Nat.add_comm (stepCost i)])
    (fun ⟨i, acc⟩ s ⟨hi_le, hi_inv⟩ hm hng => by
      obtain rfl : i = n := by omega
      exact hpost acc s hi_inv hm)
  refine ⟨hs, ht.bind (fun st s' hQ => StoreTriple.pure hQ) (fun _ => Set.Subset.rfl)
    Set.Subset.rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl ?_⟩
  dsimp only [pot]
  rw [Nat.sub_zero, Nat.add_zero]
  exact (Finset.sum_congr rfl fun k _ => congrArg stepCost (Nat.zero_add k)).le

/-- Paired `forRangeFoldSafe` and `StoreTriple` rule for `forRangeFold` with a uniform per-step
store-cost budget `c`. -/
theorem forRangeFold_storeTriple {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Env Acc : Type} {body : (Env × ℕ) × Acc → Prog σ Acc}
    {bodySafe : ℕ → (Env × ℕ) × Acc → AddressSpaceStore ι → Prop}
    {w c n : ℕ} {F : StoreFootprint ι} {env : Env} {init : Acc} {s₀ : AddressSpaceStore ι}
    {Q : Acc → AddressSpaceStore ι → Prop}
    (inv : ℕ → Acc → AddressSpaceStore ι → Prop)
    (h₀ : inv 0 init s₀)
    (hstep : ∀ k < n, ∀ acc s, inv k acc s → ModifiesStore F s₀ s →
      bodySafe w ((env, k), acc) s ∧
        StoreTriple w s (body ((env, k), acc)) c F (inv (k + 1)))
    (hpost : ∀ acc s, inv n acc s → ModifiesStore F s₀ s → Q acc s) :
    forRangeFoldSafe body bodySafe w env n init s₀ ∧
      StoreTriple w s₀ (forRangeFold body env n init) (c * n) F Q := by
  have h := forRangeFold_storeTriple_sum (fun _ => c) inv h₀ hstep hpost
  simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm] using h

/-- Pointwise peak-frontier bound for `forRangeFold` from an indexed invariant preserved along the
width-`0` run. -/
theorem forRangeFold_peak_le {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Env Acc : Type} {body : (Env × ℕ) × Acc → Prog σ Acc}
    {env : Env} {n : ℕ} {init : Acc} {s₀ : AddressSpaceStore ι} {t : ι} {bound : ℕ}
    (inv : ℕ → Acc → AddressSpaceStore ι → Prop)
    (h₀ : inv 0 init s₀)
    (hfr : ∀ k ≤ n, ∀ acc s, inv k acc s → (s t).frontier ≤ bound)
    (hstep : ∀ k < n, ∀ acc s, inv k acc s →
      peak (body ((env, k), acc)) s t ≤ bound ∧
        inv (k + 1)
          ((spec σ 0).clientResult s (body ((env, k), acc)))
          ((spec σ 0).clientState s (body ((env, k), acc)))) :
    peak (forRangeFold body env n init) s₀ t ≤ bound := by
  rw [forRangeFold, peak_bind]
  have hwf : peak (whileFuel forRangeFoldGuard (forRangeFoldStep body) (env, n) n (0, init))
      s₀ t ≤ bound := by
    refine whileFuel_peak_le (fun (i, acc) s => i ≤ n ∧ inv i acc s)
      (fun ⟨i, acc⟩ s ⟨hi, hinv⟩ => hfr i hi acc s hinv) (fun ⟨i, acc⟩ s ⟨_, hinv⟩ hg => ?_)
      n ⟨Nat.zero_le n, h₀⟩
    dsimp only [forRangeFoldStep]
    obtain ⟨hpk, hinv'⟩ := hstep i hg acc s hinv
    rw [peak_bind]
    refine ⟨Nat.max_le.mpr ⟨hpk, hfr (i + 1) hg _ _ hinv'⟩, ?_⟩
    dsimp only [StateTransitionSpec.clientState]
    rw [StateTransitionSpec.runClient_bind]
    simp only [StateTransitionSpec.runClient_pure']
    rcases hrc : (spec σ 0).runClient s (body ((env, i), acc)) with ⟨v₁, s₁, os₁⟩
    have hr' : (spec σ 0).clientResult s (body ((env, i), acc)) = v₁ := congrArg Prod.fst hrc
    have hs' : (spec σ 0).clientState s (body ((env, i), acc)) = s₁ :=
      congrArg (fun x => x.2.1) hrc
    rw [hr', hs'] at hinv'
    exact ⟨hg, hinv'⟩
  exact Nat.max_le.mpr ⟨hwf, (clientState_frontier_le_peak _ s₀ t).trans hwf⟩

/-- An empty `forRangeFold` accumulates zero non-store work. -/
theorem forRangeFoldWork_zero {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Env Acc : Type} (body : (Env × ℕ) × Acc → Prog σ Acc)
    (bodyWork : (Env × ℕ) × Acc → AddressSpaceStore ι → ℕ)
    (env : Env) (init : Acc) (s : AddressSpaceStore ι) :
    forRangeFoldWork body bodyWork env 0 init s = 0 := by
  rfl

/-- Per-step upper bound on `forRangeFoldWork` from an indexed invariant preserved along the
width-`0` run. -/
theorem forRangeFoldWork_le_sum {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Env Acc : Type} {body : (Env × ℕ) × Acc → Prog σ Acc}
    {bodyWork : (Env × ℕ) × Acc → AddressSpaceStore ι → ℕ}
    {env : Env} {n : ℕ} {init : Acc} {s₀ : AddressSpaceStore ι}
    (stepWork : ℕ → ℕ) (inv : ℕ → Acc → AddressSpaceStore ι → Prop)
    (h₀ : inv 0 init s₀)
    (hstep : ∀ k < n, ∀ acc s, inv k acc s →
      bodyWork ((env, k), acc) s ≤ stepWork k ∧
        inv (k + 1)
          ((spec σ 0).clientResult s (body ((env, k), acc)))
          ((spec σ 0).clientState s (body ((env, k), acc)))) :
    forRangeFoldWork body bodyWork env n init s₀ ≤
      ∑ k ∈ Finset.range n, (stepWork k + 1) := by
  suffices haux : ∀ (m i : ℕ) (acc : Acc) (s : AddressSpaceStore ι),
      inv i acc s →
      whileWork forRangeFoldGuard (forRangeFoldStep body)
        (fun ((e, _), (k, a)) t => bodyWork ((e, k), a) t) (env, n) m (i, acc) s ≤
        ∑ k ∈ Finset.range m, (stepWork (i + k) + 1) by
    dsimp only [forRangeFoldWork]
    exact (haux n 0 init s₀ h₀).trans_eq
      (Finset.sum_congr rfl fun k _ => by rw [Nat.zero_add])
  intro m
  induction m with
  | zero =>
    intro _ _ _ _
    exact Nat.zero_le _
  | succ m ih =>
    intro i acc s hinv
    dsimp only [whileWork, forRangeFoldGuard]
    by_cases hg : i < n
    · rw [ite_eq_left hg, Finset.sum_range_succ', Nat.add_zero i]
      obtain ⟨hw, hinv'⟩ := hstep i hg acc s hinv
      have hres : (spec σ 0).clientResult s (forRangeFoldStep body ((env, n), (i, acc))) =
          (i + 1, (spec σ 0).clientResult s (body ((env, i), acc))) := by
        dsimp only [forRangeFoldStep]
        rw [PFunctor.FreeM.bind_eq_bind, StateTransitionSpec.clientResult_bind]
        rfl
      have hst : (spec σ 0).clientState s (forRangeFoldStep body ((env, n), (i, acc))) =
          (spec σ 0).clientState s (body ((env, i), acc)) := by
        dsimp only [forRangeFoldStep]
        rw [PFunctor.FreeM.bind_eq_bind, StateTransitionSpec.clientState_bind]
        rfl
      rw [hres, hst]
      have hrec := ih (i + 1) _ _ hinv'
      have hsum : ∑ k ∈ Finset.range m, (stepWork (i + 1 + k) + 1) =
          ∑ k ∈ Finset.range m, (stepWork (i + (k + 1)) + 1) :=
        Finset.sum_congr rfl fun k _ => congrArg (fun j => stepWork j + 1) (by omega)
      exact (Nat.add_le_add_right (Nat.add_le_add hw (hrec.trans_eq hsum)) 1).trans_eq (by omega)
    · rw [ite_eq_right hg]
      exact Nat.zero_le _

/-- Uniform upper bound on `forRangeFoldWork` from an indexed invariant preserved along the
width-`0` run. -/
theorem forRangeFoldWork_le {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Env Acc : Type} {body : (Env × ℕ) × Acc → Prog σ Acc}
    {bodyWork : (Env × ℕ) × Acc → AddressSpaceStore ι → ℕ}
    {env : Env} {c n : ℕ} {init : Acc} {s₀ : AddressSpaceStore ι}
    (inv : ℕ → Acc → AddressSpaceStore ι → Prop)
    (h₀ : inv 0 init s₀)
    (hstep : ∀ k < n, ∀ acc s, inv k acc s →
      bodyWork ((env, k), acc) s ≤ c ∧
        inv (k + 1)
          ((spec σ 0).clientResult s (body ((env, k), acc)))
          ((spec σ 0).clientState s (body ((env, k), acc)))) :
    forRangeFoldWork body bodyWork env n init s₀ ≤ (c + 1) * n := by
  have h := forRangeFoldWork_le_sum (fun _ => c) inv h₀ hstep
  simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm] using h

private theorem forRangeFoldStep_whileSafe {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Env Acc : Type} {body : (Env × ℕ) × Acc → Prog σ Acc}
    {bodySafe : ℕ → (Env × ℕ) × Acc → AddressSpaceStore ι → Prop}
    {w : ℕ} {d : Env × ℕ} :
    ∀ (m : ℕ) {st : ℕ × Acc} {s : AddressSpaceStore ι},
      whileSafe forRangeFoldGuard (forRangeFoldStep body)
        (fun w ((e, _), (i, acc)) t => bodySafe w ((e, i), acc) t) w d m st s →
      whileSafe forRangeFoldGuard (forRangeFoldStep body)
        (fun w ((e, lim), (i, acc)) t => i < lim ∧ bodySafe w ((e, i), acc) t) w d m st s
  | 0, _, _, hs => hs
  | m + 1, (i, acc), s, hs => by
    rcases d with ⟨e, lim⟩
    dsimp only [whileSafe, forRangeFoldGuard] at hs ⊢
    by_cases hg : i < lim
    · rw [ite_eq_left hg] at hs ⊢
      exact ⟨⟨hg, hs.1⟩, forRangeFoldStep_whileSafe m hs.2⟩
    · rw [ite_eq_right hg]
      trivial

private theorem realizes_forRangeFoldTail {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Env Acc : Type} [WordEncoding Env] [WordEncoding Acc] :
    Realizes σ .exact
      (fun ((((_, _), (i, _)), acc') : ((Env × ℕ) × (ℕ × Acc)) × Acc) =>
        (pure (i + 1, acc') : Prog σ (ℕ × Acc)))
      (appendWords
        (appendWords (WordEncoding.encode (α := Env × ℕ)) (WordEncoding.encode (α := ℕ × Acc)))
        (WordEncoding.encode (α := Acc)))
      (WordEncoding.encode (α := ℕ × Acc))
      (fun w (((_, _), (i, _)), _) _ => Cslib.WordRAM.Fits w (i + 1)) (fun _ _ => 0) :=
  let wi : Cslib.WordRAM.Realization.Wire
      (fun x : ((Env × ℕ) × (ℕ × Acc)) × Acc => x.1.2.1) :=
    Cslib.WordRAM.Realization.Wire.fst.comp
      (Cslib.WordRAM.Realization.Wire.snd.comp Cslib.WordRAM.Realization.Wire.fst)
  let wout : Cslib.WordRAM.Realization.Wire
      (fun y : (((Env × ℕ) × (ℕ × Acc)) × Acc) × ℕ => (y.2, y.1.2)) :=
    Cslib.WordRAM.Realization.Wire.snd.prod
      (Cslib.WordRAM.Realization.Wire.snd.comp Cslib.WordRAM.Realization.Wire.fst)
  (Realizes.of_pure_bounded (σ := σ)
    ((((Cslib.WordRAM.Realization.Wire.addConstBounded wi 1).bind₀ wout.pureBounded).congr
      fun _ => rfl).consequence_valid fun _ _ _ _ _ _ h => ⟨h, trivial⟩)).congr
    fun _ => rfl

private theorem realizes_forRangeFoldStep {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Env Acc : Type} [WordEncoding Env] [WordEncoding Acc]
    {body : (Env × ℕ) × Acc → Prog σ Acc}
    {bodySafe : ℕ → (Env × ℕ) × Acc → AddressSpaceStore ι → Prop}
    {bodyWork : (Env × ℕ) × Acc → AddressSpaceStore ι → ℕ}
    (hbody : Realizes σ .exact body WordEncoding.encode WordEncoding.encode bodySafe bodyWork) :
    Realizes σ .exact (forRangeFoldStep body)
      (appendWords (WordEncoding.encode (α := Env × ℕ)) (WordEncoding.encode (α := ℕ × Acc)))
      (WordEncoding.encode (α := ℕ × Acc))
      (fun w ((e, lim), (i, acc)) t => i < lim ∧ bodySafe w ((e, i), acc) t)
      (fun ((e, _), (i, acc)) t => bodyWork ((e, i), acc) t + 1) := by
  let wf : Cslib.WordRAM.Realization.Wire
      (fun (((e, _), (i, acc)) : (Env × ℕ) × (ℕ × Acc)) => ((e, i), acc)) :=
    ((Cslib.WordRAM.Realization.Wire.fst.comp Cslib.WordRAM.Realization.Wire.fst).prod
      (Cslib.WordRAM.Realization.Wire.fst.comp Cslib.WordRAM.Realization.Wire.snd)).prod
      (Cslib.WordRAM.Realization.Wire.snd.comp Cslib.WordRAM.Realization.Wire.snd)
  have hP := Realizes.reindex hbody (fun ((e, _), (i, acc)) => ((e, i), acc))
    (appendWords (WordEncoding.encode (α := Env × ℕ)) (WordEncoding.encode (α := ℕ × Acc)))
    wf.ix wf.encode_eq
  have hbind := hP.bind (realizes_forRangeFoldTail (σ := σ) (Env := Env) (Acc := Acc))
  let wlim : Cslib.WordRAM.Realization.Wire
      (fun (((_, lim), _) : (Env × ℕ) × (ℕ × Acc)) => lim) :=
    Cslib.WordRAM.Realization.Wire.snd.comp Cslib.WordRAM.Realization.Wire.fst
  refine hbind.consequence_valid fun w ((e, lim), (i, acc)) s hfits _ _ ⟨hlt, hs⟩ => ?_
  refine ⟨hs, ?_⟩
  have hlim : Cslib.WordRAM.Fits w (WordEncoding.encode ((e, lim), (i, acc)) (wlim.ix 0)) :=
    hfits (wlim.ix 0)
  rw [← wlim.encode_eq ((e, lim), (i, acc)) 0] at hlim
  exact hlim.of_le hlt

namespace Realizes

/-- Exact-basis realization of `forRangeFold` with general per-iteration non-store work, valid at
every CPU width including `w = 0`. -/
theorem forRangeFold {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Env Acc : Type} [WordEncoding Env] [WordEncoding Acc]
    {body : (Env × ℕ) × Acc → Prog σ Acc}
    {bodySafe : ℕ → (Env × ℕ) × Acc → AddressSpaceStore ι → Prop}
    {bodyWork : (Env × ℕ) × Acc → AddressSpaceStore ι → ℕ}
    (hbody : Realizes σ .exact body WordEncoding.encode WordEncoding.encode bodySafe bodyWork) :
    Realizes σ .exact (fun ((env, n), init) => Store.forRangeFold body env n init)
      WordEncoding.encode WordEncoding.encode
      (fun w ((env, n), init) s => forRangeFoldSafe body bodySafe w env n init s)
      (fun ((env, n), init) s => forRangeFoldWork body bodyWork env n init s) := by
  have hzero : Realizes σ .exact (fun _ : (Env × ℕ) × Acc => (pure 0 : Prog σ ℕ))
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) :=
    (of_pure_bounded (Cslib.WordRAM.Realization.Wire.pureConstBounded 0)).consequence_valid
      fun w _ _ _ _ _ _ => Cslib.WordRAM.fits_zero w
  let wlim : Cslib.WordRAM.Realization.Wire
      (fun (((_, lim), _) : (Env × ℕ) × (ℕ × Acc)) => lim) :=
    Cslib.WordRAM.Realization.Wire.snd.comp Cslib.WordRAM.Realization.Wire.fst
  let wi : Cslib.WordRAM.Realization.Wire
      (fun ((_, (i, _)) : (Env × ℕ) × (ℕ × Acc)) => i) :=
    Cslib.WordRAM.Realization.Wire.fst.comp Cslib.WordRAM.Realization.Wire.snd
  let cond : Cond (WordEncoding.width ((Env × ℕ) × (ℕ × Acc))) := .lt (wi.ix 0) (wlim.ix 0)
  have hguard (d : Env × ℕ) (st : ℕ × Acc) :
      forRangeFoldGuard d st ↔
        test cond (appendWords WordEncoding.encode WordEncoding.encode (d, st)) := by
    change st.1 < d.2 ↔ WordEncoding.encode (d, st) (wi.ix 0) <
      WordEncoding.encode (d, st) (wlim.ix 0)
    rw [← wi.encode_eq (d, st) 0, ← wlim.encode_eq (d, st) 0]
    rfl
  have hwf := Realizes.whileFuel cond hguard (fun d => d.1.2) (realizes_forRangeFoldStep hbody)
  let wf : Cslib.WordRAM.Realization.Wire
      (fun ((((e, n), init), z) : ((Env × ℕ) × Acc) × ℕ) => ((e, n), (z, init))) :=
    (Cslib.WordRAM.Realization.Wire.fst.comp Cslib.WordRAM.Realization.Wire.fst).prod
      (Cslib.WordRAM.Realization.Wire.snd.prod
        (Cslib.WordRAM.Realization.Wire.snd.comp Cslib.WordRAM.Realization.Wire.fst))
  have hwf' := hwf.reindex _ WordEncoding.encode wf.ix wf.encode_eq
  have hmid := hzero.bind hwf'
  have hproj : Realizes σ .exact
      (fun (((_, _), st) : ((Env × ℕ) × Acc) × (ℕ × Acc)) => (pure st.2 : Prog σ Acc))
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) :=
    of_pure_bounded (Cslib.WordRAM.Realization.Wire.pureBounded
      (Cslib.WordRAM.Realization.Wire.snd.comp Cslib.WordRAM.Realization.Wire.snd))
  have hfull := ((hmid.bind hproj).congr
      (p' := fun ((env, n), init) => Store.forRangeFold body env n init)
      fun ((env, n), init) => rfl).mono_mul
    (work' := fun ((env, n), init) s => forRangeFoldWork body bodyWork env n init s) 2
    fun ((env, n), init) s => by
      have hc0 : (spec σ 0).clientResult s (pure 0 : Prog σ ℕ) = 0 := rfl
      have hs0 : (spec σ 0).clientState s (pure 0 : Prog σ ℕ) = s := rfl
      have hw := whileWork_succ_le_two_mul (guard := forRangeFoldGuard)
        (body := forRangeFoldStep body)
        (fun ((e, _), (i, acc)) t => bodyWork ((e, i), acc) t) (env, n) n (0, init) s
      dsimp only [forRangeFoldWork] at hw ⊢
      rw [hc0, hs0]
      omega
  exact hfull.consequence_valid fun w ((env, n), init) s _ _ _ hsafe =>
    ⟨⟨trivial, forRangeFoldStep_whileSafe n hsafe⟩, trivial⟩

/-- Zero-work exact-basis realization of `forRangeFold` when every safe iteration performs at least
one store operation. -/
theorem forRangeFold₀ {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Env Acc : Type} [WordEncoding Env] [WordEncoding Acc]
    {body : (Env × ℕ) × Acc → Prog σ Acc}
    {bodySafe : ℕ → (Env × ℕ) × Acc → AddressSpaceStore ι → Prop}
    (hbody : Realizes σ .exact body WordEncoding.encode WordEncoding.encode
      bodySafe (fun _ _ => 0))
    (hcost : ∀ w x s, bodySafe w x s → 1 ≤ cost (body x) s) :
    Realizes σ .exact (fun ((env, n), init) => Store.forRangeFold body env n init)
      WordEncoding.encode WordEncoding.encode
      (fun w ((env, n), init) s => forRangeFoldSafe body bodySafe w env n init s)
      (fun _ _ => 0) := by
  obtain ⟨n', C, emit, he⟩ := Realizes.forRangeFold hbody
  refine ⟨n', C * 2, emit, fun src tmp hi hd => ?_⟩
  obtain ⟨hnw, hrun⟩ := he src tmp hi hd
  refine ⟨hnw, fun w ((env, n), init) x hx hin hsafe hv => ?_⟩
  obtain ⟨y, hy, hm, hout, hfr⟩ := hrun w ((env, n), init) x hx hin hsafe hv
  refine ⟨y, hy.mono_bound ?_, hm, hout, hfr⟩
  have hstep_cost : ∀ d st s, bodySafe w ((d.1, st.1), st.2) s →
      1 ≤ cost (forRangeFoldStep body (d, st)) s := by
    intro d st s hs
    dsimp only [forRangeFoldStep]
    rw [cost_bind]
    have h1 := hcost w ((d.1, st.1), st.2) s hs
    omega
  have hw := whileWork_zero_le_cost_of_safe
    (guard := forRangeFoldGuard) (body := forRangeFoldStep body)
    (fun (d, st) s hs => hstep_cost d st s hs) n hsafe
  have hc : cost (Store.forRangeFold body env n init) x.addressSpaces =
      cost (Store.whileFuel forRangeFoldGuard (forRangeFoldStep body) (env, n) n (0, init))
        x.addressSpaces := by
    dsimp only [Store.forRangeFold]
    rw [cost_bind]
    exact Nat.add_zero _
  dsimp only [forRangeFoldWork]
  rw [hc, Nat.mul_assoc]
  exact Nat.mul_le_mul_left C (by omega)

/-- Zero-work exact-basis realization of `satSubProg`. -/
theorem satSub {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} :
    Realizes σ .exact satSubProg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  have h := of_bounded_zero (σ := σ) (f := fun x : ℕ × ℕ => x.1 - x.2)
    Cslib.WordRAM.Realization.realizesBounded_subSat
    (fun _ _ _ => Cslib.WordRAM.Realization.validHistory_subSatProg _ _)
    (fun w x _ => by
      rw [Cslib.WordRAM.Realization.clientState_width w,
        Cslib.WordRAM.Realization.clientState_subSatProg])
    (fun w x _ => by
      rw [Cslib.WordRAM.Realization.clientResult_width w,
        Cslib.WordRAM.Realization.clientResult_subSatProg])
  rw [show (fun d (_ : AddressSpaceStore ι) =>
      Cslib.WordRAM.Realization.memoryCost
        (Cslib.WordRAM.Realization.subSatProg d) ⟨fun _ => 0, 0⟩ + 0) =
      (fun _ _ => 0) from funext fun d => funext fun _ =>
    Cslib.WordRAM.Realization.memoryCost_subSatProg d _] at h
  exact h.congr fun ⟨a, b⟩ => (satSubProg_eq a b).symm

end Realizes

/-- Pull a zero-work `Store.Realizes` certificate back along a `Wire`. -/
theorem storeWire {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {ε δ α : Type} [WordEncoding ε] [WordEncoding δ] [WordEncoding α]
    {fn : ε → δ} (wf : Wire fn) {p : δ → Prog σ α}
    {safe : ℕ → δ → AddressSpaceStore ι → Prop}
    (h : Realizes σ .exact p WordEncoding.encode WordEncoding.encode safe (fun _ _ => 0)) :
    Realizes σ .exact (fun e => p (fn e)) WordEncoding.encode WordEncoding.encode
      (fun w e s => safe w (fn e) s) (fun _ _ => 0) :=
  h.reindex fn WordEncoding.encode wf.ix wf.encode_eq

/-- Zero-work `Store.Realizes` for `pure ()` in any `WordEncoding` environment. -/
theorem storePureUnit {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {ε : Type} [WordEncoding ε] :
    Realizes σ .exact (fun _ : ε => (pure () : Prog σ Unit))
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) :=
  Realizes.of_pure_bounded Wire.pureUnitBounded

/-- Zero-work `Store.Realizes` for returning a compile-time constant `c`. -/
theorem storePureConst {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {ε : Type} [WordEncoding ε] (c : ℕ) :
    Realizes σ .exact (fun _ : ε => (pure c : Prog σ ℕ))
      WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w c) (fun _ _ => 0) :=
  Realizes.of_pure_bounded (Wire.pureConstBounded c)

/-- Zero-work sequential composition for `Store.Prog` over any `WordEncoding` types. -/
theorem storeBind₀ {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {ε α β : Type} [WordEncoding ε] [WordEncoding α] [WordEncoding β]
    {p : ε → Prog σ α} {q : ε × α → Prog σ β}
    {safeP : ℕ → ε → AddressSpaceStore ι → Prop}
    {safeQ : ℕ → ε × α → AddressSpaceStore ι → Prop}
    (hP : Realizes σ .exact p WordEncoding.encode WordEncoding.encode safeP (fun _ _ => 0))
    (hQ : Realizes σ .exact q WordEncoding.encode WordEncoding.encode safeQ (fun _ _ => 0)) :
    Realizes σ .exact (fun d => (p d).bind fun a => q (d, a))
      WordEncoding.encode WordEncoding.encode
      (fun w d s => safeP w d s ∧
        safeQ w (d, (spec σ 0).clientResult s (p d))
          ((spec σ 0).clientState s (p d)))
      (fun _ _ => 0) :=
  (hP.bind hQ).mono_mul 1 fun _ _ => by omega

/-- Zero-work `Store.Realizes` sequencing a wired argument adapter into an operation `op`. -/
theorem storeCallWith {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Ctx P A Arg Out : Type} [WordEncoding Ctx] [WordEncoding P] [WordEncoding A]
    [WordEncoding Arg] [WordEncoding Out]
    {argFn : P → A} {ctxFn : P → Ctx}
    {argProg : A → Prog σ Arg} {preArg : ℕ → A → AddressSpaceStore ι → Prop}
    {op : Ctx × Arg → Prog σ Out} {preOp : ℕ → Ctx × Arg → AddressSpaceStore ι → Prop}
    (wA : Wire argFn)
    (hArg : Realizes σ .exact argProg WordEncoding.encode WordEncoding.encode preArg
      (fun _ _ => 0))
    (wCtx : Wire ctxFn)
    (hOp : Realizes σ .exact op WordEncoding.encode WordEncoding.encode preOp
      (fun _ _ => 0)) :
    Realizes σ .exact
      (fun p => do
        let c ← argProg (argFn p)
        op (ctxFn p, c))
      WordEncoding.encode WordEncoding.encode
      (fun w p s => preArg w (argFn p) s ∧
        preOp w (ctxFn p, (spec σ 0).clientResult s (argProg (argFn p)))
          ((spec σ 0).clientState s (argProg (argFn p))))
      (fun _ _ => 0) :=
  (storeBind₀ (storeWire wA hArg) (storeWire ((wCtx.comp Wire.fst).prod Wire.snd) hOp)).congr
    fun _ => by simp only [PFunctor.FreeM.bind_eq_bind]

private theorem storeBranch {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {ε α : Type} [WordEncoding ε] [WordEncoding α]
    {a b : ε → ℕ} (wa : Wire a) (wb : Wire b)
    (c : Cond (WordEncoding.width ε)) (rel : ℕ → ℕ → Prop)
    [∀ x y, Decidable (rel x y)]
    (hc : ∀ v, test c v ↔ rel (v (wa.ix 0)) (v (wb.ix 0)))
    {pos neg : ε → Prog σ α} {safePos safeNeg : ℕ → ε → AddressSpaceStore ι → Prop}
    (hp : Realizes σ .exact pos WordEncoding.encode WordEncoding.encode safePos (fun _ _ => 0))
    (hn : Realizes σ .exact neg WordEncoding.encode WordEncoding.encode safeNeg (fun _ _ => 0)) :
    Realizes σ .exact (fun e => if rel (a e) (b e) then pos e else neg e)
      WordEncoding.encode WordEncoding.encode
      (fun w e s => if rel (a e) (b e) then safePos w e s else safeNeg w e s) (fun _ _ => 0) := by
  have htest (e : ε) : test c (WordEncoding.encode e) ↔ rel (a e) (b e) := by
    rw [hc, wa.encode_word, wb.encode_word]
  exact ((Realizes.branch₀ c hp hn).congr
    (fun e => if_congr (htest e) rfl rfl)).consequence_valid
    (fun _ e _ _ _ _ h => by simpa only [htest e] using h)

/-- Conditional `Store.Realizes` on `a e < b e` between wired `ℕ` registers. -/
theorem storeBranchLt {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {ε α : Type} [WordEncoding ε] [WordEncoding α]
    {a b : ε → ℕ} (wa : Wire a) (wb : Wire b)
    {pos neg : ε → Prog σ α} {safePos safeNeg : ℕ → ε → AddressSpaceStore ι → Prop}
    (hp : Realizes σ .exact pos WordEncoding.encode WordEncoding.encode safePos (fun _ _ => 0))
    (hn : Realizes σ .exact neg WordEncoding.encode WordEncoding.encode safeNeg (fun _ _ => 0)) :
    Realizes σ .exact (fun e => if a e < b e then pos e else neg e)
      WordEncoding.encode WordEncoding.encode
      (fun w e s => if a e < b e then safePos w e s else safeNeg w e s) (fun _ _ => 0) :=
  storeBranch wa wb (.lt (wa.ix 0) (wb.ix 0)) LT.lt (fun _ => Iff.rfl) hp hn

/-- Conditional `Store.Realizes` on `a e = c` for a wired `ℕ` register and constant `c`. -/
theorem storeBranchEqConst {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {ε α : Type} [WordEncoding ε] [WordEncoding α]
    {a : ε → ℕ} (wa : Wire a) (c : ℕ)
    {pos neg : ε → Prog σ α} {safePos safeNeg : ℕ → ε → AddressSpaceStore ι → Prop}
    (hp : Realizes σ .exact pos WordEncoding.encode WordEncoding.encode safePos (fun _ _ => 0))
    (hn : Realizes σ .exact neg WordEncoding.encode WordEncoding.encode safeNeg (fun _ _ => 0)) :
    Realizes σ .exact (fun e => if a e = c then pos e else neg e)
      WordEncoding.encode WordEncoding.encode
      (fun w e s => Fits w c ∧ if a e = c then safePos w e s else safeNeg w e s) (fun _ _ => 0) :=
  Realizes.consequence_valid
    ((storeBind₀ (storePureConst (σ := σ) (ε := ε) c)
      (storeBranch (wa.comp Wire.fst) Wire.snd
        (.eq ((wa.comp Wire.fst).ix 0) (Wire.snd.ix 0)) Eq (fun _ => Iff.rfl)
        (storeWire Wire.fst hp) (storeWire Wire.fst hn))).congr
      (fun _ => rfl))
    (fun _ e s _ _ _ ⟨hc, hs⟩ => by
      rw [StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure]
      exact ⟨hc, hs⟩)

/-- Boundary witness at `w = 0` and `n = 0`: `forRangeFold` is safe even under a `False` body
precondition and returns the initial accumulator at zero store cost. -/
private example :
    let sig : AddressSpaceSig Bool := fun _ => .readOnly
    let s : AddressSpaceStore Bool := fun _ => ⟨0, 0, fun _ => 0⟩
    let body : (Unit × ℕ) × ℕ → Prog sig ℕ := fun ((_, _), acc) => pure acc
    forRangeFoldSafe body (fun _ _ _ => False) 0 () 0 0 s ∧
      StoreTriple (σ := sig) 0 s (forRangeFold body () 0 0) 0 (StoreFootprint.only ∅)
        (fun r s' => r = 0 ∧ s' = s) := by
  intro sig s body
  exact forRangeFold_storeTriple (c := 0) (fun _ acc s' => acc = 0 ∧ s' = s)
    ⟨rfl, rfl⟩ (fun _ hk => (Nat.not_lt_zero _ hk).elim) (fun _ _ h _ => h)

end Cslib.DataStructure.WordRAM.AddressSpace.Store

end
