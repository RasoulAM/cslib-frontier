/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.AddressSpace.BitView
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Store
import CslibFrontier.Computability.WordRAM.Realization.Backend
import CslibFrontier.DataStructure.StateTransition.OfFn

/-!
# Framed correctness-and-cost triples over `Store.spec`

`StoreTriple` combines `StateTransitionSpec.CostHoare` on the unit-charge multi-port memory oracle
`Store.spec σ w` with the bit-level framing predicate `ModifiesStore` from
`CslibFrontier.DataStructure.WordRAM.AddressSpace.BitView`. It mirrors `Memory.FramedTriple` for
capability-indexed `Store.Prog σ` clients, keeping the port index type universe-polymorphic in
`ι : Type u` and result types in `Type`.

Because `Store.step` is independent of the CPU register width `w`, `storeTriple_iff` unfolds the
budget directly to `Store.cost p s ≤ c` (evaluated at `spec σ 0`). `StoreTriple.of_framedTriple`
lifts any non-allocating `Memory.FramedTriple` onto a writable port `t` of cell width `w` whose
allocated cells fit in `w` bits, preserving every other port verbatim and preserving whole-store
`AddressSpaceStore.Bounded` (including zero-fill at and above `(s t).frontier`) without requiring
`Fits w (s t).frontier`. All definitions and results are original library infrastructure.

## Main definitions

* `Cslib.DataStructure.WordRAM.AddressSpace.Store.StoreTriple`: unit-charge `CostHoare` triple over
  `Store.spec σ w` bundled with `ModifiesStore F s s'`.

## Main results

* `Cslib.DataStructure.WordRAM.AddressSpace.Store.storeTriple_iff`: characterization along the
  unique deterministic run of `p` in terms of `ValidHistory`, `Store.cost`, `ModifiesStore`, and the
  postcondition.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.StoreTriple.pure`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.StoreTriple.mono`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.StoreTriple.exists_post`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.StoreTriple.read_bind`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.StoreTriple.bind`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.StoreTriple.bind_eq_only`: return, consequence,
  existential postcondition extraction, read-continuation, footprint-widening sequential
  composition, and pinned-footprint sequential composition rules.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.StoreTriple.of_framedTriple`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.StoreTriple.onPort_step`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.StoreTriple.onPort_read_step`: lifting of a
  non-allocating flat `Memory.FramedTriple` onto a single writable port via `Store.onPort`,
  pinned-outcome lifting with width-`0` realization side conditions, and read-only single-port
  store-preserving lifting.
-/

public section

namespace Cslib.DataStructure.WordRAM.AddressSpace.Store

open Cslib.WordRAM (AddressSpaceSig AddressSpaceStore Fits fits_zero)

universe u

variable {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {α β : Type} {w : ℕ}

/-- Unit-charge `CostHoare` triple for `p : Prog σ α` from initial store `s` at CPU register width
`w`, bundled with bit-level store framing `ModifiesStore F s s'`. -/
abbrev StoreTriple (w : ℕ) (s : AddressSpaceStore ι) (p : Prog σ α) (c : ℕ)
    (F : StoreFootprint ι) (Q : α → AddressSpaceStore ι → Prop) : Prop :=
  (spec σ w).CostHoare (fun _ _ => 1) (· = s) p
    (fun a s' => ModifiesStore F s s' ∧ Q a s') (fun _ => c)

private theorem storeTotalCost_width (w : ℕ) (p : Prog σ α) (s : AddressSpaceStore ι) :
    (spec σ w).totalCost (fun _ _ => 1) s ((spec σ w).clientHistory s p) = cost p s := by
  dsimp only [cost]
  rw [StateTransitionSpec.totalCost_one, StateTransitionSpec.totalCost_one]
  exact congrArg (fun ((_, _, os) : α × AddressSpaceStore ι × List (Op σ)) => os.length)
    (StateTransitionSpec.runClient_ofFn_valid (step (σ := σ)) (valid w) (valid 0) s p)

/-- Unfold `StoreTriple` along the unique deterministic run of `p` from `s`. -/
theorem storeTriple_iff {s : AddressSpaceStore ι} {p : Prog σ α} {c : ℕ}
    {F : StoreFootprint ι} {Q : α → AddressSpaceStore ι → Prop} :
    StoreTriple w s p c F Q ↔
      (spec σ w).ValidHistory s ((spec σ w).clientHistory s p) ∧
      cost p s ≤ c ∧
      ModifiesStore F s ((spec σ w).clientState s p) ∧
      Q ((spec σ w).clientResult s p) ((spec σ w).clientState s p) := by
  rw [StoreTriple, StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
  simp only [forall_eq, storeTotalCost_width]
  exact ⟨fun ⟨⟨hv, hm, hq⟩, hc⟩ => ⟨hv, hc, hm, hq⟩,
    fun ⟨hv, hc, hm, hq⟩ => ⟨⟨hv, hm, hq⟩, hc⟩⟩

namespace StoreTriple

/-- Returning a pure value costs `0` store operations and satisfies every footprint `F`. -/
theorem pure {s : AddressSpaceStore ι} {a : α} {F : StoreFootprint ι}
    {Q : α → AddressSpaceStore ι → Prop} (hQ : Q a s) :
    StoreTriple w s (Pure.pure a : Prog σ α) 0 F Q :=
  storeTriple_iff.mpr ⟨trivial, le_rfl,
    ⟨fun _ => rfl, fun _ _ => rfl, id, fun _ _ _ => rfl⟩, hQ⟩

/-- Widen the cost budget, writable footprint, and postcondition of a `StoreTriple`, exposing
`ModifiesStore F₁ s s'` (including preserved port widths, frontiers, and boundedness) to the
postcondition implication. -/
theorem mono {s : AddressSpaceStore ι} {p : Prog σ α} {c₁ c₂ : ℕ}
    {F₁ F₂ : StoreFootprint ι} {Q₁ Q₂ : α → AddressSpaceStore ι → Prop}
    (hp : StoreTriple w s p c₁ F₁ Q₁) (hc : c₁ ≤ c₂)
    (hF : ∀ t, F₁.bits t ⊆ F₂.bits t) (hR : F₁.resize ⊆ F₂.resize)
    (hQ : ∀ a s', ModifiesStore F₁ s s' → Q₁ a s' → Q₂ a s') :
    StoreTriple w s p c₂ F₂ Q₂ := by
  obtain ⟨hv, hcost, hm, hq⟩ := storeTriple_iff.mp hp
  exact storeTriple_iff.mpr ⟨hv, hcost.trans hc, hm.mono hF hR, hQ _ _ hm hq⟩

/-- Extract a fresh existential result and final store satisfying `ModifiesStore F s s'` and `Q`
from a `StoreTriple`, avoiding repeated unfolding of `clientResult` and `clientState`. -/
theorem exists_post {s : AddressSpaceStore ι} {p : Prog σ α} {c : ℕ}
    {F : StoreFootprint ι} {Q : α → AddressSpaceStore ι → Prop}
    (hp : StoreTriple w s p c F Q) :
    ∃ a s', ModifiesStore F s s' ∧ Q a s' := by
  obtain ⟨-, -, hms, hq⟩ := storeTriple_iff.mp hp
  exact ⟨_, _, hms, hq⟩

/-- Prepend an in-bounds, `w`-fitting read of cell `a` on port `t` at unit cost without enlarging
the continuation's footprint. -/
theorem read_bind {s : AddressSpaceStore ι} {t : ι} {a c : ℕ}
    {k : ℕ → Prog σ α} {F : StoreFootprint ι} {Q : α → AddressSpaceStore ι → Prop}
    (ha : a < (s t).frontier) (hf : Fits w ((s t).mem a))
    (hk : StoreTriple w s (k ((s t).mem a)) c F Q) :
    StoreTriple w s (read t a >>= k) (c + 1) F Q := by
  obtain ⟨hv, hc, hm, hq⟩ := storeTriple_iff.mp hk
  exact storeTriple_iff.mpr ⟨⟨⟨ha, hf⟩, hv⟩,
    (Nat.add_le_add_left hc 1).trans_eq (Nat.add_comm 1 c), hm, hq⟩

/-- Sequentially compose two `StoreTriple`s, widening both footprints into `F` and absorbing the
sum of their budgets into `c`. -/
theorem bind {s : AddressSpaceStore ι} {p : Prog σ α} {q : α → Prog σ β}
    {c₁ c₂ c : ℕ} {F₁ F₂ F : StoreFootprint ι}
    {R : α → AddressSpaceStore ι → Prop} {Q : β → AddressSpaceStore ι → Prop}
    (hp : StoreTriple w s p c₁ F₁ R)
    (hq : ∀ a s', R a s' → StoreTriple w s' (q a) c₂ F₂ Q)
    (hF₁ : ∀ t, F₁.bits t ⊆ F.bits t) (hR₁ : F₁.resize ⊆ F.resize)
    (hF₂ : ∀ t, F₂.bits t ⊆ F.bits t) (hR₂ : F₂.resize ⊆ F.resize)
    (hc : c₁ + c₂ ≤ c) :
    StoreTriple w s (p >>= q) c F Q := by
  obtain ⟨hv₁, hc₁, hm₁, hR⟩ := storeTriple_iff.mp hp
  obtain ⟨hv₂, hc₂, hm₂, hQ⟩ := storeTriple_iff.mp (hq _ _ hR)
  refine storeTriple_iff.mpr ⟨(validHistory_bind w p q s).mpr ⟨hv₁, hv₂⟩, ?_, ?_, ?_⟩
  · change cost (p.bind q) s ≤ c
    rw [cost_bind, ← clientResult_width w p s, ← clientState_width w p s]
    omega
  · rw [StateTransitionSpec.clientState_bind]
    exact (hm₁.mono hF₁ hR₁).trans (hm₂.mono hF₂ hR₂)
  · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind]
    exact hQ

/-- Sequentially compose a `StoreFootprint.only S₁` `StoreTriple` with a pinned result `r` and
final store `s₁` into a continuation scoped to `StoreFootprint.only S` whenever `S₁ ⊆ S`. -/
theorem bind_eq_only {s s₁ : AddressSpaceStore ι} {r : α} {S₁ S : Set ι}
    {p : Prog σ α} {q : α → Prog σ β} {c₁ c₂ c : ℕ}
    {Q : β → AddressSpaceStore ι → Prop} (hS : S₁ ⊆ S)
    (hp : StoreTriple w s p c₁ (StoreFootprint.only S₁) (fun a s' => a = r ∧ s' = s₁))
    (hq : StoreTriple w s₁ (q r) c₂ (StoreFootprint.only S) Q)
    (hc : c₁ + c₂ ≤ c) :
    StoreTriple w s (p >>= q) c (StoreFootprint.only S) Q :=
  bind (σ := σ) (F := StoreFootprint.only S) (F₂ := StoreFootprint.only S) (q := q) hp
    (fun a s' ⟨ha, hs⟩ => by
      subst a s'
      exact hq)
    (fun _ _ hm => Set.mem_ofPred_eq.mpr (hS (Set.mem_ofPred_eq.mp hm)))
    Set.Subset.rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl hc

private theorem memFits_step {m : Memory.State} (hm : ∀ a, Fits w (m.mem a))
    {o : Memory.Op} (hv : Memory.valid w m o) : ∀ a, Fits w ((Memory.step m o).1.mem a) := by
  cases o with
  | read _ | allocDirty _ => exact hm
  | write b _ => exact (Memory.WellFormed.write (s := ⟨m.mem, 0⟩) ⟨fits_zero w, hm⟩ b hv.2).mem_fits
  | alloc _ => exact (Memory.WellFormed.clear (s := ⟨m.mem, 0⟩) ⟨fits_zero w, hm⟩ hv).mem_fits

/-- Lift a non-allocating flat `Memory.FramedTriple` onto writable port `t` via `Store.onPort`.
Because `Memory.Modifies` is frontier-monotone, `hfr` forces port `t`'s final frontier to equal
`(s t).frontier`; every port `q ≠ t` is unchanged verbatim, and `StoreFootprint.only {t}` preserves
whole-store boundedness (including zero-fill above `(s t).frontier`). -/
theorem of_framedTriple {s : AddressSpaceStore ι} (t : ι)
    (ht : (σ t).canWrite = true) {p : Memory.Prog α} {c : ℕ} {S : Set ℕ}
    {Q : α → Memory.State → Prop}
    (hw : (s t).width = w) (hmem : ∀ a < (s t).frontier, Fits w ((s t).mem a))
    (hft : Memory.FramedTriple w ⟨(s t).mem, (s t).frontier⟩ p c S Q)
    (hfr : ∀ a s', Q a s' → s'.frontier ≤ (s t).frontier) :
    StoreTriple w s (onPort t ht p) c (StoreFootprint.only {t}) fun a s' =>
      (∀ q, q ≠ t → s' q = s q) ∧
      Memory.Modifies S ⟨(s t).mem, (s t).frontier⟩ ⟨(s' t).mem, (s' t).frontier⟩ ∧
      Q a ⟨(s' t).mem, (s' t).frontier⟩ := by
  let ms : Memory.State := ⟨(s t).mem, (s t).frontier⟩
  obtain ⟨hv, hc, hmod, hQ⟩ := Memory.framedTriple_iff.mp hft
  have hfle : ((Memory.spec w).clientState ms p).frontier ≤ (s t).frontier := hfr _ _ hQ
  have hfeq : ((Memory.spec w).clientState ms p).frontier = (s t).frontier :=
    Nat.le_antisymm hfle hmod.1
  have hres := clientResult_onPort t ht w p s hw.ge hv hfle
  have hst := clientState_onPort t ht w p s hw.ge hv hfle
  have hms' : (⟨((Memory.spec w).clientState ⟨(s t).mem, (s t).frontier⟩ p).mem, (s t).frontier⟩ :
      Memory.State) = (Memory.spec w).clientState ⟨(s t).mem, (s t).frontier⟩ p :=
    Memory.State.ext rfl hfeq.symm
  refine storeTriple_iff.mpr ⟨(validHistory_onPort t ht w p s hw hmem hfle).mpr hv, ?_, ?_, ?_⟩
  · rw [cost_onPort t ht w p s hw.ge hv hfle]
    exact (Cslib.WordRAM.Realization.memoryCost_eq_totalCost w p ms).le.trans hc
  · rw [hst]
    refine ⟨fun q => ?_, fun q _ => ?_, fun hb q => ?_, fun q i hi => ?_⟩
    · by_cases hq : q = t
      · rw [hq, Function.update_self]
      · rw [Function.update_of_ne hq]
    · by_cases hq : q = t
      · rw [hq, Function.update_self]
      · rw [Function.update_of_ne hq]
    · by_cases hq : q = t
      · rw [hq, Function.update_self]
        have hf := Memory.invariant_clientState (P := fun m => ∀ a, Fits w (m.mem a))
          memFits_step (fun a => Eq.mp (congrArg (Fits · _) hw) ((hb t).mem_fits a)) hv
        have hz := Memory.invariant_clientState (s := ms) Memory.ZeroAbove.step (hb t).2 hv
        exact ⟨fun a _ => Eq.mpr (congrArg (Fits · _) hw) (hf a), fun a ha => hz a (hfle.trans ha)⟩
      · rw [Function.update_of_ne hq]
        exact hb q
    · have hne : q ≠ t := fun heq => hi (by
        simp only [StoreFootprint.only, Set.mem_ofPred_eq, Set.mem_singleton_iff, heq])
      rw [Function.update_of_ne hne]
  · rw [hres, hst]
    refine ⟨fun q hq => Function.update_of_ne hq _ _, ?_, ?_⟩
    · simpa only [Function.update_self, hms'] using hmod
    · simpa only [Function.update_self, hms'] using hQ

/-- Lift a non-allocating flat `Memory.FramedTriple` on writable port `t` (equal to `b`) into
the width-`0` `onPort` realization side conditions, a pinned-outcome `StoreTriple`, and the
post-step width, frontier, untouched-port, `Memory.Modifies`, and `Q` facts. -/
theorem onPort_step {s : AddressSpaceStore ι} {b : Cslib.WordRAM.AddressSpace}
    (t : ι) (ht : (σ t).canWrite = true) (hb : s t = b)
    (p : Memory.Prog α) {c : ℕ} {S : Set ℕ} {Q : α → Memory.State → Prop}
    (pre : Memory.State → Prop) (hw : b.width = w)
    (hwf : Memory.WellFormed w ⟨b.mem, b.frontier⟩)
    (hpre : pre ⟨b.mem, b.frontier⟩)
    (hft : Memory.FramedTriple w ⟨b.mem, b.frontier⟩ p c S Q)
    (hfr : ∀ a m', Q a m' → m'.frontier ≤ b.frontier) :
    let sp := onPort t ht p
    let r := (spec σ 0).clientResult s sp
    let s' := (spec σ 0).clientState s sp
    ((s t).width = w ∧ Fits w (s t).frontier ∧ pre ⟨(s t).mem, (s t).frontier⟩ ∧
      ((Memory.spec 0).clientState ⟨(s t).mem, (s t).frontier⟩ p).frontier ≤ (s t).frontier) ∧
    StoreTriple w s sp c (StoreFootprint.only {t}) (fun a s₁ => a = r ∧ s₁ = s') ∧
    (s' t).width = w ∧ (s' t).frontier = b.frontier ∧
    (∀ q, q ≠ t → s' q = s q) ∧
    Memory.Modifies S ⟨b.mem, b.frontier⟩ ⟨(s' t).mem, (s' t).frontier⟩ ∧
    Q r ⟨(s' t).mem, (s' t).frontier⟩ := by
  subst b
  intro sp r s'
  obtain ⟨-, -, -, hQm⟩ := Memory.framedTriple_iff.mp hft
  have hfr0 : ((Memory.spec 0).clientState ⟨(s t).mem, (s t).frontier⟩ p).frontier ≤
      (s t).frontier := by
    rw [← Cslib.WordRAM.Realization.clientState_width w]
    exact hfr _ _ hQm
  obtain ⟨hv, hc, hms, hoth, hmod, hQ⟩ := storeTriple_iff.mp
    (of_framedTriple (σ := σ) t ht hw (fun a _ => hwf.mem_fits a) hft hfr)
  have hw' : ((spec σ w).clientState s (onPort t ht p) t).width = w :=
    (hms.width_eq t).trans hw
  have hfeq : ((spec σ w).clientState s (onPort t ht p) t).frontier = (s t).frontier :=
    hms.frontier_eq t (Set.notMem_empty t)
  have hr : (spec σ w).clientResult s (onPort t ht p) = r := clientResult_width w sp s
  have hs' : (spec σ w).clientState s (onPort t ht p) = s' := clientState_width w sp s
  rw [hs'] at hw' hfeq hoth hmod hQ
  rw [hr] at hQ
  exact ⟨⟨hw, hwf.frontier_fits, hpre, hfr0⟩,
    storeTriple_iff.mpr ⟨hv, hc, hms, hr, hs'⟩, hw', hfeq, hoth, hmod, hQ⟩

/-- Lift a read-only, store-preserving flat `Memory.FramedTriple` on writable port `t` (equal to
`b`) into the width-`0` `onPort` realization side conditions, an empty-footprint `StoreTriple`,
and exact width-`0` `clientResult`/`clientState` equalities. -/
theorem onPort_read_step {s : AddressSpaceStore ι} {b : Cslib.WordRAM.AddressSpace}
    (t : ι) (ht : (σ t).canWrite = true) (hb : s t = b)
    (p : Memory.Prog α) {c : ℕ} {S : Set ℕ} {v : α}
    (pre : Memory.State → Prop) (hw : b.width = w)
    (hwf : Memory.WellFormed w ⟨b.mem, b.frontier⟩)
    (hpre : pre ⟨b.mem, b.frontier⟩)
    (hft : Memory.FramedTriple w ⟨b.mem, b.frontier⟩ p c S
      (fun a m' => a = v ∧ m' = ⟨b.mem, b.frontier⟩)) :
    let sp := onPort t ht p
    ((s t).width = w ∧ Fits w (s t).frontier ∧ pre ⟨(s t).mem, (s t).frontier⟩ ∧
      ((Memory.spec 0).clientState ⟨(s t).mem, (s t).frontier⟩ p).frontier ≤ (s t).frontier) ∧
    StoreTriple w s sp c (StoreFootprint.only ∅) (fun a s₁ => a = v ∧ s₁ = s) ∧
    (spec σ 0).clientResult s sp = v ∧
    (spec σ 0).clientState s sp = s := by
  subst b
  intro sp
  obtain ⟨hok, htr, hw', -, hoth, -, hr, hm⟩ := onPort_step (σ := σ) (s := s) t ht rfl p pre
    hw hwf hpre hft (fun _ _ hq => (congrArg Memory.State.frontier hq.2).le)
  have hs_eq : (spec σ 0).clientState s sp = s := by
    funext q
    rcases eq_or_ne q t with rfl | hq
    · exact Cslib.WordRAM.AddressSpace.ext (hw'.trans hw.symm)
        (congrArg Memory.State.frontier hm) (congrArg Memory.State.mem hm)
    · exact hoth q hq
  obtain ⟨hv, hc, -, -⟩ := storeTriple_iff.mp htr
  exact ⟨hok, storeTriple_iff.mpr ⟨hv, hc,
      Eq.mpr (congrArg (ModifiesStore (StoreFootprint.only ∅) s)
        ((clientState_width w sp s).trans hs_eq))
        ⟨fun _ => rfl, fun _ _ => rfl, id, fun _ _ _ => rfl⟩,
      (clientResult_width w sp s).trans hr, (clientState_width w sp s).trans hs_eq⟩,
    hr, hs_eq⟩

end StoreTriple

/-- Boundary witness at `w = 0` with non-fitting `frontier = 1` (`¬Fits 0 1`):
`StoreTriple.of_framedTriple` lifts `Memory.write 0 0` onto port `false`, preserving the width-`1`
second port `true` and whole-store `Bounded`, while reading port `true`'s cell `0` (holding `1`) at
CPU width `w = 0` fails `StoreTriple`. -/
private example :
    let sig : AddressSpaceSig Bool := fun | false => .readWrite .fixed | true => .readOnly
    let s : AddressSpaceStore Bool := fun
      | false => ⟨0, 1, fun _ => 0⟩
      | true => Cslib.WordRAM.AddressSpace.ofMem 1 1 (fun _ => 1)
    let p : Prog sig Unit := onPort (σ := sig) false rfl (Memory.write 0 0)
    ¬Fits 0 (s false).frontier ∧
    StoreTriple (σ := sig) 0 s p 1 (StoreFootprint.only {false})
      (fun _ s' => s' true = s true ∧ s'.Bounded) ∧
    ¬StoreTriple (σ := sig) 0 s (read (σ := sig) true 0) 1
      (StoreFootprint.only ∅) (fun _ _ => True) := by
  intro sig s p
  have hnf : ¬Fits 0 1 := show ¬(1 < 2 ^ 0) by decide
  have hft : Memory.FramedTriple 0 ⟨(s false).mem, (s false).frontier⟩
      (Memory.write 0 0) 1 {0} (fun _ s' => s'.frontier = 1) :=
    Memory.FramedTriple.write (w := 0) (s := ⟨fun _ => 0, 1⟩) (S := {0})
      (a := 0) (v := 0) Nat.zero_lt_one (fits_zero 0) (Set.mem_singleton_self 0) rfl
  have hof := StoreTriple.of_framedTriple (σ := sig) (w := 0) (s := s) false rfl rfl
    (fun _ _ => fits_zero 0) hft (fun _ _ hf => hf.le)
  obtain ⟨hv, hc, hms, hoth, -, -⟩ := storeTriple_iff.mp hof
  have hsb : s.Bounded := fun
    | false => ⟨fun _ _ => fits_zero 0, fun _ _ => rfl⟩
    | true => Cslib.WordRAM.AddressSpace.ofMem_bounded (w := 1) (fr := 1)
        (fun _ _ => show 1 < 2 ^ 1 by decide)
  refine ⟨hnf, storeTriple_iff.mpr ⟨hv, hc, hms, hoth true (by decide), hms.bounded hsb⟩,
    fun hbad => ?_⟩
  obtain ⟨⟨⟨-, hfit⟩, -⟩, -⟩ := storeTriple_iff.mp hbad
  exact hnf hfit

end Cslib.DataStructure.WordRAM.AddressSpace.Store

end
