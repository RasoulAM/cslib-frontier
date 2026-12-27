/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Omega.ParityGameDeterminacy
public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.OmegaSequence.Temporal
import Mathlib.SetTheory.Cardinal.Order

/-!
# Positional Determinacy of Bounded-Priority Parity Games on Arbitrary Arenas

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
proof of uniform positional determinacy for two-player turn-based max-parity games with finitely
many priorities (`∀ v, G.prio v ≤ d`) on arbitrary — including countably infinite and
arbitrarily branching — arenas `V : Type*` ([EmersonJutla1991], [Mostowski1991],
[Zielonka1998], [Thomas1997]).

This extends `Cslib.Automata.Omega.ParityGame.positional_determinacy` (which requires `[Finite V]`)
to arbitrary arenas, as required by the membership games `G(A, t)` in Rabin's tree-automaton
complementation theorem ([Thomas1997], §6.2, Theorem 6.3).

The proof proceeds by induction on the priority bound `d`, using well-ordering fusion of closed
positional forcing regions (`ClosedOutside` / `ForcesObj`, specializing to both positional winning
regions `SubWin` with `X = ∅` and positional reachability attractors `ReachesPos`) in place of
finite cardinality recursion.

## Main results

* `Cslib.Automata.Omega.ParityGame.not_evenWinsPlay_and_oddWinsPlay`: no play satisfies both
  `EvenWinsPlay` and `OddWinsPlay`.
* `Cslib.Automata.Omega.ParityGame.evenWinsPlay_iff_not_odd_of_prio_le`: on any arena with
  bounded priorities `∀ v, G.prio v ≤ d`, `EvenWinsPlay` and `OddWinsPlay` are exact negations.
* `Cslib.Automata.Omega.ParityGame.positional_determinacy_of_prio_le`: Emerson–Jutla /
  Mostowski / Zielonka uniform positional determinacy on arbitrary arenas with bounded priorities.

## References

* [EmersonJutla1991]
* [Mostowski1991]
* [Zielonka1998]
* [Thomas1997]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Automata.Omega.ParityGame

open Set

/-! ### Part 1: Bounded-priority winning dichotomy -/

/-- No play can be won by both Player Even and Player Odd. -/
theorem not_evenWinsPlay_and_oddWinsPlay {V : Type*} (G : ParityGame V) (π : ℕ → V) :
    ¬ (G.EvenWinsPlay π ∧ G.OddWinsPlay π) := by
  rintro ⟨⟨p₁, hp₁, hinf₁, N₁, hbd₁⟩, ⟨p₂, hp₂, hinf₂, N₂, hbd₂⟩⟩
  obtain ⟨k₁, hk₁, hpk₁⟩ := hinf₁ N₂
  obtain ⟨k₂, hk₂, hpk₂⟩ := hinf₂ N₁
  have h1 : p₁ ≤ p₂ := hpk₁ ▸ hbd₂ k₁ hk₁
  have h2 : p₂ ≤ p₁ := hpk₂ ▸ hbd₁ k₂ hk₂
  have heq : p₁ = p₂ := le_antisymm h1 h2
  rw [heq] at hp₁
  exact Nat.not_odd_iff_even.mpr hp₁ hp₂

/-- On any arena with priorities bounded by `d`, every play has a maximum infinitely-occurring
priority `p ≤ d`, so `EvenWinsPlay π ↔ ¬ OddWinsPlay π`. -/
theorem evenWinsPlay_iff_not_odd_of_prio_le {V : Type*} (G : ParityGame V) {d : ℕ}
    (hd : ∀ v, G.prio v ≤ d) (π : ℕ → V) :
    G.EvenWinsPlay π ↔ ¬ G.OddWinsPlay π := by
  classical
  refine ⟨fun hE hO => G.not_evenWinsPlay_and_oddWinsPlay π ⟨hE, hO⟩, fun hnotO => ?_⟩
  let infP : Finset ℕ := (Finset.range (d + 1)).filter fun p => ∀ N, ∃ k ≥ N, G.prio (π k) = p
  have hfin : ∃ N₀, ∀ k ≥ N₀, G.prio (π k) ∈ infP := by
    let finP : Finset ℕ := Finset.range (d + 1) \ infP
    have hex : ∀ p : ℕ, ∃ M : ℕ, p ∈ finP → ∀ k ≥ M, G.prio (π k) ≠ p := by
      intro p
      by_cases hp : p ∈ finP
      · have hnot : ¬ ∀ N, ∃ k ≥ N, G.prio (π k) = p := fun h =>
          (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, h⟩)
        push Not at hnot
        obtain ⟨M, hM⟩ := hnot
        exact ⟨M, fun _ => hM⟩
      · exact ⟨0, fun h => absurd h hp⟩
    choose bound hbound using hex
    refine ⟨finP.sup bound, fun k hk => ?_⟩
    by_contra hnot
    have hmem : G.prio (π k) ∈ finP :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hd (π k))), hnot⟩
    exact hbound (G.prio (π k)) hmem k (le_trans (Finset.le_sup hmem) hk) rfl
  obtain ⟨N₀, hN₀⟩ := hfin
  have hne : infP.Nonempty := ⟨G.prio (π N₀), hN₀ N₀ le_rfl⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup infP hne id
  have hinf : ∀ N, ∃ k ≥ N, G.prio (π k) = p := (Finset.mem_filter.mp hp).2
  have hbd : ∃ N, ∀ k ≥ N, G.prio (π k) ≤ p :=
    ⟨N₀, fun k hk => le_trans (Finset.le_sup (f := id) (hN₀ k hk)) (le_of_eq hmax)⟩
  rcases Nat.even_or_odd p with hev | hodd
  · exact ⟨p, hev, hinf, hbd⟩
  · exact absurd ⟨p, hodd, hinf, hbd⟩ hnotO

/-! ### Part 2: Unified well-ordering fusion for forcing regions and attractors -/

private def IsSubarena {V : Type*} (G : ParityGame V) (U : Set V) : Prop :=
  ∀ u ∈ U, ∃ v ∈ U, G.adj u v

/-- Positional closure of a region `S ⊆ U` outside an exit target `X`: on `S \ X`, `plr`'s
positional strategy `σ` stays legally in `S` and all opponent moves inside `U` stay in `S`. -/
private structure ClosedOutside {V : Type*} (G : ParityGame V) (U : Set V) (plr : Bool)
    (X : Set V) (σ : PosStrategy V) (S : Set V) : Prop where
  subset : S ⊆ U
  closed_own : ∀ u ∈ S \ X, G.owner u = plr → G.adj u (σ u) ∧ σ u ∈ S
  closed_opp : ∀ u ∈ S \ X, G.owner u ≠ plr → ∀ v ∈ U, G.adj u v → v ∈ S

private theorem ClosedOutside.stay {V : Type*} {G : ParityGame V} {U X S : Set V}
    {plr : Bool} {σ : PosStrategy V} (h : G.ClosedOutside U plr X σ S)
    {π : ℕ → V} (h0 : π 0 ∈ S)
    (hU : ∀ k : ℕ, π k ∈ U ∧ G.adj (π k) (π (k + 1)))
    (hσ : ∀ k : ℕ, π k ∈ S \ X → G.owner (π k) = plr → π (k + 1) = σ (π k))
    (hnoX : ∀ k : ℕ, π k ∉ X) : ∀ k : ℕ, π k ∈ S
  | 0 => h0
  | k + 1 =>
    have ih := h.stay h0 hU hσ hnoX k
    if ho : G.owner (π k) = plr then
      (hσ k ⟨ih, hnoX k⟩ ho) ▸ (h.closed_own (π k) ⟨ih, hnoX k⟩ ho).2
    else
      h.closed_opp (π k) ⟨ih, hnoX k⟩ ho (π (k + 1)) (hU (k + 1)).1 (hU k).2

/-- A region `S ⊆ U` closed outside `X` under positional strategy `σ` where every play from `S`
consistent with `σ` on `S \ X` satisfies the objective `Obj`.
* Setting `X = ∅` and `Obj = G.WinsPlay plr` yields positional winning regions (`SubWin`).
* Setting `Obj = fun π => ∃ k, π k ∈ X` yields positional reachability attractors (`ReachesPos`).
-/
private structure ForcesObj {V : Type*} (G : ParityGame V) (U : Set V) (plr : Bool)
    (X : Set V) (Obj : (ℕ → V) → Prop) (σ : PosStrategy V) (S : Set V) : Prop where
  closed : G.ClosedOutside U plr X σ S
  forces : ∀ v₀ ∈ S, ∀ π : ℕ → V,
    π 0 = v₀ →
    (∀ k : ℕ, π k ∈ U ∧ G.adj (π k) (π (k + 1))) →
    (∀ k : ℕ, π k ∈ S \ X → G.owner (π k) = plr → π (k + 1) = σ (π k)) →
    Obj π

private abbrev SubWin {V : Type*} (G : ParityGame V) (U : Set V) (plr : Bool)
    (σ : PosStrategy V) (W : Set V) : Prop :=
  G.ForcesObj U plr ∅ (G.WinsPlay plr) σ W

private abbrev ReachesPos {V : Type*} (G : ParityGame V) (U : Set V) (plr : Bool)
    (X : Set V) (σ : PosStrategy V) (A : Set V) : Prop :=
  G.ForcesObj U plr X (fun π => ∃ k : ℕ, π k ∈ X) σ A

/-- Well-ordering fusion for any tail-invariant forcing objective `Obj` containing `X`: the union
`S_max` of all `ForcesObj` sets admits a single uniform positional strategy. -/
private theorem forcesObj_fusion {V : Type*} (G : ParityGame V) (U : Set V) (plr : Bool)
    (X : Set V) (Obj : (ℕ → V) → Prop)
    (hshift : ∀ π k, Obj (fun j => π (k + j)) → Obj π)
    (hX : ∀ π, (∃ k, π k ∈ X) → Obj π) :
    let S_max : Set V :=
      {u | ∃ (S : Set V) (σ : PosStrategy V), u ∈ S ∧ G.ForcesObj U plr X Obj σ S}
    ∃ σ : PosStrategy V, G.ForcesObj U plr X Obj σ S_max := by
  classical
  intro S_max
  let Pair := {p : Set V × PosStrategy V // G.ForcesObj U plr X Obj p.2 p.1}
  let r := @WellOrderingRel Pair
  have hr : WellFounded r := WellOrderingRel.isWellOrder.wf
  have hmin_ex : ∀ u ∈ S_max, ∃ p : Pair, u ∈ p.val.1 ∧ ∀ q : Pair, r q p → u ∉ q.val.1 := by
    rintro u ⟨S, σ, huS, hf⟩
    obtain ⟨p, hp, hmin⟩ := hr.has_min {q : Pair | u ∈ q.val.1} ⟨⟨(S, σ), hf⟩, huS⟩
    exact ⟨p, hp, fun q hqp hq => hmin q hq hqp⟩
  let idx (u : V) : Option Pair :=
    if h : u ∈ S_max then some (Classical.choose (hmin_ex u h)) else none
  let σ : PosStrategy V := fun u =>
    match idx u with | some p => p.val.2 u | none => u
  have hidx_some : ∀ {u} (h : u ∈ S_max), ∃ p : Pair,
      idx u = some p ∧ u ∈ p.val.1 ∧ ∀ q : Pair, r q p → u ∉ q.val.1 := fun h =>
    ⟨Classical.choose (hmin_ex _ h), dite_eq_left h, Classical.choose_spec (hmin_ex _ h)⟩
  have hcl : G.ClosedOutside U plr X σ S_max := by
    refine ⟨fun _ ⟨_, _, hu, hf⟩ => hf.closed.subset hu, fun u ⟨hu, huX⟩ ho => ?_,
      fun u ⟨hu, huX⟩ ho v hvU hadj => ?_⟩
    · obtain ⟨p, hp, hup, _⟩ := hidx_some hu
      have hσu : σ u = p.val.2 u := by simp only [σ, hp]
      obtain ⟨hadj, hm⟩ := p.property.closed.closed_own u ⟨hup, huX⟩ ho
      exact ⟨hσu ▸ hadj, p.val.1, p.val.2, hσu ▸ hm, p.property⟩
    · obtain ⟨p, hp, hup, _⟩ := hidx_some hu
      have hm := p.property.closed.closed_opp u ⟨hup, huX⟩ ho v hvU hadj
      exact ⟨p.val.1, p.val.2, hm, p.property⟩
  refine ⟨σ, hcl, fun v₀ hv₀ π h0 hUπ hσπ => ?_⟩
  by_contra hnoObj
  have hnoX : ∀ k, π k ∉ X := fun k hkX => hnoObj (hX π ⟨k, hkX⟩)
  have hstay : ∀ k, π k ∈ S_max := hcl.stay (h0 ▸ hv₀) hUπ hσπ hnoX
  let f : ℕ → Pair := fun k => Classical.choose (hmin_ex (π k) (hstay k))
  have hf_spec : ∀ k, idx (π k) = some (f k) ∧ π k ∈ (f k).val.1 ∧
      ∀ q : Pair, r q (f k) → π k ∉ q.val.1 :=
    fun k => ⟨dite_eq_left (hstay k), Classical.choose_spec (hmin_ex (π k) (hstay k))⟩
  have hdec : ∀ k, f (k + 1) = f k ∨ r (f (k + 1)) (f k) := by
    intro k
    have hmem : π (k + 1) ∈ (f k).val.1 := by
      by_cases ho : G.owner (π k) = plr
      · have hσk : σ (π k) = (f k).val.2 (π k) := by simp only [σ, (hf_spec k).1]
        rw [hσπ k ⟨hstay k, hnoX k⟩ ho, hσk]
        exact ((f k).property.closed.closed_own _ ⟨(hf_spec k).2.1, hnoX k⟩ ho).2
      · exact (f k).property.closed.closed_opp _ ⟨(hf_spec k).2.1, hnoX k⟩ ho _
          (hUπ (k + 1)).1 (hUπ k).2
    rcases trichotomous (r := r) (f (k + 1)) (f k) with hlt | heq | hgt
    · exact Or.inr hlt
    · exact Or.inl heq
    · exact absurd hmem ((hf_spec (k + 1)).2.2 (f k) hgt)
  obtain ⟨_, _, ⟨⟩⟩ := ωSequence.leadsTo_wf (xs := ⟨f⟩) hr (fun p => {p}) ∅
    (fun p => ωSequence.leadsTo_of_step_of_exit
      (fun k ⟨hk, _⟩ => (hdec k).elim (fun h => .inl (h.trans hk))
        fun h => .inr (.inr ⟨_, (show f k = p from hk) ▸ h, rfl⟩))
      fun k₀ hk₀ => absurd (hshift π k₀ ((f k₀).property.forces (π k₀) (hf_spec k₀).2.1
        (fun j => π (k₀ + j)) rfl (fun j => hUπ (k₀ + j)) fun j _ ho => by
          have hidx : idx (π (k₀ + j)) = some (f k₀) := (hf_spec (k₀ + j)).1.trans
            (congrArg some ((hk₀ _ (Nat.le_add_right k₀ j)).1.trans (hk₀ k₀ le_rfl).1.symm))
          rw [← Nat.add_assoc, hσπ (k₀ + j) ⟨hstay (k₀ + j), hnoX (k₀ + j)⟩ ho]
          simp only [σ, hidx])) hnoObj) 0 ⟨f 0, rfl⟩

/-- One-step closure of a maximal forcing region `S_max`: `X ∩ U ⊆ S_max`, its complement
`U \ S_max` is a subarena, and `plr` has no edges from `U \ S_max` into `S_max`. -/
private theorem forcesObj_max_complement {V : Type*} (G : ParityGame V) {U : Set V}
    (hU : G.IsSubarena U) (plr : Bool) (X : Set V) (Obj : (ℕ → V) → Prop)
    (hshift : ∀ π k, Obj (fun j => π (k + j)) → Obj π)
    (hX : ∀ π, (∃ k, π k ∈ X) → Obj π) :
    let S_max : Set V :=
      {u | ∃ (S : Set V) (σ : PosStrategy V), u ∈ S ∧ G.ForcesObj U plr X Obj σ S}
    X ∩ U ⊆ S_max ∧
    G.IsSubarena (U \ S_max) ∧
    (∀ u ∈ U \ S_max, G.owner u = plr → ∀ v ∈ U, G.adj u v → v ∈ U \ S_max) := by
  classical
  intro S_max
  obtain ⟨σ, hσ⟩ := G.forcesObj_fusion U plr X Obj hshift hX
  have hXU : X ∩ U ⊆ S_max := fun u ⟨huX, huU⟩ =>
    ⟨X ∩ U, id, ⟨huX, huU⟩,
      ⟨⟨Set.inter_subset_right, fun _ ⟨⟨hwX, _⟩, hnot⟩ => absurd hwX hnot,
        fun _ ⟨⟨hwX, _⟩, hnot⟩ => absurd hwX hnot⟩,
       fun v₀ ⟨hvX, _⟩ π h0 _ _ => hX π ⟨0, h0.symm ▸ hvX⟩⟩⟩
  have hfromS : ∀ {u : V} (σ' : PosStrategy V),
      (∀ w ∈ S_max, σ' w = σ w) →
      ∀ (π : ℕ → V),
        (∀ k, π k ∈ U ∧ G.adj (π k) (π (k + 1))) →
        (∀ k, π k ∈ (S_max ∪ {u}) \ X → G.owner (π k) = plr → π (k + 1) = σ' (π k)) →
        ∀ k, π k ∈ S_max → Obj π := fun σ' hσ'_eq π hUπ hσ'π k hkS =>
    hshift π k (hσ.forces (π k) hkS (fun j => π (k + j)) rfl (fun j => hUπ (k + j))
      fun j ⟨hjS, hjX⟩ ho => by
        rw [show k + (j + 1) = (k + j) + 1 by omega,
          hσ'π (k + j) ⟨Or.inl hjS, hjX⟩ ho, hσ'_eq _ hjS])
  have hext : ∀ {u : V}, u ∈ U → u ∉ S_max → ∀ (σ' : PosStrategy V),
      (∀ w ∈ S_max, σ' w = σ w) →
      (G.owner u = plr → G.adj u (σ' u) ∧ σ' u ∈ S_max) →
      (G.owner u ≠ plr → ∀ z ∈ U, G.adj u z → z ∈ S_max) → False := by
    intro u huU huS σ' hσ'_eq hown hopp
    have huX : u ∉ X := fun h => huS (hXU ⟨h, huU⟩)
    refine huS ⟨S_max ∪ {u}, σ', Or.inr rfl,
      ⟨⟨Set.union_subset hσ.closed.subset (Set.singleton_subset_iff.mpr huU), ?_, ?_⟩, ?_⟩⟩
    · rintro w ⟨hwS | rfl, hwX⟩ hwo
      · rw [hσ'_eq w hwS]
        exact ⟨(hσ.closed.closed_own w ⟨hwS, hwX⟩ hwo).1,
          Or.inl (hσ.closed.closed_own w ⟨hwS, hwX⟩ hwo).2⟩
      · exact ⟨(hown hwo).1, Or.inl (hown hwo).2⟩
    · rintro w ⟨hwS | rfl, hwX⟩ hwo z hzU hadjz
      · exact Or.inl (hσ.closed.closed_opp w ⟨hwS, hwX⟩ hwo z hzU hadjz)
      · exact Or.inl (hopp hwo z hzU hadjz)
    · rintro v₀ (hvS | rfl) π h0 hUπ hσ'π
      · exact hfromS σ' hσ'_eq π hUπ hσ'π 0 (h0 ▸ hvS)
      · refine hfromS σ' hσ'_eq π hUπ hσ'π 1 ?_
        by_cases ho : G.owner v₀ = plr
        · rw [hσ'π 0 ⟨Or.inr h0, h0 ▸ huX⟩ (h0 ▸ ho), h0]
          exact (hown ho).2
        · exact hopp ho (π 1) (hUπ 1).1 (h0 ▸ (hUπ 0).2)
  have hno_own : ∀ u ∈ U \ S_max, G.owner u = plr → ∀ v ∈ S_max, ¬ G.adj u v :=
    fun u ⟨huU, huS⟩ ho v hvS hadj =>
      hext huU huS (fun w => if w = u then v else σ w)
        (fun w hw => by simp only [show w ≠ u from fun h => huS (h ▸ hw), ↓reduceIte])
        (fun _ => by simpa only [↓reduceIte] using ⟨hadj, hvS⟩) (fun hne => absurd ho hne)
  refine ⟨hXU, fun u hu => ?_,
    fun u hu ho v hvU hadj => ⟨hvU, fun hvS => hno_own u hu ho v hvS hadj⟩⟩
  by_cases ho : G.owner u = plr
  · obtain ⟨v, hvU, hadj⟩ := hU u hu.1
    exact ⟨v, ⟨hvU, fun hvS => hno_own u hu ho v hvS hadj⟩, hadj⟩
  · by_contra hall
    push Not at hall
    exact hext hu.1 hu.2 σ (fun _ _ => rfl) (fun h => absurd h ho)
      (fun _ z hzU hadj => by_contra fun hzS => hall z ⟨hzU, hzS⟩ hadj)

/-! ### Part 3: Priority-bound induction and arbitrary-arena positional determinacy -/

private theorem subWin_lift_of_trap {V : Type*} (G : ParityGame V) {U B W : Set V}
    {plr : Bool} {σ : PosStrategy V}
    (hUB_trap : ∀ u ∈ U \ B, G.owner u = !plr → ∀ v ∈ U, G.adj u v → v ∈ U \ B)
    (hσ : G.SubWin (U \ B) plr σ W) :
    G.SubWin U plr σ W := by
  have hcl : G.ClosedOutside U plr ∅ σ W :=
    ⟨Set.Subset.trans hσ.closed.subset Set.sdiff_subset, hσ.closed.closed_own,
      fun u hu ho v hvU hadj =>
        hσ.closed.closed_opp u hu ho v
          (hUB_trap u (hσ.closed.subset hu.1) (Bool.eq_not_of_ne ho) v hvU hadj) hadj⟩
  exact ⟨hcl, fun v₀ hv₀ π h0 hUπ hσπ =>
    have hstay := hcl.stay (h0 ▸ hv₀) hUπ hσπ (fun _ => id)
    hσ.forces v₀ hv₀ π h0 (fun k => ⟨hσ.closed.subset (hstay k), (hUπ k).2⟩) hσπ⟩

private theorem subWin_combine_union {V : Type*} (G : ParityGame V)
    {U A W_opp W₂ : Set V} {plr : Bool} {τ₁ τ₂ : PosStrategy V}
    (hW₁ : G.SubWin U (!plr) τ₁ W_opp)
    (hUA_trap : ∀ u ∈ (U \ W_opp) \ A, G.owner u = plr →
      ∀ v ∈ U \ W_opp, G.adj u v → v ∈ (U \ W_opp) \ A)
    (hW₂ : G.SubWin ((U \ W_opp) \ A) (!plr) τ₂ W₂) :
    ∃ τ : PosStrategy V, G.SubWin U (!plr) τ (W_opp ∪ W₂) := by
  classical
  let τ : PosStrategy V := fun u => if u ∈ W_opp then τ₁ u else τ₂ u
  have hcl : G.ClosedOutside U (!plr) ∅ τ (W_opp ∪ W₂) := by
    refine ⟨Set.union_subset hW₁.closed.subset (Set.Subset.trans hW₂.closed.subset
      (Set.Subset.trans Set.sdiff_subset Set.sdiff_subset)), ?_, ?_⟩
    · intro u ⟨hu, _⟩ ho
      by_cases hu1 : u ∈ W_opp
      · simp only [τ, hu1, ↓reduceIte]
        obtain ⟨hadj, hm⟩ := hW₁.closed.closed_own u ⟨hu1, id⟩ ho
        exact ⟨hadj, Or.inl hm⟩
      · simp only [τ, hu1, ↓reduceIte]
        obtain ⟨hadj, hm⟩ := hW₂.closed.closed_own u ⟨hu.resolve_left hu1, id⟩ ho
        exact ⟨hadj, Or.inr hm⟩
    · intro u ⟨hu, _⟩ ho v hvU hadj
      by_cases hu1 : u ∈ W_opp
      · exact Or.inl (hW₁.closed.closed_opp u ⟨hu1, id⟩ ho v hvU hadj)
      · by_cases hv1 : v ∈ W_opp
        · exact Or.inl hv1
        · have ho' : G.owner u = plr := by
            have := Bool.eq_not_of_ne ho
            rwa [Bool.not_not] at this
          have hvUA := hUA_trap u (hW₂.closed.subset (hu.resolve_left hu1)) ho' v ⟨hvU, hv1⟩ hadj
          exact Or.inr (hW₂.closed.closed_opp u ⟨hu.resolve_left hu1, id⟩ ho v hvUA hadj)
  refine ⟨τ, hcl, fun v₀ hv₀ π h0 hUπ hτπ => ?_⟩
  by_cases hev : ∃ k : ℕ, π k ∈ W_opp
  · obtain ⟨k₀, hk₀⟩ := hev
    rw [← G.winsPlay_shift_iff (!plr) π k₀]
    refine hW₁.forces (π k₀) hk₀ (fun j => π (k₀ + j)) rfl (fun j => hUπ (k₀ + j))
      fun j ⟨hj1, _⟩ ho => ?_
    rw [show k₀ + (j + 1) = (k₀ + j) + 1 by omega, hτπ (k₀ + j) ⟨Or.inl hj1, id⟩ ho]
    simp only [τ, hj1, ↓reduceIte]
  · push Not at hev
    have hv₀2 : v₀ ∈ W₂ := hv₀.resolve_left (h0 ▸ hev 0)
    have hstay2 : ∀ k, π k ∈ W₂ :=
      fun k => (hcl.stay (h0 ▸ hv₀) hUπ hτπ (fun _ => id) k).resolve_left (hev k)
    refine hW₂.forces v₀ hv₀2 π h0 (fun k => ⟨hW₂.closed.subset (hstay2 k), (hUπ k).2⟩)
      fun k ⟨hk2, _⟩ ho => ?_
    rw [hτπ k ⟨Or.inr hk2, id⟩ ho]
    simp only [τ, hev k, ↓reduceIte]

private theorem subWin_full_of_attractor_and_rest {V : Type*} (G : ParityGame V)
    {U' A : Set V} {d : ℕ} (hU'_sub : G.IsSubarena U') (hd : ∀ u ∈ U', G.prio u ≤ d)
    {σA σ'' : PosStrategy V}
    (hA_rec : G.ReachesPos U' (decide (d % 2 = 0)) {u ∈ U' | G.prio u = d} σA A)
    (hσ'' : G.SubWin (U' \ A) (decide (d % 2 = 0)) σ'' (U' \ A)) :
    ∃ σ : PosStrategy V, G.SubWin U' (decide (d % 2 = 0)) σ U' := by
  classical
  set plr := decide (d % 2 = 0)
  set Pd : Set V := {u ∈ U' | G.prio u = d}
  have hex_U' : ∀ u : V, ∃ v : V, u ∈ U' → v ∈ U' ∧ G.adj u v := fun u =>
    if hu : u ∈ U' then let ⟨v, hv, hadj⟩ := hU'_sub u hu; ⟨v, fun _ => ⟨hv, hadj⟩⟩
    else ⟨u, fun h => absurd h hu⟩
  choose fU hfU using hex_U'
  let σ : PosStrategy V := fun u =>
    if u ∈ U' \ A then σ'' u else if u ∈ A \ Pd then σA u else fU u
  refine ⟨σ, ⟨Set.Subset.rfl, fun u ⟨hu, _⟩ ho => ?_, fun _ _ _ v hv _ => hv⟩,
    fun _ _ π _ hUπ hσπ => ?_⟩
  · by_cases huUA : u ∈ U' \ A
    · simp only [σ, huUA, ↓reduceIte]
      obtain ⟨hadj, hm⟩ := hσ''.closed.closed_own u ⟨huUA, id⟩ ho
      exact ⟨hadj, hm.1⟩
    · by_cases huAPd : u ∈ A \ Pd
      · simp only [σ, huUA, huAPd, ↓reduceIte]
        obtain ⟨hadj, hm⟩ := hA_rec.closed.closed_own u huAPd ho
        exact ⟨hadj, hA_rec.closed.subset hm⟩
      · simp only [σ, huUA, huAPd, ↓reduceIte]
        exact ⟨(hfU u hu).2, (hfU u hu).1⟩
  · by_cases hinf : ∀ N : ℕ, ∃ k ≥ N, G.prio (π k) = d
    · exact G.winsPlay_of_inf_and_le hinf ⟨0, fun k _ => hd (π k) (hUπ k).1⟩
    · push Not at hinf
      obtain ⟨N, hN⟩ := hinf
      have hstayUA : ∀ k ≥ N, π k ∈ U' \ A := fun k hk => ⟨(hUπ k).1, fun hkA => by
        obtain ⟨j, hjPd⟩ := hA_rec.forces (π k) hkA (fun j => π (k + j)) rfl
          (fun j => hUπ (k + j)) (fun j ⟨hjA, hjnot⟩ ho => by
            rw [show k + (j + 1) = (k + j) + 1 by omega,
              hσπ (k + j) ⟨(hUπ (k + j)).1, id⟩ ho]
            simp only [σ, show π (k + j) ∉ U' \ A from fun h => h.2 hjA,
              show π (k + j) ∈ A \ Pd from ⟨hjA, hjnot⟩, ↓reduceIte])
        exact hN (k + j) (by omega) hjPd.2⟩
      rw [← G.winsPlay_shift_iff plr π N]
      refine hσ''.forces (π N) (hstayUA N le_rfl) (fun j => π (N + j)) rfl
        (fun j => ⟨hstayUA (N + j) (by omega), (hUπ (N + j)).2⟩) fun j _ ho => ?_
      rw [show N + (j + 1) = (N + j) + 1 by omega, hσπ (N + j) ⟨(hUπ (N + j)).1, id⟩ ho]
      simp only [σ, hstayUA (N + j) (by omega), ↓reduceIte]

/-- Core induction on the priority bound `d`: every subarena `U` with priorities `≤ d` partitions
into uniform positional winning regions for Even and Odd. -/
private theorem subarena_positional_determinacy :
    ∀ (d : ℕ) {V : Type*} (G : ParityGame V) (U : Set V),
      G.IsSubarena U → (∀ u ∈ U, G.prio u ≤ d) →
      ∃ (W_E W_O : Set V) (σ_E τ_O : PosStrategy V),
        W_E ∪ W_O = U ∧ G.SubWin U true σ_E W_E ∧ G.SubWin U false τ_O W_O
  | d, V, G, U, hU_sub, hd => by
    let plr := decide (d % 2 = 0)
    let opp := !plr
    have hshiftW : ∀ (b : Bool) π k, G.WinsPlay b (fun j => π (k + j)) → G.WinsPlay b π :=
      fun b π k => (G.winsPlay_shift_iff b π k).mp
    have hX0 : ∀ (b : Bool) π, (∃ k, π k ∈ (∅ : Set V)) → G.WinsPlay b π :=
      fun _ _ ⟨_, h⟩ => h.elim
    let W_opp : Set V := {u | ∃ (W : Set V) (τ : PosStrategy V), u ∈ W ∧ G.SubWin U opp τ W}
    obtain ⟨τ_opp, hτ_opp⟩ := G.forcesObj_fusion U opp ∅ (G.WinsPlay opp) (hshiftW opp) (hX0 opp)
    obtain ⟨_, hU'_sub, hU'_trap⟩ :=
      G.forcesObj_max_complement hU_sub opp ∅ (G.WinsPlay opp) (hshiftW opp) (hX0 opp)
    let U' : Set V := U \ W_opp
    let Pd : Set V := {u ∈ U' | G.prio u = d}
    let A : Set V :=
      {u | ∃ (S : Set V) (σ : PosStrategy V), u ∈ S ∧ G.ReachesPos U' plr Pd σ S}
    obtain ⟨σA, hσA⟩ := G.forcesObj_fusion U' plr Pd (fun π => ∃ k, π k ∈ Pd)
      (fun _ k ⟨j, hj⟩ => ⟨k + j, hj⟩) (fun _ h => h)
    obtain ⟨hPdA, hU''_sub, hU''_trap⟩ := G.forcesObj_max_complement hU'_sub plr Pd
      (fun π => ∃ k, π k ∈ Pd) (fun _ k ⟨j, hj⟩ => ⟨k + j, hj⟩) (fun _ h => h)
    have hU''_win : ∃ σ'' : PosStrategy V, G.SubWin (U' \ A) plr σ'' (U' \ A) := by
      cases d with
      | zero =>
        have hempty : U' \ A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun u ⟨hu', huA⟩ =>
          huA (hPdA ⟨⟨hu', Nat.eq_zero_of_le_zero (hd u hu'.1)⟩, hu'⟩)
        rw [hempty]
        exact ⟨id, ⟨⟨Set.Subset.rfl, fun _ h => h.1.elim, fun _ h => h.1.elim⟩, fun _ h => h.elim⟩⟩
      | succ d' =>
        have hd'' : ∀ u ∈ U' \ A, G.prio u ≤ d' := fun u ⟨hu', huA⟩ => by
          have hle : G.prio u ≤ d' + 1 := hd u hu'.1
          have hne : G.prio u ≠ d' + 1 := fun heq => huA (hPdA ⟨⟨hu', heq⟩, hu'⟩)
          omega
        obtain ⟨W''_E, W''_O, σ''_E, τ''_O, hunion'', hE'', hO''⟩ :=
          subarena_positional_determinacy d' G (U' \ A) hU''_sub hd''
        have hW''_opp_empty : ∀ {W'' τ''}, G.SubWin (U' \ A) opp τ'' W'' → W'' = ∅ := by
          intro W'' τ'' hτ''
          obtain ⟨τ_comb, hτ_comb⟩ := G.subWin_combine_union hτ_opp hU''_trap hτ''
          exact Set.eq_empty_iff_forall_notMem.mpr fun u hu =>
            (hτ''.closed.subset hu).1.2 ⟨_, τ_comb, Or.inr hu, hτ_comb⟩
        cases hplr : plr
        · have hopp : opp = true := by simp [opp, hplr]
          have hE0 := hW''_opp_empty (hopp.symm ▸ hE'')
          have heq : W''_O = U' \ A := by simpa only [hE0, Set.empty_union] using hunion''
          exact ⟨τ''_O, heq ▸ hO''⟩
        · have hopp : opp = false := by simp [opp, hplr]
          have hO0 := hW''_opp_empty (hopp.symm ▸ hO'')
          have heq : W''_E = U' \ A := by simpa only [hO0, Set.union_empty] using hunion''
          exact ⟨σ''_E, heq ▸ hE''⟩
    obtain ⟨σ'', hσ''⟩ := hU''_win
    obtain ⟨σ_plr', hσ_plr'⟩ :=
      G.subWin_full_of_attractor_and_rest hU'_sub (fun u hu => hd u hu.1) hσA hσ''
    have hσ_plr : G.SubWin U plr σ_plr' U' := G.subWin_lift_of_trap hU'_trap hσ_plr'
    have hunion : U' ∪ W_opp = U := Set.sdiff_union_of_subset hτ_opp.closed.subset
    cases hplr : plr
    · have hopp : opp = true := by simp [opp, hplr]
      exact ⟨W_opp, U', τ_opp, σ_plr', Set.union_comm U' W_opp ▸ hunion,
        hopp ▸ hτ_opp, hplr ▸ hσ_plr⟩
    · have hopp : opp = false := by simp [opp, hplr]
      exact ⟨U', W_opp, σ_plr', τ_opp, hunion, hplr ▸ hσ_plr, hopp ▸ hτ_opp⟩

private theorem extend_subWin_strategy {V : Type*} (G : ParityGame V) {plr : Bool}
    {σ : PosStrategy V} {W : Set V} (hW : G.SubWin Set.univ plr σ W) :
    ∃ σ' : PosStrategy V, G.IsLegalPos plr σ' ∧
      ∀ v₀ ∈ W, ∀ π : ℕ → V,
        π 0 = v₀ →
        (∀ k : ℕ, G.adj (π k) (π (k + 1))) →
        (∀ k : ℕ, G.owner (π k) = plr → π (k + 1) = σ' (π k)) →
        G.WinsPlay plr π := by
  classical
  choose f_any hf_any using G.sinkFree
  let σ' : PosStrategy V := fun u => if u ∈ W then σ u else f_any u
  have hleg : G.IsLegalPos plr σ' := fun u ho => by
    by_cases hu : u ∈ W
    · simp only [σ', hu, ↓reduceIte]
      exact (hW.closed.closed_own u ⟨hu, id⟩ ho).1
    · simp only [σ', hu, ↓reduceIte]
      exact hf_any u
  refine ⟨σ', hleg, fun v₀ hv₀ π h0 hadj hπ =>
    hW.forces v₀ hv₀ π h0 (fun k => ⟨trivial, hadj k⟩) fun k ⟨hkW, _⟩ ho => by
      rw [hπ k ho]
      simp only [σ', hkW, ↓reduceIte]⟩

/-- **Uniform positional determinacy of bounded-priority parity games on arbitrary arenas**
([EmersonJutla1991], [Mostowski1991], [Zielonka1998], [Thomas1997]): for any sink-free parity
game `G` on an arbitrary (possibly infinite) arena `V` whose priorities are bounded by `d`, the
winning regions `G.winEven` and `G.winOdd` partition `V`, and each player has a uniform positional
winning strategy on their winning region against all history-dependent opponent strategies. -/
theorem positional_determinacy_of_prio_le {V : Type*} (G : ParityGame V) {d : ℕ}
    (hd : ∀ v : V, G.prio v ≤ d) :
    Disjoint G.winEven G.winOdd ∧
    G.winEven ∪ G.winOdd = Set.univ ∧
    (∃ σ_E : PosStrategy V, ∀ v ∈ G.winEven, G.PosWinsEvenFrom σ_E v) ∧
    (∃ τ_O : PosStrategy V, ∀ v ∈ G.winOdd, G.PosWinsOddFrom τ_O v) := by
  have huniv_sub : G.IsSubarena Set.univ := fun u _ =>
    let ⟨v, hadj⟩ := G.sinkFree u
    ⟨v, trivial, hadj⟩
  obtain ⟨W_E, W_O, σ, τ, hunion, hσ, hτ⟩ :=
    subarena_positional_determinacy d G Set.univ huniv_sub (fun u _ => hd u)
  obtain ⟨σ_E, hσE_leg, hσE_win⟩ := G.extend_subWin_strategy hσ
  obtain ⟨τ_O, hτO_leg, hτO_win⟩ := G.extend_subWin_strategy hτ
  have hposE : ∀ v ∈ W_E, G.PosWinsEvenFrom σ_E v := fun v hv =>
    ⟨hσE_leg, fun τ' hτ' =>
      hσE_win v hv (G.playOf σ_E.toHist τ' v) rfl
        (G.playOf_adj (fun h ho => hσE_leg _ ho) hτ' v)
        (fun k ho => by
          rw [G.playOf_succ, ite_eq_left ho]
          rfl)⟩
  have hposO : ∀ v ∈ W_O, G.PosWinsOddFrom τ_O v := fun v hv =>
    ⟨hτO_leg, fun σ' hσ' =>
      hτO_win v hv (G.playOf σ' τ_O.toHist v) rfl
        (G.playOf_adj hσ' (fun h ho => hτO_leg _ ho) v)
        (fun k ho => by
          have hne : G.owner (G.playOf σ' τ_O.toHist v k) ≠ true := by
            rw [ho]
            exact Bool.false_ne_true
          rw [G.playOf_succ, ite_eq_right hne]
          rfl)⟩
  have hdisj : Disjoint G.winEven G.winOdd := by
    rw [Set.disjoint_left]
    rintro v₀ ⟨σ', hσ', hwE⟩ ⟨τ', hτ', hwO⟩
    exact G.not_evenWinsPlay_and_oddWinsPlay (G.playOf σ' τ' v₀) ⟨hwE τ' hτ', hwO σ' hσ'⟩
  have hWE_sub : W_E ⊆ G.winEven := fun v hv =>
    ⟨σ_E.toHist, fun h ho => (hposE v hv).1 _ ho, (hposE v hv).2⟩
  have hWO_sub : W_O ⊆ G.winOdd := fun v hv =>
    ⟨τ_O.toHist, fun h ho => (hposO v hv).1 _ ho, (hposO v hv).2⟩
  have hWE_eq : W_E = G.winEven := Set.Subset.antisymm hWE_sub fun v hv =>
    (hunion.symm ▸ trivial : v ∈ W_E ∪ W_O).resolve_right fun hvO =>
      Set.disjoint_left.mp hdisj hv (hWO_sub hvO)
  have hWO_eq : W_O = G.winOdd := Set.Subset.antisymm hWO_sub fun v hv =>
    (hunion.symm ▸ trivial : v ∈ W_E ∪ W_O).resolve_left fun hvE =>
      Set.disjoint_left.mp hdisj (hWE_sub hvE) hv
  exact ⟨hdisj, by rw [← hWE_eq, ← hWO_eq, hunion],
    ⟨σ_E, fun v hv => hposE v (hWE_eq ▸ hv)⟩,
    ⟨τ_O, fun v hv => hposO v (hWO_eq ▸ hv)⟩⟩

end Cslib.Automata.Omega.ParityGame
