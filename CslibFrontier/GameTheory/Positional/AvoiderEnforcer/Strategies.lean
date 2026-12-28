/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Positional.AvoiderEnforcer.Positions
import CslibFrontier.GameTheory.Positional.AvoiderEnforcer.Rename

/-!
# Avoider-enforcer games: strategies

Three ways to show that a player wins an avoider-enforcer game.

* **Pairing.** A player may assume that a pair `{u, v}` of free cells has already been played, the
  avoider claiming `u` and the enforcer `v`, if the opposite outcome of the pair is no worse for
  that player (`Cslib.GameTheory.Positional.AvoiderWinsAt.of_pair`,
  `Cslib.GameTheory.Positional.EnforcerWinsAt.of_pair`): the player answers every move in the pair
  by the other cell of the pair, and otherwise plays as in the position with the pair played. If
  the opponent claims `u`, the player gets the opposite outcome, which by assumption is no worse.
  Several pairs are assumed one after the other, each one in the position in which the earlier ones
  are played.
* **Switch domination.** If every avoider set that contains the cell `a` also contains the cell
  `b`, then the enforcer gains nothing by claiming `b` instead of `a`
  (`Cslib.GameTheory.Positional.AvoiderWinsAt.of_dominated`): the avoider plays as if the enforcer
  had claimed `a`, with the cells `a` and `b` exchanged.
* **Invariants.** A property of the positions with the enforcer to move that holds at the start,
  can be restored after every enforcer move by a reply, and implies a win at the end
  (`Cslib.GameTheory.Positional.AvoiderWinsAt.of_invariant`,
  `Cslib.GameTheory.Positional.EnforcerWinsAt.of_invariant`). The avoider's replies may use switch
  domination.

## Main results

* `Cslib.GameTheory.Positional.AvoiderWinsAt.of_pair`,
  `Cslib.GameTheory.Positional.EnforcerWinsAt.of_pair`: a pair of free cells may be assumed played.
* `Cslib.GameTheory.Positional.AvoiderWinsAt.of_dominated`: switch domination.
* `Cslib.GameTheory.Positional.AvoiderWinsAt.of_invariant`,
  `Cslib.GameTheory.Positional.EnforcerWinsAt.of_invariant`: invariants.
* `Cslib.GameTheory.Positional.EnforcerWinsAt.of_lost`,
  `Cslib.GameTheory.Positional.EnforcerWinsAt.of_one`: the enforcer wins once the avoider holds an
  avoider set, or all of one but a free cell.
-/

public section

namespace Cslib.GameTheory.Positional

variable {C J : Type*} [DecidableEq C] {A : J → Finset C}

/-! ### Pairing -/

section Pairing

variable {u v : C}

private theorem erase_insert_insert {F : Finset C} {x : C} (hu : u ∉ F) (hv : v ∉ F)
    (hx : x ∈ F) : (insert u (insert v F)).erase x = insert u (insert v (F.erase x)) := by
  rw [Finset.erase_insert_of_ne (by rintro rfl; exact hu hx),
    Finset.erase_insert_of_ne (by rintro rfl; exact hv hx)]

private theorem erase_pair (huv : u ≠ v) :
    (insert u (insert v (∅ : Finset C))).erase u = {v} ∧
      (insert u (insert v (∅ : Finset C))).erase v = {u} := by
  constructor <;> ext y <;> simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    <;> grind

/-- **The avoider may assume a pair played**: if the avoider wins from the position in which they
hold `u` and the enforcer holds `v`, and holding `v` instead of `u` at the end never makes the
avoider lose, then the avoider wins with `u` and `v` free. -/
theorem AvoiderWinsAt.of_pair (huv : u ≠ v) {p : Role} {F M : Finset C} (hu : u ∉ F)
    (hv : v ∉ F) (hdom : ∀ N ⊆ M ∪ F, (∀ j, ¬ A j ⊆ insert u N) → ∀ j, ¬ A j ⊆ insert v N)
    (hw : AvoiderWinsAt A p F (insert u M)) : AvoiderWinsAt A p (insert u (insert v F)) M := by
  have hswitch {F M : Finset C}
      (hdom : ∀ N ⊆ M ∪ F, (∀ j, ¬ A j ⊆ insert u N) → ∀ j, ¬ A j ⊆ insert v N) {p : Role}
      (h : AvoiderWinsAt A p F (insert u M)) : AvoiderWinsAt A p F (insert v M) := by
    have := AvoiderWinsAt.transfer (S := {u}) (S' := {v})
      (fun N hN hl => by simpa using hdom N hN (by simpa using hl)) (by simpa using h)
    simpa using this
  generalize hM : insert u M = M₀ at hw
  induction hw generalizing M with
  | @done p F _ hF hl =>
    subst hM hF
    have hl' := hdom M (by simp) hl
    obtain ⟨e₁, e₂⟩ := erase_pair huv
    cases p with
    | avoider =>
      refine .avoider v (by simp) ?_
      rw [e₂]
      refine .enforcer (by simp) fun x hx => ?_
      rw [Finset.mem_singleton] at hx
      subst hx
      exact .done (by simp) hl'
    | enforcer =>
      refine .enforcer (by simp) fun x hx => ?_
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx
      rcases hx with rfl | rfl
      · rw [e₁]
        exact .avoider v (by simp) (.done (by simp) hl')
      · rw [e₂]
        exact .avoider u (by simp) (.done (by simp) hl)
  | @avoider F _ x hx _ ih =>
    subst hM
    refine .avoider x (by simp [hx]) ?_
    rw [erase_insert_insert hu hv hx]
    refine ih (fun h => hu (Finset.mem_of_mem_erase h)) (fun h => hv (Finset.mem_of_mem_erase h))
      (fun N hN => hdom N (hN.trans ?_)) (Finset.insert_comm _ _ _)
    intro y hy
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at hy ⊢
    rcases hy with (rfl | hy) | ⟨-, hy⟩ <;> simp_all
  | @enforcer F _ hne h ih =>
    subst hM
    refine .enforcer (by simp) fun y hy => ?_
    by_cases hyF : y ∈ F
    · rw [erase_insert_insert hu hv hyF]
      exact ih y hyF (fun h => hu (Finset.mem_of_mem_erase h))
        (fun h => hv (Finset.mem_of_mem_erase h))
        (fun N hN => hdom N (hN.trans (Finset.union_subset_union_right
          (Finset.erase_subset _ _)))) rfl
    · simp only [Finset.mem_insert, hyF, or_false] at hy
      rcases hy with rfl | rfl
      · rw [Finset.erase_insert (by simp [hu, huv])]
        refine .avoider v (by simp) ?_
        rw [Finset.erase_insert hv]
        exact hswitch hdom (.enforcer hne h)
      · rw [Finset.erase_insert_of_ne huv, Finset.erase_insert hv]
        exact .avoider u (by simp) (by rw [Finset.erase_insert hu]; exact .enforcer hne h)

/-- **The enforcer may assume a pair played**: if the enforcer wins from the position in which the
avoider holds `u` and the enforcer holds `v`, and the avoider holding `v` instead of `u` at the end
never makes the avoider win, then the enforcer wins with `u` and `v` free. -/
theorem EnforcerWinsAt.of_pair (huv : u ≠ v) {p : Role} {F M : Finset C} (hu : u ∉ F)
    (hv : v ∉ F) (hdom : ∀ N ⊆ M ∪ F, (∃ j, A j ⊆ insert u N) → ∃ j, A j ⊆ insert v N)
    (hw : EnforcerWinsAt A p F (insert u M)) : EnforcerWinsAt A p (insert u (insert v F)) M := by
  have hswitch {F M : Finset C}
      (hdom : ∀ N ⊆ M ∪ F, (∃ j, A j ⊆ insert u N) → ∃ j, A j ⊆ insert v N) {p : Role}
      (h : EnforcerWinsAt A p F (insert u M)) : EnforcerWinsAt A p F (insert v M) := by
    have := EnforcerWinsAt.transfer (S := {u}) (S' := {v})
      (fun N hN hl => by simpa using hdom N hN (by simpa using hl)) (by simpa using h)
    simpa using this
  generalize hM : insert u M = M₀ at hw
  induction hw generalizing M with
  | @done p F _ hF hl =>
    subst hM hF
    have hl' := hdom M (by simp) hl
    obtain ⟨e₁, e₂⟩ := erase_pair huv
    cases p with
    | avoider =>
      refine .avoider (by simp) fun x hx => ?_
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx
      rcases hx with rfl | rfl
      · rw [e₁]
        exact .enforcer v (by simp) (.done (by simp) hl)
      · rw [e₂]
        exact .enforcer u (by simp) (.done (by simp) hl')
    | enforcer =>
      refine .enforcer u (by simp) ?_
      rw [e₁]
      refine .avoider (by simp) fun x hx => ?_
      rw [Finset.mem_singleton] at hx
      subst hx
      exact .done (by simp) hl'
  | @avoider F _ hne h ih =>
    subst hM
    refine .avoider (by simp) fun y hy => ?_
    by_cases hyF : y ∈ F
    · rw [erase_insert_insert hu hv hyF]
      refine ih y hyF (fun h => hu (Finset.mem_of_mem_erase h))
        (fun h => hv (Finset.mem_of_mem_erase h)) (fun N hN => hdom N (hN.trans ?_))
        (Finset.insert_comm _ _ _)
      intro z hz
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at hz ⊢
      rcases hz with (rfl | hz) | ⟨-, hz⟩ <;> simp_all
    · simp only [Finset.mem_insert, hyF, or_false] at hy
      rcases hy with rfl | rfl
      · rw [Finset.erase_insert (by simp [hu, huv])]
        refine .enforcer v (by simp) ?_
        rw [Finset.erase_insert hv]
        exact .avoider hne h
      · rw [Finset.erase_insert_of_ne huv, Finset.erase_insert hv]
        refine .enforcer u (by simp) ?_
        rw [Finset.erase_insert hu]
        exact hswitch hdom (.avoider hne h)
  | @enforcer F _ x hx _ ih =>
    subst hM
    refine .enforcer x (by simp [hx]) ?_
    rw [erase_insert_insert hu hv hx]
    exact ih (fun h => hu (Finset.mem_of_mem_erase h)) (fun h => hv (Finset.mem_of_mem_erase h))
      (fun N hN => hdom N (hN.trans (Finset.union_subset_union_right
        (Finset.erase_subset _ _)))) rfl

end Pairing

/-! ### Switch domination -/

/-- **Switch domination**: if every avoider set that contains `a` also contains `b`, and the
avoider wins after the enforcer claims `a`, then the avoider also wins after the enforcer claims
`b`. -/
theorem AvoiderWinsAt.of_dominated {a b : C} (hab : ∀ j, a ∈ A j → b ∈ A j) {p : Role}
    {F M : Finset C} (ha : a ∈ F) (hb : b ∈ F) (hbM : b ∉ M)
    (h : AvoiderWinsAt A p (F.erase a) M) : AvoiderWinsAt A p (F.erase b) M := by
  by_cases hab' : a = b
  · subst hab'
    exact h
  let e := (Equiv.swap a b).toEmbedding
  have he {x : C} (hxa : x ≠ a) (hxb : x ≠ b) : e x = x := Equiv.swap_apply_of_ne_of_ne hxa hxb
  have hF : (F.erase a).map e = F.erase b := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_map, e, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, ⟨hxa, hx⟩, rfl⟩
      rw [Equiv.swap_apply_def]
      split_ifs with h₁ h₂ <;> simp_all [Ne.symm hab']
    · intro ⟨hyb, hy⟩
      refine ⟨Equiv.swap a b y, ?_, by simp⟩
      rw [Equiv.swap_apply_def]
      split_ifs <;> simp_all [Ne.symm hab']
  have h' := (avoiderWinsAt_map_iff e A).2 h
  rw [hF] at h'
  have := AvoiderWinsAt.transfer (A := fun j => (A j).map e) (B := A) (S := M.map e) (S' := M)
    (M := ∅) (fun N hN hl j hj => ?_) (by simpa using h')
  · simpa using this
  have hbj : b ∉ A j := fun h => by
    rcases Finset.mem_union.1 (hj h) with h | h
    · simpa using hN h
    · exact hbM h
  have haj : a ∉ A j := fun h => hbj (hab j h)
  refine hl j fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
  rw [he (by rintro rfl; exact haj hx) (by rintro rfl; exact hbj hx)]
  rcases Finset.mem_union.1 (hj hx) with h | h
  · exact Finset.mem_union_left _ h
  · refine Finset.mem_union_right _ (Finset.mem_map.2 ⟨x, h, ?_⟩)
    exact he (by rintro rfl; exact haj hx) (by rintro rfl; exact hbj hx)

/-! ### Invariants -/

/-- **Invariants for the avoider**: if the property `Good` of positions with the enforcer to move
implies that the free cells and the avoider's cells are disjoint, implies at the end that the
avoider holds no avoider set, and can be restored after every enforcer move `x` by an avoider
reply, possibly answering as if the enforcer had claimed a cell `x'` switch-dominated by `x`
instead, then the avoider wins from every position with `Good`. -/
theorem AvoiderWinsAt.of_invariant (Good : Finset C → Finset C → Prop)
    (hdisj : ∀ F M, Good F M → Disjoint F M)
    (hfin : ∀ M, Good ∅ M → ∀ j, ¬ A j ⊆ M)
    (hstep : ∀ F M, Good F M → F.Nonempty →
      ∀ x ∈ F, ∃ x' ∈ F, (∀ j, x' ∈ A j → x ∈ A j) ∧
        ∃ y ∈ F.erase x', Good ((F.erase x').erase y) (insert y M)) :
    ∀ F M, Good F M → AvoiderWinsAt A .enforcer F M := by
  intro F
  induction h : F.card using Nat.strong_induction_on generalizing F with
  | _ k ih =>
    intro M hG
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact .done rfl (hfin M hG)
    refine .enforcer hne fun x hx => ?_
    obtain ⟨x', hx', hdom, y, hy, hG'⟩ := hstep F M hG hne x hx
    refine .of_dominated hdom hx' hx (Finset.disjoint_left.1 (hdisj F M hG) hx)
      (.avoider y hy (ih _ ?_ _ rfl _ hG'))
    have h₁ := Finset.card_erase_of_mem hy
    have h₂ := Finset.card_erase_of_mem hx'
    have h₃ := Finset.card_pos.2 hne
    omega

/-- **Invariants for the enforcer**: if the property `Good` of positions with the enforcer to move
implies at the end that the avoider holds an avoider set, and the enforcer has a move after which
every avoider reply restores it, then the enforcer wins from every position with `Good`. -/
theorem EnforcerWinsAt.of_invariant (Good : Finset C → Finset C → Prop)
    (hfin : ∀ M, Good ∅ M → ∃ j, A j ⊆ M)
    (hstep : ∀ F M, Good F M → F.Nonempty →
      ∃ x ∈ F, (F.erase x).Nonempty ∧
        ∀ y ∈ F.erase x, Good ((F.erase x).erase y) (insert y M)) :
    ∀ F M, Good F M → EnforcerWinsAt A .enforcer F M := by
  intro F
  induction h : F.card using Nat.strong_induction_on generalizing F with
  | _ k ih =>
    intro M hG
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact .done rfl (hfin M hG)
    obtain ⟨x, hx, hne', hG'⟩ := hstep F M hG hne
    refine .enforcer x hx (.avoider hne' fun y hy => ih _ ?_ _ rfl _ (hG' y hy))
    have h₁ := Finset.card_erase_of_mem hy
    have h₂ := Finset.card_erase_of_mem hx
    have h₃ := Finset.card_pos.2 hne
    omega

/-! ### The enforcer's endgame -/

/-- Once the avoider holds an avoider set, the enforcer wins. -/
theorem EnforcerWinsAt.of_lost {j : J} {p : Role} {F M : Finset C} (hj : A j ⊆ M) :
    EnforcerWinsAt A p F M := by
  induction h : F.card using Nat.strong_induction_on generalizing p F M with
  | _ k ih =>
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact .done rfl ⟨j, hj⟩
    have hlt : ∀ y ∈ F, (F.erase y).card < k := fun y hy => h ▸ Finset.card_erase_lt_of_mem hy
    cases p with
    | enforcer =>
      obtain ⟨x, hx⟩ := hne
      exact .enforcer x hx (ih _ (hlt x hx) hj rfl)
    | avoider =>
      exact .avoider hne fun y hy => ih _ (hlt y hy) (hj.trans (Finset.subset_insert _ _)) rfl

/-- **One missing cell**: if the avoider holds all cells of an avoider set but the free cell `c`,
the enforcer, to move with an even number of free cells, wins by never claiming `c`. -/
theorem EnforcerWinsAt.of_one {j : J} {c : C} {F M : Finset C} (hev : Even F.card) (hc : c ∈ F)
    (hj : A j ⊆ insert c M) : EnforcerWinsAt A .enforcer F M := by
  induction h : F.card using Nat.strong_induction_on generalizing F M with
  | _ k ih =>
    subst h
    have h₂ : 1 < F.card := by
      have := Finset.card_pos.2 ⟨c, hc⟩
      obtain ⟨r, hr⟩ := hev
      omega
    obtain ⟨x, hx, hxc⟩ := Finset.exists_mem_ne h₂ c
    refine .enforcer x hx (.avoider ⟨c, Finset.mem_erase.2 ⟨Ne.symm hxc, hc⟩⟩ fun y hy => ?_)
    by_cases hyc : y = c
    · subst hyc
      exact .of_lost hj
    have hcard : ((F.erase x).erase y).card = F.card - 2 := by
      rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]
      omega
    refine ih _ (by omega) ?_ ?_ ?_ rfl
    · rw [hcard]
      obtain ⟨r, hr⟩ := hev
      exact ⟨r - 1, by omega⟩
    · exact Finset.mem_erase.2 ⟨Ne.symm hyc, Finset.mem_erase.2 ⟨Ne.symm hxc, hc⟩⟩
    · exact hj.trans (Finset.insert_subset_insert _ (Finset.subset_insert _ _))

end Cslib.GameTheory.Positional
