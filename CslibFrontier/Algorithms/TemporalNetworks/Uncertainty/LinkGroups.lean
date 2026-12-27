/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.WorstDistance

/-!
# Groups of time-points joined by links with one possible duration

If the least and the greatest duration of a contingent link are equal, its ends are always at the
same distance. Such links join time-points to groups, and requirements that start in the same group
can stand in for each other. Every group has a first time-point if links have different ends and do
not form a cycle. In dispatchable networks they never do
(`ExtendedSTNU.IsDispatchable.exists_rank`). This file moves all nonnegative requirements to the
first time-points.

## Main definitions

* `STNU.SameGroup`: links with one possible duration join the time-points.
* `STNU.IsRooting`: the first time-points of all groups, and the times since then.
* `STNU.roots`: a computation of these in rounds over the links.
* `ExtendedSTNU.flatten`: the network with the nonnegative requirements moved to the first
  time-points, and without entries inside groups.
* `ExtendedSTNU.IsFlat`: what flattened networks satisfy.

## Main results

* `STNU.isRooting_roots`: `STNU.roots` finds the first time-points.
* `STNU.IsRooting.dists`: flattening does not change the distances for any durations, and every
  distance still has a vee-path. So the flattened network is equivalent to the given one, and
  dispatchable if that one is (`ExtendedSTNU.IsDispatchable.flatten`).
-/

namespace Cslib.Algorithms.TemporalNetworks

open ShortestPaths VeeWalk
variable {V K G : Type*}

namespace STNU

/-- Two time-points are in the same group if links with one possible duration join them. -/
@[expose] public def SameGroup (N : STNU V K G) : V → V → Prop :=
  Relation.EqvGen fun x y => ∃ k, N.lower k = N.upper k ∧ N.tgt k = x ∧ N.act k = y

/-- Links with one possible duration lead from `x` up to `y`, and take the time `a` together. -/
public inductive UpTo [Zero G] [Add G] (N : STNU V K G) : V → V → G → Prop
  /-- No link. -/
  | refl (x : V) : UpTo N x x 0
  /-- One more link. -/
  | step {k : K} {y : V} {a : G} (hk : N.lower k = N.upper k) (h : UpTo N (N.act k) y a) :
      UpTo N (N.tgt k) y (N.lower k + a)

/-- `r` gives the first time-point of every group, and `o` the time since then. -/
public structure IsRooting [Zero G] [Add G] (N : STNU V K G) (r : V → V) (o : V → G) :
    Prop where
  /-- Links lead up to the first time-point. -/
  up : ∀ x, N.UpTo x (r x) (o x)
  /-- No link with one possible duration ends there. -/
  root : ∀ x k, N.lower k = N.upper k → N.tgt k ≠ r x

section
variable [AddCommGroup G] {N : STNU V K G} {r : V → V} {o : V → G} {x y z i j : V} {a b : G}

private theorem UpTo.sameGroup (h : N.UpTo x y a) : N.SameGroup x y := by
  induction h with
  | refl => exact .refl _
  | step hk _ ih => exact .trans _ _ _ (.rel _ _ ⟨_, hk, rfl, rfl⟩) ih

private theorem UpTo.unique (hN : Function.Injective N.tgt) (h : N.UpTo x y a)
    (hy : ∀ k, N.lower k = N.upper k → N.tgt k ≠ y) (h' : N.UpTo x z b)
    (hz : ∀ k, N.lower k = N.upper k → N.tgt k ≠ z) : y = z := by
  induction h generalizing b with
  | refl x =>
    cases h' with
    | refl => rfl
    | step hk _ => exact absurd rfl (hy _ hk)
  | @step k y a hk h ih =>
    generalize hx : N.tgt k = x at h'
    cases h' with
    | refl => exact absurd hx (hz _ hk)
    | @step l _ _ hl h' => exact ih hy (hN hx ▸ h')

/-- The first time-points of the groups only depend on the links. -/
public theorem IsRooting.congr {M : STNU V K G} (h : N.IsRooting r o) (h₁ : M.act = N.act)
    (h₂ : M.tgt = N.tgt) (h₃ : M.lower = N.lower) (h₄ : M.upper = N.upper) :
    M.IsRooting r o where
  up x := by
    have := h.up x
    generalize r x = y, o x = a at this
    induction this with
    | refl => exact .refl _
    | step hk _ ih =>
      rw [← h₁] at ih
      rw [← h₂, ← h₃]
      exact .step (h₃ ▸ h₄ ▸ hk) ih
  root x k hk := h₂ ▸ h.root x k (h₃ ▸ h₄ ▸ hk)

/-- Two time-points are in one group if they have the same first time-point. -/
public theorem IsRooting.eq_iff (h : N.IsRooting r o) (hN : Function.Injective N.tgt) :
    r x = r y ↔ N.SameGroup x y := by
  refine ⟨fun e => .trans _ _ _ (h.up x).sameGroup (e ▸ .symm _ _ (h.up y).sameGroup), fun e => ?_⟩
  induction e with
  | rel x y e =>
    obtain ⟨k, hk, rfl, rfl⟩ := e
    exact (h.up (N.tgt k)).unique hN (h.root _) (.step hk (h.up (N.act k))) (h.root _)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem UpTo.of_root (h : N.UpTo i y a) (hi : ∀ k, N.lower k = N.upper k → N.tgt k ≠ i) :
    y = i ∧ a = 0 := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step hk _ => exact absurd rfl (hi _ hk)

/-- A time-point where no link with one possible duration ends is the first of its group. -/
public theorem IsRooting.of_root (h : N.IsRooting r o)
    (hi : ∀ k, N.lower k = N.upper k → N.tgt k ≠ i) : r i = i ∧ o i = 0 :=
  (h.up i).of_root hi

end

/-! ### Finding the first time-points -/

section Roots
variable [DecidableEq V] [AddCommGroup G] [DecidableEq G] (N : STNU V K G)

/-- If the link `k` has one possible duration, its end gets the values of its start. The pair holds
a time-point further up for every time-point, and the time since then. -/
@[expose] public def rootStep (p : (V → V) × (V → G)) (k : K) : (V → V) × (V → G) :=
  if N.lower k = N.upper k then
    (Function.update p.1 (N.tgt k) (p.1 (N.act k)),
      Function.update p.2 (N.tgt k) (N.lower k + p.2 (N.act k)))
  else p

/-- The result of `t` rounds over the links `ks`. With enough rounds these are the first time-points
of the groups and the times since then. -/
@[expose] public def roots (ks : List K) (t : ℕ) : (V → V) × (V → G) :=
  (fun p => ks.foldl N.rootStep p)^[t] (id, 0)

variable {N} {p : (V → V) × (V → G)} {ρ : V → ℕ} {t : ℕ} {ks : List K}

private theorem rootStep_up (h : ∀ x, N.UpTo x (p.1 x) (p.2 x)) (k : K) (x : V) :
    N.UpTo x ((N.rootStep p k).1 x) ((N.rootStep p k).2 x) := by
  unfold rootStep
  split_ifs with hk
  · by_cases hx : x = N.tgt k
    · subst hx; simpa using UpTo.step hk (h (N.act k))
    · simpa [hx] using h x
  · exact h x

public theorem foldl_rootStep_up (h : ∀ x, N.UpTo x (p.1 x) (p.2 x)) (ks : List K) :
    ∀ x, N.UpTo x ((ks.foldl N.rootStep p).1 x) ((ks.foldl N.rootStep p).2 x) :=
  List.foldlRecOn (motive := fun p : (V → V) × (V → G) => ∀ x, N.UpTo x (p.1 x) (p.2 x)) _ _ h
    fun _ h k _ => rootStep_up h k

public theorem roots_up (ks : List K) (t : ℕ) (x : V) :
    N.UpTo x ((N.roots ks t).1 x) ((N.roots ks t).2 x) := by
  unfold roots
  induction t generalizing x with
  | zero => exact .refl x
  | succ t ih => rw [Function.iterate_succ_apply']; exact foldl_rootStep_up ih ks x

/-- No link with one possible duration ends at `x`. -/
private def IsTop (N : STNU V K G) (x : V) : Prop := ∀ k, N.lower k = N.upper k → N.tgt k ≠ x

/-- One round finishes the time-points of rank `t` if those of smaller rank are finished. -/
private theorem foldl_rootStep_top (hρ : ∀ k, ρ (N.act k) < ρ (N.tgt k)) (ks : List K)
    (hp : ∀ x, ρ x < t → N.IsTop (p.1 x)) {x : V} (hx : ρ x ≤ t)
    (h : N.IsTop (p.1 x) ∨ ∃ k ∈ ks, N.lower k = N.upper k ∧ N.tgt k = x) :
    N.IsTop ((ks.foldl N.rootStep p).1 x) := by
  induction ks generalizing p with
  | nil => simpa using h
  | cons k ks ih =>
    have keep {y} (hy : ρ y ≤ t) (h : N.IsTop (p.1 y)) : N.IsTop ((N.rootStep p k).1 y) := by
      unfold rootStep
      split_ifs
      · by_cases hk : y = N.tgt k
        · subst hk; simpa using hp _ ((hρ k).trans_le hy)
        · simpa [hk] using h
      · exact h
    refine ih (fun y hy => keep hy.le (hp y hy)) ?_
    rcases h with h | ⟨l, hl, hl', rfl⟩
    · exact .inl (keep hx h)
    rcases List.mem_cons.mp hl with rfl | hl
    · exact .inl (by simpa [rootStep, hl'] using hp _ ((hρ l).trans_le hx))
    · exact .inr ⟨l, hl, hl', rfl⟩

/-- **The rounds find the first time-points**, if there are more rounds than ranks. -/
public theorem isRooting_roots (hρ : ∀ k, ρ (N.act k) < ρ (N.tgt k)) (hks : ∀ k, k ∈ ks)
    (ht : ∀ x, ρ x < t) : N.IsRooting (N.roots ks t).1 (N.roots ks t).2 := by
  suffices ∀ t x, ρ x < t → N.IsTop ((N.roots ks t).1 x) from
    ⟨roots_up ks t, fun x => this t x (ht x)⟩
  intro t
  induction t with
  | zero => exact fun x hx => absurd hx (Nat.not_lt_zero _)
  | succ t ih =>
    intro x hx
    unfold roots at ih ⊢
    rw [Function.iterate_succ_apply']
    refine foldl_rootStep_top hρ ks ih (Nat.lt_succ_iff.mp hx) ?_
    by_cases h : N.IsTop x
    · have := (roots_up (N := N) ks t x).of_root h
      exact .inl (by unfold roots at this; rwa [this.1])
    · unfold IsTop at h
      push Not at h
      obtain ⟨k, hk, hx⟩ := h
      exact .inr ⟨k, hks k, hk, hx⟩

end Roots

end STNU

namespace ExtendedSTNU

/-- Requirements and waits lead out of groups, and the nonnegative requirements start where no link
with one possible duration ends. -/
public structure IsFlat [Zero G] [LT G] (N : ExtendedSTNU V K G) : Prop where
  /-- No requirement joins two time-points of a group. -/
  req : ∀ x y, N.SameGroup x y → N.req x y = ⊤
  /-- No time-point waits for a link that starts in its group. -/
  wait : ∀ x k, N.SameGroup x (N.act k) → N.wait x k = ⊤
  /-- The end of a link with one possible duration only has negative requirements. -/
  start : ∀ k y, N.lower k = N.upper k → N.req (N.tgt k) y < 0 ∨ N.req (N.tgt k) y = ⊤

/-- The network with the nonnegative requirements moved to the first time-points of the groups, and
without entries inside groups. -/
@[expose] public def flatten [Fintype V] [DecidableEq V] [AddCommGroup G] [LinearOrder G]
    (N : ExtendedSTNU V K G) (r : V → V) (o : V → G) : ExtendedSTNU V K G where
  __ := N
  req i j := if r i = r j then ⊤ else (if N.req i j < 0 then N.req i j else ⊤) ⊓
    Finset.univ.inf fun y =>
      if r y = i ∧ 0 ≤ N.req y j then (o y : WithTop G) + N.req y j else ⊤
  wait x k := if r x = r (N.act k) then ⊤ else N.wait x k

variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
  {N : ExtendedSTNU V K G} {ω : K → G} {r : V → V} {o : V → G} {C d : V → V → WithTop G}
  {x y i j : V} {a b c w : G} {dd : (K → G) → V → V → WithTop G}

/-- Along links with one possible duration there are walks both ways. -/
public theorem _root_.Cslib.Algorithms.TemporalNetworks.STNU.UpTo.walks (h : N.UpTo x y a)
    (hω : N.IsSituation ω) (hN : ∀ k, 0 < N.lower k)
    (hd : IsDistanceMatrix d) (hC : ∀ i j, d i j ≤ C i j)
    (h₁ : ∀ k, C (N.act k) (N.tgt k) ≤ ω k)
    (h₂ : ∀ k, C (N.tgt k) (N.act k) ≤ ((-ω k : G) : WithTop G)) :
    Walk C (· < 0) x y (-a) ∧ Walk (fun i j => C j i) (0 ≤ ·) x y a := by
  induction h with
  | refl => exact ⟨by simpa using Walk.nil _, .nil _⟩
  | @step k y a hk h ih =>
    have hk' : ω k = N.lower k := le_antisymm (hk ▸ (hω k).2) (hω k).1
    obtain ⟨u, hu, hu'⟩ := WithTop.le_coe_iff.mp (h₁ k)
    obtain ⟨v, hv, hv'⟩ := WithTop.le_coe_iff.mp (h₂ k)
    have := hd.nonneg_add ((hC _ _).trans_eq hu) ((hC _ _).trans_eq hv)
    have := hN k
    obtain rfl : u = N.lower k := by grind
    obtain rfl : v = -N.lower k := by grind
    refine ⟨?_, .cons hu (hN k).le ih.2⟩
    rw [neg_add]
    exact .cons hv (by grind) ih.1

omit [IsOrderedAddMonoid G] in
private theorem vee_of_le (h : C x y ≤ (w : WithTop G)) : Vee C x y w := by
  obtain ⟨v, hv, hvw⟩ := WithTop.le_coe_iff.mp h
  rcases lt_or_ge v 0 with h0 | h0
  · exact ⟨y, v + 0, 0, .cons hv h0 (.nil _), .nil _, by simpa using hvw⟩
  · exact ⟨x, 0, v + 0, .nil _, .cons hv h0 (.nil _), by simpa using hvw⟩

private theorem vee_append (h : Walk C (· < 0) x y a) (h' : Vee C y j b) : Vee C x j (a + b) := by
  obtain ⟨z, u, v, h₁, h₂, h₃⟩ := h'
  exact ⟨z, a + u, v, h.append h₁, h₂, by grind⟩

variable [Fintype K] [DecidableEq V] [Fintype V]

omit [Fintype K] [IsOrderedAddMonoid G] in
/-- The flattened network is well-formed. -/
public theorem WellFormed.flatten (hN : N.WellFormed) : (N.flatten r o).WellFormed where
  __ := hN.toWellFormed
  wait_neg x k h := by
    unfold ExtendedSTNU.flatten at h ⊢
    dsimp only at h ⊢
    split_ifs at h ⊢ with h'
    · exact absurd rfl h
    · exact hN.wait_neg x k h

omit [Fintype K] [IsOrderedAddMonoid G] in
/-- The flattened network is flat. -/
public theorem _root_.Cslib.Algorithms.TemporalNetworks.STNU.IsRooting.isFlat
    (h : N.IsRooting r o) (hN : N.WellFormed) :
    (N.flatten r o).IsFlat where
  req x y hxy := ite_eq_left ((h.eq_iff hN.tgt_injective).mpr hxy)
  wait x k hxk := ite_eq_left ((h.eq_iff hN.tgt_injective).mpr hxk)
  start k y hk := by
    change (if r (N.tgt k) = r y then (⊤ : WithTop G) else _) < 0 ∨
      (if r (N.tgt k) = r y then (⊤ : WithTop G) else _) = ⊤
    by_cases h₂ : r (N.tgt k) = r y
    · exact .inr (ite_eq_left h₂)
    · have h₃ : (Finset.univ.inf fun x => if r x = N.tgt k ∧ 0 ≤ N.req x y then
          (o x : WithTop G) + N.req x y else ⊤) = ⊤ := by
        simp [fun x => (h.root x k hk).symm]
      rw [ite_eq_right h₂]
      change _ ⊓ (Finset.univ.inf fun x => if r x = N.tgt k ∧ 0 ≤ N.req x y then
        (o x : WithTop G) + N.req x y else ⊤) < 0 ∨ _ ⊓ (Finset.univ.inf fun x =>
          if r x = N.tgt k ∧ 0 ≤ N.req x y then (o x : WithTop G) + N.req x y else ⊤) = ⊤
      rw [h₃, inf_top_eq]
      split_ifs with h₃
      exacts [.inl h₃, .inr rfl]

/-- **Flattening changes no distances**, and every distance still has a vee-path. -/
public theorem _root_.Cslib.Algorithms.TemporalNetworks.STNU.IsRooting.dists
    (h : N.IsRooting r o) (hN : N.WellFormed) (D : N.Dists dd) :
    (N.flatten r o).Dists dd := by
  have low : ∀ ω, N.IsSituation ω → ∀ i j, dd ω i j ≤ (N.flatten r o).projection ω i j := by
    intro ω hω i j
    obtain ⟨l₁, l₂⟩ := le_projection_iff.mp (D.le ω hω i j)
    refine le_projection_iff.mpr ⟨?_, fun k => ⟨(l₂ k).1, fun hk => ⟨((l₂ k).2 hk).1, ?_⟩⟩⟩
    · change _ ≤ if r i = r j then (⊤ : WithTop G) else _
      by_cases h₁ : r i = r j
      · rw [ite_eq_left h₁]; exact le_top
      rw [ite_eq_right h₁]
      refine le_inf (by split_ifs; exacts [l₁, le_top]) (Finset.le_inf fun y _ => ?_)
      split_ifs with hy
      · obtain ⟨rfl, -⟩ := hy
        have w := ((h.up y).walks hω hN.lower_pos (D.ref ω hω) (D.le ω hω) projection_act_tgt
          projection_tgt_act).2.unflip.le (D.ref ω hω) (D.le ω hω)
        cases hq : N.req y j with
        | top => simp
        | coe q =>
          exact (D.ref ω hω).le_add w ((D.le ω hω y j).trans ((projection_le_req y j).trans hq.le))
      · exact le_top
    · change _ ≤ (if r i = r (N.act k) then (⊤ : WithTop G) else N.wait i k) ⊔ _
      split_ifs
      · simp
      · exact ((l₂ k).2 hk).2
  refine ⟨D.ref, low, fun ω hω => (D.vees ω hω).of_vees (D.ref ω hω) (D.le ω hω) (low ω hω)
    fun i j c hc => ?_⟩
  have up x := (h.up x).walks (C := (N.flatten r o).projection ω) hω hN.lower_pos (D.ref ω hω)
    (low ω hω) (projection_act_tgt (N := N.flatten r o)) (projection_tgt_act (N := N.flatten r o))
  by_cases hij : r i = r j
  · refine ⟨r i, -o i, o j, (up i).1, hij ▸ (up j).2, ?_⟩
    have h₁ := ((up j).1.le (D.ref ω hω) (low ω hω))
    have h₂ := ((up i).2.unflip.le (D.ref ω hω) (low ω hω))
    have := (D.ref ω hω).nonneg_add ((D.le ω hω i j).trans_eq hc)
      ((D.ref ω hω).le_add h₁ (hij ▸ h₂))
    grind
  rcases projection_le_coe_iff.mp hc.le with g | ⟨k, ⟨rfl, rfl, g⟩ | ⟨rfl, ⟨rfl, g⟩ | g⟩⟩
  · rcases lt_or_ge (N.req i j) 0 with h0 | h0
    · refine vee_of_le ((projection_le_req i j).trans (le_trans ?_ g))
      change (if r i = r j then (⊤ : WithTop G) else _) ≤ _
      rw [ite_eq_right hij, ite_eq_left h0]
      exact inf_le_left
    · obtain ⟨q, hq, hqc⟩ := WithTop.le_coe_iff.mp g
      have hr : r (r i) = r i :=
        (h.eq_iff hN.tgt_injective).mpr (.symm _ _ (h.up i).sameGroup)
      have : (N.flatten r o).projection ω (r i) j ≤ ((o i + q : G) : WithTop G) := by
        refine (projection_le_req _ _).trans ?_
        change (if r (r i) = r j then (⊤ : WithTop G) else _) ≤ _
        rw [ite_eq_right (by rwa [hr])]
        refine inf_le_right.trans ((Finset.inf_le (Finset.mem_univ i)).trans ?_)
        rw [ite_eq_left ⟨rfl, h0⟩, hq]
        rfl
      exact (vee_append (up i).1 (vee_of_le this)).mono_right (by grind)
  · exact vee_of_le ((projection_act_tgt (N := N.flatten r o) k).trans (by exact_mod_cast g))
  · exact vee_of_le ((projection_tgt_act (N := N.flatten r o) k).trans (by exact_mod_cast g))
  · refine vee_of_le ((projection_wait (N := N.flatten r o) i k).trans (le_trans ?_ g))
    change (if r i = r (N.act k) then (⊤ : WithTop G) else N.wait i k) ⊔ _ ≤ _
    rw [ite_eq_right hij]

end ExtendedSTNU

end Cslib.Algorithms.TemporalNetworks
