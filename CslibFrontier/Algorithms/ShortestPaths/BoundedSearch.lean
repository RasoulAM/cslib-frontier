/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.MinMax
import Mathlib.Data.Fintype.EquivFin

/-!
# Nearest-first search with a bound

Dijkstra's algorithm on a graph with negative arcs and a potential, going backwards, that passes a
vertex only if its distance is below a bound. The distances that it finds are closed under the arcs
into the vertices below their bound. They need not be shortest distances in the whole graph.

## Main definitions

* `Cslib.Algorithms.ShortestPaths.boundedSearch`: the program. It finds the nearest vertex by
  looking at all of them.

## Main results

* `Cslib.Algorithms.ShortestPaths.boundedSearch_spec`: its distances are at most the initial ones,
  are closed, and have every property that the arcs preserve.
* `Cslib.Algorithms.ShortestPaths.boundedSearch_le`,
  `Cslib.Algorithms.ShortestPaths.boundedSearch_of_top`: it only lowers distances, and it finds none
  if there are none at the start. These need no potential.
* `Cslib.Algorithms.ShortestPaths.eq_boundedSearch`: no other distances have these properties, so
  any search with them finds the same distances.
* `Cslib.Algorithms.ShortestPaths.exists_boundedDistance`: such distances exist on any finite type
  of vertices.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to
  Algorithms*][CLRS2009], Sections 24.3 and 25.3.
-/

public section

namespace Cslib.Algorithms.ShortestPaths

variable {n : ℕ} {G : Type*} [AddCommMonoid G] [LinearOrder G]

/-- Nearest-first search backwards along `arc`, only through `q` at a distance less than `Δ q`. The
potential `h` gives the order. The number bounds the length of the queue. -/
def boundedSearch (arc : Fin n → Fin n → WithTop G) (h Δ : Fin n → G) :
    ℕ → List (Fin n) → Vector (WithTop G) n → Vector (WithTop G) n
  | 0, _, d => d
  | c + 1, queue, d =>
    match queue.argmin fun q => (h q : WithTop G) + d[q] with
    | none => d
    | some q => boundedSearch arc h Δ c (queue.erase q) <|
      if d[q] < Δ q then .ofFn fun p => min d[p] (arc p q + d[q]) else d

/-- The search only lowers the distances. -/
theorem boundedSearch_le (arc : Fin n → Fin n → WithTop G) (h Δ : Fin n → G) (c : ℕ)
    (Q : List (Fin n)) (d : Vector (WithTop G) n) (p : Fin n) :
    (boundedSearch arc h Δ c Q d)[p] ≤ d[p] := by
  induction c generalizing Q d with
  | zero => exact le_rfl
  | succ c ih =>
    rw [boundedSearch]
    split
    · exact le_rfl
    · refine (ih _ _).trans ?_
      split_ifs <;> simp

/-- Without a first distance, the search finds none. -/
theorem boundedSearch_of_top (arc : Fin n → Fin n → WithTop G) (h Δ : Fin n → G) (c : ℕ)
    (Q : List (Fin n)) {d : Vector (WithTop G) n} (hd : ∀ p : Fin n, d[p] = ⊤) :
    boundedSearch arc h Δ c Q d = d := by
  induction c generalizing Q with
  | zero => rfl
  | succ c ih =>
    rw [boundedSearch]
    split
    · rfl
    · rw [ite_eq_right (by simp [hd]), ih]

variable [IsOrderedCancelAddMonoid G]

private theorem boundedSearch_aux {arc : Fin n → Fin n → WithTop G} {h Δ : Fin n → G}
    (hh : ∀ p q, (h q : WithTop G) ≤ h p + arc p q) {R : Fin n → G → Prop}
    (hR : ∀ {p q v w}, arc p q = (v : G) → R q w → w < Δ q → R p (v + w)) (c : ℕ) :
    ∀ (Q : List (Fin n)) (d : Vector (WithTop G) n), Q.length ≤ c → Q.Nodup →
      (∀ {p : Fin n} {w}, d[p] = (w : G) → R p w) →
      (∀ p, ∀ q ∉ Q, d[q] < Δ q → d[p] ≤ arc p q + d[q]) →
      (∀ q ∉ Q, ∀ p ∈ Q, (h q : WithTop G) + d[q] ≤ h p + d[p]) →
      (∀ {p : Fin n} {w}, (boundedSearch arc h Δ c Q d)[p] = (w : G) → R p w) ∧
      ∀ p q : Fin n, (boundedSearch arc h Δ c Q d)[q] < Δ q →
        (boundedSearch arc h Δ c Q d)[p] ≤ arc p q + (boundedSearch arc h Δ c Q d)[q] := by
  induction c with
  | zero =>
    intro Q d hl _ hd hc _
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    exact ⟨hd, fun p q => hc p q (by simp)⟩
  | succ c ih =>
    intro Q d hl hn hd hc ho
    rw [boundedSearch]
    cases hq : Q.argmin fun q => (h q : WithTop G) + d[q] with
    | none =>
      obtain rfl := List.argmin_eq_none.mp hq
      exact ⟨hd, fun p q => hc p q (by simp)⟩
    | some q =>
      have hqQ := List.argmin_mem hq
      have hout {r} (hr : r ∉ Q.erase q) : r = q ∨ r ∉ Q := by
        rw [hn.mem_erase_iff] at hr
        tauto
      dsimp only
      set d' : Vector (WithTop G) n :=
        if d[q] < Δ q then .ofFn fun p => min d[p] (arc p q + d[q]) else d with hd'
      -- each new distance is an old one, or it goes through `q`
      have hv (p : Fin n) : d'[p] = d[p] ∨ d[q] < Δ q ∧ d'[p] = arc p q + d[q] := by
        rw [hd']
        split_ifs with hg
        · rw [Fin.getElem_fin, Vector.getElem_ofFn]
          exact (min_choice d[p] (arc p q + d[q])).imp_right fun e => ⟨hg, e⟩
        · exact .inl rfl
      have hle (p : Fin n) : d'[p] ≤ d[p] := by
        rw [hd']
        split_ifs <;> simp
      have hnew (p : Fin n) (hg : d[q] < Δ q) : d'[p] ≤ arc p q + d[q] := by
        rw [hd', ite_eq_left hg]
        simp
      -- no new distance is nearer than `q`
      have hmin {p : Fin n} (hp : (h q : WithTop G) + d[q] ≤ h p + d[p]) :
          (h q : WithTop G) + d[q] ≤ h p + d'[p] := by
        rcases hv p with e | ⟨-, e⟩ <;> rw [e]
        · exact hp
        · rw [← add_assoc]
          exact add_le_add_left (hh p q) _
      have old {p : Fin n} (hp : p ∉ Q.erase q) : d'[p] = d[p] := by
        refine (hle p).antisymm <|
          (WithTop.add_le_add_iff_left (WithTop.coe_ne_top (a := h p))).mp ?_
        rcases hout hp with rfl | hp
        · exact hmin le_rfl
        · rcases hv p with e | ⟨-, e⟩ <;> rw [e]
          rw [← add_assoc]
          exact (ho p hp q hqQ).trans (add_le_add_left (hh p q) _)
      have hl' : (Q.erase q).length ≤ c := by
        rw [List.length_erase_of_mem hqQ]
        omega
      refine ih (Q.erase q) d' hl' (hn.erase q)
        (fun {p w} hw => ?_) (fun p r hr hr' => ?_) fun r hr p hp => ?_
      · rcases hv p with e | ⟨hg, e⟩ <;> rw [e] at hw
        · exact hd hw
        · obtain ⟨v, u, hv, hu, rfl⟩ := WithTop.add_eq_coe.mp hw
          exact hR hv.symm (hd hu.symm) (WithTop.coe_lt_coe.mp (hu.symm ▸ hg))
      · rw [old hr] at hr' ⊢
        rcases hout hr with rfl | hr
        exacts [hnew p hr', (hle p).trans (hc p r hr hr')]
      · rw [old hr]
        have hqp := hmin (List.le_of_mem_argmin (f := fun q => (h q : WithTop G) + d[q])
          (List.mem_of_mem_erase hp) hq)
        rcases hout hr with rfl | hr
        exacts [hqp, (ho r hr q hqQ).trans hqp]

/-- **The search is correct.** `R` is any property of the lengths found that holds at the start and
is preserved along the arcs. -/
theorem boundedSearch_spec {arc : Fin n → Fin n → WithTop G} {h Δ : Fin n → G}
    (hh : ∀ p q, (h q : WithTop G) ≤ h p + arc p q) {R : Fin n → G → Prop}
    (hR : ∀ {p q v w}, arc p q = (v : G) → R q w → w < Δ q → R p (v + w))
    {d₀ : Vector (WithTop G) n} (hd₀ : ∀ {p : Fin n} {w}, d₀[p] = (w : G) → R p w) :
    let d := boundedSearch arc h Δ n (List.finRange n) d₀
    (∀ p : Fin n, d[p] ≤ d₀[p]) ∧ (∀ {p : Fin n} {w}, d[p] = (w : G) → R p w) ∧
      ∀ p q : Fin n, d[q] < Δ q → d[p] ≤ arc p q + d[q] :=
  ⟨boundedSearch_le arc h Δ n _ d₀, boundedSearch_aux hh hR n _ _ (by simp) (List.nodup_finRange n)
    hd₀ (fun _ q hq => absurd (List.mem_finRange q) hq) fun q hq => absurd (List.mem_finRange q) hq⟩

/-- **The distances are unique.** Any distances with the properties in `boundedSearch_spec` are
those that `boundedSearch` finds. -/
theorem eq_boundedSearch {arc : Fin n → Fin n → WithTop G} {h Δ : Fin n → G}
    (hh : ∀ p q, (h q : WithTop G) ≤ h p + arc p q) {d₀ : Vector (WithTop G) n}
    {d : Fin n → WithTop G} (h₁ : ∀ p, d p ≤ d₀[p])
    (h₂ : ∀ R : Fin n → G → Prop,
      (∀ {p q v w}, arc p q = (v : G) → R q w → w < Δ q → R p (v + w)) →
      (∀ {p : Fin n} {w}, d₀[p] = (w : G) → R p w) → ∀ {p w}, d p = (w : G) → R p w)
    (h₃ : ∀ p q, d q < Δ q → d p ≤ arc p q + d q) (p : Fin n) :
    d p = (boundedSearch arc h Δ n (List.finRange n) d₀)[p] := by
  have key {d d' : Fin n → WithTop G} (h₁ : ∀ p, d p ≤ d₀[p])
      (h₃ : ∀ p q, d q < Δ q → d p ≤ arc p q + d q)
      (h₂ : ∀ R : Fin n → G → Prop,
        (∀ {p q v w}, arc p q = (v : G) → R q w → w < Δ q → R p (v + w)) →
        (∀ {p : Fin n} {w}, d₀[p] = (w : G) → R p w) → ∀ {p w}, d' p = (w : G) → R p w) (p) :
      d p ≤ d' p := by
    cases e : d' p with
    | top => exact le_top
    | coe w =>
      refine h₂ (fun p w => d p ≤ w) (fun {p q v w} hv hw hg => ?_) (fun hw => hw ▸ h₁ _) e
      refine (h₃ p q (hw.trans_lt (WithTop.coe_lt_coe.mpr hg))).trans ?_
      rw [hv, WithTop.coe_add]
      exact add_le_add_right hw _
  have spec (R : Fin n → G → Prop)
      (hR : ∀ {p q v w}, arc p q = (v : G) → R q w → w < Δ q → R p (v + w))
      (hd₀ : ∀ {p : Fin n} {w}, d₀[p] = (w : G) → R p w) := boundedSearch_spec hh hR hd₀
  have s₀ := spec (fun _ _ => True) (by simp) (by simp)
  exact (key h₁ h₃ (fun R hR hd => (spec R hR hd).2.1) p).antisymm (key s₀.1 s₀.2.2 h₂ p)

/-- Closed distances as `boundedSearch` finds them exist on any finite type of vertices. -/
theorem exists_boundedDistance {V : Type*} [Finite V] {arc : V → V → WithTop G} {h Δ : V → G}
    (hh : ∀ p q, (h q : WithTop G) ≤ h p + arc p q) {R : V → G → Prop}
    (hR : ∀ {p q v w}, arc p q = (v : G) → R q w → w < Δ q → R p (v + w)) {d₀ : V → WithTop G}
    (hd₀ : ∀ {p w}, d₀ p = (w : G) → R p w) :
    ∃ d : V → WithTop G, (∀ p, d p ≤ d₀ p) ∧ (∀ {p w}, d p = (w : G) → R p w) ∧
      ∀ p q, d q < Δ q → d p ≤ arc p q + d q := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  obtain ⟨h₁, h₂, h₃⟩ := boundedSearch_spec (arc := fun p q => arc (e.symm p) (e.symm q))
    (h := fun p => h (e.symm p)) (Δ := fun p => Δ (e.symm p)) (fun _ _ => hh _ _)
    (R := fun p => R (e.symm p)) hR (d₀ := .ofFn fun p => d₀ (e.symm p))
    (fun {p w} hw => hd₀ (by simpa using hw))
  refine ⟨fun p => _, fun p => (h₁ (e p)).trans (by simp), fun {p w} hw => ?_, fun p q hq => ?_⟩
  · simpa using h₂ hw
  · simpa using h₃ (e p) (e q) (by simpa using hq)

end Cslib.Algorithms.ShortestPaths
