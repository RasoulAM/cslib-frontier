/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Dijkstra.Bounded
public import CslibFrontier.Algorithms.ShortestPaths.BoundedSearch
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The bounded search on arcs with a potential

`ShortestPaths.boundedSearch` runs on integer arcs with a potential, from given distances.
`boundedDijkstra` runs on natural weights, from single vertices, with the bounds stored as loops.
`reducedGraph` turns the first problem into the second. It has one more vertex, whose edges are the
given distances, and its weights are reduced by the potential.

## Main definitions

* `Cslib.Algorithms.Lean.Dijkstra.Lists`: a list of pairs has the values of a function as minima.
* `Cslib.Algorithms.Lean.Dijkstra.reducedGraph`: the graph.

## Main results

* `Cslib.Algorithms.Lean.Dijkstra.boundedSearch_eq_of_passes`: distances with the properties that
  `boundedDijkstra_spec` gives are those of `boundedSearch`, up to the potential.
-/

public section

namespace Cslib.Algorithms.Lean.Dijkstra

open Cslib.DataStructure Cslib.Algorithms.ShortestPaths

variable {n : ℕ}

/-- For each vertex `p`, the least number listed with `p` is `f p`, or `⊤` if there is none. -/
structure Lists (L : List (Fin n × ℤ)) (f : Fin n → WithTop ℤ) : Prop where
  /-- Nothing listed is less. -/
  le {p w} : (p, w) ∈ L → f p ≤ (w : ℤ)
  /-- The value is listed. -/
  mem {p} {w : ℤ} : f p = w → (p, w) ∈ L

/-- A listed number is the value, if no lesser one is listed. -/
theorem Lists.eq_coe {L : List (Fin n × ℤ)} {f : Fin n → WithTop ℤ} (hL : Lists L f) {p : Fin n}
    {w : ℤ} (hm : (p, w) ∈ L) (hle : ∀ v, (p, v) ∈ L → w ≤ v) : f p = w := by
  cases e : f p with
  | top => exact absurd (e ▸ hL.le hm) (by simp)
  | coe v => exact congrArg _ (le_antisymm (by exact_mod_cast e ▸ hL.le hm) (hle v (hL.mem e)))

/-- The search graph for the arcs `L q` into `q`, the potential `h`, the bounds `Δ` and the first
distances `S`. The first edge of each vertex is a loop with its bound. The number `C` is at most
every first distance plus potential. -/
@[expose] def reducedGraph (L : Fin n → List (Fin n × ℤ)) (h Δ : Fin n → ℤ) (S : List (Fin n × ℤ))
    (C : ℤ) : AdjacencyList.State (n + 1) :=
  Fin.lastCases ((Fin.last n, 1) :: S.map fun e => (e.1.castSucc, (h e.1 + e.2 - C).toNat))
    fun q => (q.castSucc, (h q + Δ q - C).toNat) ::
      (L q).map fun e => (e.1.castSucc, (h e.1 + e.2 - h q).toNat)

/-- The bounds in `reducedGraph`. -/
@[expose] def reducedBound (h Δ : Fin n → ℤ) (C : ℤ) : Fin (n + 1) → ℕ :=
  Fin.lastCases 1 fun q => (h q + Δ q - C).toNat

variable {L : Fin n → List (Fin n × ℤ)} {h Δ : Fin n → ℤ} {S : List (Fin n × ℤ)} {C : ℤ}

theorem reducedGraph_last : reducedGraph L h Δ S C (Fin.last n) =
    (Fin.last n, 1) :: S.map fun e => (e.1.castSucc, (h e.1 + e.2 - C).toNat) :=
  Fin.lastCases_last

theorem reducedGraph_castSucc (q : Fin n) : reducedGraph L h Δ S C q.castSucc =
    (q.castSucc, (h q + Δ q - C).toNat) ::
      (L q).map fun e => (e.1.castSucc, (h e.1 + e.2 - h q).toNat) :=
  Fin.lastCases_castSucc _

theorem head?_reducedGraph (u : Fin (n + 1)) :
    (reducedGraph L h Δ S C u).head? = some (u, reducedBound h Δ C u) := by
  refine Fin.lastCases ?_ (fun q => ?_) u
  · simp [reducedGraph_last, reducedBound]
  · simp [reducedGraph_castSucc, reducedBound]

private theorem eq_zero_of_passes_last {β : Fin (n + 1) → ℕ} {d : ℕ}
    (hd : Passes (reducedGraph L h Δ S C) β [(Fin.last n, 0)] (Fin.last n) d) : d = 0 := by
  generalize hv : Fin.last n = v at hd
  cases hd with
  | seed he => simp_all
  | @edge u _ _ c _ _ he =>
    subst hv
    revert he
    refine Fin.lastCases ?_ (fun q => ?_) u <;>
      simp [reducedGraph_last, reducedGraph_castSucc, Fin.castSucc_ne_last]

/-- **The search on the reduced graph finds the distances of `boundedSearch`.** The distance of `p`
there, plus `C` and less the potential of `p`, is the distance of `p` here. -/
theorem boundedSearch_eq_of_passes {arc : Fin n → Fin n → WithTop ℤ} {d₀ : Vector (WithTop ℤ) n}
    (hL : ∀ q, Lists (L q) fun p => arc p q) (hS : Lists S fun p => d₀[p])
    (hh : ∀ p q, (h q : WithTop ℤ) ≤ h p + arc p q) (hC : ∀ e ∈ S, C ≤ h e.1 + e.2)
    {dist : Dictionary.State (n + 1)} (hsrc : ∃ d, dist (Fin.last n) = some d)
    (hpass : ∀ v d, dist v = some d →
      Passes (reducedGraph L h Δ S C) (reducedBound h Δ C) [(Fin.last n, 0)] v d)
    (hclosed : ∀ u v d c, dist u = some d → d < reducedBound h Δ C u →
      (v, c) ∈ reducedGraph L h Δ S C u → ∃ d' ≤ d + c, dist v = some d') (p : Fin n) :
    (boundedSearch arc h Δ n (List.finRange n) d₀)[p] =
      (dist p.castSucc).elim ⊤ fun d => ((d + C - h p : ℤ) : WithTop ℤ) := by
  have hw {p q : Fin n} {w : ℤ} (he : (p, w) ∈ L q) : 0 ≤ h p + w - h q := by
    have := (hh p q).trans (add_le_add_right ((hL q).le he) _)
    have : h q ≤ h p + w := by exact_mod_cast this
    omega
  have h0 : dist (Fin.last n) = some 0 := by
    obtain ⟨d, hd⟩ := hsrc
    rw [hd, eq_zero_of_passes_last (hpass _ d hd)]
  have hstart {p : Fin n} {w : ℤ} (he : (p, w) ∈ S) :
      ∃ d ≤ (h p + w - C).toNat, dist p.castSucc = some d := by
    simpa using hclosed (Fin.last n) p.castSucc 0 (h p + w - C).toNat h0 (by simp [reducedBound])
      (by rw [reducedGraph_last]; exact .tail _ (List.mem_map.mpr ⟨_, he, rfl⟩))
  have hstep {p q : Fin n} {w : ℤ} {d : ℕ} (hd : dist q.castSucc = some d)
      (hg : d < (h q + Δ q - C).toNat) (he : (p, w) ∈ L q) :
      ∃ d' ≤ d + (h p + w - h q).toNat, dist p.castSucc = some d' :=
    hclosed q.castSucc p.castSucc d _ hd (by simpa [reducedBound] using hg)
      (by rw [reducedGraph_castSucc]; exact .tail _ (List.mem_map.mpr ⟨_, he, rfl⟩))
  symm
  refine eq_boundedSearch hh (d := fun p => (dist p.castSucc).elim ⊤ fun d =>
    ((d + C - h p : ℤ) : WithTop ℤ)) (fun p => ?_) (fun R hR hR₀ => ?_) (fun p q hq => ?_) p
  · cases e : d₀[p] with
    | top => exact le_top
    | coe w =>
      have hm := hS.mem e
      obtain ⟨d, hd, hd'⟩ := hstart hm
      have := hC _ hm
      simp only [hd', Option.elim_some]
      exact_mod_cast (by dsimp only at this; omega : (d + C - h p : ℤ) ≤ w)
  · have key {v : Fin (n + 1)} {D : ℕ} (hv : Passes (reducedGraph L h Δ S C) (reducedBound h Δ C)
        [(Fin.last n, 0)] v D) : ∃ d ≤ D, dist v = some d ∧
          ∀ p : Fin n, v = p.castSucc → d = D → R p (D + C - h p) := by
      induction hv with
      | seed he =>
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (List.mem_singleton.mp he)
        exact ⟨0, le_rfl, h0, fun p hp => absurd hp.symm (Fin.castSucc_ne_last p)⟩
      | @edge u v D c _ hg he ih =>
        obtain ⟨d, hd, hu, hRu⟩ := ih
        revert hg he hu hRu
        refine Fin.lastCases ?_ (fun q => ?_) u
        · intro hg he hu _
          obtain rfl : d = 0 := Option.some.inj (hu.symm.trans h0)
          obtain rfl : D = 0 := by simpa [reducedBound] using hg
          rw [reducedGraph_last] at he
          obtain ⟨⟨p, w⟩, hm, hpc⟩ := List.mem_map.mp he
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpc
          obtain ⟨d', hd', hp⟩ := hstart hm
          refine ⟨d', by simpa using hd', hp, fun p' hp' e => ?_⟩
          obtain rfl := Fin.castSucc_injective _ hp'
          have := hC _ hm
          have hd₀ : d₀[p] = w := hS.eq_coe hm fun w' hm' => by
            obtain ⟨d, hd, hp'⟩ := hstart hm'
            have := Option.some.inj (hp.symm.trans hp')
            have := hC _ hm'
            dsimp only at *
            omega
          dsimp only at this ⊢
          convert hR₀ hd₀ using 1
          omega
        · intro hg he hu hRu
          rw [reducedGraph_castSucc] at he
          obtain ⟨⟨p, w⟩, hm, hpc⟩ := List.mem_map.mp he
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpc
          simp only [reducedBound, Fin.lastCases_castSucc] at hg
          obtain ⟨d', hd', hp⟩ := hstep hu (hd.trans_lt hg) hm
          refine ⟨d', by dsimp only; omega, hp, fun p' hp' e => ?_⟩
          obtain rfl := Fin.castSucc_injective _ hp'
          have h₁ := hw hm
          obtain rfl : d = D := by dsimp only at *; omega
          have ha : arc p q = w := (hL q).eq_coe hm fun w' hm' => by
            obtain ⟨d'', hd'', hp'⟩ := hstep hu hg hm'
            have := Option.some.inj (hp.symm.trans hp')
            have := hw hm'
            dsimp only at *
            omega
          convert hR ha (hRu q rfl rfl) (by omega) using 1
          dsimp only
          omega
    intro p w hp
    cases e : dist p.castSucc with
    | none => simp [e] at hp
    | some d =>
      obtain ⟨d', -, hd', hR'⟩ := key (hpass _ _ e)
      obtain rfl : d = d' := Option.some.inj (e.symm.trans hd')
      simp only [e, Option.elim_some] at hp
      exact WithTop.coe_injective hp ▸ hR' p rfl rfl
  · cases e : dist q.castSucc with
    | none => simp [e] at hq
    | some d =>
      simp only [e, Option.elim_some] at hq ⊢
      have hq' : (d + C - h q : ℤ) < Δ q := by exact_mod_cast hq
      cases ea : arc p q with
      | top => simp
      | coe w =>
        have hm := (hL q).mem ea
        obtain ⟨d', hd', hp⟩ := hstep e (by omega) hm
        have := hw hm
        simp only [hp, Option.elim_some]
        exact_mod_cast (by omega : (d' + C - h p : ℤ) ≤ w + (d + C - h q))

end Cslib.Algorithms.Lean.Dijkstra
