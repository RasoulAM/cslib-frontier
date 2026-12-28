/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.InPlace
public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.UpperCaseSize

/-!
# The first potential of the upper-case checker

Run in-place Bellman–Ford on the requirement and lower-case arcs.

## Main results

* `STNU.isPotential_iff` identifies arc potentials with lower potentials of the network.
* `STNU.relaxPass_iterate_spec` shows that if a lower potential exists, the passes find one
  with values between `-n * W` and zero.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.STNU

open ShortestPaths.InPlace

variable {n : ℕ} {h s : Fin n → ℤ}
variable {m : ℕ} {N : STNU (Fin n) (Fin m) ℤ} {req : List (Fin n × Fin n × ℤ)}

/-- The lower-case edges as arcs. -/
@[expose] def lowerArcs (N : STNU (Fin n) (Fin m) ℤ) : List (Fin n × Fin n × ℤ) :=
  (List.finRange m).map fun j => (N.act j, N.tgt j, N.lower j)

/-- The potentials of the arcs are those of the network, if `req` lists its edges. -/
theorem isPotential_iff (hle : ∀ {p q w}, (p, q, w) ∈ req → N.req p q ≤ (w : ℤ))
    (hmem : ∀ {p q} {w : ℤ}, N.req p q = w → (p, q, w) ∈ req) :
    IsPotential (req ++ N.lowerArcs) h ↔ N.IsLowerPotential N.req h := by
  constructor
  · refine fun hh => ⟨fun p q => ?_, fun k => hh (N.act k, N.tgt k, N.lower k)
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange k)))⟩
    cases e : N.req p q with
    | top => simp
    | coe w => exact_mod_cast hh _ (List.mem_append_left _ (hmem e))
  · rintro hh ⟨p, q, w⟩ ha
    dsimp only [tripleGraph]
    rcases List.mem_append.mp ha with ha | ha
    · exact_mod_cast (hh.ordinary p q).trans (add_le_add_right (hle ha) _)
    · obtain ⟨j, -, hj⟩ := List.mem_map.mp ha
      simp only [Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl, rfl⟩ := hj
      exact hh.lower j

/-- **The first potential.** If the network has a potential, then the passes find one with values
from `-n * W` to `0`. -/
theorem relaxPass_iterate_spec {W : ℕ} (hW : N.Within W)
    (hle : ∀ {p q w}, (p, q, w) ∈ req → N.req p q ≤ (w : ℤ))
    (hmem : ∀ {p q} {w : ℤ}, N.req p q = w → (p, q, w) ∈ req) (hs : N.IsLowerPotential N.req s) :
    N.IsLowerPotential N.req ((relaxPass (req ++ N.lowerArcs))^[n] 0) ∧
      ∀ p, ((relaxPass (req ++ N.lowerArcs))^[n] 0 p).natAbs ≤ n * W := by
  have hneg {p q : Fin n} {v : ℤ} (hv : N.req p q = v) : -(W : ℤ) ≤ v := by
    have := hW.req hv
    omega
  obtain ⟨g, hg, hg'⟩ := (small_init (h₀ := s) hneg).exists_potential hs (fun _ _ => le_rfl) hneg
    fun k => by have := hW.lower_nonneg k; omega
  have hbasic : N.basicEdges N.req = N.req := by
    funext p q
    simp [basicEdges]
  rw [hbasic] at hg'
  have hpot : IsPotential (req ++ N.lowerArcs) fun p => g p - n * W := fun a ha => by
    have := (isPotential_iff hle hmem).mpr hg' a ha
    dsimp only [tripleGraph] at this ⊢
    omega
  have hnonpos (p : Fin n) : g p - n * W ≤ 0 := by have := hg p; omega
  refine ⟨(isPotential_iff hle hmem).mp
    (by simpa only [Fintype.card_fin] using relaxPass_iterate_isPotential hpot), fun p => ?_⟩
  have h₁ := le_relaxPass_iterate hpot hnonpos n p
  have h₂ := relaxPass_iterate_nonpos (req ++ N.lowerArcs) n p
  have h₃ := hg p
  zify
  rw [abs_le]
  constructor <;> omega

end Cslib.Algorithms.TemporalNetworks.STNU
