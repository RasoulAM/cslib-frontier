/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.OmegaSequence.Temporal

/-!
# Progress and ranking rules for `Cslib.ωSequence.LeadsTo`

Supplements `Cslib.Foundations.Data.OmegaSequence.Temporal` with a persistence-and-exit rule
(`leadsTo_of_step_of_exit`), a well-founded lattice rule (`leadsTo_wf`), and a natural-number
ranking specialization (`leadsTo_measure`), stated directly over `Cslib.ωSequence.Step` and
`Cslib.ωSequence.LeadsTo`.

Unlike `Cslib.ωSequence.until_frequently_not_leadsTo`, `leadsTo_of_step_of_exit` permits steps
from `p \ q` to leave `p` directly into `q` (requiring `xs.Step (p \ q) (p ∪ q)` rather than
`xs.Step (p ∩ qᶜ) p`) and accepts an exit witness derived under continuous occupancy of `p \ q`.

## Main results

* `Cslib.ωSequence.leadsTo_of_step_of_exit`: if `p` persists until `q` and staying in `p \ q`
  from any index forces a later step into `q`, then `xs.LeadsTo p q`.
* `Cslib.ωSequence.leadsTo_wf`: well-founded induction rule for `Cslib.ωSequence.LeadsTo`.
* `Cslib.ωSequence.leadsTo_measure`: natural-number measure specialization of `leadsTo_wf`.
-/

public section

namespace Cslib.ωSequence

/-- Persistence-and-exit rule for `LeadsTo`: if every step from `p \ q` lands in `p ∪ q`, and
remaining in `p \ q` from any index `k` yields a later step `j ≥ k` entering `q`, then
`xs.LeadsTo p q`. -/
theorem leadsTo_of_step_of_exit {α : Type*} {xs : ωSequence α} {p q : Set α}
    (hstay : xs.Step (p \ q) (p ∪ q))
    (hexit : ∀ k, (∀ j, k ≤ j → xs j ∈ p \ q) → ∃ j, k ≤ j ∧ xs (j + 1) ∈ q) :
    xs.LeadsTo p q := by
  intro k hk
  by_contra! hno
  have hall : ∀ j, k ≤ j → xs j ∈ p \ q := fun j hj =>
    Nat.le_induction ⟨hk, hno k le_rfl⟩
      (fun m hm ih =>
        have hnq := hno (m + 1) (Nat.le_succ_of_le hm)
        ⟨(hstay m ih).resolve_right hnq, hnq⟩) j hj
  obtain ⟨j, hkj, hqj⟩ := hexit k hall
  exact hno (j + 1) (Nat.le_succ_of_le hkj) hqj

/-- Well-founded lattice rule for `LeadsTo`: if from each `p x` the sequence reaches either `q` or
`p y` for some `r`-smaller `y`, then `{s | ∃ x, s ∈ p x}` leads to `q`. -/
theorem leadsTo_wf {α : Type*} {ι : Sort*} {xs : ωSequence α} {r : ι → ι → Prop}
    (hwf : WellFounded r) (p : ι → Set α) (q : Set α)
    (hstep : ∀ x, xs.LeadsTo (p x) (q ∪ {s | ∃ y, r y x ∧ s ∈ p y})) :
    xs.LeadsTo {s | ∃ x, s ∈ p x} q := by
  have haux : ∀ x, xs.LeadsTo (p x) q := fun x =>
    hwf.induction x fun x ih =>
      leadsTo_trans (hstep x) fun k hk =>
        hk.elim (fun hq => ⟨k, le_rfl, hq⟩) fun ⟨y, hyx, hpy⟩ => ih y hyx k hpy
  rintro k ⟨x, hx⟩
  exact haux x k hx

/-- Natural-number ranking rule for `LeadsTo`: if from every state in `p` of measure `n` the
sequence reaches either `q` or a state in `p` of measure strictly less than `n`, then
`xs.LeadsTo p q`. -/
theorem leadsTo_measure {α : Type*} {xs : ωSequence α} (μ : α → ℕ) {p q : Set α}
    (hstep : ∀ n, xs.LeadsTo {s ∈ p | μ s = n} (q ∪ {s ∈ p | μ s < n})) :
    xs.LeadsTo p q := by
  have hwf := leadsTo_wf (xs := xs) Nat.lt_wfRel.wf (fun n => {s ∈ p | μ s = n}) q fun n =>
    leadsTo_trans (hstep n) fun k hk =>
      ⟨k, le_rfl, hk.imp_right fun ⟨hp, hlt⟩ => ⟨μ (xs k), hlt, hp, rfl⟩⟩
  exact fun k hk => hwf k ⟨μ (xs k), hk, rfl⟩

end Cslib.ωSequence
