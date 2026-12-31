/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF.Uniform

/-!
# Uniform-slot replacement stationarity on finite product spaces

Drawing a uniform tuple `f : ι → α`, selecting a uniform coordinate `i` satisfying a predicate `P`,
emitting a query distributed as `qLaw ⟨f i, _⟩`, and replacing `f i` with an independent uniform
draw from `{a : α // P a}` (or emitting `sim` unchanged when no coordinate satisfies `P`) leaves
`f` uniform and emits an independent draw from `sim`, whenever `qLaw` averages to `sim` on
`{a : α // P a}` (`uniform_bind_replaceAt_eq`).

## Main results

* `Cslib.Probability.PMF.uniform_bind_replaceAt_eq`: uniform-slot replacement stationarity for
  uniform finite product distributions.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

private def swapCoord {ι α : Type*} [DecidableEq ι] (P : α → Prop) [DecidablePred P] (i : ι) :
    (ι → α) × {a : α // P a} → (ι → α) × {a : α // P a} :=
  fun ⟨f, m⟩ => if h : P (f i) then (Function.update f i m.val, ⟨f i, h⟩) else (f, m)

private theorem swapCoord_involutive {ι α : Type*} [DecidableEq ι] (P : α → Prop) [DecidablePred P]
    (i : ι) : Function.Involutive (swapCoord P i) := fun ⟨f, ⟨a, ha⟩⟩ => by
  by_cases h : P (f i)
  · simp [swapCoord, h, ha, Function.update_idem]
  · simp [swapCoord, h]

private theorem filter_swapCoord {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (P : α → Prop) [DecidablePred P] (i : ι) (f : ι → α) (m : {a : α // P a}) :
    Finset.univ.filter (fun j => P ((swapCoord P i (f, m)).1 j)) =
      Finset.univ.filter (fun j => P (f j)) := by
  by_cases h : P (f i)
  · ext j
    rcases eq_or_ne j i with rfl | hji
    · simp [swapCoord, h, m.property]
    · simp [swapCoord, h, Function.update_of_ne hji]
  · simp [swapCoord, h]

private theorem map_pair_apply {α β : Type*} [DecidableEq α]
    (g f' : α) (μ : PMF β) (q : β) :
    (μ.map (g, ·)) (f', q) = if g = f' then μ q else 0 := by
  simp only [PMF.map_apply, Prod.mk.injEq]
  by_cases hg : g = f'
  · subst hg
    simp only [↓reduceIte]
    rw [tsum_eq_single q (fun q' hq' => by simp [hq'.symm])]
    simp
  · simp [hg, Ne.symm hg]

private theorem swapCoord_sum_eq {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (P : α → Prop) [DecidablePred P] [Nonempty {a : α // P a}]
    (qLaw : {a : α // P a} → PMF β) (sim : PMF β)
    (hsim : (PMF.uniformOfFintype {a : α // P a}).bind qLaw = sim)
    (f' : ι → α) (q : β) (i : ι) :
    let Sf := fun f : ι → α => Finset.univ.filter fun j => P (f j)
    (∑ p : (ι → α) × {a : α // P a},
      if hi : P (p.1 i) then
        if Function.update p.1 i p.2.val = f' then
          ((Sf p.1).card : ℝ≥0∞)⁻¹ * (Fintype.card {a : α // P a} : ℝ≥0∞)⁻¹ * qLaw ⟨p.1 i, hi⟩ q
        else 0
      else 0) = if P (f' i) then ((Sf f').card : ℝ≥0∞)⁻¹ * sim q else 0 := by
  intro Sf
  let rhs : (ι → α) × {a : α // P a} → ℝ≥0∞ := fun p => if p.1 = f' ∧ P (f' i) then
    ((Sf f').card : ℝ≥0∞)⁻¹ * ((Fintype.card {a : α // P a} : ℝ≥0∞)⁻¹ * qLaw p.2 q) else 0
  rw [← Fintype.sum_equiv (swapCoord_involutive P i).toPerm rhs _ fun ⟨f, m⟩ => by
    by_cases hi : P (f i)
    · have _ : Sf (Function.update f i m.val) = Sf f := by
        simpa [swapCoord, hi] using filter_swapCoord P i f m
      rcases eq_or_ne f f' with rfl | hf <;> simp [rhs, swapCoord, m.property, mul_assoc, *]
    · rcases eq_or_ne f f' with rfl | hf <;> simp [rhs, swapCoord, *], Fintype.sum_prod_type]
  by_cases hi : P (f' i)
  · rw [Finset.sum_eq_single f' (fun f _ hf => by simp [rhs, hf]) (by simp)]
    simpa only [rhs, hi, and_self, ↓reduceIte, ← Finset.mul_sum, PMF.bind_apply, tsum_fintype,
      PMF.uniformOfFintype_apply] using congrArg (((Sf f').card : ℝ≥0∞)⁻¹ * ·) (congrArg (· q) hsim)
  · simp [rhs, hi]

/-- **Uniform-slot replacement stationarity**: given i.i.d. uniform values `f : ι → α`, picking a
uniform coordinate `i` satisfying `P (f i)`, emitting `qLaw ⟨f i, _⟩`, and replacing `f i` with an
independent uniform draw from `{a : α // P a}` (or emitting `sim` unchanged when no coordinate
satisfies `P`) leaves `f` uniform and emits an independent draw from `sim`, whenever `qLaw`
averages to `sim` on `{a : α // P a}`. -/
theorem uniform_bind_replaceAt_eq {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] (P : α → Prop) [DecidablePred P]
    [Nonempty {a : α // P a}] (qLaw : {a : α // P a} → PMF β) (sim : PMF β)
    (hsim : (PMF.uniformOfFintype {a : α // P a}).bind qLaw = sim) :
    (PMF.uniformOfFintype (ι → α)).bind (fun f =>
      let S := Finset.univ.filter fun i => P (f i)
      if h : S.Nonempty then
        haveI : Nonempty S := h.to_subtype
        (PMF.uniformOfFintype S).bind fun i =>
          (PMF.uniformOfFintype {a : α // P a}).bind fun m =>
            (qLaw ⟨f i.val, (Finset.mem_filter.mp i.property).2⟩).map
              (Function.update f i.val m.val, ·)
      else sim.map (f, ·)) =
    (PMF.uniformOfFintype (ι → α)).bind fun f => sim.map (f, ·) := by
  let : DecidableEq α := Classical.decEq α
  ext ⟨f', q⟩
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, map_pair_apply]
  conv_rhs =>
    rw [Finset.sum_eq_single f' (fun f _ hf => by simp [hf])
      (fun h => (h (Finset.mem_univ f')).elim)]
    simp only [↓reduceIte]
  let Sf := fun f : ι → α => Finset.univ.filter fun i => P (f i)
  let g : (ι → α) → ι → {a : α // P a} → ℝ≥0∞ := fun f i m =>
    if hi : P (f i) then
      if Function.update f i m.val = f' then
        ((Sf f).card : ℝ≥0∞)⁻¹ * (Fintype.card {a : α // P a} : ℝ≥0∞)⁻¹ * qLaw ⟨f i, hi⟩ q
      else 0
    else 0
  by_cases hne' : (Sf f').Nonempty
  · have hterm : ∀ f : ι → α,
        (if h : (Sf f).Nonempty then
          haveI : Nonempty (Sf f) := h.to_subtype
          (PMF.uniformOfFintype (Sf f)).bind fun i =>
            (PMF.uniformOfFintype {a : α // P a}).bind fun m =>
              (qLaw ⟨f i.val, (Finset.mem_filter.mp i.property).2⟩).map
                (Function.update f i.val m.val, ·)
        else sim.map (f, ·)) (f', q) = ∑ i : ι, ∑ m : {a : α // P a}, g f i m := fun f => by
      split_ifs with hne
      · simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.card_coe,
          map_pair_apply]
        rw [Finset.sum_coe_sort_eq_attach,
          Finset.sum_congr rfl fun i _ => show _ = ∑ m, g f i.val m by
            simp only [g, (Finset.mem_filter.mp i.property).2, ↓reduceDIte, Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ => by split_ifs <;> simp [mul_assoc],
          Finset.sum_attach (Sf f) (fun i => ∑ m, g f i m), Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ => by by_cases hi : P (f i) <;> simp [g, hi]
      · simp only [map_pair_apply]
        rcases eq_or_ne f f' with rfl | hf
        · exact (hne hne').elim
        · simp only [hf, ↓reduceIte]
          exact (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun m _ => by
            simp [g, show ¬ P (f i) from fun hi =>
              hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩]).symm
    rw [Finset.sum_congr rfl fun f _ => congrArg _ (hterm f), ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    rw [Finset.sum_congr rfl fun i _ =>
        (Fintype.sum_prod_type fun p : (ι → α) × {a : α // P a} => g p.1 i p.2).symm.trans
          (swapCoord_sum_eq P qLaw sim hsim f' q i),
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (by exact_mod_cast hne'.card_ne_zero) (ENNReal.natCast_ne_top _),
      one_mul]
  · rw [Finset.sum_eq_single f' (fun f _ hf => ?_) (fun h => (h (Finset.mem_univ f')).elim)]
    · simp only [Sf, hne', ↓reduceDIte, map_pair_apply, ↓reduceIte]
    · split_ifs with hne
      · simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, map_pair_apply,
          mul_eq_zero, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left, Subtype.forall,
          Finset.mem_filter, true_and]
        refine Or.inr fun i _ => Or.inr fun a ha => Or.inr ?_
        split_ifs with heq
        · exact (hne' ⟨i, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by rwa [← heq, Function.update_self]⟩⟩).elim
        · rfl
      · simp only [map_pair_apply, hf, ↓reduceIte, mul_zero]

end Cslib.Probability.PMF
