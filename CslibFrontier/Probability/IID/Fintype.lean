/-
Copyright (c) 2026 Samuel Schlesinger, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Pointwise

/-!
# Independent `PMF` Products over Finite Index Types

Constructs `Cslib.Probability.PMF.piFintype μ`, independent draws from a `Fintype`-indexed family
of distributions `μ : E → PMF α` without requiring `α` to be finite (lifting `PMF.piFin`),
together with:

* `Cslib.Probability.PMF.piFintype_apply`: pointwise mass formula `∏ x, μ x (w x)`.
* `Cslib.Probability.PMF.mem_support_piFintype_iff`: support membership holds iff every coordinate
  belongs to the support of its marginal.
* `Cslib.Probability.PMF.piFintype_eq_map_piFin`: identification with pushing `PMF.piFin (μ ∘ σ)`
  along any arrival bijection `σ : Fin n ≃ E`.
* `Cslib.Probability.PMF.piFin_map_comp_perm`: reindexing `PMF.piFin p` along a permutation
  `π : Equiv.Perm (Fin n)` permutes the coordinate laws `p ∘ π`.
* `Cslib.Probability.PMF.iid_eq_piFintype`: identification of `iid μ k` with `piFintype` of a
  constant family.
* `Cslib.Probability.PMF.tsum_prod_fintype`: Tonelli/Fubini factorization for `ℝ≥0∞`-valued
  products over a finite index type.
* `Cslib.Probability.PMF.toMeasure_piFintype`: `piFintype μ` induces the product measure
  `Measure.pi (fun i => (μ i).toMeasure)` on any measurable codomain.
* `Cslib.Probability.PMF.piFintype_map_eval`: each coordinate marginal of `piFintype μ` is `μ i`.
* `Cslib.Probability.PMF.tsum_piFintype_decouple`: swapping one coordinate with an independent copy
  leaves expectations invariant when `g w y` is insensitive to `w e`.
* `Cslib.Probability.PMF.combineFinsetElem`, `Cslib.Probability.PMF.piFintype_finset_eq_bind_erase`:
  peeling a single distinguished element `x₀ : I` out of `piFintype μ` over a `Finset α`.
* `Cslib.Probability.PMF.piFintype_comp_equiv`, `Cslib.Probability.PMF.piFintype_eq_bind_erase`,
  `Cslib.Probability.PMF.piFintype_eq_bind_erase_pair`: reindexing and peeling one or two
  distinguished coordinates out of `piFintype μ`.
-/

@[expose] public section

namespace Cslib.Probability.PMF

open scoped ENNReal

section ProductDistribution

variable {E α : Type*} [Fintype E]

/-- Independent draws from a `Fintype`-indexed family of distributions `μ : E → PMF α`, without
requiring `α` to be finite. -/
noncomputable def piFintype (μ : E → PMF α) : PMF (E → α) :=
  let e : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  (piFin (fun i => μ (e i))).map fun v x => v (e.symm x)

private theorem map_piFin_apply (μ : E → PMF α) {n : ℕ} (σ : Fin n ≃ E) (w : E → α) :
    ((piFin (fun i => μ (σ i))).map fun v x => v (σ.symm x)) w = ∏ x, μ x (w x) := by
  rw [map_apply_eq_of_unique _ (a₀ := fun i => w (σ i))
      (funext fun x => by simp) fun v _ h => funext fun i => by simpa using congrFun h (σ i),
    piFin_apply]
  exact Fintype.prod_equiv σ (fun i => μ (σ i) (w (σ i))) (fun x => μ x (w x)) fun _ => rfl

/-- Each weight vector has mass equal to the product of its coordinate masses. -/
@[simp] theorem piFintype_apply (μ : E → PMF α) (w : E → α) :
    piFintype μ w = ∏ x, μ x (w x) :=
  map_piFin_apply μ (Fintype.equivFin E).symm w

/-- A vector belongs to the support of `piFintype μ` exactly when each coordinate belongs to the
support of `μ x`. -/
theorem mem_support_piFintype_iff (μ : E → PMF α) (w : E → α) :
    w ∈ (piFintype μ).support ↔ ∀ x, w x ∈ (μ x).support := by
  simp [PMF.mem_support_iff, Finset.prod_ne_zero_iff]

/-- `piFintype μ` agrees with pushing `piFin (μ ∘ σ)` along any arrival bijection `σ`. -/
theorem piFintype_eq_map_piFin (μ : E → PMF α) {n : ℕ} (σ : Fin n ≃ E) :
    piFintype μ = (piFin (fun i => μ (σ i))).map fun v x => v (σ.symm x) := by
  ext w
  rw [piFintype_apply, map_piFin_apply]

/-- Reindexing `piFin` along a permutation `π : Equiv.Perm (Fin n)` permutes the coordinate laws. -/
theorem piFin_map_comp_perm {n : ℕ} {α : Type*} (p : Fin n → PMF α) (π : Equiv.Perm (Fin n)) :
    (piFin p).map (fun z => z ∘ π) = piFin (p ∘ π) := by
  have h1 := piFintype_eq_map_piFin (p ∘ π) π.symm
  have h2 := piFintype_eq_map_piFin (p ∘ π) (Equiv.refl (Fin n))
  simp only [Function.comp_apply, Equiv.apply_symm_apply, Equiv.symm_symm, Equiv.refl_apply,
    Equiv.refl_symm] at h1 h2
  simpa only [Function.comp_def, show (fun v : Fin n → α => fun x => v x) = id from rfl,
    PMF.map_id] using h1.symm.trans h2

/-- `iid μ k` agrees with `piFintype` of the constant family `fun _ : Fin k => μ`. -/
theorem iid_eq_piFintype (μ : PMF α) (k : ℕ) :
    iid μ k = piFintype (fun _ : Fin k => μ) := by
  ext w
  simp [iid_apply]

private theorem tsum_prod_fin :
    ∀ {n : ℕ} (f : Fin n → α → ℝ≥0∞),
      ∑' w : Fin n → α, ∏ i : Fin n, f i (w i) = ∏ i : Fin n, ∑' a : α, f i a
  | 0, _ => by simp
  | n + 1, f => by
    let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
      { toFun := fun w => (w 0, Fin.tail w)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun w => Fin.cons_self_tail w
        right_inv := fun ⟨a, v⟩ => Prod.ext (by simp) (by simp) }
    rw [← e.symm.tsum_eq, tsum_prod']
    simp only [e, Equiv.coe_fn_symm_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tsum_prod_fin (fun i => f i.succ)]

/-- Tonelli/Fubini factorization for `ℝ≥0∞`-valued products over a finite index type:
`∑' w : E → α, ∏ i : E, f i (w i) = ∏ i : E, ∑' a : α, f i a`. -/
theorem tsum_prod_fintype (f : E → α → ℝ≥0∞) :
    ∑' w : E → α, ∏ i : E, f i (w i) = ∏ i : E, ∑' a : α, f i a := by
  let σ : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  calc ∑' w : E → α, ∏ i : E, f i (w i)
      = ∑' w : Fin (Fintype.card E) → α, ∏ i : E, f i (w (σ.symm i)) :=
        ((Equiv.arrowCongr σ (Equiv.refl α)).tsum_eq _).symm
    _ = ∑' w : Fin (Fintype.card E) → α, ∏ j : Fin (Fintype.card E), f (σ j) (w j) :=
        tsum_congr fun w => (Fintype.prod_equiv σ _ _ fun j => by simp).symm
    _ = ∏ j : Fin (Fintype.card E), ∑' a : α, f (σ j) a :=
        tsum_prod_fin (fun j a => f (σ j) a)
    _ = ∏ i : E, ∑' a : α, f i a :=
        Fintype.prod_equiv σ _ _ fun _ => rfl

/-- The measure induced by `piFintype μ` is the product measure
`Measure.pi (fun i => (μ i).toMeasure)`, without requiring `α` to be countable or have measurable
singletons. -/
theorem toMeasure_piFintype [MeasurableSpace α] (μ : E → PMF α) :
    (piFintype μ).toMeasure = MeasureTheory.Measure.pi (fun i => (μ i).toMeasure) := by
  refine (MeasureTheory.Measure.pi_eq fun s hs => ?_).symm
  rw [PMF.toMeasure_apply _ (MeasurableSet.univ_pi hs)]
  have hind (w : E → α) :
      (Set.univ.pi s).indicator (piFintype μ) w =
        ∏ i : E, (s i).indicator (μ i) (w i) := by
    by_cases hw : w ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hw, piFintype_apply]
      exact Finset.prod_congr rfl fun i _ =>
        (Set.indicator_of_mem (hw i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hw]
      simp only [Set.mem_univ_pi, not_forall] at hw
      obtain ⟨i₀, hi₀⟩ := hw
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  simp only [hind, PMF.toMeasure_apply _ (hs _)]
  exact tsum_prod_fintype (fun i a => (s i).indicator (μ i) a)

/-- Each coordinate of `piFintype μ` has marginal distribution `μ i`. -/
@[simp] theorem piFintype_map_eval (μ : E → PMF α) (i : E) :
    (piFintype μ).map (fun w => w i) = μ i := by
  let _ : MeasurableSpace α := ⊤
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map _ _ (measurable_pi_apply i), toMeasure_piFintype]
  exact (MeasureTheory.measurePreserving_eval (fun j => (μ j).toMeasure) i).map_eq

/-- **Decoupling one coordinate** of independent draws: if `g w y` ignores the coordinate `w e`,
then replacing `w e` by the same coordinate of an independent copy `w'` does not change the
expectation. Proved by swapping coordinate `e` between two independent draws, which preserves the
product weight. -/
theorem tsum_piFintype_decouple [DecidableEq E] (μ : E → PMF α) (e : E)
    (g : (E → α) → α → ℝ≥0∞) (hinv : ∀ w y z, g (Function.update w e z) y = g w y) :
    ∑' w, piFintype μ w * g w (w e) =
      ∑' w, piFintype μ w * ∑' w', piFintype μ w' * g w (w' e) := by
  let sw : (E → α) × (E → α) ≃ (E → α) × (E → α) :=
    { toFun := fun p => (Function.update p.1 e (p.2 e), Function.update p.2 e (p.1 e))
      invFun := fun p => (Function.update p.1 e (p.2 e), Function.update p.2 e (p.1 e))
      left_inv := fun ⟨w, w'⟩ => by
        ext x <;> by_cases hx : x = e <;> simp [hx]
      right_inv := fun ⟨w, w'⟩ => by
        ext x <;> by_cases hx : x = e <;> simp [hx] }
  have hprod (w w' : E → α) :
      piFintype μ (Function.update w e (w' e)) * piFintype μ (Function.update w' e (w e)) =
        piFintype μ w * piFintype μ w' := by
    simp only [piFintype_apply]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
      ← Finset.mul_prod_erase _ (fun x => μ x (w x)) (Finset.mem_univ e),
      ← Finset.mul_prod_erase _ (fun x => μ x (w' x)) (Finset.mem_univ e)]
    have h1 : ∏ x ∈ Finset.univ.erase e, μ x (Function.update w e (w' e) x) =
        ∏ x ∈ Finset.univ.erase e, μ x (w x) :=
      Finset.prod_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
    have h2 : ∏ x ∈ Finset.univ.erase e, μ x (Function.update w' e (w e) x) =
        ∏ x ∈ Finset.univ.erase e, μ x (w' x) :=
      Finset.prod_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
    simp only [Function.update_self, h1, h2]
    ring
  calc ∑' w, piFintype μ w * g w (w e)
      = ∑' w, ∑' w', (piFintype μ w * piFintype μ w') * g w (w e) := by
          refine tsum_congr fun w => ?_
          have : ∑' w', (piFintype μ w * piFintype μ w') * g w (w e) =
              (piFintype μ w * g w (w e)) * ∑' w', piFintype μ w' := by
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun w' => by ring
          rw [this, PMF.tsum_coe, mul_one]
    _ = ∑' p : (E → α) × (E → α), (piFintype μ p.1 * piFintype μ p.2) * g p.1 (p.1 e) := by
          rw [tsum_prod']
    _ = ∑' p : (E → α) × (E → α),
          (piFintype μ (sw p).1 * piFintype μ (sw p).2) * g (sw p).1 ((sw p).1 e) :=
          (sw.tsum_eq _).symm
    _ = ∑' p : (E → α) × (E → α), (piFintype μ p.1 * piFintype μ p.2) * g p.1 (p.2 e) := by
          refine tsum_congr fun ⟨w, w'⟩ => ?_
          change (piFintype μ (Function.update w e (w' e)) *
            piFintype μ (Function.update w' e (w e))) *
              g (Function.update w e (w' e)) (Function.update w e (w' e) e) = _
          rw [hprod w w', Function.update_self, hinv w (w' e) (w' e)]
    _ = ∑' w, ∑' w', (piFintype μ w * piFintype μ w') * g w (w' e) := by rw [tsum_prod']
    _ = ∑' w, piFintype μ w * ∑' w', piFintype μ w' * g w (w' e) := by
          refine tsum_congr fun w => ?_
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun w' => by ring

end ProductDistribution

section CoordinatePeeling

/-- Reindexing `piFintype` along an equivalence `σ : E' ≃ E`. -/
theorem piFintype_comp_equiv {E E' α : Type*} [Fintype E] [Fintype E']
    (μ : E → PMF α) (σ : E' ≃ E) :
    piFintype (fun i => μ (σ i)) = (piFintype μ).map fun w i => w (σ i) := by
  ext w
  rw [piFintype_apply,
    map_apply_eq_of_unique _ (a₀ := fun x => w (σ.symm x)) (funext fun i => by simp)
      fun v _ h => funext fun x => by simpa using congrFun h (σ.symm x),
    piFintype_apply]
  exact Fintype.prod_equiv σ (fun i => μ (σ i) (w i)) (fun x => μ x (w (σ.symm x))) fun i => by
    simp

/-- Peeling one coordinate `e : E` out of `piFintype μ`: drawing from `piFintype μ` equals
drawing `y` from `μ e` and splicing it into an independent draw from the remaining coordinates
`{i : E // i ≠ e}`. -/
theorem piFintype_eq_bind_erase {E α : Type*} [Fintype E] [DecidableEq E]
    (μ : E → PMF α) (e : E) :
    piFintype μ =
      (μ e).bind fun y =>
        (piFintype (fun i : {i : E // i ≠ e} => μ i.val)).map fun rest i =>
          if h : i = e then y else rest ⟨i, h⟩ := by
  ext w
  let rest₀ : {i : E // i ≠ e} → α := fun i => w i.val
  have hcomb : (fun i => if h : i = e then w e else rest₀ ⟨i, h⟩) = w := by
    ext i
    by_cases h : i = e <;> simp [rest₀, h]
  rw [piFintype_apply, PMF.bind_apply, tsum_eq_single (w e)]
  · rw [PMF.map_apply, tsum_eq_single rest₀, ite_eq_left hcomb.symm, piFintype_apply]
    · rw [← Finset.mul_prod_erase Finset.univ (fun i : E => μ i (w i)) (Finset.mem_univ e)]
      congr 1
      let eqv : {i : E // i ≠ e} ≃ ↥(Finset.univ.erase e) :=
        { toFun := fun ⟨i, hi⟩ => ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
          invFun := fun ⟨i, hi⟩ => ⟨i, (Finset.mem_erase.mp hi).1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Finset.prod_attach (Finset.univ.erase e)]
      exact (Fintype.prod_equiv eqv _ _ fun _ => rfl).symm
    · intro rest hrest
      exact ite_eq_right fun h => hrest (funext fun ⟨i, hi⟩ => by
        simpa [rest₀, hi] using congrFun h.symm i)
  · intro y hy
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro rest
    exact ite_eq_right fun h => hy (by simpa using congrFun h.symm e)

/-- Peeling two distinct coordinates `e₁ ≠ e₂` out of `piFintype μ`: drawing from `piFintype μ`
equals drawing `(y₁, y₂)` independently from `μ e₁` and `μ e₂` and splicing them into an
independent draw from `{i : E // i ≠ e₁ ∧ i ≠ e₂}`. -/
theorem piFintype_eq_bind_erase_pair {E α : Type*} [Fintype E] [DecidableEq E]
    (μ : E → PMF α) {e₁ e₂ : E} (hne : e₁ ≠ e₂) :
    piFintype μ =
      ((μ e₁).bind fun y₁ => (μ e₂).bind fun y₂ => PMF.pure (y₁, y₂)).bind fun p =>
        (piFintype (fun i : {i : E // i ≠ e₁ ∧ i ≠ e₂} => μ i.val)).map fun rest i =>
          if h₁ : i = e₁ then p.1
          else if h₂ : i = e₂ then p.2
          else rest ⟨i, h₁, h₂⟩ := by
  let e₂' : {i : E // i ≠ e₁} := ⟨e₂, hne.symm⟩
  let σ : {j : {i : E // i ≠ e₁} // j ≠ e₂'} ≃ {i : E // i ≠ e₁ ∧ i ≠ e₂} :=
    { toFun := fun ⟨⟨i, hi₁⟩, hi₂⟩ => ⟨i, hi₁, fun h => hi₂ (Subtype.ext h)⟩
      invFun := fun ⟨i, hi₁, hi₂⟩ => ⟨⟨i, hi₁⟩, fun h => hi₂ (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [piFintype_eq_bind_erase μ e₁]
  simp only [PMF.bind_bind, PMF.pure_bind]
  refine congrArg ((μ e₁).bind) (funext fun y₁ => ?_)
  rw [piFintype_eq_bind_erase (fun i : {i : E // i ≠ e₁} => μ i.val) e₂', PMF.map_bind]
  refine congrArg ((μ e₂).bind) (funext fun y₂ => ?_)
  have hre : piFintype (fun j : {j : {i : E // i ≠ e₁} // j ≠ e₂'} => μ j.val.val) =
      (piFintype (fun i : {i : E // i ≠ e₁ ∧ i ≠ e₂} => μ i.val)).map fun w j => w (σ j) :=
    piFintype_comp_equiv (fun i : {i : E // i ≠ e₁ ∧ i ≠ e₂} => μ i.val) σ
  rw [hre, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun rest => funext fun i => ?_)
  by_cases h₁ : i = e₁
  · simp [h₁]
  · by_cases h₂ : i = e₂
    · subst h₂
      simp [h₁, e₂']
    · have h₂' : (⟨i, h₁⟩ : {i : E // i ≠ e₁}) ≠ e₂' := fun h => h₂ (congrArg Subtype.val h)
      simp [h₁, h₂, h₂', σ]

end CoordinatePeeling

section FinsetErase

/-- Recombine a distinguished value `y` at coordinate `x₀ : I` with an assignment `rest` on
`I.erase x₀.val`. -/
def combineFinsetElem {α : Type*} [DecidableEq α] {β : Type*}
    {I : Finset α} (x₀ : I) (y : β) (rest : ↥(I.erase x₀.val) → β) : I → β :=
  fun i => if h : i = x₀ then y
    else rest ⟨i.val, Finset.mem_erase.mpr ⟨fun heq => h (Subtype.ext heq), i.property⟩⟩

/-- Splitting a single coordinate `x₀ : I` out of a `Finset`-indexed product `piFintype μ`. -/
theorem piFintype_finset_eq_bind_erase {α : Type*} [DecidableEq α] {β : Type*}
    {I : Finset α} (x₀ : I) (μ : I → PMF β) :
    piFintype μ =
      (piFintype (fun i : ↥(I.erase x₀.val) =>
          μ ⟨i.val, (Finset.mem_erase.mp i.property).2⟩)).bind fun rest =>
        (μ x₀).map fun y => combineFinsetElem x₀ y rest := by
  let σ : {i : I // i ≠ x₀} ≃ ↥(I.erase x₀.val) :=
    { toFun := fun ⟨i, hi⟩ =>
        ⟨i.val, Finset.mem_erase.mpr ⟨fun h => hi (Subtype.ext h), i.property⟩⟩
      invFun := fun ⟨i, hi⟩ =>
        ⟨⟨i, (Finset.mem_erase.mp hi).2⟩,
          fun h => (Finset.mem_erase.mp hi).1 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hre : piFintype (fun i : {i : I // i ≠ x₀} => μ i.val) =
      (piFintype (fun i : ↥(I.erase x₀.val) =>
        μ ⟨i.val, (Finset.mem_erase.mp i.property).2⟩)).map fun w i => w (σ i) :=
    piFintype_comp_equiv
      (fun i : ↥(I.erase x₀.val) => μ ⟨i.val, (Finset.mem_erase.mp i.property).2⟩) σ
  rw [piFintype_eq_bind_erase μ x₀, hre]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  rw [PMF.bind_comm]
  rfl

end FinsetErase

end Cslib.Probability.PMF
