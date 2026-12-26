/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Fintype.ScopedTensor
public import CslibFrontier.Probability.KLocality
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Local products and typed tensor contraction

Suppose the mass of an assignment is proportional to a product of local factors. Matching
the marginal on each factor's scope preserves the forbidden patterns. On the remaining
support, the negative log mass is a sum of local scores plus a constant. Its expectation
is therefore fixed, and Gibbs' inequality proves maximal entropy.

Each coordinate has its own alphabet. A tensor takes an assignment on its own scope,
so callers need no proof of independence from the other coordinates. Multiplication
shares coordinates, and contraction sums once over each hidden coordinate.

## Main results

* `ScopedTensor.exists_localLiftOn` identifies the whole joint law of a contraction.

* `Cslib.BitString.isKLocal_of_prod` allows zeros in the factors.
* `Cslib.BitString.localizationComplexity_le_of_sum_prod` hides the summed coordinates,
  charging each bit only once even when it occurs in many factors.

This is a sufficient condition. A boundary law may have an exposed support that cannot
be specified by forbidding local patterns [Schlesinger and Grochow][SchlesingerGrochow2026].
-/

public section

namespace Cslib.BitString

open Cslib.Probability.PMF

variable {I H V : Type*} [Fintype V] {k : ℕ} {Z : ℝ}

/-- Local factors suffice even if some table entries vanish. The normalized masses must
form a probability law. The proof also permits signs that cancel pointwise. -/
theorem isKLocal_of_prod [Finite I] {μ : I → Type*} [∀ i, Finite (μ i)]
    {p : PMF (∀ i, μ i)} (w : V → (∀ i, μ i) → ℝ)
    (hw : ∀ v, ∃ s : Set I, s.encard ≤ k ∧ DependsOn (w v) s)
    (hp : ∀ x, (p x).toReal = (∏ v, w v x) / Z) : IsKLocal k p := by
  classical
  let := Fintype.ofFinite I
  let : ∀ i, Fintype (μ i) := fun i => Fintype.ofFinite (μ i)
  intro q h
  have hn (x) (hx : x ∈ p.support) : (∏ v, w v x) ≠ 0 ∧ Z ≠ 0 :=
    div_ne_zero_iff.mp <|
      hp x ▸ (ENNReal.toReal_pos ((PMF.mem_support_iff p x).mp hx) (p.apply_ne_top x)).ne'
  have hsub : q.support ⊆ p.support := by
    intro x hx
    have hnz : ∏ v, w v x ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun v hv => ?_
      obtain ⟨s, hs, hd⟩ := hw v
      obtain ⟨y, hy, he⟩ := h.exists_eqOn hs hx
      rw [← hd (x := y) (y := x) (fun i hi => he hi)]
      exact Finset.prod_ne_zero_iff.mp (hn y hy).1 v hv
    obtain ⟨y, hy⟩ := p.support_nonempty
    rw [PMF.mem_support_iff]
    intro hzero
    exact div_ne_zero hnz (hn y hy).2 ((hp x).symm.trans (by rw [hzero, ENNReal.toReal_zero]))
  let score (x : ∀ i, μ i) := Real.logb 2 Z - ∑ v, Real.logb 2 (w v x)
  have hs (x) (hx : x ∈ p.support) : surprisal p x = score x := by
    obtain ⟨hprod, hZ⟩ := hn x hx
    rw [surprisal, hp, Real.logb_div hprod hZ,
      Real.logb_prod _ _ (Finset.prod_ne_zero_iff.mp hprod), neg_sub]
  refine (entropy_le_sum_mul_surprisal hsub).trans_eq ?_
  rw [entropy_eq_sum_surprisal, sum_toReal_mul_congr_support q (g := score)
    (fun x hx => hs x (hsub hx)), sum_toReal_mul_congr_support p hs]
  simp only [score, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal,
    Finset.mul_sum]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (∀ i, μ i)))
    (t := (Finset.univ : Finset V))]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨s, hcard, hd⟩ := hw v
  exact (h.sum_eq hcard (f := fun x => Real.logb 2 (w v x))
    fun _ _ he => congrArg _ (hd he)).symm

namespace ScopedTensor

variable {B : I ⊕ H → Type*}

/-- The normalized product is a local joint law with the stated contraction as
its marginal. Only joint masses must be nonnegative. No alphabet size is charged
as a bit count, and no uniqueness of hidden completions is assumed. -/
theorem exists_localLiftOn [Finite I] [Fintype H] [DecidableEq H] [∀ i, Fintype (B i)]
    {p : PMF (∀ i, B (.inl i))}
    (F : V → ScopedTensor B ℝ) (hk : ∀ v, (F v).scope.encard ≤ k)
    (hn : ∀ z, 0 ≤ weight F z / Z)
    (hp : ∀ x, (p x).toReal = contraction F x / Z) :
    ∃ L : LocalLiftOn k B p, ∀ z, (L.joint z).toReal = weight F z / Z := by
  classical
  let := Fintype.ofFinite I
  let f (z : ∀ i, B i) := ENNReal.ofReal (weight F z / Z)
  let e := Equiv.sumPiEquivProdPi B
  have hrow (x : ∀ i, B (.inl i)) : ∑ a, f (e.symm (x, a)) = p x := by
    unfold f
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hn (e.symm (x, a))), ← Finset.sum_div]
    exact (congrArg ENNReal.ofReal (hp x).symm).trans (ENNReal.ofReal_toReal (p.apply_ne_top x))
  have hsum : ∑ z, f z = 1 := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    simp only [hrow]
    exact (tsum_fintype _).symm.trans p.tsum_coe
  let r := PMF.ofFintype f hsum
  have hm : r.map (fun z i => z (.inl i)) = p := by
    ext x
    rw [PMF.map_apply, tsum_fintype, ← e.symm.sum_comp, Fintype.sum_prod_type]
    let : DecidableEq (∀ i, B (.inl i)) := Classical.typeDecidableEq _
    change (∑ y, ∑ a, if x = y then f (e.symm (y, a)) else 0) = p x
    simp [Finset.sum_ite_irrel, hrow]
  have hw (z) : (r z).toReal = weight F z / Z := ENNReal.toReal_ofReal (hn z)
  refine ⟨⟨r, isKLocal_of_prod (Z := Z) (fun v => (F v).eval) ?_ hw, hm⟩, hw⟩
  intro v
  exact ⟨(F v).scope, hk v, fun _ _ h => congrArg (F v).table (funext fun i => h i i.property)⟩

end ScopedTensor

/-- A nonnegative sum-product representation of the visible masses gives a localization.
The summation is over all assignments of `H` hidden bits. No unique extension is required. -/
theorem localizationComplexity_le_of_sum_prod [Finite I] [Fintype H] [DecidableEq H]
    {p : PMF (I → Bool)} (w : V → ((I ⊕ H) → Bool) → ℝ)
    (hw : ∀ v, ∃ s : Set (I ⊕ H), s.encard ≤ k ∧ DependsOn (w v) s)
    (hn : ∀ z, 0 ≤ (∏ v, w v z) / Z)
    (hp : ∀ x, (p x).toReal = (∑ a : H → Bool, ∏ v, w v (Sum.elim x a)) / Z) :
    localizationComplexity k p ≤ (Nat.card H : ℕ∞) := by
  choose s hcard hs using hw
  let F (v) := ScopedTensor.ofDependsOn (hs v)
  have hw' (z) : ScopedTensor.weight F z = ∏ v, w v z := by
    simp only [ScopedTensor.weight, F, ScopedTensor.eval_ofDependsOn]
  have hc (x : I → Bool) : ScopedTensor.contraction F x = ∑ a, ∏ v, w v (Sum.elim x a) := by
    simp only [ScopedTensor.contraction, hw']
    rfl
  obtain ⟨L, _⟩ := ScopedTensor.exists_localLiftOn (p := p) (Z := Z) F hcard
    (fun z => by simpa only [hw'] using hn z) (fun x => by simpa only [hc] using hp x)
  have he : L.joint.map (fun z => z ∘ Sum.inl) = p := L.marginal
  exact he ▸ L.isKLocal.localizationComplexity_map_inl_le

end Cslib.BitString
