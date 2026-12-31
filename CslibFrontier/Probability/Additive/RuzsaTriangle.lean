/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Algebra.Group.Subgroup.Defs
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.RealExpect

/-!
# Entropic Ruzsa Distance and the Entropic Ruzsa Triangle Inequality

Formalizes the finite-group entropic Ruzsa distance `d[X; Y] = H(X - Y) - (H(X) + H(Y)) / 2`
(in bits, `Real.logb 2`) for independent random variables over any finite additive group `G`,
its conditional and shared-condition extensions, and the **entropic Ruzsa triangle inequality**
`d[X; Z] ≤ d[X; Y] + d[Y; Z]` ([Tao2010]; [GowersGreenMannersTao2025];
[CoverThomas2006]).

## Main definitions

* `Cslib.Probability.RuzsaTriangle.ruzsaDist`: entropic Ruzsa distance `d[X; Y]`.
* `Cslib.Probability.RuzsaTriangle.condRuzsaDist`: independent-conditioning Ruzsa distance
  `d[X | U; Y | V]`.
* `Cslib.Probability.RuzsaTriangle.sameCondRuzsaDist`: shared-condition Ruzsa distance
  `𝔼_{a}[d[X|_{U=a}; Y|_{U=a}]]`.

## Main results

* `Cslib.Probability.RuzsaTriangle.ruzsaDist_symm`: symmetry `d[X; Y] = d[Y; X]`.
* `Cslib.Probability.RuzsaTriangle.entropy_le_entropy_sub_left`,
  `Cslib.Probability.RuzsaTriangle.entropy_le_entropy_sub_right`,
  `Cslib.Probability.RuzsaTriangle.ruzsaDist_nonneg`,
  `Cslib.Probability.RuzsaTriangle.abs_entropy_sub_le_two_mul_ruzsaDist`: basic
  nonnegativity and entropy comparison bounds.
* `Cslib.Probability.RuzsaTriangle.ruzsaDist_pure_left`,
  `Cslib.Probability.RuzsaTriangle.ruzsaDist_pure_right`,
  `Cslib.Probability.RuzsaTriangle.ruzsaDist_pure_pure`,
  `Cslib.Probability.RuzsaTriangle.ruzsaDist_uniformOfFintype_right`,
  `Cslib.Probability.RuzsaTriangle.ruzsaDist_uniformOfFinset_subgroup`,
  `Cslib.Probability.RuzsaTriangle.ruzsaDist_bitString_add_eq`: exact evaluations on point
  masses, uniform laws, finite subgroups, and `𝔽₂ⁿ` (`BitString n`).
* `Cslib.Probability.RuzsaTriangle.entropy_sub_add_entropy_le`,
  `Cslib.Probability.RuzsaTriangle.ruzsaDist_triangle`: the **entropic Ruzsa triangle
  inequality** `d[X; Z] ≤ d[X; Y] + d[Y; Z]` over any finite additive group
  `[AddGroup G] [Finite G]` ([Tao2010]; [GowersGreenMannersTao2025]).
* `Cslib.Probability.RuzsaTriangle.condRuzsaDist_eq_sum`,
  `Cslib.Probability.RuzsaTriangle.condRuzsaDist_symm`,
  `Cslib.Probability.RuzsaTriangle.condRuzsaDist_nonneg`,
  `Cslib.Probability.RuzsaTriangle.condRuzsaDist_triangle`,
  `Cslib.Probability.RuzsaTriangle.condRuzsaDist_le_ruzsaDist_add_half_mutualInfo`:
  conditional Ruzsa distance properties and triangle inequality.
* `Cslib.Probability.RuzsaTriangle.sameCondRuzsaDist_symm`,
  `Cslib.Probability.RuzsaTriangle.sameCondRuzsaDist_nonneg`,
  `Cslib.Probability.RuzsaTriangle.sameCondRuzsaDist_triangle`: shared-condition metric
  laws.

## References

* [T. M. Cover and J. A. Thomas, *Elements of Information Theory*][CoverThomas2006]
* [W. T. Gowers, B. Green, F. Manners, and T. Tao, *On a conjecture of
  Marton*][GowersGreenMannersTao2025]
* [T. Tao, *Sumset and inverse sumset theory for Shannon entropy*][Tao2010]
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.Probability.RuzsaTriangle

open Finset Cslib Cslib.BitString
open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

section CoreDefs

/-- Entropic Ruzsa distance between two independent finite group-valued distributions:
`d[X; Y] = H(X - Y) - (H(X) + H(Y)) / 2` in bits. -/
@[expose] noncomputable def ruzsaDist {G : Type*} [Sub G] [Finite G] (p q : PMF G) : ℝ :=
  entropy ((p.bind fun a => q.map (a, ·)).map fun xy => xy.1 - xy.2) - (entropy p + entropy q) / 2

/-- Independent-conditioning entropic Ruzsa distance `d[X | U; Y | V]` between two finite joint
distributions `j₁ : PMF (α × G)` and `j₂ : PMF (β × G)` sampled independently. -/
@[expose] noncomputable def condRuzsaDist {α β G : Type*} [Finite α] [Finite β]
    [Sub G] [Finite G] (j₁ : PMF (α × G)) (j₂ : PMF (β × G)) : ℝ :=
  conditionalEntropy
      ((j₁.bind fun a => j₂.map (a, ·)).map fun ((u, x), (v, y)) => ((u, v), x - y)) -
    (conditionalEntropy j₁ + conditionalEntropy j₂) / 2

/-- Shared-condition entropic Ruzsa distance `𝔼_{a}[d[X|_{U=a}; Y|_{U=a}]]` for two joint laws
`j₁ j₂ : PMF (α × G)` sharing their first marginal. -/
@[expose] noncomputable def sameCondRuzsaDist {α G : Type*} [Fintype α] [Sub G] [Finite G]
    (j₁ j₂ : PMF (α × G)) : ℝ :=
  ∑ a : α, ((j₁.map Prod.fst) a).toReal * ruzsaDist (conditionalSnd j₁ a) (conditionalSnd j₂ a)

end CoreDefs

section BasicRuzsa

variable {G : Type*} [AddGroup G] [Finite G]

private theorem entropy_sub_comm (p q : PMF G) :
    entropy ((p.bind fun a => q.map (a, ·)).map fun xy => xy.1 - xy.2) =
      entropy ((q.bind fun b => p.map (b, ·)).map fun yx => yx.1 - yx.2) := by
  rw [← entropy_map_of_injective _ neg_injective]
  congr 1
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, neg_sub]
  exact PMF.bind_comm p q fun a b => PMF.pure (b - a)

/-- Symmetry of the entropic Ruzsa distance over any finite additive group:
`d[X; Y] = d[Y; X]`. -/
theorem ruzsaDist_symm (p q : PMF G) : ruzsaDist p q = ruzsaDist q p := by
  rw [ruzsaDist, ruzsaDist, entropy_sub_comm, add_comm (entropy p)]

/-- Lower bound `H(X) ≤ H(X - Y)` for independent group-valued random variables. -/
theorem entropy_le_entropy_sub_left (p q : PMF G) :
    entropy p ≤ entropy ((p.bind fun a => q.map (a, ·)).map fun xy => xy.1 - xy.2) := by
  let j := (p.bind fun a => q.map (a, ·)).map fun xy => (xy.2, xy.1 - xy.2)
  have hinj : Function.Injective fun xy : G × G => (xy.2, xy.1 - xy.2) := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    obtain ⟨rfl, hsub⟩ := Prod.mk.inj h
    exact Prod.ext (sub_left_inj.mp hsub) rfl
  have hfst : j.map Prod.fst = q := by
    simp only [j, PMF.map_comp, PMF.map_bind, Function.comp_def, PMF.bind_const]
    exact PMF.map_id q
  have hsubadd := entropy_le_entropy_map_fst_add_entropy_map_snd j
  rw [hfst, entropy_map_of_injective _ hinj, entropy_prod, add_comm (entropy p)] at hsubadd
  simpa only [j, PMF.map_comp, Function.comp_def] using le_of_add_le_add_left hsubadd

/-- Lower bound `H(Y) ≤ H(X - Y)` for independent group-valued random variables. -/
theorem entropy_le_entropy_sub_right (p q : PMF G) :
    entropy q ≤ entropy ((p.bind fun a => q.map (a, ·)).map fun xy => xy.1 - xy.2) :=
  (entropy_sub_comm p q).symm ▸ entropy_le_entropy_sub_left q p

/-- Nonnegativity of the entropic Ruzsa distance: `0 ≤ d[X; Y]`. -/
theorem ruzsaDist_nonneg (p q : PMF G) : 0 ≤ ruzsaDist p q :=
  sub_nonneg.mpr <| (div_le_iff₀ zero_lt_two).mpr <| by
    rw [mul_two]
    exact add_le_add (entropy_le_entropy_sub_left p q) (entropy_le_entropy_sub_right p q)

/-- Entropy difference bound: `|H(X) - H(Y)| ≤ 2 * d[X; Y]`. -/
theorem abs_entropy_sub_le_two_mul_ruzsaDist (p q : PMF G) :
    |entropy p - entropy q| ≤ 2 * ruzsaDist p q := by
  have hL := sub_nonneg.mpr (entropy_le_entropy_sub_left p q)
  have hR := sub_nonneg.mpr (entropy_le_entropy_sub_right p q)
  rw [← sub_sub_sub_cancel_left (entropy q) (entropy p)
    (entropy ((p.bind fun a => q.map (a, ·)).map fun xy => xy.1 - xy.2)),
    abs_sub_comm]
  refine (abs_sub _ _).trans_eq ?_
  rw [abs_of_nonneg hL, abs_of_nonneg hR, ruzsaDist, mul_sub, mul_div_cancel₀ _ two_ne_zero,
    two_mul, sub_add_sub_comm]

/-- Point-mass Ruzsa distance on the left: `d[g; Y] = H(Y) / 2`. -/
@[simp] theorem ruzsaDist_pure_left (g : G) (q : PMF G) :
    ruzsaDist (PMF.pure g) q = entropy q / 2 := by
  simp only [ruzsaDist, PMF.pure_bind, PMF.map_comp, Function.comp_def]
  rw [entropy_map_of_injective q (fun _ _ h => sub_right_inj.mp h), entropy_pure, zero_add,
    sub_half]

/-- Point-mass Ruzsa distance on the right: `d[X; g] = H(X) / 2`. -/
@[simp] theorem ruzsaDist_pure_right (p : PMF G) (g : G) :
    ruzsaDist p (PMF.pure g) = entropy p / 2 := by
  rw [ruzsaDist_symm, ruzsaDist_pure_left]

/-- Ruzsa distance between two point masses is zero. -/
theorem ruzsaDist_pure_pure (a b : G) :
    ruzsaDist (PMF.pure a) (PMF.pure b) = 0 := by
  simp only [ruzsaDist_pure_left, entropy_pure, zero_div]

/-- In a Boolean-ring vector space (`BitString n`), subtraction equals coordinatewise XOR `+`. -/
theorem ruzsaDist_bitString_add_eq {n : ℕ} (p q : PMF (BitString n)) :
    ruzsaDist p q =
      entropy ((p.bind fun a => q.map (a, ·)).map fun xy => xy.1 + xy.2) -
        (entropy p + entropy q) / 2 := by
  have hsub : (fun xy : BitString n × BitString n => xy.1 - xy.2) = fun xy => xy.1 + xy.2 :=
    funext fun ⟨x, y⟩ => funext fun i => by cases x i <;> cases y i <;> rfl
  rw [ruzsaDist, hsub]

/-- Ruzsa distance to the full uniform distribution on a nonempty finite additive group equals
`(log₂ |G| - H(X)) / 2`. -/
theorem ruzsaDist_uniformOfFintype_right [Fintype G] [Nonempty G] (p : PMF G) :
    ruzsaDist p (PMF.uniformOfFintype G) = (Real.logb 2 (Fintype.card G) - entropy p) / 2 := by
  have hconv : (p.bind fun a => (PMF.uniformOfFintype G).map (a, ·)).map (fun xy => xy.1 - xy.2) =
      PMF.uniformOfFintype G := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    have hshift (a : G) : (PMF.uniformOfFintype G).map (a - ·) = PMF.uniformOfFintype G := by
      ext z
      rw [show (fun x => a - x) = (Equiv.subLeft a) from rfl, map_equiv_apply,
        PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply]
    simp only [hshift, PMF.bind_const]
  rw [ruzsaDist, hconv, entropy_uniform, add_comm (entropy p), add_div, sub_add_eq_sub_sub,
    sub_half, ← sub_div]

/-- Uniform distribution on any finite subgroup has self-Ruzsa distance `0`. -/
theorem ruzsaDist_uniformOfFinset_subgroup (H : AddSubgroup G)
    (s : Finset G) (hs : (s : Set G) = (H : Set G)) (hne : s.Nonempty) :
    ruzsaDist (PMF.uniformOfFinset s hne) (PMF.uniformOfFinset s hne) = 0 := by
  classical
  have hmem (g : G) : g ∈ s ↔ g ∈ H := by rw [← Finset.mem_coe, hs, SetLike.mem_coe]
  let u := PMF.uniformOfFinset s hne
  have hconv : (u.bind fun a => u.map (a, ·)).map (fun xy => xy.1 - xy.2) = u := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    ext z
    rw [PMF.bind_apply]
    have hterm (a : G) : u a * (u.map (a - ·)) z = u a * u z := by
      by_cases ha : a ∈ s
      · congr 1
        rw [show (fun x => a - x) = (Equiv.subLeft a) from rfl, map_equiv_apply]
        have haH : a ∈ H := (hmem a).mp ha
        have hiff : (Equiv.subLeft a).symm z ∈ s ↔ z ∈ s := by
          rw [hmem, hmem]
          exact ⟨fun h => (Equiv.subLeft a).apply_symm_apply z ▸ H.sub_mem haH h,
            fun hz => H.add_mem (H.neg_mem hz) haH⟩
        simp only [u, PMF.uniformOfFinset_apply, hiff]
      · simp only [u, PMF.uniformOfFinset_apply, ha, ↓reduceIte, zero_mul]
    rw [tsum_congr hterm, ENNReal.tsum_mul_right, u.tsum_coe, one_mul]
  rw [ruzsaDist, hconv, add_div, add_halves, sub_self]

end BasicRuzsa

section TriangleInequality

variable {G : Type*} [AddGroup G] [Finite G]

/-- Submodularity entropy inequality for independent random variables `X ~ p, Y ~ q, Z ~ r`
over any finite additive group: `H(X - Z) + H(Y) ≤ H(X - Y) + H(Y - Z)`. -/
theorem entropy_sub_add_entropy_le (p q r : PMF G) :
    entropy ((p.bind fun a => r.map (a, ·)).map fun xz => xz.1 - xz.2) + entropy q ≤
      entropy ((p.bind fun a => q.map (a, ·)).map fun xy => xy.1 - xy.2) +
        entropy ((q.bind fun a => r.map (a, ·)).map fun yz => yz.1 - yz.2) := by
  let ν : PMF (G × G × G) := p.bind fun a => (q.bind fun b => r.map (b, ·)).map (a, ·)
  have hmap_pr : ν.map (fun t => (t.1, t.2.2)) = p.bind fun a => r.map (a, ·) := by
    simp only [ν, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
  have hmap_pq : ν.map (fun t => (t.1, t.2.1)) = p.bind fun a => q.map (a, ·) :=
    (PMF.map_bind _ _ _).trans <| congrArg (PMF.bind p) <| funext fun a =>
      (PMF.map_comp _ _ _).trans <|
        (PMF.map_comp Prod.fst _ (a, ·)).symm.trans (congrArg _ (map_fst_bind_pair _ _))
  have hmap_qr : ν.map (fun t => (t.2.1, t.2.2)) = q.bind fun b => r.map (b, ·) := by
    simp only [ν, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
  have heinj : Function.Injective fun t : G × G × G => ((t.1, t.2.2), t.1 - t.2.1) := by
    rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
    obtain ⟨hxz, hsub⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxz
    exact Prod.ext rfl (Prod.ext (sub_right_inj.mp hsub) rfl)
  have hpair_inj : Function.Injective fun uv : G × G => (uv.1 + uv.2, uv.1) := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
    obtain ⟨hadd, rfl⟩ := Prod.mk.inj h
    exact Prod.ext rfl (add_left_cancel hadd)
  have h3 : entropy (ν.map fun t => (t.1 - t.2.2, t.1 - t.2.1)) ≤
      entropy ((p.bind fun a => q.map (a, ·)).map fun xy => xy.1 - xy.2) +
        entropy ((q.bind fun a => r.map (a, ·)).map fun yz => yz.1 - yz.2) := by
    have hmap_eq : (ν.map fun t => (t.1 - t.2.2, t.1 - t.2.1)) =
        (ν.map fun t => (t.1 - t.2.1, t.2.1 - t.2.2)).map fun uv => (uv.1 + uv.2, uv.1) := by
      rw [PMF.map_comp]
      exact congrArg (PMF.map · ν)
        (funext fun ⟨x, y, z⟩ => Prod.ext (sub_add_sub_cancel x y z).symm rfl)
    rw [hmap_eq, entropy_map_of_injective _ hpair_inj]
    simpa only [← hmap_pq, ← hmap_qr, PMF.map_comp, Function.comp_def] using
      entropy_le_entropy_map_fst_add_entropy_map_snd
        (ν.map fun t => (t.1 - t.2.1, t.2.1 - t.2.2))
  have hcond := conditionalEntropy_map_fst_ge
    (ν.map fun t => ((t.1, t.2.2), t.1 - t.2.1)) (fun xz : G × G => xz.1 - xz.2)
  simp only [conditionalEntropy, PMF.map_comp, Function.comp_def] at hcond
  rw [entropy_map_of_injective ν heinj, hmap_pr, entropy_prod, entropy_prod, entropy_prod,
    add_left_comm (entropy p), add_sub_cancel_right] at hcond
  rw [← hmap_pr, PMF.map_comp]
  exact le_sub_iff_add_le'.mp (hcond.trans (sub_le_sub_right h3 _))

/-- **Entropic Ruzsa triangle inequality:** for any independent distributions `p, q, r : PMF G`
over a finite additive group, `d[X; Z] ≤ d[X; Y] + d[Y; Z]`. -/
theorem ruzsaDist_triangle (p q r : PMF G) :
    ruzsaDist p r ≤ ruzsaDist p q + ruzsaDist q r := by
  have halg (a b x y z : ℝ) :
      (a - (x + y) / 2) + (b - (y + z) / 2) = a + b - y - (x + z) / 2 := by
    rw [sub_add_sub_comm, ← add_div, add_comm y z, add_add_add_comm, add_div, add_div y,
      add_halves, sub_add_eq_sub_sub, sub_right_comm]
  exact (sub_le_sub_right (le_sub_iff_add_le.mpr (entropy_sub_add_entropy_le p q r))
    ((entropy p + entropy r) / 2)).trans_eq (halg _ _ _ _ _).symm

end TriangleInequality

section ConditionalRuzsa

variable {α β γ G : Type*}

/-- Conditional Ruzsa distance equals the expectation over `(u, v)` of the pairwise Ruzsa
distances of the conditional fibers `(X | U = u)` and `(Y | V = v)`. -/
theorem condRuzsaDist_eq_sum [Fintype α] [Fintype β] [Sub G] [Finite G]
    (j₁ : PMF (α × G)) (j₂ : PMF (β × G)) :
    condRuzsaDist j₁ j₂ =
      ∑ u : α, ((j₁.map Prod.fst) u).toReal *
        ∑ v : β, ((j₂.map Prod.fst) v).toReal *
          ruzsaDist (conditionalSnd j₁ u) (conditionalSnd j₂ v) := by
  have hbind :
      ((j₁.bind fun a => j₂.map (a, ·)).map fun ((u, x), (v, y)) => ((u, v), x - y)) =
        ((j₁.map Prod.fst).bind fun a => (j₂.map Prod.fst).map (a, ·)).bind fun uv =>
          (((conditionalSnd j₁ uv.1).bind fun a => (conditionalSnd j₂ uv.2).map (a, ·)).map
            fun xy => xy.1 - xy.2).map (uv, ·) := by
    classical
    let := Fintype.ofFinite G
    ext ⟨uv, z⟩
    rw [bind_map_prodMk_apply, bind_map_prodMk_apply, PMF.map_apply,
      PMF.map_apply (f := fun xy : G × G => xy.1 - xy.2),
      ← (Equiv.prodProdProdComm α β G G).tsum_eq,
      ← ENNReal.tsum_mul_left, tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single uv
      (fun _ _ h => by
        simp only [Equiv.prodProdProdComm_apply, Prod.mk.injEq, h.symm, false_and,
          ↓reduceIte, Finset.sum_const_zero])
      (absurd (Finset.mem_univ uv))]
    refine Finset.sum_congr rfl fun xy _ => ?_
    simp only [Equiv.prodProdProdComm_apply, Prod.mk.injEq, true_and,
      bind_map_prodMk_apply, mul_ite, mul_zero]
    rw [mul_mul_mul_comm, marginal_mul_conditionalSnd, marginal_mul_conditionalSnd]
  rw [condRuzsaDist, hbind, conditionalEntropy_bind_pair, Fintype.sum_prod_type,
    conditionalEntropy_eq_sum j₁, conditionalEntropy_eq_sum j₂]
  simp only [bind_map_prodMk_apply, ENNReal.toReal_mul, mul_assoc, ← Finset.mul_sum]
  conv_rhs =>
    enter [2, u]
    rw [Finset.sum_congr rfl fun v _ => by rw [ruzsaDist, mul_sub], Finset.sum_sub_distrib,
      mul_sub]
  rw [Finset.sum_sub_distrib]
  congr 1
  simp only [add_div, mul_add, Finset.sum_add_distrib, sum_toReal_mul_const, Finset.sum_div,
    mul_div_assoc]

/-- Symmetry of conditional Ruzsa distance: `d[X | U; Y | V] = d[Y | V; X | U]`. -/
theorem condRuzsaDist_symm [Finite α] [Finite β] [AddGroup G] [Finite G]
    (j₁ : PMF (α × G)) (j₂ : PMF (β × G)) :
    condRuzsaDist j₁ j₂ = condRuzsaDist j₂ j₁ := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [condRuzsaDist_eq_sum, condRuzsaDist_eq_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [mul_left_comm, ruzsaDist_symm]

/-- Nonnegativity of conditional Ruzsa distance. -/
theorem condRuzsaDist_nonneg [Finite α] [Finite β] [AddGroup G] [Finite G]
    (j₁ : PMF (α × G)) (j₂ : PMF (β × G)) :
    0 ≤ condRuzsaDist j₁ j₂ := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [condRuzsaDist_eq_sum]
  exact sum_toReal_mul_nonneg _ fun u _ => sum_toReal_mul_nonneg _ fun v _ => ruzsaDist_nonneg _ _

/-- **Conditional entropic Ruzsa triangle inequality:**
`d[X | U; Z | W] ≤ d[X | U; Y | V] + d[Y | V; Z | W]`. -/
theorem condRuzsaDist_triangle [Finite α] [Finite β] [Finite γ] [AddGroup G] [Finite G]
    (j₁ : PMF (α × G)) (j₂ : PMF (β × G)) (j₃ : PMF (γ × G)) :
    condRuzsaDist j₁ j₃ ≤ condRuzsaDist j₁ j₂ + condRuzsaDist j₂ j₃ := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  let := Fintype.ofFinite γ
  rw [condRuzsaDist_eq_sum, condRuzsaDist_eq_sum, condRuzsaDist_eq_sum]
  refine (Finset.sum_congr rfl fun _ _ =>
    congrArg _ (sum_toReal_mul_const (j₂.map Prod.fst) _).symm).trans_le ?_
  refine (Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
        (ruzsaDist_triangle _ (conditionalSnd j₂ v) _) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg).trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib, sum_toReal_mul_const]

/-- Conditioning can increase Ruzsa distance by at most half the mutual information revealed
about the two variables: `d[X | U; Y | V] ≤ d[X; Y] + (I(U; X) + I(V; Y)) / 2`. -/
theorem condRuzsaDist_le_ruzsaDist_add_half_mutualInfo [Finite α] [Finite β] [Sub G] [Finite G]
    (j₁ : PMF (α × G)) (j₂ : PMF (β × G)) :
    condRuzsaDist j₁ j₂ ≤
      ruzsaDist (j₁.map Prod.snd) (j₂.map Prod.snd) +
        (mutualInfo j₁ + mutualInfo j₂) / 2 := by
  have hcond_le := conditionalEntropy_le_entropy_map_snd
    ((j₁.bind fun a => j₂.map (a, ·)).map fun ((u, x), (v, y)) => ((u, v), x - y))
  have hmap : ((j₁.bind fun a => j₂.map (a, ·)).map
        fun ((u, x), (v, y)) => ((u, v), x - y)).map Prod.snd =
      ((j₁.map Prod.snd).bind fun a => (j₂.map Prod.snd).map (a, ·)).map
        fun xy => xy.1 - xy.2 := by
    simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  rw [hmap] at hcond_le
  rw [condRuzsaDist, ruzsaDist, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy j₁,
    mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy j₂, sub_add_sub_comm, sub_div,
    sub_add_sub_cancel]
  exact sub_le_sub_right hcond_le _

/-- Symmetry of shared-condition Ruzsa distance when both joint laws share the first marginal. -/
theorem sameCondRuzsaDist_symm [Fintype α] [AddGroup G] [Finite G]
    {j₁ j₂ : PMF (α × G)} (hmarg : j₁.map Prod.fst = j₂.map Prod.fst) :
    sameCondRuzsaDist j₁ j₂ = sameCondRuzsaDist j₂ j₁ := by
  rw [sameCondRuzsaDist, sameCondRuzsaDist, hmarg]
  exact Finset.sum_congr rfl fun a _ => by rw [ruzsaDist_symm]

/-- Nonnegativity of shared-condition Ruzsa distance. -/
theorem sameCondRuzsaDist_nonneg [Fintype α] [AddGroup G] [Finite G]
    (j₁ j₂ : PMF (α × G)) : 0 ≤ sameCondRuzsaDist j₁ j₂ :=
  sum_toReal_mul_nonneg _ fun _ _ => ruzsaDist_nonneg _ _

/-- **Shared-condition entropic Ruzsa triangle inequality:** for any three joint laws sharing their
conditioning marginal `j₁.map Prod.fst = j₂.map Prod.fst`,
`sameCondRuzsaDist j₁ j₃ ≤ sameCondRuzsaDist j₁ j₂ + sameCondRuzsaDist j₂ j₃`. -/
theorem sameCondRuzsaDist_triangle [Fintype α] [AddGroup G] [Finite G]
    {j₁ j₂ j₃ : PMF (α × G)} (hmarg : j₁.map Prod.fst = j₂.map Prod.fst) :
    sameCondRuzsaDist j₁ j₃ ≤ sameCondRuzsaDist j₁ j₂ + sameCondRuzsaDist j₂ j₃ := by
  simp only [sameCondRuzsaDist]
  rw [← hmarg, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (ruzsaDist_triangle _ _ _) ENNReal.toReal_nonneg

end ConditionalRuzsa

end Cslib.Probability.RuzsaTriangle
