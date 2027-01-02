/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RepresentationTheory.SchurMackeyBrauer.SchurFirst

import CslibFrontier.Foundations.RepresentationTheory.SchurMackeyBrauer.FrobeniusDivisibility
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Burnside–Brauer Theorem via Cyclotomic Galois Conjugates and Ramanujan Sums

Proves the Burnside–Brauer theorem (`burnside_brauer_faithful_tensor_power`) over every
algebraically closed field `K` of characteristic `0`, strictly without `Real` or `Complex`:
for any faithful finite-dimensional representation `ρ` whose character takes at most `r` distinct
values, `ρ.character g = ρ.character 1 ↔ g = 1` and every irreducible representation `σ` embeds
into `tensorPowRep ρ k` for some `k < r`.

## Main results

* `Cslib.RepresentationTheory.CharactersAndMackey.burnside_brauer_faithful_tensor_power`:
  character-kernel faithfulness (`χ_ρ(g) = χ_ρ(1) ↔ g = 1`) and irreducible embedding into a
  bounded tensor power `tensorPowRep ρ k` (`k < r`).

## Implementation notes

* The usual analytic triangle-inequality proof of `|∑ λ_a| = d → ∀ a, λ_a = 1` over `ℂ` is
  replaced by a purely algebraic characteristic-zero argument:
  1. Dedekind's mod-`p` irreducibility step (`dedekind_minpoly_pow_coprime`) shows that raising an
     `m`-th root of unity `ζ` to any coprime power `u` preserves `minpoly ℤ ζ`, so
     `∑ λ_a = d` implies `∑ λ_a ^ u = d` for all `u ∈ (ZMod m)ˣ`.
  2. Summing over `u ∈ (ZMod m)ˣ` yields multiples of Ramanujan sums (`ramanujan_sum_mem_pm_one`),
     which lie in `{-1, 0, 1}` (computed via prime-power evaluation and CRT multiplicativity) and
     are strictly less than `φ(t)` whenever `t ≥ 2`, forcing every eigenvalue `λ_a = 1`.
* Part 2 applies the annihilating polynomial `∏_{c ≠ χ(1)} (X - C c)` of degree `< r` together
  with `tensorPowRep_zero_succ_and_character` and `finrank_intertwiningMap_eq_charInner`.

## References

* W. Burnside, *Theory of Groups of Finite Order*, 2nd ed., Cambridge Univ. Press (1911)
* R. Brauer, *A note on theorems of Burnside and Blichfeldt*, Proc. Amer. Math. Soc. 15 (1964)
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RepresentationTheory.CharactersAndMackey

open scoped BigOperators Polynomial

universe u v

/-! ### Primitive roots of unity and Dedekind's mod-`p` Galois-conjugate lemma -/

/-- Every algebraically closed field of characteristic `0` contains a primitive `m`-th root of
unity generating all solutions of `x ^ m = 1`. -/
private theorem exists_primitive_root_of_unity {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ ζ : K, orderOf ζ = m ∧ ∀ x : K, x ^ m = 1 → ∃ e : ℕ, x = ζ ^ e := by
  let instDecK : DecidableEq K := Classical.decEq K
  let R_m : Finset K := rootsOfUnityFinset K m
  have hRm_card : R_m.card = m := card_rootsOfUnityFinset (K := K) hm
  have hmem_Rm : ∀ μ : K, μ ∈ R_m ↔ μ ^ m = 1 := mem_rootsOfUnityFinset (K := K) hm
  let U : Subgroup Kˣ :=
    { carrier := {u : Kˣ | u ^ m = 1}
      one_mem' := one_pow m
      mul_mem' := fun {a b} ha hb => by
        change (a * b) ^ m = 1
        rw [mul_pow, ha, hb, one_mul]
      inv_mem' := fun {a} ha => by
        change (a⁻¹) ^ m = 1
        rw [inv_pow, ha, inv_one] }
  let eU : U ≃ R_m :=
    { toFun := fun u => ⟨(u.val : K), (hmem_Rm _).mpr (by
        have h := congrArg (fun z : Kˣ => (z : K)) u.property
        simpa using h)⟩
      invFun := fun r =>
        let hr_ne : r.val ≠ 0 := fun h0 => by
          have hr1 : r.val ^ m = 1 := (hmem_Rm r.val).mp r.property
          rw [h0, zero_pow (by omega : m ≠ 0)] at hr1
          exact zero_ne_one hr1
        ⟨Units.mk0 r.val hr_ne, Units.ext (by
          change r.val ^ m = 1
          exact (hmem_Rm r.val).mp r.property)⟩
      left_inv := fun u => Subtype.ext (Units.ext rfl)
      right_inv := fun r => Subtype.ext rfl }
  let instFinU : Fintype U := Fintype.ofEquiv R_m eU.symm
  have hU_card : Fintype.card U = m := by
    rw [Fintype.card_congr eU, Fintype.card_coe, hRm_card]
  have hU_finite : Finite U := Fintype.finite instFinU
  have hU_cyc : IsCyclic U := isCyclic_subgroup_units U
  obtain ⟨u₀, hu₀⟩ := hU_cyc.exists_generator
  let ζ : K := (u₀.val : K)
  have hord_u0 : orderOf u₀ = m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu₀, Nat.card_eq_fintype_card, hU_card]
  have hord_ζ : orderOf ζ = m := by
    have hpow_iff : ∀ n : ℕ, ζ ^ n = 1 ↔ u₀ ^ n = 1 := by
      intro n
      constructor
      · intro hn
        apply Subtype.ext
        apply Units.ext
        simpa [ζ] using hn
      · intro hn
        have h := congrArg (fun z : U => (z.val : K)) hn
        simpa [ζ] using h
    rw [← hord_u0]
    exact orderOf_eq_orderOf_iff.mpr hpow_iff
  refine ⟨ζ, hord_ζ, fun x hx => ?_⟩
  have hx_ne : x ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by omega : m ≠ 0)] at hx
    exact zero_ne_one hx
  let ux : U := ⟨Units.mk0 x hx_ne, Units.ext (by simpa using hx)⟩
  obtain ⟨k, hk⟩ := hu₀ ux
  let e : ℕ := (k % (m : ℤ)).toNat
  have he_eq : (e : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
  have hpow_eq : u₀ ^ e = ux := by
    rw [← zpow_natCast, he_eq, ← hk]
    change u₀ ^ (k % (m : ℤ)) = u₀ ^ k
    have hdiv : (m : ℤ) * (k / (m : ℤ)) + k % (m : ℤ) = k := Int.mul_ediv_add_emod k m
    conv_rhs => rw [← hdiv]
    rw [zpow_add, zpow_mul, zpow_natCast, ← hord_u0, pow_orderOf_eq_one, one_zpow, one_mul]
  refine ⟨e, ?_⟩
  have h := congrArg (fun z : U => (z.val : K)) hpow_eq
  simpa [ζ, ux] using h.symm

/-- Dedekind's mod-`p` argument: if `X ^ m - 1 = f * g` in `ℤ[X]` with `p ∤ m`, then `f` cannot
divide `g(X ^ p)` because reducing mod `p` produces a repeated root of `X ^ m - 1`. -/
private theorem dedekind_mod_p_contradiction {m p : ℕ} [hp : Fact p.Prime]
    (hm : 1 ≤ m) (hndvd : ¬ p ∣ m) (f g : Polynomial ℤ)
    (hf_mon : f.Monic) (hf_deg : 0 < f.natDegree)
    (hfg : Polynomial.X ^ m - 1 = f * g) (hdvd : f ∣ g.comp (Polynomial.X ^ p)) : False := by
  let φ : Polynomial ℤ →+* Polynomial (ZMod p) := Polynomial.mapRingHom (Int.castRingHom (ZMod p))
  let fb : Polynomial (ZMod p) := φ f
  let gb : Polynomial (ZMod p) := φ g
  have hfb_mon : fb.Monic := hf_mon.map (Int.castRingHom (ZMod p))
  have hfb_deg : fb.natDegree = f.natDegree := hf_mon.natDegree_map (Int.castRingHom (ZMod p))
  have hfb_ne0 : fb ≠ 0 := hfb_mon.ne_zero
  have hfb_not_unit : ¬ IsUnit fb := by
    intro hu
    have hdeg0 : fb.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hinstCharPoly : CharP (Polynomial (ZMod p)) p :=
    ⟨fun n => by rw [← map_natCast Polynomial.C, Polynomial.C_eq_zero, ZMod.natCast_eq_zero_iff]⟩
  have hfermat : ∀ a : ZMod p, a ^ p = a := by
    intro a
    rw [← ZMod.natCast_zmod_val a]
    induction a.val with
    | zero => simp [hp.out.ne_zero]
    | succ n ih => rw [Nat.cast_succ, add_pow_char, ih, one_pow]
  have hfresh : ∀ q : Polynomial (ZMod p), q.comp (Polynomial.X ^ p) = q ^ p := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      have hadd : (q₁ + q₂) ^ p = q₁ ^ p + q₂ ^ p :=
        @add_pow_char (Polynomial (ZMod p)) _ p q₁ q₂ hp hinstCharPoly
      rw [Polynomial.add_comp, ih₁, ih₂, hadd]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, hfermat a, ← pow_mul,
        ← pow_mul, mul_comm n p]
  have hfg_bar : (Polynomial.X : Polynomial (ZMod p)) ^ m - 1 = fb * gb := by
    have h := congrArg φ hfg
    simpa [φ, fb, gb] using h
  have hcomp_map : φ (g.comp (Polynomial.X ^ p)) = gb.comp (Polynomial.X ^ p) := by
    dsimp only [φ, gb]
    rw [Polynomial.coe_mapRingHom, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
  have hfb_dvd_gbp : fb ∣ gb ^ p := by
    rw [← hfresh gb, ← hcomp_map]
    exact map_dvd φ hdvd
  -- Extract an irreducible factor `q` of `fb`; then `q ^ 2 ∣ X ^ m - 1` contradicts `p ∤ m`.
  obtain ⟨q, hq_irr, hq_dvd_fb⟩ := WfDvdMonoid.exists_irreducible_factor hfb_not_unit hfb_ne0
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hq_dvd_gb : q ∣ gb := hq_prime.dvd_of_dvd_pow (dvd_trans hq_dvd_fb hfb_dvd_gbp)
  have hq2_dvd : q * q ∣ (Polynomial.X : Polynomial (ZMod p)) ^ m - 1 := by
    rw [hfg_bar]
    exact mul_dvd_mul hq_dvd_fb hq_dvd_gb
  obtain ⟨r, hr⟩ := hq2_dvd
  have hq_dvd_deriv : q ∣ Polynomial.C (m : ZMod p) *
      (Polynomial.X : Polynomial (ZMod p)) ^ (m - 1) := by
    have hd := congrArg Polynomial.derivative hr
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
      sub_zero, Polynomial.derivative_mul, Polynomial.derivative_mul] at hd
    refine ⟨Polynomial.derivative q * r + Polynomial.derivative q * r +
      q * Polynomial.derivative r, ?_⟩
    rw [hd]
    ring
  have hm_ne0 : (m : ZMod p) ≠ 0 := fun h => hndvd ((ZMod.natCast_eq_zero_iff m p).mp h)
  have hq_dvd_Xpow : q ∣ (Polynomial.X : Polynomial (ZMod p)) ^ (m - 1) := by
    obtain ⟨s, hs⟩ := hq_dvd_deriv
    refine ⟨Polynomial.C (m : ZMod p)⁻¹ * s, ?_⟩
    calc (Polynomial.X : Polynomial (ZMod p)) ^ (m - 1)
        = Polynomial.C ((m : ZMod p)⁻¹ * (m : ZMod p)) * Polynomial.X ^ (m - 1) := by
          rw [inv_mul_cancel₀ hm_ne0, map_one, one_mul]
      _ = Polynomial.C (m : ZMod p)⁻¹ * (Polynomial.C (m : ZMod p) * Polynomial.X ^ (m - 1)) := by
          rw [map_mul, mul_assoc]
      _ = q * (Polynomial.C (m : ZMod p)⁻¹ * s) := by
          rw [hs]
          ring
  have hq_dvd_X : q ∣ (Polynomial.X : Polynomial (ZMod p)) := hq_prime.dvd_of_dvd_pow hq_dvd_Xpow
  have hq_dvd_Xm : q ∣ (Polynomial.X : Polynomial (ZMod p)) ^ m := by
    rw [← Nat.sub_add_cancel hm, pow_succ]
    exact dvd_mul_of_dvd_right hq_dvd_X _
  have hq_dvd_Xsub : q ∣ (Polynomial.X : Polynomial (ZMod p)) ^ m - 1 :=
    dvd_trans (dvd_mul_right q q) ⟨r, hr⟩
  have hq_dvd_1 : q ∣ 1 := by
    have h := dvd_sub hq_dvd_Xm hq_dvd_Xsub
    rwa [sub_sub_cancel] at h
  exact hq_irr.not_isUnit (isUnit_of_dvd_one hq_dvd_1)

private theorem dedekind_minpoly_pow_prime {K : Type u} [Field K] [CharZero K]
    {m : ℕ} (hm : 1 ≤ m) {x : K} (hx : x ^ m = 1) {p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ m) :
    Polynomial.aeval (x ^ p) (minpoly ℤ x) = 0 := by
  have hx_int : IsIntegral ℤ x :=
    ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), by
      simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, hx]⟩
  let f : Polynomial ℤ := minpoly ℤ x
  have hf_mon : f.Monic := minpoly.monic hx_int
  have hf_deg : 0 < f.natDegree := minpoly.natDegree_pos hx_int
  have hXm_eval : Polynomial.aeval x (Polynomial.X ^ m - 1 : Polynomial ℤ) = 0 := by simp [hx]
  have hf_dvd : f ∣ (Polynomial.X ^ m - 1 : Polynomial ℤ) :=
    minpoly.isIntegrallyClosed_dvd hx_int hXm_eval
  obtain ⟨g, hfg⟩ := hf_dvd
  by_contra hne
  have hxp_root : Polynomial.aeval (x ^ p) (f * g) = 0 := by
    rw [← hfg]
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
    rw [← pow_mul, mul_comm p m, pow_mul, hx, one_pow, sub_self]
  rw [map_mul] at hxp_root
  have hgp0 : Polynomial.aeval (x ^ p) g = 0 := (mul_eq_zero.mp hxp_root).resolve_left hne
  have hcomp0 : Polynomial.aeval x (g.comp (Polynomial.X ^ p)) = 0 := by
    rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, hgp0]
  have hdvd : f ∣ g.comp (Polynomial.X ^ p) := minpoly.isIntegrallyClosed_dvd hx_int hcomp0
  exact @dedekind_mod_p_contradiction m p ⟨hp⟩ hm hndvd f g hf_mon hf_deg hfg hdvd

private theorem dedekind_minpoly_pow_coprime {K : Type u} [Field K] [CharZero K]
    {m : ℕ} (hm : 1 ≤ m) :
    ∀ (u : ℕ), 1 ≤ u → Nat.Coprime u m → ∀ {x : K}, x ^ m = 1 →
      minpoly ℤ (x ^ u) ∣ minpoly ℤ x := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu hcop x hx
    by_cases hu1 : u = 1
    · subst hu1
      rw [pow_one]
    · let p := u.minFac
      have hp : p.Prime := Nat.minFac_prime hu1
      obtain ⟨u', hu_eq⟩ := Nat.minFac_dvd u
      have hu'_pos : 1 ≤ u' := by
        by_contra h0
        have hu'0 : u' = 0 := by omega
        subst hu'0
        omega
      have hu'_lt : u' < u := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hcop_p : ¬ p ∣ m := fun hpm => by
        have hd : p ∣ Nat.gcd u m := Nat.dvd_gcd ⟨u', hu_eq⟩ hpm
        rw [hcop.gcd_eq_one] at hd
        exact hp.not_dvd_one hd
      have hcop_u' : Nat.Coprime u' m := by
        rw [hu_eq] at hcop
        exact (Nat.coprime_mul_iff_left.mp hcop).right
      have hxu'_m : (x ^ u') ^ m = 1 := by
        rw [← pow_mul, mul_comm u' m, pow_mul, hx, one_pow]
      have hxu_int : IsIntegral ℤ (x ^ u) :=
        ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), by
          simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one]
          rw [← pow_mul, mul_comm u m, pow_mul, hx, one_pow, sub_self]⟩
      have hstep : Polynomial.aeval ((x ^ u') ^ p) (minpoly ℤ (x ^ u')) = 0 :=
        dedekind_minpoly_pow_prime hm hxu'_m hp hcop_p
      rw [← pow_mul, mul_comm u' p, ← hu_eq] at hstep
      have hdvd1 : minpoly ℤ (x ^ u) ∣ minpoly ℤ (x ^ u') :=
        minpoly.isIntegrallyClosed_dvd hxu_int hstep
      exact dvd_trans hdvd1 (ih u' hu'_lt hu'_pos hcop_u' hx)

/-! ### Ramanujan sums and root-of-unity sum characterization -/

/-- Prime-power Ramanujan sum: for a primitive `p ^ k`-th root of unity (`k ≥ 1`), the sum over
`(ZMod (p ^ k))ˣ` is `-1` when `k = 1` and `0` when `k ≥ 2`. -/
private theorem ramanujan_sum_prime_pow {K : Type u} [Field K] {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    [NeZero (p ^ k)] {lam : K} (hord : orderOf lam = p ^ k) :
    ∃ z : ℤ, (∑ u : (ZMod (p ^ k))ˣ, lam ^ ZMod.val u.val) = (z : K) ∧
      (z = 0 ∨ z = -1) := by
  let t := p ^ k
  have ht_pos : 1 ≤ t := Nat.one_le_pow k p hp.pos
  have hp_dvd : p ∣ t := dvd_pow_self p (by omega)
  have hlam_t : lam ^ t = 1 := by
    dsimp only [t]
    rw [← hord]
    exact pow_orderOf_eq_one lam
  have hlam_ne1 : lam ≠ 1 := fun h1 => by
    rw [h1, orderOf_one] at hord
    have hp2 : 2 ≤ p := hp.two_le
    have hge2 : 2 ≤ p ^ k := le_trans hp2 (Nat.le_self_pow (by omega : k ≠ 0) p)
    omega
  have hgeom_t : (∑ a ∈ Finset.range t, lam ^ a) = 0 := by
    have h := geom_sum_mul lam t
    rw [hlam_t, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hlam_ne1)
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range t)
    (fun a => p ∣ a) (fun a => lam ^ a)).symm
  rw [hgeom_t] at hsplit
  have hunits_sum : (∑ u : (ZMod t)ˣ, lam ^ ZMod.val u.val) =
      ∑ a ∈ (Finset.range t).filter (fun a => ¬ p ∣ a), lam ^ a := by
    refine Finset.sum_bij (fun u _ => ZMod.val u.val) ?_ ?_ ?_ ?_
    · intro u _
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨ZMod.val_lt u.val, fun hpa => ?_⟩
      have hcu : Nat.Coprime (ZMod.val u.val) t := ZMod.val_coe_unit_coprime u
      have hd : p ∣ Nat.gcd (ZMod.val u.val) t := Nat.dvd_gcd hpa hp_dvd
      rw [hcu.gcd_eq_one] at hd
      exact hp.not_dvd_one hd
    · intro u₁ _ u₂ _ heq
      apply Units.ext
      exact (ZMod.val_injective t) heq
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      have hacop : Nat.Coprime a t :=
        (hp.coprime_iff_not_dvd.mpr ha.right).symm.pow_right k
      let ua : (ZMod t)ˣ := ZMod.unitOfCoprime a hacop
      refine ⟨ua, Finset.mem_univ ua, ?_⟩
      change ZMod.val (a : ZMod t) = a
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha.left]
    · intro _ _
      rfl
  have hmult_sum : (∑ a ∈ (Finset.range t).filter (fun a => p ∣ a), lam ^ a) =
      ∑ c ∈ Finset.range (p ^ (k - 1)), (lam ^ p) ^ c := by
    refine (Finset.sum_bij (fun c _ => p * c) ?_ ?_ ?_ ?_).symm
    · intro c hc
      rw [Finset.mem_range] at hc
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, dvd_mul_right p c⟩
      change p * c < p ^ k
      rw [← Nat.sub_add_cancel hk, pow_succ']
      exact Nat.mul_lt_mul_of_pos_left hc hp.pos
    · intro c₁ _ c₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hp.pos heq
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      obtain ⟨c, rfl⟩ := ha.right
      refine ⟨c, Finset.mem_range.mpr ?_, rfl⟩
      have hlt : p * c < p * p ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk]
        exact ha.left
      exact Nat.lt_of_mul_lt_mul_left hlt
    · intro c _
      rw [pow_mul]
  by_cases hk1 : k = 1
  · have hm1 : (∑ c ∈ Finset.range (p ^ (k - 1)), (lam ^ p) ^ c) = 1 := by
      rw [hk1]
      simp
    rw [hmult_sum, hm1, ← hunits_sum] at hsplit
    refine ⟨-1, ?_, Or.inr rfl⟩
    rw [Int.cast_neg, Int.cast_one]
    exact eq_neg_of_add_eq_zero_right hsplit.symm
  · have hlamp_ne1 : lam ^ p ≠ 1 := by
      intro h1
      have hd := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at hd
      have hle := Nat.le_of_dvd hp.pos hd
      have hlt : p < p ^ k := by
        have h2 : 2 ≤ k := by omega
        have hpow : p * p ≤ p ^ k := by
          rw [← sq]
          exact Nat.pow_le_pow_right hp.pos h2
        nlinarith [hp.two_le]
      omega
    have hlamp_pow : (lam ^ p) ^ (p ^ (k - 1)) = 1 := by
      rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel hk]
      exact hlam_t
    have hm0 : (∑ c ∈ Finset.range (p ^ (k - 1)), (lam ^ p) ^ c) = 0 := by
      have h := geom_sum_mul (lam ^ p) (p ^ (k - 1))
      rw [hlamp_pow, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hlamp_ne1)
    rw [hmult_sum, hm0, zero_add, ← hunits_sum] at hsplit
    refine ⟨0, ?_, Or.inl rfl⟩
    rw [Int.cast_zero]
    exact hsplit.symm

/-- Multiplicativity of Ramanujan sums along coprime factorizations `t = a * b` via the CRT
bijection `(ZMod a)ˣ × (ZMod b)ˣ ≃ (ZMod t)ˣ`. -/
private theorem ramanujan_sum_mul_of_coprime {K : Type u} [Field K]
    {a b t : ℕ} [NeZero a] [NeZero b] [NeZero t]
    (htb : a * b = t) (hcop : Nat.Coprime a b) {lam : K} (hlam_t : lam ^ t = 1) :
    (∑ u : (ZMod t)ˣ, lam ^ ZMod.val u.val) =
      (∑ u₁ : (ZMod a)ˣ, (lam ^ b) ^ ZMod.val u₁.val) *
        (∑ u₂ : (ZMod b)ˣ, (lam ^ a) ^ ZMod.val u₂.val) := by
  let ub : (ZMod a)ˣ := ZMod.unitOfCoprime b hcop.symm
  let ua : (ZMod b)ˣ := ZMod.unitOfCoprime a hcop
  have hcop_n : ∀ p : (ZMod a)ˣ × (ZMod b)ˣ,
      Nat.Coprime (ZMod.val p.fst.val * b + ZMod.val p.snd.val * a) t := by
    intro p
    rw [← htb]
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.coprime_add_mul_right_left]
      exact (ZMod.val_coe_unit_coprime p.fst).mul_left hcop.symm
    · rw [add_comm, Nat.coprime_add_mul_right_left]
      exact (ZMod.val_coe_unit_coprime p.snd).mul_left hcop
  let φ : (ZMod a)ˣ × (ZMod b)ˣ → (ZMod t)ˣ := fun p =>
    ZMod.unitOfCoprime (ZMod.val p.fst.val * b + ZMod.val p.snd.val * a) (hcop_n p)
  have hφ_inj : Function.Injective φ := by
    intro p₁ p₂ heq
    have hval : ((ZMod.val p₁.fst.val * b + ZMod.val p₁.snd.val * a : ℕ) : ZMod t) =
        ((ZMod.val p₂.fst.val * b + ZMod.val p₂.snd.val * a : ℕ) : ZMod t) :=
      congrArg Units.val heq
    have ha_dvd : a ∣ t := ⟨b, htb.symm⟩
    have hb_dvd : b ∣ t := ⟨a, by rw [← htb, mul_comm]⟩
    have h1 := congrArg (ZMod.castHom ha_dvd (ZMod a)) hval
    rw [map_natCast, map_natCast] at h1
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_self, mul_zero, add_zero] at h1
    have h1u : p₁.fst * ub = p₂.fst * ub := Units.ext (by simpa [ub] using h1)
    have h2 := congrArg (ZMod.castHom hb_dvd (ZMod b)) hval
    rw [map_natCast, map_natCast] at h2
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_self, mul_zero, zero_add] at h2
    have h2u : p₁.snd * ua = p₂.snd * ua := Units.ext (by simpa [ua] using h2)
    exact Prod.ext (mul_right_cancel h1u) (mul_right_cancel h2u)
  have hcard_eq : Fintype.card ((ZMod a)ˣ × (ZMod b)ˣ) = Fintype.card (ZMod t)ˣ := by
    rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
      ZMod.card_units_eq_totient, ← Nat.totient_mul hcop, htb]
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_eq⟩
  have hpow_mod : ∀ n : ℕ, lam ^ (n % t) = lam ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n t]
    rw [pow_add, pow_mul, hlam_t, one_pow, one_mul]
  rw [← Fintype.sum_equiv (Equiv.ofBijective φ hφ_bij)
    (fun p => lam ^ ZMod.val (φ p).val) (fun u => lam ^ ZMod.val u.val) (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u₂ _ => ?_
  change lam ^ ZMod.val ((ZMod.val u₁.val * b + ZMod.val u₂.val * a : ℕ) : ZMod t) = _
  rw [ZMod.val_natCast, hpow_mod, pow_add, pow_mul', pow_mul']

/-- Every primitive-root Ramanujan sum equals an integer `z ∈ {-1, 0, 1}` with `z < φ(t)` for
`t ≥ 2`. -/
private theorem ramanujan_sum_mem_pm_one {K : Type u} [Field K] :
    ∀ (t : ℕ), 1 ≤ t → ∀ [NeZero t], ∀ {lam : K}, orderOf lam = t →
      ∃ z : ℤ, (∑ u : (ZMod t)ˣ, lam ^ ZMod.val u.val) = (z : K) ∧
        (z = 1 ∨ z = 0 ∨ z = -1) ∧ (2 ≤ t → z < (Nat.totient t : ℤ)) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht instNe lam hord
    have hlam_t : lam ^ t = 1 := by
      rw [← hord]
      exact pow_orderOf_eq_one lam
    by_cases ht1 : t = 1
    · subst ht1
      have hlam_1 : lam = 1 := orderOf_eq_one_iff.mp hord
      refine ⟨1, ?_, Or.inl rfl, fun h => by omega⟩
      have hcard1 : Fintype.card (ZMod 1)ˣ = 1 := by
        rw [ZMod.card_units_eq_totient, Nat.totient_one]
      have hsub : Subsingleton (ZMod 1)ˣ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      rw [Finset.sum_eq_single (1 : (ZMod 1)ˣ)]
      · simp [hlam_1]
      · intro u _ hu
        exact absurd (Subsingleton.elim u 1) hu
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · -- Factor `t = p ^ k * b` with `gcd(p ^ k, b) = 1`.
      let p := t.minFac
      have hp : p.Prime := Nat.minFac_prime ht1
      have hp_dvd : p ∣ t := Nat.minFac_dvd t
      let k := t.factorization p
      have hk_pos : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
      have hpk_dvd : p ^ k ∣ t := Nat.ordProj_dvd t p
      let b := t / p ^ k
      have htb : p ^ k * b = t := Nat.mul_div_cancel' hpk_dvd
      have hb_pos : 1 ≤ b := by
        by_contra h0
        have hb0 : b = 0 := Nat.eq_zero_of_not_pos h0
        rw [hb0, mul_zero] at htb
        omega
      have hcop : Nat.Coprime (p ^ k) b := by
        have hndvd : ¬ p ∣ b := by
          intro hpb
          have hpow : p ^ (k + 1) ∣ t := by
            rw [← htb, pow_succ]
            exact mul_dvd_mul_left (p ^ k) hpb
          have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow
          dsimp only [k] at hle
          omega
        exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
      by_cases hb1 : b = 1
      · -- Prime power case `t = p ^ k`.
        have htpk : t = p ^ k := by rw [← htb, hb1, mul_one]
        have hprime_case : ∀ {t' : ℕ} [NeZero t'], t' = p ^ k → orderOf lam = t' →
            ∃ z : ℤ, (∑ u : (ZMod t')ˣ, lam ^ ZMod.val u.val) = (z : K) ∧
              (z = 0 ∨ z = -1) := by
          rintro _ _ rfl hord'
          exact ramanujan_sum_prime_pow hp hk_pos hord'
        obtain ⟨z, hz_eq, hz_01⟩ := hprime_case htpk hord
        refine ⟨z, hz_eq, Or.inr hz_01, fun _ => ?_⟩
        have hφ : 1 ≤ Nat.totient t := Nat.totient_pos.mpr (by omega)
        rcases hz_01 with rfl | rfl <;> omega
      · -- Coprime product case `t = a * b` with `a = p ^ k ≥ 2` and `b ≥ 2`.
        let a := p ^ k
        have htb' : a * b = t := htb
        have ha_ge2 : 2 ≤ a := le_trans hp.two_le (Nat.le_self_pow (by omega : k ≠ 0) p)
        have hb_ge2 : 2 ≤ b := by omega
        have ha_lt : a < t := by
          have hmul : a * 1 < a * b := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          omega
        have hb_lt : b < t := by
          have hmul : 1 * b < a * b := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          omega
        have hne_a : NeZero a := ⟨by omega⟩
        have hne_b : NeZero b := ⟨by omega⟩
        have hord_a : orderOf (lam ^ b) = a := by
          apply Nat.dvd_antisymm
          · exact orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, mul_comm, htb, hlam_t])
          · have h1 : lam ^ (b * orderOf (lam ^ b)) = 1 := by
              rw [pow_mul, pow_orderOf_eq_one]
            have hd : t ∣ b * orderOf (lam ^ b) := hord ▸ orderOf_dvd_of_pow_eq_one h1
            rw [← htb, mul_comm a b] at hd
            exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < b) hd
        have hord_b : orderOf (lam ^ a) = b := by
          apply Nat.dvd_antisymm
          · exact orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, htb, hlam_t])
          · have h1 : lam ^ (a * orderOf (lam ^ a)) = 1 := by
              rw [pow_mul, pow_orderOf_eq_one]
            have hd : t ∣ a * orderOf (lam ^ a) := hord ▸ orderOf_dvd_of_pow_eq_one h1
            rw [← htb] at hd
            exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < a) hd
        obtain ⟨z₁, hz₁_eq, hz₁_pm, _⟩ := @ih a ha_lt (by omega) hne_a (lam ^ b) hord_a
        obtain ⟨z₂, hz₂_eq, hz₂_pm, _⟩ := @ih b hb_lt (by omega) hne_b (lam ^ a) hord_b
        have hsum_prod := ramanujan_sum_mul_of_coprime htb hcop hlam_t
        have hz_pm : z₁ * z₂ = 1 ∨ z₁ * z₂ = 0 ∨ z₁ * z₂ = -1 := by
          rcases hz₁_pm with rfl | rfl | rfl <;> rcases hz₂_pm with rfl | rfl | rfl <;> decide
        have htot_ge2 : 2 ≤ Nat.totient t := by
          have hpos : 0 < Nat.totient t := Nat.totient_pos.mpr (by omega)
          obtain ⟨m, hm⟩ := Nat.totient_even (by nlinarith : 2 < t)
          omega
        refine ⟨z₁ * z₂, ?_, hz_pm, fun _ => ?_⟩
        · rw [hsum_prod, hz₁_eq, hz₂_eq, Int.cast_mul]
        · rcases hz_pm with h | h | h <;> omega

/-- For any `m`-th root of unity `μ`, the Galois-orbit sum `∑ u : (ZMod m)ˣ, μ ^ u.val` is an
integer `s ≤ φ(m)`, with strict inequality `s < φ(m)` whenever `μ ≠ 1`. -/
private theorem sum_units_pow_root_of_unity_bound {K : Type u} [Field K]
    {m : ℕ} (hm : 1 ≤ m) [NeZero m]
    {μ : K} (hμ : μ ^ m = 1) :
    ∃ s : ℤ, (∑ u : (ZMod m)ˣ, μ ^ ZMod.val u.val) = (s : K) ∧
      s ≤ (Nat.totient m : ℤ) ∧ (μ ≠ 1 → s < (Nat.totient m : ℤ)) := by
  let t := orderOf μ
  have ht_dvd : t ∣ m := orderOf_dvd_of_pow_eq_one hμ
  have ht_pos : 1 ≤ t := Nat.pos_of_dvd_of_pos ht_dvd (by omega)
  have ht_ne : NeZero t := ⟨by omega⟩
  have hμ_t : μ ^ t = 1 := pow_orderOf_eq_one μ
  have hpow_mod_t : ∀ n : ℕ, μ ^ (n % t) = μ ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n t]
    rw [pow_add, pow_mul, hμ_t, one_pow, one_mul]
  let π : (ZMod m)ˣ →* (ZMod t)ˣ := ZMod.unitsMap ht_dvd
  have hπ_surj : Function.Surjective π := ZMod.unitsMap_surjective ht_dvd
  let k_fib : ℕ := (Finset.univ.filter fun u : (ZMod m)ˣ => π u = 1).card
  have hfib_card : ∀ v : (ZMod t)ˣ,
      (Finset.univ.filter fun u : (ZMod m)ˣ => π u = v).card = k_fib := by
    intro v
    obtain ⟨u₀, hu₀⟩ := hπ_surj v
    refine Finset.card_bij (fun u _ => u₀⁻¹ * u) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [map_mul, map_inv, hu₀, hu.right, inv_mul_cancel]
    · intro u₁ _ u₂ _ h
      exact mul_left_cancel h
    · intro w hw
      rw [Finset.mem_filter] at hw
      refine ⟨u₀ * w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_mul_cancel_left u₀ w⟩
      rw [map_mul, hu₀, hw.right, mul_one]
  have hkf_pos : 1 ≤ k_fib :=
    Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, map_one π⟩⟩
  have hcard_mul : k_fib * Nat.totient t = Nat.totient m := by
    have hpart : Fintype.card (ZMod m)ˣ =
        ∑ v : (ZMod t)ˣ, (Finset.univ.filter fun u : (ZMod m)ˣ => π u = v).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := π)
        (fun _ _ => Finset.mem_univ _)]
    simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ZMod.card_units_eq_totient] at hpart
    rw [mul_comm]
    exact hpart.symm
  have hpow_π : ∀ u : (ZMod m)ˣ, μ ^ ZMod.val u.val = μ ^ ZMod.val (π u).val := by
    intro u
    have hval_π : ZMod.val (π u).val = ZMod.val u.val % t := by
      have h1 : (π u).val = ((ZMod.val u.val : ℕ) : ZMod t) := by
        rw [ZMod.unitsMap_val, ZMod.cast_eq_val]
      rw [h1, ZMod.val_natCast]
    rw [hval_π, hpow_mod_t]
  have hsum_fib : (∑ u : (ZMod m)ˣ, μ ^ ZMod.val u.val) =
      (k_fib : K) * ∑ v : (ZMod t)ˣ, μ ^ ZMod.val v.val := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := π) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hconst : ∀ u ∈ Finset.univ.filter (fun u : (ZMod m)ˣ => π u = v),
        μ ^ ZMod.val u.val = μ ^ ZMod.val v.val := by
      intro u hu
      rw [hpow_π u, (Finset.mem_filter.mp hu).right]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfib_card v, nsmul_eq_mul]
  obtain ⟨z, hz_eq, hz_pm, hz_lt⟩ := @ramanujan_sum_mem_pm_one K _ t ht_pos ht_ne μ rfl
  have hcm : (k_fib : ℤ) * (Nat.totient t : ℤ) = (Nat.totient m : ℤ) := by
    exact_mod_cast hcard_mul
  refine ⟨(k_fib : ℤ) * z, ?_, ?_, ?_⟩
  · rw [hsum_fib, hz_eq, Int.cast_mul, Int.cast_natCast]
  · by_cases ht2 : 2 ≤ t
    · have hmul : (k_fib : ℤ) * z < (k_fib : ℤ) * (Nat.totient t : ℤ) :=
        mul_lt_mul_of_pos_left (hz_lt ht2) (by omega)
      omega
    · have ht1 : t = 1 := by omega
      rw [ht1, Nat.totient_one, Nat.cast_one, mul_one] at hcm
      rcases hz_pm with rfl | rfl | rfl <;> omega
  · intro hne
    have ht2 : 2 ≤ t := by
      by_contra hlt
      have ht1 : t = 1 := by omega
      exact hne (orderOf_eq_one_iff.mp ht1)
    have hmul : (k_fib : ℤ) * z < (k_fib : ℤ) * (Nat.totient t : ℤ) :=
      mul_lt_mul_of_pos_left (hz_lt ht2) (by omega)
    omega

/-- Purely algebraic characteristic-zero root-of-unity triangle-equality law: if `d` `m`-th roots
of unity sum to `d`, then every one of them equals `1`. -/
private theorem sum_roots_of_unity_eq_card_imp_all_one {K : Type u} [Field K]
    [CharZero K] [IsAlgClosed K]
    {m d : ℕ} (hm : 1 ≤ m) (lam : Fin d → K)
    (hpow : ∀ a : Fin d, lam a ^ m = 1) (hsum : (∑ a : Fin d, lam a) = (d : K)) :
    ∀ a : Fin d, lam a = 1 := by
  have hm_ne : NeZero m := ⟨by omega⟩
  obtain ⟨ζ, hζ_ord, hζ_gen⟩ := exists_primitive_root_of_unity (K := K) m hm
  have hζ_m : ζ ^ m = 1 := hζ_ord ▸ pow_orderOf_eq_one ζ
  have hexp : ∀ a : Fin d, ∃ e : ℕ, lam a = ζ ^ e := fun a => hζ_gen (lam a) (hpow a)
  let e : Fin d → ℕ := fun a => (hexp a).choose
  have he_spec : ∀ a : Fin d, lam a = ζ ^ (e a) := fun a => (hexp a).choose_spec
  let P : Polynomial ℤ := (∑ a : Fin d, Polynomial.X ^ (e a)) - Polynomial.C (d : ℤ)
  have hP_eval : Polynomial.aeval ζ P = 0 := by
    dsimp only [P]
    rw [map_sub, map_sum, Polynomial.aeval_C]
    simp_rw [map_pow, Polynomial.aeval_X, ← he_spec]
    rw [hsum]
    simp
  have hζ_int : IsIntegral ℤ ζ :=
    ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), by
      simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, hζ_m]⟩
  have hmin_dvd_P : minpoly ℤ ζ ∣ P := minpoly.isIntegrallyClosed_dvd hζ_int hP_eval
  -- By Dedekind's lemma, `∑ a, (lam a) ^ u = d` for every `u : (ZMod m)ˣ`.
  have hgal : ∀ u : (ZMod m)ˣ, (∑ a : Fin d, (lam a) ^ ZMod.val u.val) = (d : K) := by
    intro u
    by_cases hm1 : m = 1
    · subst hm1
      have hlam1 : ∀ a : Fin d, lam a = 1 := fun a => by simpa using hpow a
      simp [hlam1]
    · have hu_pos : 1 ≤ ZMod.val u.val := by
        by_contra h0
        have hv0 : ZMod.val u.val = 0 := by omega
        have hcop := ZMod.val_coe_unit_coprime u
        rw [hv0, Nat.coprime_zero_left] at hcop
        exact hm1 hcop
      have hdvd : minpoly ℤ (ζ ^ ZMod.val u.val) ∣ P :=
        dvd_trans (dedekind_minpoly_pow_coprime hm (ZMod.val u.val) hu_pos
          (ZMod.val_coe_unit_coprime u) hζ_m) hmin_dvd_P
      obtain ⟨Q, hQ⟩ := hdvd
      have hP_u : Polynomial.aeval (ζ ^ ZMod.val u.val) P = 0 := by
        rw [hQ, map_mul, minpoly.aeval, zero_mul]
      dsimp only [P] at hP_u
      rw [map_sub, map_sum, Polynomial.aeval_C] at hP_u
      simp_rw [map_pow, Polynomial.aeval_X, ← pow_mul, mul_comm (ZMod.val u.val), pow_mul,
        ← he_spec] at hP_u
      have hcast : (algebraMap ℤ K) (d : ℤ) = (d : K) := by simp
      rw [hcast] at hP_u
      exact sub_eq_zero.mp hP_u
  -- Sum over `u : (ZMod m)ˣ`: each root contributes an integer `s a ≤ φ(m)`, strictly `<` if `≠ 1`.
  have hbound : ∀ a : Fin d, ∃ s : ℤ,
      (∑ u : (ZMod m)ˣ, (lam a) ^ ZMod.val u.val) = (s : K) ∧
      s ≤ (Nat.totient m : ℤ) ∧ (lam a ≠ 1 → s < (Nat.totient m : ℤ)) :=
    fun a => sum_units_pow_root_of_unity_bound hm (hpow a)
  choose s hs_eq hs_le hs_lt using hbound
  have hsum_K : ((∑ a : Fin d, s a : ℤ) : K) = ((∑ _a : Fin d, (Nat.totient m : ℤ) : ℤ) : K) := by
    rw [Int.cast_sum, Int.cast_sum]
    calc ∑ a : Fin d, (s a : K)
        = ∑ a : Fin d, ∑ u : (ZMod m)ˣ, (lam a) ^ ZMod.val u.val :=
          Finset.sum_congr rfl fun a _ => (hs_eq a).symm
      _ = ∑ u : (ZMod m)ˣ, ∑ a : Fin d, (lam a) ^ ZMod.val u.val := Finset.sum_comm
      _ = ∑ _u : (ZMod m)ˣ, (d : K) := Finset.sum_congr rfl fun u _ => hgal u
      _ = (Nat.totient m : K) * (d : K) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
      _ = ∑ _a : Fin d, ((Nat.totient m : ℤ) : K) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Int.cast_natCast, mul_comm]
  have hsum_Z : (∑ a : Fin d, s a) = ∑ _a : Fin d, (Nat.totient m : ℤ) :=
    Int.cast_injective hsum_K
  intro a
  by_contra hne
  have hlt_sum : (∑ x : Fin d, s x) < ∑ _x : Fin d, (Nat.totient m : ℤ) :=
    Finset.sum_lt_sum (fun x _ => hs_le x) ⟨a, Finset.mem_univ a, hs_lt a hne⟩
  omega

/-! ### Burnside–Brauer faithful tensor-power theorem -/

section BurnsideBrauer

variable {K : Type u} {G : Type v} {V : Type u}
  [Field K] [CharZero K] [IsAlgClosed K] [Group G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- For a faithful representation in characteristic `0`, `ρ.character g = ρ.character 1 ↔ g = 1`.
-/
private theorem character_eq_character_one_iff_of_faithful [Finite G]
    (ρ : Representation K G V) (hfaith : Function.Injective ρ) (g : G) :
    ρ.character g = ρ.character 1 ↔ g = 1 := by
  have : Fintype G := Fintype.ofFinite G
  let instDecK : DecidableEq K := Classical.decEq K
  have hcard_pos : 1 ≤ Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
  have hchar1 : ρ.character 1 = (Module.finrank K V : K) := by
    dsimp only [Representation.character]
    rw [map_one, Module.End.one_eq_id, LinearMap.trace_id]
  constructor
  · intro hEq
    have hpow_g : (ρ g) ^ Fintype.card G = 1 := by
      rw [← map_pow, pow_card_eq_one, map_one]
    let R_m : Finset K := rootsOfUnityFinset K (Fintype.card G)
    obtain ⟨hmem_Rm, hsum_dim, htr_eq, hall_one⟩ :=
      @finite_order_spectral_decomp K _ instDecK _ _ V _ _ _ (Fintype.card G) hcard_pos (ρ g) hpow_g
    -- Assemble the `d = finrank K V` eigenvalues of `ρ g` as an explicit tuple of roots of unity.
    let d := Module.finrank K V
    let mult : R_m → ℕ := fun μ =>
      Module.finrank K (LinearMap.ker (ρ g - μ.val • LinearMap.id))
    have hsum_mult : ∑ μ : R_m, mult μ = d := by
      rw [Finset.univ_eq_attach]
      exact (Finset.sum_attach R_m fun μ =>
        Module.finrank K (LinearMap.ker (ρ g - μ • LinearMap.id))).trans hsum_dim
    let eIdx : (Σ μ : R_m, Fin (mult μ)) ≃ Fin d :=
      (Fintype.equivFin (Σ μ : R_m, Fin (mult μ))).trans
        (finCongr (by
          rw [Fintype.card_sigma]
          simp only [Fintype.card_fin]
          exact hsum_mult))
    let lam : Fin d → K := fun idx => (eIdx.symm idx).fst.val
    have hlam_pow : ∀ idx : Fin d, lam idx ^ Fintype.card G = 1 := fun idx =>
      hmem_Rm _ (eIdx.symm idx).fst.property
    have hlam_sum : (∑ idx : Fin d, lam idx) = (d : K) := by
      rw [← hchar1, ← hEq]
      dsimp only [Representation.character]
      rw [htr_eq]
      rw [← Fintype.sum_equiv eIdx (fun p => p.fst.val) lam (fun p => by
        dsimp only [lam]
        rw [Equiv.symm_apply_apply])]
      rw [Fintype.sum_sigma]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.sum_coe_sort R_m (fun μ => (Module.finrank K
        (LinearMap.ker (ρ g - μ • LinearMap.id)) : K) * μ)]
    have hall_lam1 : ∀ idx : Fin d, lam idx = 1 :=
      sum_roots_of_unity_eq_card_imp_all_one hcard_pos lam hlam_pow hlam_sum
    have hact_id : ρ g = LinearMap.id := by
      refine hall_one fun μ hμ hne => ?_
      by_contra hpos
      have hlt : 0 < mult ⟨μ, hμ⟩ := by
        dsimp only [mult]
        omega
      let idx := eIdx ⟨⟨μ, hμ⟩, ⟨0, hlt⟩⟩
      have h1 : lam idx = 1 := hall_lam1 idx
      have hμ1 : lam idx = μ := by
        dsimp only [lam, idx]
        rw [Equiv.symm_apply_apply]
      exact hne (hμ1.symm.trans h1)
    exact hfaith (by rw [hact_id, map_one, Module.End.one_eq_id])
  · intro h1
    subst h1
    rfl

/-- **Burnside–Brauer Theorem** over any algebraically closed field of characteristic zero:
for a faithful representation `ρ` whose character takes values in `{vals j | j : Fin r}`,
`ρ.character g = ρ.character 1 ↔ g = 1`, and every irreducible representation `σ` embeds into
`tensorPowRep ρ k` for some `k < r`. -/
theorem burnside_brauer_faithful_tensor_power [Fintype G]
    {W : Type u} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (ρ : Representation K G V) (hfaith : Function.Injective ρ)
    {r : ℕ} (vals : Fin r → K) (hvals : ∀ g : G, ∃ j : Fin r, ρ.character g = vals j)
    (σ : Representation K G W) (hσ : Representation.IsIrreducible σ) :
    (∀ g : G, Representation.character ρ g = Representation.character ρ 1 ↔ g = 1) ∧
    ∃ k : ℕ, k < r ∧
      charInner (Representation.character (tensorPowRep ρ k)) (Representation.character σ) ≠ 0 ∧
      ∃ T : Representation.IntertwiningMap σ (tensorPowRep ρ k),
        Function.Injective T.toLinearMap := by
  let instDecK : DecidableEq K := Classical.decEq K
  let instDecG : DecidableEq G := Classical.decEq G
  have hcard_pos : 1 ≤ Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
  have hcard : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hker_char := character_eq_character_one_iff_of_faithful ρ hfaith
  -- Build the annihilating polynomial `Q(X) = ∏_{c ∈ S} (X - C c)` of degree `< r`.
  let imgVals : Finset K := Finset.univ.image vals
  let S : Finset K := imgVals.erase (ρ.character 1)
  have h1_mem : ρ.character 1 ∈ imgVals := by
    obtain ⟨j, hj⟩ := hvals 1
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩
  have hS_card_lt : S.card < r := by
    have hle : imgVals.card ≤ r := by
      calc imgVals.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
        _ = r := Finset.card_fin r
    have hpos : 0 < imgVals.card := Finset.card_pos.mpr ⟨ρ.character 1, h1_mem⟩
    have her : S.card = imgVals.card - 1 := Finset.card_erase_of_mem h1_mem
    omega
  let Q : Polynomial K := ∏ c ∈ S, (Polynomial.X - Polynomial.C c)
  have hQ_deg : Q.natDegree = S.card := by
    dsimp only [Q]
    rw [Polynomial.natDegree_prod_of_monic S _ (fun c _ => Polynomial.monic_X_sub_C c)]
    simp
  have hQ_eval_1 : Q.eval (ρ.character 1) ≠ 0 := by
    dsimp only [Q]
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun c hc => ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr (Finset.mem_erase.mp hc).left.symm
  have hQ_eval_ne1 : ∀ g : G, g ≠ 1 → Q.eval (ρ.character g) = 0 := by
    intro g hg
    have hmem_S : ρ.character g ∈ S := by
      refine Finset.mem_erase.mpr ⟨fun h => hg ((hker_char g).mp h), ?_⟩
      obtain ⟨j, hj⟩ := hvals g
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩
    dsimp only [Q]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hmem_S (by simp)
  -- `∑ g, Q(χ_ρ(g)) χ_σ(g⁻¹) = Q(χ_ρ(1)) * dim W ≠ 0`, so some tensor power `k < r` pairs
  -- nontrivially with `σ`.
  have hsum_Q_ne : (∑ g : G, Q.eval (ρ.character g) * σ.character g⁻¹) ≠ 0 := by
    rw [Finset.sum_eq_single (1 : G)]
    · have hσ1 : σ.character (1 : G)⁻¹ = (Module.finrank K W : K) := by
        rw [inv_one]
        dsimp only [Representation.character]
        rw [map_one, Module.End.one_eq_id, LinearMap.trace_id]
      rw [hσ1]
      have hW_pos : 0 < Module.finrank K W := by
        have hnt : Nontrivial W := ((isIrreducible_iff _).mp hσ).left
        exact Module.finrank_pos
      exact mul_ne_zero hQ_eval_1 (Nat.cast_ne_zero.mpr (by omega))
    · intro g _ hg
      rw [hQ_eval_ne1 g hg, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ 1) hnot
  have hpow_char : ∀ (k : ℕ) (g : G), (tensorPowRep ρ k).character g = (ρ.character g) ^ k := by
    intro k g
    obtain ⟨_, _, hpow_eq⟩ := tensorPowRep_zero_succ_and_character ρ g k
    exact hpow_eq
  have hsum_expand : (∑ g : G, Q.eval (ρ.character g) * σ.character g⁻¹) =
      ∑ k ∈ Finset.range (Q.natDegree + 1),
        Q.coeff k * ((Fintype.card G : K) *
          charInner (tensorPowRep ρ k).character σ.character) := by
    have hcard_mul (f₁ f₂ : G → K) :
        (Fintype.card G : K) * charInner f₁ f₂ = ∑ g : G, f₁ g * f₂ g⁻¹ := by
      dsimp only [charInner]
      rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
    sum_ring [Polynomial.eval_eq_sum_range, hpow_char, hcard_mul]
  rw [hsum_expand] at hsum_Q_ne
  have hex_k : ∃ k ∈ Finset.range (Q.natDegree + 1),
      charInner (tensorPowRep ρ k).character σ.character ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hsum_Q_ne
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [hall k hk, mul_zero, mul_zero]
  obtain ⟨k, hk_mem, hk_ne⟩ := hex_k
  have hk_lt : k < r := by
    have hle := Finset.mem_range.mp hk_mem
    omega
  -- Nonzero `charInner` implies `0 < finrank Hom_G(σ, ρ^{⊗ k})`, giving an injective intertwiner.
  have hfin_eq : (Module.finrank K (Representation.IntertwiningMap σ (tensorPowRep ρ k)) : K) =
      charInner (tensorPowRep ρ k).character σ.character := by
    have h := finrank_intertwiningMap_eq_charInner hcard σ (tensorPowRep ρ k)
    rw [h]
    dsimp only [charInner]
    congr 1
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
    simp only [Equiv.inv_apply, inv_inv, mul_comm]
  have hfin_pos : 0 < Module.finrank K (Representation.IntertwiningMap σ (tensorPowRep ρ k)) := by
    by_contra h0
    have h0' : Module.finrank K (Representation.IntertwiningMap σ (tensorPowRep ρ k)) = 0 := by
      omega
    rw [h0', Nat.cast_zero] at hfin_eq
    exact hk_ne hfin_eq.symm
  have hnt : Nontrivial (Representation.IntertwiningMap σ (tensorPowRep ρ k)) :=
    Module.nontrivial_of_finrank_pos hfin_pos
  obtain ⟨T, hT_ne⟩ := exists_ne (0 : Representation.IntertwiningMap σ (tensorPowRep ρ k))
  have hT_inj : Function.Injective T.toLinearMap := by
    rw [← LinearMap.ker_eq_bot]
    have hker_inv : ∀ g : G, ∀ w ∈ LinearMap.ker T.toLinearMap,
        σ g w ∈ LinearMap.ker T.toLinearMap := by
      intro g w hw
      rw [LinearMap.mem_ker] at hw ⊢
      rw [intertwiner_map_act T g w, hw, map_zero]
    rcases ((isIrreducible_iff σ).mp hσ).right (LinearMap.ker T.toLinearMap) hker_inv with
      hbot | htop
    · exact hbot
    · exfalso
      apply hT_ne
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro w
      exact LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
  exact ⟨hker_char, k, hk_lt, hk_ne, T, hT_inj⟩

end BurnsideBrauer

end Cslib.RepresentationTheory.CharactersAndMackey
