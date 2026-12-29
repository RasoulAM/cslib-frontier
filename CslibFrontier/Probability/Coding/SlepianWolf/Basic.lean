/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.UniversalHash
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.Entropy.Pi
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ExpectCalculus
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.PMF.UniformPi

/-!
# Slepian-Wolf source coding: random binning and the converse

This module defines deterministic two-source Slepian-Wolf codes (`SlepianWolfCode`), block
distributions for i.i.d. correlated sources (`jointBlock`), the finite random-binning lemma via
independent two-universal hash families, and the finite and asymptotic Fano converses for the
Slepian-Wolf rate region ([CoverThomas2006], Section 15.4, Theorem 15.4.1).

All entropies and coding rates are measured in bits (`Real.logb 2`). Following
`Cslib.Probability.PMF.conditionalEntropy`, which takes `(observation, hidden)`, for a joint law
`p : PMF (α × β)` we have `H(Y | X) = conditionalEntropy p` and
`H(X | Y) = conditionalEntropy (p.map Prod.swap)`. Achievability uses `EReal`-valued
`Filter.limsup` so unbounded message-count sequences and negative rates cannot produce degenerate
bounds.

## Main definitions

* `Cslib.Probability.Coding.SlepianWolfCode`: deterministic separate encoders and joint decoder
  for length-`n` blocks with message counts `M` and `N`.
* `Cslib.Probability.Coding.jointBlock`: paired-block distribution `(X^n, Y^n)` of `n` i.i.d.
  draws from `p : PMF (α × β)`.
* `Cslib.Probability.Coding.SlepianWolfCode.errProb`: average pair decoding error probability.
* `Cslib.Probability.Coding.SlepianWolfAchievable`,
  `Cslib.Probability.Coding.slepianWolfAchievableRegion`: achievable rate pairs via `EReal`
  limsups and vanishing pair error.
* `Cslib.Probability.Coding.slepianWolfRegion`: the closed Slepian-Wolf rate region
  `R_X ≥ H(X | Y)`, `R_Y ≥ H(Y | X)`, `R_X + R_Y ≥ H(X, Y)`.

## Main results

* `Cslib.Probability.Coding.exists_binning_code_of_isTwoUniversal`,
  `Cslib.Probability.Coding.exists_binning_code`: finite random-binning error bound
  `Pr[(X, Y) ∉ T] + A / M + B / N + |T| / (M * N)`.
* `Cslib.Probability.Coding.SlepianWolfCode.mul_entropy_le`,
  `Cslib.Probability.Coding.SlepianWolfCode.mul_conditionalEntropy_swap_le`,
  `Cslib.Probability.Coding.SlepianWolfCode.mul_conditionalEntropy_le`: finite Fano converses for
  `n H(X, Y)`, `n H(X | Y)`, and `n H(Y | X)`.
* `Cslib.Probability.Coding.isClosed_slepianWolfRegion`: the Slepian-Wolf rate region is closed.
* `Cslib.Probability.Coding.SlepianWolfAchievable.mem_slepianWolfRegion`: asymptotic converse of
  [CoverThomas2006], Theorem 15.4.1.

## References

* [T. M. Cover and J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], 2nd ed.,
  Section 15.4, Theorem 15.4.1.
-/

public section

namespace Cslib.Probability.Coding

open Cslib.Probability Cslib.Probability.PMF Filter Topology
open scoped BigOperators ENNReal

variable {α β : Type*} {n M N : ℕ}

/-! ### Codes and joint i.i.d. block distributions -/

/-- A deterministic `((M, N), n)` two-source Slepian-Wolf code: separate encoders for blocks of
length `n` over `α` and `β`, and a single joint decoder reconstructing both blocks. -/
structure SlepianWolfCode (α β : Type*) (n M N : ℕ) where
  /-- Encoder for the first source block `(Fin n → α) → Fin M`. -/
  encX : (Fin n → α) → Fin M
  /-- Encoder for the second source block `(Fin n → β) → Fin N`. -/
  encY : (Fin n → β) → Fin N
  /-- Joint decoder reconstructing `(X^n, Y^n)` from the message pair. -/
  dec : Fin M × Fin N → (Fin n → α) × (Fin n → β)

/-- Swap the two sources of a Slepian-Wolf code. -/
@[expose] def SlepianWolfCode.swap (c : SlepianWolfCode α β n M N) :
    SlepianWolfCode β α n N M where
  encX := c.encY
  encY := c.encX
  dec uv := (c.dec (uv.2, uv.1)).swap

/-- The first encoder of `c.swap` is `c.encY`. -/
@[simp, scoped grind =]
theorem SlepianWolfCode.swap_encX (c : SlepianWolfCode α β n M N) : c.swap.encX = c.encY := rfl

/-- The second encoder of `c.swap` is `c.encX`. -/
@[simp, scoped grind =]
theorem SlepianWolfCode.swap_encY (c : SlepianWolfCode α β n M N) : c.swap.encY = c.encX := rfl

/-- The joint decoder of `c.swap` swaps both its input message pair and its output block pair. -/
@[simp, scoped grind =]
theorem SlepianWolfCode.swap_dec (c : SlepianWolfCode α β n M N) (uv : Fin N × Fin M) :
    c.swap.dec uv = (c.dec (uv.2, uv.1)).swap := rfl

/-- Swapping a Slepian-Wolf code twice recovers the original code. -/
@[simp, scoped grind =]
theorem SlepianWolfCode.swap_swap (c : SlepianWolfCode α β n M N) : c.swap.swap = c := rfl

/-- Any Slepian-Wolf code on a nonempty first alphabet has a positive first message count. -/
theorem SlepianWolfCode.msgX_pos [Nonempty α] (c : SlepianWolfCode α β n M N) : 0 < M :=
  Fin.pos (c.encX fun _ => Classical.arbitrary α)

scoped grind_pattern SlepianWolfCode.msgX_pos => c.encX

/-- Any Slepian-Wolf code on a nonempty second alphabet has a positive second message count. -/
theorem SlepianWolfCode.msgY_pos [Nonempty β] (c : SlepianWolfCode α β n M N) : 0 < N :=
  c.swap.msgX_pos

scoped grind_pattern SlepianWolfCode.msgY_pos => c.encY

/-- The joint distribution of `n` i.i.d. draws from `p : PMF (α × β)`, presented as a pair of
blocks `(X^n, Y^n)`. -/
noncomputable def jointBlock (p : PMF (α × β)) (n : ℕ) : PMF ((Fin n → α) × (Fin n → β)) :=
  (PMF.iid p n).map (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => α) (fun _ => β))

/-- Point masses of `jointBlock p n` agree with `PMF.iid p n` on coordinatewise pairs. -/
@[scoped grind =]
theorem jointBlock_apply (p : PMF (α × β)) (n : ℕ) (x : Fin n → α) (y : Fin n → β) :
    jointBlock p n (x, y) = PMF.iid p n (fun i => (x i, y i)) :=
  map_equiv_apply (PMF.iid p n)
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => α) (fun _ => β)) (x, y)

/-- Recombining the two blocks of `jointBlock p n` coordinatewise recovers `PMF.iid p n`. -/
@[simp, scoped grind =]
theorem jointBlock_map_pair (p : PMF (α × β)) (n : ℕ) :
    (jointBlock p n).map (fun z i => (z.1 i, z.2 i)) = PMF.iid p n :=
  map_map_eq_self (PMF.iid p n) fun _ => rfl

/-- The first marginal of `jointBlock p n` is `n` i.i.d. draws from `p.map Prod.fst`. -/
@[simp, scoped grind =]
theorem jointBlock_map_fst (p : PMF (α × β)) (n : ℕ) :
    (jointBlock p n).map Prod.fst = PMF.iid (p.map Prod.fst) n := by
  rw [jointBlock, PMF.map_comp, PMF.iid_map]
  rfl

/-- The second marginal of `jointBlock p n` is `n` i.i.d. draws from `p.map Prod.snd`. -/
@[simp, scoped grind =]
theorem jointBlock_map_snd (p : PMF (α × β)) (n : ℕ) :
    (jointBlock p n).map Prod.snd = PMF.iid (p.map Prod.snd) n := by
  rw [jointBlock, PMF.map_comp, PMF.iid_map]
  rfl

/-- Swapping the two blocks of `jointBlock p n` yields `jointBlock (p.map Prod.swap) n`. -/
@[simp, scoped grind =]
theorem jointBlock_map_swap (p : PMF (α × β)) (n : ℕ) :
    (jointBlock p n).map Prod.swap = jointBlock (p.map Prod.swap) n := by
  rw [jointBlock, jointBlock, PMF.iid_map, PMF.map_comp, PMF.map_comp]
  rfl

/-- The Shannon entropy of `n` i.i.d. draws from a finite distribution `p` is `n * entropy p`. -/
private theorem entropy_iid [Finite α] (p : PMF α) (n : ℕ) :
    entropy (PMF.iid p n) = (n : ℝ) * entropy p := by
  rw [PMF.iid_eq_pi, entropy_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The joint block entropy of `n` i.i.d. draws from `p` is `n * entropy p`. -/
@[simp, scoped grind =]
theorem entropy_jointBlock [Finite α] [Finite β] (p : PMF (α × β)) (n : ℕ) :
    entropy (jointBlock p n) = (n : ℝ) * entropy p := by
  rw [jointBlock, entropy_map_of_injective _
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => α) (fun _ => β)).injective, entropy_iid]

/-- The conditional block entropy `H(Y^n | X^n)` of `n` i.i.d. draws from `p` is
`n * conditionalEntropy p`. -/
@[simp, scoped grind =]
theorem conditionalEntropy_jointBlock [Finite α] [Finite β] (p : PMF (α × β)) (n : ℕ) :
    conditionalEntropy (jointBlock p n) = (n : ℝ) * conditionalEntropy p := by
  rw [conditionalEntropy, conditionalEntropy, entropy_jointBlock, jointBlock_map_fst, entropy_iid,
    mul_sub]

/-- Average pair decoding error probability `Pr[dec (encX X^n, encY Y^n) ≠ (X^n, Y^n)]`. -/
@[expose] noncomputable def SlepianWolfCode.errProb (c : SlepianWolfCode α β n M N)
    (p : PMF (α × β)) : ℝ :=
  ((jointBlock p n).toOuterMeasure {z | c.dec (c.encX z.1, c.encY z.2) ≠ z}).toReal

/-- The average pair error probability is nonnegative. -/
theorem SlepianWolfCode.errProb_nonneg (c : SlepianWolfCode α β n M N) (p : PMF (α × β)) :
    0 ≤ c.errProb p :=
  ENNReal.toReal_nonneg

scoped grind_pattern SlepianWolfCode.errProb_nonneg => c.errProb p

/-- The average pair error probability is at most `1`. -/
theorem SlepianWolfCode.errProb_le_one (c : SlepianWolfCode α β n M N) (p : PMF (α × β)) :
    c.errProb p ≤ 1 := by
  simpa only [SlepianWolfCode.errProb, ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one (jointBlock p n) _)

scoped grind_pattern SlepianWolfCode.errProb_le_one => c.errProb p

/-- Swapping both sources and the code preserves the average pair error probability. -/
@[simp, scoped grind =]
theorem SlepianWolfCode.errProb_swap (c : SlepianWolfCode α β n M N) (p : PMF (α × β)) :
    c.swap.errProb (p.map Prod.swap) = c.errProb p := by
  rw [SlepianWolfCode.errProb, SlepianWolfCode.errProb, ← jointBlock_map_swap,
    PMF.toOuterMeasure_map_apply]
  congr 2
  ext ⟨x, y⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.swap_prod_mk, swap_encX, swap_encY,
    swap_dec, ne_eq]
  exact not_congr Prod.swap_eq_iff_eq_swap

/-! ### Uniform two-universality and finite random binning -/

/-- Uniformly random functions `X → Y` into any finite nonempty codomain form a two-universal hash
family (without requiring an additive group structure on `Y`). -/
private theorem isTwoUniversal_uniformOfFintype {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] :
    IsTwoUniversal (PMF.uniformOfFintype (X → Y)) id :=
  fun _ _ hne => (toOuterMeasure_uniformOfFintype_pi_eq_pair hne).le

open Classical in
/-- Unique-candidate binning decoder: returns the unique element of `T` hashing to `uv`, or the
fallback `z₀` if zero or multiple candidates match. -/
private noncomputable def binDecode {OutX OutY : Type*}
    (T : Finset (α × β)) (z₀ : α × β) (f : α → OutX) (g : β → OutY) (uv : OutX × OutY) :
    α × β :=
  if h : ∃! z, z ∈ T ∧ f z.1 = uv.1 ∧ g z.2 = uv.2 then h.choose else z₀

/-- If `binDecode` fails on `z`, then either `z ∉ T` or another element of `T` collides with `z`
in the first coordinate, the second coordinate, or both. -/
private theorem binDecode_ne_imp {OutX OutY : Type*}
    (T : Finset (α × β)) (z₀ : α × β) (f : α → OutX) (g : β → OutY) (z : α × β)
    (hne : binDecode T z₀ f g (f z.1, g z.2) ≠ z) :
    z ∉ T ∨
      (∃ x', (x', z.2) ∈ T ∧ x' ≠ z.1 ∧ f x' = f z.1) ∨
      (∃ y', (z.1, y') ∈ T ∧ y' ≠ z.2 ∧ g y' = g z.2) ∨
      (∃ z' ∈ T, z'.1 ≠ z.1 ∧ z'.2 ≠ z.2 ∧ f z'.1 = f z.1 ∧ g z'.2 = g z.2) := by
  by_contra h
  push Not at h
  obtain ⟨hzT, hX, hY, hXY⟩ := h
  have huniq : ∃! w, w ∈ T ∧ f w.1 = f z.1 ∧ g w.2 = g z.2 := by
    refine ⟨z, ⟨hzT, rfl, rfl⟩, fun ⟨x', y'⟩ ⟨hwT, hfx, hgy⟩ => ?_⟩
    by_cases hx : x' = z.1 <;> by_cases hy : y' = z.2
    · exact Prod.ext hx hy
    · exact absurd hgy (hY y' (hx ▸ hwT) hy)
    · exact absurd hfx (hX x' (hy ▸ hwT) hx)
    · exact absurd hgy (hXY (x', y') hwT hx hy hfx)
  apply hne
  simp only [binDecode, dite_eq_left huniq]
  exact (huniq.choose_spec.2 z ⟨hzT, rfl, rfl⟩).symm

open Classical in
/-- Pointwise indicator upper bound for `binDecode` failure at a fixed pair `z = (x, y)`. -/
private theorem binDecode_err_ind_le {OutX OutY : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset (α × β)) (z₀ : α × β) (f : α → OutX) (g : β → OutY) (z : α × β) :
    (if binDecode T z₀ f g (f z.1, g z.2) ≠ z then (1 : ℝ) else 0) ≤
      (if z ∉ T then 1 else 0) +
      (if ∃ x' ∈ (T.filter fun w => w.2 = z.2).image Prod.fst, x' ≠ z.1 ∧ f x' = f z.1
        then 1 else 0) +
      (if ∃ y' ∈ (T.filter fun w => w.1 = z.1).image Prod.snd, y' ≠ z.2 ∧ g y' = g z.2
        then 1 else 0) +
      ∑ w ∈ T.filter fun w => w.1 ≠ z.1 ∧ w.2 ≠ z.2,
        (if f w.1 = f z.1 then 1 else 0) * (if g w.2 = g z.2 then 1 else 0) := by
  have hs : 0 ≤ ∑ w ∈ T.filter fun w => w.1 ≠ z.1 ∧ w.2 ≠ z.2,
      (if f w.1 = f z.1 then (1 : ℝ) else 0) * (if g w.2 = g z.2 then 1 else 0) :=
    Finset.sum_nonneg fun _ _ => by positivity
  by_cases herr : binDecode T z₀ f g (f z.1, g z.2) ≠ z
  · rw [ite_eq_left herr]
    rcases binDecode_ne_imp T z₀ f g z herr with hz | ⟨x', hxT, hne, hfx⟩ |
        ⟨y', hyT, hne, hgy⟩ | ⟨w, hwT, hwx, hwy, hfw, hgw⟩
    · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
        (le_add_of_le_of_nonneg (ite_eq_left hz).ge (by positivity)) (by positivity)) hs
    · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity)
        (ite_eq_left ⟨x', Finset.mem_image.mpr
          ⟨(x', z.2), Finset.mem_filter.mpr ⟨hxT, rfl⟩, rfl⟩, hne, hfx⟩).ge) (by positivity)) hs
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity)
        (ite_eq_left ⟨y', Finset.mem_image.mpr
          ⟨(z.1, y'), Finset.mem_filter.mpr ⟨hyT, rfl⟩, rfl⟩, hne, hgy⟩).ge) hs
    · exact le_add_of_nonneg_of_le (by positivity)
        ((Finset.single_le_sum (fun _ _ => by positivity)
          (Finset.mem_filter.mpr ⟨hwT, hwx, hwy⟩)).trans_eq' (by simp [hfw, hgw]))
  · rw [ite_eq_right herr]
    positivity

open Classical in
/-- Expected collision indicator against a candidate set `S` with `|S| ≤ k`. -/
private theorem sum_collision_le {Seed Out Input : Type*} [Fintype Seed] [Fintype Out]
    {seed : PMF Seed} {hash : Seed → Input → Out} (hh : IsTwoUniversal seed hash)
    (S : Finset Input) (x : Input) {k : ℕ} (hk : S.card ≤ k) :
    (∑ s, (seed s).toReal * if ∃ y ∈ S, y ≠ x ∧ hash s y = hash s x then (1 : ℝ) else 0) ≤
      (k : ℝ) / Fintype.card Out := by
  have heq : (∑ s, (seed s).toReal *
      if ∃ y ∈ S, y ≠ x ∧ hash s y = hash s x then (1 : ℝ) else 0) =
      ∑ s, if ∃ y ∈ S, y ≠ x ∧ hash s y = hash s x then (seed s).toReal else 0 :=
    Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  rw [heq]
  exact (hh.collision_with_set_le S x).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_erase_le.trans hk)) (by positivity))

open Classical in
/-- Averaging the joint-collision term over independent two-universal hash seeds bounds it by
`|T| / (|OutX| * |OutY|)`. -/
private theorem sum_joint_collision_le {SeedX SeedY OutX OutY : Type*}
    [Fintype SeedX] [Fintype SeedY] [Fintype OutX] [Fintype OutY]
    {seedX : PMF SeedX} {hashX : SeedX → α → OutX} (hhX : IsTwoUniversal seedX hashX)
    {seedY : PMF SeedY} {hashY : SeedY → β → OutY} (hhY : IsTwoUniversal seedY hashY)
    (T : Finset (α × β)) (z : α × β) :
    (∑ sX, ∑ sY, (seedX sX).toReal * (seedY sY).toReal *
      ∑ w ∈ T.filter fun w => w.1 ≠ z.1 ∧ w.2 ≠ z.2,
        (if hashX sX w.1 = hashX sX z.1 then (1 : ℝ) else 0) *
          (if hashY sY w.2 = hashY sY z.2 then 1 else 0)) ≤
      (T.card : ℝ) / (Fintype.card OutX * Fintype.card OutY) := by
  calc
    _ = ∑ w ∈ T.filter fun w => w.1 ≠ z.1 ∧ w.2 ≠ z.2,
          (∑ sX, if hashX sX w.1 = hashX sX z.1 then (seedX sX).toReal else 0) *
            (∑ sY, if hashY sY w.2 = hashY sY z.2 then (seedY sY).toReal else 0) := by
        simp only [Finset.mul_sum]
        refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
        refine Finset.sum_congr rfl fun _ _ => ?_
        simp only [Finset.sum_mul]
        exact Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    _ ≤ ∑ _w ∈ T.filter fun w => w.1 ≠ z.1 ∧ w.2 ≠ z.2,
          (Fintype.card OutX : ℝ)⁻¹ * (Fintype.card OutY : ℝ)⁻¹ :=
        Finset.sum_le_sum fun _ hw =>
          have ⟨_, hwx, hwy⟩ := Finset.mem_filter.mp hw
          mul_le_mul (hhX.sum_ite_le hwx) (hhY.sum_ite_le hwy)
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_inv, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_filter_le T _)) (by positivity)

open Classical in
/-- Averaging `binDecode` failure at a fixed pair `z` over independent two-universal hash seeds. -/
private theorem sum_binDecode_err_le {SeedX SeedY OutX OutY : Type*}
    [DecidableEq α] [DecidableEq β]
    [Fintype SeedX] [Fintype SeedY] [Fintype OutX] [Fintype OutY]
    {seedX : PMF SeedX} {hashX : SeedX → α → OutX} (hhX : IsTwoUniversal seedX hashX)
    {seedY : PMF SeedY} {hashY : SeedY → β → OutY} (hhY : IsTwoUniversal seedY hashY)
    (T : Finset (α × β)) (z₀ : α × β) {A B : ℕ}
    (hA : ∀ y, (T.filter fun w => w.2 = y).card ≤ A)
    (hB : ∀ x, (T.filter fun w => w.1 = x).card ≤ B) (z : α × β) :
    (∑ sX, ∑ sY, (seedX sX).toReal * (seedY sY).toReal *
      (if binDecode T z₀ (hashX sX) (hashY sY) (hashX sX z.1, hashY sY z.2) ≠ z
        then (1 : ℝ) else 0)) ≤
      (if z ∉ T then 1 else 0) +
        (A : ℝ) / Fintype.card OutX + (B : ℝ) / Fintype.card OutY +
        (T.card : ℝ) / (Fintype.card OutX * Fintype.card OutY) := by
  refine (Finset.sum_le_sum fun sX _ => Finset.sum_le_sum fun sY _ =>
    mul_le_mul_of_nonneg_left (binDecode_err_ind_le T z₀ (hashX sX) (hashY sY) z)
      (by positivity)).trans ?_
  simp only [mul_add, Finset.sum_add_distrib]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_)
    (by convert sum_joint_collision_le hhX hhY T z)
  · simp only [← Finset.sum_mul, ← Finset.mul_sum, sum_toReal, one_mul, le_refl]
  · simp only [← Finset.sum_mul, ← Finset.mul_sum, sum_toReal, mul_one]
    convert sum_collision_le hhX _ z.1 (Finset.card_image_le.trans (hA z.2))
  · rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, sum_toReal, one_mul]
    convert sum_collision_le hhY _ z.2 (Finset.card_image_le.trans (hB z.1))

/-- **Finite random-binning lemma for independent two-universal hash families**: given a candidate
set `T` with fiber sizes bounded by `A` (first component per second) and `B` (second component per
first), averaging over independent two-universal hash seeds fixes a deterministic seed pair and
unique-candidate decoder with pair error at most
`Pr[(X, Y) ∉ T] + A / |OutX| + B / |OutY| + |T| / (|OutX| * |OutY|)`. -/
theorem exists_binning_code_of_isTwoUniversal
    {SeedX SeedY OutX OutY : Type*}
    [Finite α] [Finite β] [DecidableEq α] [DecidableEq β]
    [Finite SeedX] [Finite SeedY] [Fintype OutX] [Fintype OutY]
    (joint : PMF (α × β))
    {seedX : PMF SeedX} {hashX : SeedX → α → OutX} (hhX : IsTwoUniversal seedX hashX)
    {seedY : PMF SeedY} {hashY : SeedY → β → OutY} (hhY : IsTwoUniversal seedY hashY)
    (T : Finset (α × β)) {A B : ℕ}
    (hA : ∀ y, (T.filter fun z => z.2 = y).card ≤ A)
    (hB : ∀ x, (T.filter fun z => z.1 = x).card ≤ B) :
    ∃ (sX : SeedX) (sY : SeedY) (dec : OutX × OutY → α × β),
      (joint.toOuterMeasure {z | dec (hashX sX z.1, hashY sY z.2) ≠ z}).toReal ≤
        (joint.toOuterMeasure (T : Set (α × β))ᶜ).toReal +
          (A : ℝ) / Fintype.card OutX + (B : ℝ) / Fintype.card OutY +
          (T.card : ℝ) / (Fintype.card OutX * Fintype.card OutY) := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  let := Fintype.ofFinite SeedX
  let := Fintype.ofFinite SeedY
  obtain ⟨z₀, _⟩ := joint.support_nonempty
  let seedPair : PMF (SeedX × SeedY) := seedX.bind fun sX => seedY.map (sX, ·)
  let err (s : SeedX × SeedY) : ℝ :=
    (joint.toOuterMeasure {z |
      binDecode T z₀ (hashX s.1) (hashY s.2) (hashX s.1 z.1, hashY s.2 z.2) ≠ z}).toReal
  obtain ⟨⟨sX, sY⟩, -, hsle⟩ := exists_mem_support_le_expect seedPair err
  refine ⟨sX, sY, binDecode T z₀ (hashX sX) (hashY sY), hsle.trans ?_⟩
  set C : ℝ := (A : ℝ) / Fintype.card OutX + (B : ℝ) / Fintype.card OutY +
    (T.card : ℝ) / (Fintype.card OutX * Fintype.card OutY)
  calc expect seedPair err
      = ∑ z : α × β, (joint z).toReal *
          ∑ sX, ∑ sY, (seedX sX).toReal * (seedY sY).toReal *
            (if binDecode T z₀ (hashX sX) (hashY sY) (hashX sX z.1, hashY sY z.2) ≠ z
              then (1 : ℝ) else 0) := by
        rw [expect, Fintype.sum_prod_type]
        simp only [err, seedPair, bind_map_prodMk_apply, ENNReal.toReal_mul,
          toOuterMeasure_toReal_eq_sum_ite, Set.mem_ofPred_eq, Finset.mul_sum]
        refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ z : α × β, (joint z).toReal * ((if z ∉ T then (1 : ℝ) else 0) + C) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
          (by simpa only [C, add_assoc] using sum_binDecode_err_le hhX hhY T z₀ hA hB z)
          ENNReal.toReal_nonneg
    _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul,
          toOuterMeasure_toReal_eq_sum_ite, Set.mem_compl_iff, Finset.mem_coe, C, add_assoc]

/-- **Finite random-binning lemma**: for any joint `PMF` on finite alphabets, candidate set `T`
with fiber bounds `A, B`, and positive message counts `M, N`, there exist deterministic maps
`f : α → Fin M`, `g : β → Fin N`, and `dec : Fin M × Fin N → α × β` with pair error at most
`Pr[(X, Y) ∉ T] + A / M + B / N + |T| / (M * N)`. -/
theorem exists_binning_code
    [Finite α] [Finite β] [DecidableEq α] [DecidableEq β]
    (joint : PMF (α × β)) (T : Finset (α × β)) {A B M N : ℕ}
    (hA : ∀ y, (T.filter fun z => z.2 = y).card ≤ A)
    (hB : ∀ x, (T.filter fun z => z.1 = x).card ≤ B)
    (hM : 0 < M) (hN : 0 < N) :
    ∃ (f : α → Fin M) (g : β → Fin N) (dec : Fin M × Fin N → α × β),
      (joint.toOuterMeasure {z | dec (f z.1, g z.2) ≠ z}).toReal ≤
        (joint.toOuterMeasure (T : Set (α × β))ᶜ).toReal +
          (A : ℝ) / M + (B : ℝ) / N + (T.card : ℝ) / ((M : ℝ) * N) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  simpa only [id_eq, Fintype.card_fin] using exists_binning_code_of_isTwoUniversal joint
    (isTwoUniversal_uniformOfFintype (X := α) (Y := Fin M))
    (isTwoUniversal_uniformOfFintype (X := β) (Y := Fin N)) T hA hB

/-! ### Finite Fano converses -/

/-- **Finite joint converse** (Fano's inequality and additivity of i.i.d. entropy):
`n H(X, Y) ≤ log₂ M + log₂ N + 1 + Pe * n log₂ (|α| * |β|)`. -/
theorem SlepianWolfCode.mul_entropy_le [Fintype α] [Fintype β]
    (p : PMF (α × β)) (c : SlepianWolfCode α β n M N) :
    (n : ℝ) * entropy p ≤
      Real.logb 2 M + Real.logb 2 N + 1 +
        c.errProb p * ((n : ℝ) * Real.logb 2 (Fintype.card α * Fintype.card β)) := by
  obtain ⟨⟨a₀, b₀⟩, _⟩ := p.support_nonempty
  have : Nonempty α := ⟨a₀⟩
  have : Nonempty β := ⟨b₀⟩
  let J := jointBlock p n
  let obs : (Fin n → α) × (Fin n → β) → Fin M × Fin N := fun z => (c.encX z.1, c.encY z.2)
  have hchain :
      entropy J = entropy (J.map obs) + conditionalEntropy (J.map fun z => (obs z, z)) := by
    rw [conditionalEntropy,
      entropy_map_of_injective J (f := fun z => (obs z, z)) fun _ _ h => congrArg Prod.snd h,
      PMF.map_comp]
    change entropy J = entropy (J.map obs) + (entropy J - entropy (J.map obs))
    ring
  have hobs : entropy (J.map obs) ≤ Real.logb 2 M + Real.logb 2 N := by
    refine (entropy_le_log_card (J.map obs)).trans_eq ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
      Real.logb_mul (Nat.cast_ne_zero.mpr c.msgX_pos.ne') (Nat.cast_ne_zero.mpr c.msgY_pos.ne')]
  have hfano := conditionalEntropy_le_one_add_mul_logb (J.map fun z => (obs z, z)) c.dec
  have herr : ((J.map fun z => (obs z, z)).toOuterMeasure {w | c.dec w.1 ≠ w.2}).toReal =
      c.errProb p := by
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  have hcard : Real.logb 2 (Fintype.card ((Fin n → α) × (Fin n → β))) =
      (n : ℝ) * Real.logb 2 (Fintype.card α * Fintype.card β) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← mul_pow,
      Nat.cast_pow, Nat.cast_mul, Real.logb_pow]
  rw [herr, hcard] at hfano
  have hent : entropy J = (n : ℝ) * entropy p := entropy_jointBlock p n
  linarith

/-- **Finite first-source converse** (supplying `Y^n` as side information to Fano's inequality):
`n H(X | Y) ≤ log₂ M + 1 + Pe * n log₂ |α|`. -/
theorem SlepianWolfCode.mul_conditionalEntropy_swap_le [Fintype α] [Finite β]
    (p : PMF (α × β)) (c : SlepianWolfCode α β n M N) :
    (n : ℝ) * conditionalEntropy (p.map Prod.swap) ≤
      Real.logb 2 M + 1 + c.errProb p * ((n : ℝ) * Real.logb 2 (Fintype.card α)) := by
  obtain ⟨⟨a₀, _⟩, _⟩ := p.support_nonempty
  have : Nonempty α := ⟨a₀⟩
  let J := jointBlock p n
  have hsplit := conditionalEntropy_le_add_conditionalEntropy J Prod.snd (fun z => c.encX z.1)
    Prod.fst
  have hlhs : conditionalEntropy (J.map fun z => (z.2, z.1)) =
      (n : ℝ) * conditionalEntropy (p.map Prod.swap) := by
    change conditionalEntropy ((jointBlock p n).map Prod.swap) = _
    rw [jointBlock_map_swap, conditionalEntropy_jointBlock]
  have hmsg : conditionalEntropy (J.map fun z => (z.2, c.encX z.1)) ≤ Real.logb 2 M := by
    simpa only [Fintype.card_fin] using
      conditionalEntropy_le_log_card (J.map fun z => (z.2, c.encX z.1))
  let est : (Fin n → β) × Fin M → (Fin n → α) := fun ym => (c.dec (ym.2, c.encY ym.1)).1
  have hfano := conditionalEntropy_le_one_add_mul_logb
    (J.map fun z => ((z.2, c.encX z.1), z.1)) est
  have herr : ((J.map fun z => ((z.2, c.encX z.1), z.1)).toOuterMeasure
      {w | est w.1 ≠ w.2}).toReal ≤ c.errProb p := by
    rw [PMF.toOuterMeasure_map_apply, SlepianWolfCode.errProb]
    refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (J.toOuterMeasure.mono fun z hz => ?_)
    exact fun heq => hz (congrArg Prod.fst heq)
  have hcard : Real.logb 2 (Fintype.card (Fin n → α)) = (n : ℝ) * Real.logb 2 (Fintype.card α) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow]
  have hlog_nonneg : 0 ≤ (n : ℝ) * Real.logb 2 (Fintype.card α) :=
    mul_nonneg n.cast_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos))
  rw [hcard] at hfano
  linarith [mul_le_mul_of_nonneg_right herr hlog_nonneg]

/-- **Finite second-source converse** (from `mul_conditionalEntropy_swap_le` via `c.swap`):
`n H(Y | X) ≤ log₂ N + 1 + Pe * n log₂ |β|`. -/
theorem SlepianWolfCode.mul_conditionalEntropy_le [Finite α] [Fintype β]
    (p : PMF (α × β)) (c : SlepianWolfCode α β n M N) :
    (n : ℝ) * conditionalEntropy p ≤
      Real.logb 2 N + 1 + c.errProb p * ((n : ℝ) * Real.logb 2 (Fintype.card β)) := by
  simpa only [SlepianWolfCode.errProb_swap, map_map_eq_self p Prod.swap_swap] using
    c.swap.mul_conditionalEntropy_swap_le (p.map Prod.swap)

/-! ### Achievability, the Slepian-Wolf region, and the asymptotic converse -/

/-- Rate pair `(R_X, R_Y)` (in bits per symbol) is achievable for i.i.d. draws from `p` if there
exist deterministic separate-encoder codes with positive message counts `M n, N n`, extended-real
limsups of `(1 / n) log₂ M n` and `(1 / n) log₂ N n` at most `R_X` and `R_Y`, and average pair
error tending to `0`. -/
@[expose] def SlepianWolfAchievable (p : PMF (α × β)) (R_X R_Y : ℝ) : Prop :=
  ∃ (M N : ℕ → ℕ) (c : ∀ n, SlepianWolfCode α β n (M n) (N n)),
    (∀ n, 0 < M n) ∧ (∀ n, 0 < N n) ∧
    Filter.limsup (fun n : ℕ => ((Real.logb 2 (M n) / n : ℝ) : EReal)) Filter.atTop ≤
      (R_X : EReal) ∧
    Filter.limsup (fun n : ℕ => ((Real.logb 2 (N n) / n : ℝ) : EReal)) Filter.atTop ≤
      (R_Y : EReal) ∧
    Filter.Tendsto (fun n => (c n).errProb p) Filter.atTop (nhds 0)

/-- The set of achievable Slepian-Wolf rate pairs. -/
@[expose] def slepianWolfAchievableRegion (p : PMF (α × β)) : Set (ℝ × ℝ) :=
  {R | SlepianWolfAchievable p R.1 R.2}

/-- Membership in `slepianWolfAchievableRegion p` is achievability of the rate pair. -/
@[simp, scoped grind =]
theorem mem_slepianWolfAchievableRegion (p : PMF (α × β)) (R : ℝ × ℝ) :
    R ∈ slepianWolfAchievableRegion p ↔ SlepianWolfAchievable p R.1 R.2 :=
  Iff.rfl

/-- The Slepian-Wolf rate region ([CoverThomas2006], Theorem 15.4.1):
`R_X ≥ H(X | Y)`, `R_Y ≥ H(Y | X)`, `R_X + R_Y ≥ H(X, Y)`, in bits per symbol. -/
@[expose] def slepianWolfRegion [Finite α] [Finite β] (p : PMF (α × β)) : Set (ℝ × ℝ) :=
  {R | conditionalEntropy (p.map Prod.swap) ≤ R.1 ∧
       conditionalEntropy p ≤ R.2 ∧
       entropy p ≤ R.1 + R.2}

/-- Membership in `slepianWolfRegion p` unfolds to the three Slepian-Wolf rate inequalities. -/
@[simp, scoped grind =]
theorem mem_slepianWolfRegion [Finite α] [Finite β] (p : PMF (α × β)) (R : ℝ × ℝ) :
    R ∈ slepianWolfRegion p ↔
      conditionalEntropy (p.map Prod.swap) ≤ R.1 ∧
      conditionalEntropy p ≤ R.2 ∧
      entropy p ≤ R.1 + R.2 :=
  Iff.rfl

/-- The Slepian-Wolf rate region is closed in `ℝ × ℝ`. -/
theorem isClosed_slepianWolfRegion [Finite α] [Finite β] (p : PMF (α × β)) :
    IsClosed (slepianWolfRegion p) := by
  have h1 : IsClosed {R : ℝ × ℝ | conditionalEntropy (p.map Prod.swap) ≤ R.1} :=
    isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {R : ℝ × ℝ | conditionalEntropy p ≤ R.2} :=
    isClosed_le continuous_const continuous_snd
  have h3 : IsClosed {R : ℝ × ℝ | entropy p ≤ R.1 + R.2} :=
    isClosed_le continuous_const (continuous_fst.add continuous_snd)
  exact h1.inter (h2.inter h3)

/-- An `EReal`-valued `limsup` of a real-valued family is at most a finite real `R` iff the values
are eventually at most `R + ε` for every `ε > 0`. -/
private theorem limsup_coe_le_iff {ι : Type*} {l : Filter ι} (u : ι → ℝ) (R : ℝ) :
    Filter.limsup (fun i => (u i : EReal)) l ≤ (R : EReal) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, u i ≤ R + ε := by
  rw [Filter.limsup_le_iff']
  constructor
  · intro h ε hε
    simpa only [EReal.coe_le_coe_iff] using
      h ((R + ε : ℝ) : EReal) (EReal.coe_lt_coe_iff.mpr (by linarith))
  · intro h b hb
    cases b using EReal.rec with
    | bot => exact absurd hb (not_lt_of_ge bot_le)
    | top => exact Filter.Eventually.of_forall fun _ => le_top
    | coe r =>
      have hR : R < r := EReal.coe_lt_coe_iff.mp hb
      filter_upwards [h (r - R) (by linarith)] with i hi
      exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- **Converse of the Slepian-Wolf theorem** ([CoverThomas2006], Theorem 15.4.1, converse):
every achievable rate pair satisfies `R_X ≥ H(X | Y)`, `R_Y ≥ H(Y | X)`, and
`R_X + R_Y ≥ H(X, Y)`. -/
theorem SlepianWolfAchievable.mem_slepianWolfRegion [Finite α] [Finite β] {p : PMF (α × β)}
    {R_X R_Y : ℝ} (h : SlepianWolfAchievable p R_X R_Y) :
    (R_X, R_Y) ∈ slepianWolfRegion p := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  obtain ⟨⟨a₀, b₀⟩, _⟩ := p.support_nonempty
  have : Nonempty α := ⟨a₀⟩
  have : Nonempty β := ⟨b₀⟩
  obtain ⟨M, N, c, -, -, hRX, hRY, herr⟩ := h
  set Lα : ℝ := Real.logb 2 (Fintype.card α)
  set Lβ : ℝ := Real.logb 2 (Fintype.card β)
  set L : ℝ := Real.logb 2 (Fintype.card α * Fintype.card β)
  have hLα0 : 0 ≤ Lα := Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos)
  have hLβ0 : 0 ≤ Lβ := Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos)
  have hL_eq : L = Lα + Lβ := by
    simpa only [L, Lα, Lβ] using Real.logb_mul
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hstep : ∀ δ : ℝ, 0 < δ →
      conditionalEntropy (p.map Prod.swap) ≤ R_X + δ ∧
      conditionalEntropy p ≤ R_Y + δ ∧
      entropy p ≤ R_X + R_Y + δ := by
    intro δ hδ
    set ε : ℝ := δ / (3 + L)
    have hε : 0 < ε := div_pos hδ (by linarith)
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        Real.logb 2 (M n) / n ≤ R_X + ε ∧
        Real.logb 2 (N n) / n ≤ R_Y + ε ∧
        (c n).errProb p < ε ∧
        max 1 ⌈ε⁻¹⌉₊ ≤ n :=
      (((limsup_coe_le_iff _ R_X).mp hRX ε hε).and (((limsup_coe_le_iff _ R_Y).mp hRY ε hε).and
        ((herr.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop (max 1 ⌈ε⁻¹⌉₊)))))
    obtain ⟨n, hMn, hNn, hpe, hn⟩ := hev.exists
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_left 1 _).trans hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hinv : (1 : ℝ) / n ≤ ε := by
      have hceil : ε⁻¹ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hn)
      rw [one_div, inv_le_comm₀ hn0 hε]
      exact hceil
    have h1 := (le_div_iff₀' hn0).mpr ((c n).mul_conditionalEntropy_swap_le p)
    have h2 := (le_div_iff₀' hn0).mpr ((c n).mul_conditionalEntropy_le p)
    have h3 := (le_div_iff₀' hn0).mpr ((c n).mul_entropy_le p)
    simp only [add_div, mul_div_assoc, mul_div_cancel_left₀ _ hn0.ne'] at h1 h2 h3
    have hεδ : 3 * ε + ε * L = δ := by
      simp only [ε]
      field_simp [show (3 + L : ℝ) ≠ 0 by linarith]
    exact ⟨by nlinarith [mul_le_mul hpe.le (show Lα ≤ L by linarith) hLα0 hε.le],
           by nlinarith [mul_le_mul hpe.le (show Lβ ≤ L by linarith) hLβ0 hε.le],
           by nlinarith [mul_le_mul_of_nonneg_right hpe.le (show 0 ≤ L by linarith)]⟩
  exact ⟨le_of_forall_pos_le_add fun δ hδ => (hstep δ hδ).left,
         le_of_forall_pos_le_add fun δ hδ => (hstep δ hδ).right.left,
         le_of_forall_pos_le_add fun δ hδ => (hstep δ hδ).right.right⟩

/-! ### Checked boundary witnesses -/

-- Non-vacuity: the constant source achieves `(0, 0)` with zero error and `M n = N n = 1`.
private example : SlepianWolfAchievable (PMF.pure (false, false)) 0 0 := by
  refine ⟨fun _ => 1, fun _ => 1,
    fun _ => ⟨fun _ => 0, fun _ => 0, fun _ => (fun _ => false, fun _ => false)⟩,
    fun _ => Nat.one_pos, fun _ => Nat.one_pos, ?_, ?_, ?_⟩
  · exact (limsup_coe_le_iff _ 0).mpr fun ε hε =>
      Filter.Eventually.of_forall fun n => by simp [Real.logb_one, hε.le]
  · exact (limsup_coe_le_iff _ 0).mpr fun ε hε =>
      Filter.Eventually.of_forall fun n => by simp [Real.logb_one, hε.le]
  · have herr0 : ∀ n,
        (⟨fun _ => 0, fun _ => 0, fun _ => (fun _ => false, fun _ => false)⟩ :
          SlepianWolfCode Bool Bool n 1 1).errProb (PMF.pure (false, false)) = 0 := by
      intro n
      rw [SlepianWolfCode.errProb, ENNReal.toReal_eq_zero_iff]
      refine Or.inl ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr ?_)
      rw [Set.disjoint_left]
      intro ⟨x, y⟩ hsupp hne
      rw [PMF.mem_support_iff, jointBlock_apply, PMF.iid_apply] at hsupp
      apply hne
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · have hi : PMF.pure (false, false) (x i, y i) ≠ 0 :=
          fun h0 => hsupp (Finset.prod_eq_zero (Finset.mem_univ i) h0)
        exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hi)).1.symm
      · have hi : PMF.pure (false, false) (x i, y i) ≠ 0 :=
          fun h0 => hsupp (Finset.prod_eq_zero (Finset.mem_univ i) h0)
        exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hi)).2.symm
    simpa only [herr0] using (tendsto_const_nhds (x := (0 : ℝ)))

-- Negative rates are rejected (no `ENNReal` clamping at `0`).
private example : ¬ SlepianWolfAchievable (PMF.pure (false, false)) (-1) 2 := fun h => by
  have hmem := h.mem_slepianWolfRegion
  simp only [mem_slepianWolfRegion] at hmem
  linarith [conditionalEntropy_nonneg ((PMF.pure (false, false)).map Prod.swap)]

-- Asymmetry boundary witness: for `(B, ())` with a fair bit `B`, `(0, 1)` is NOT achievable,
-- verifying that `H(X | Y) = conditionalEntropy (p.map Prod.swap) = 1` rather than `0`.
private example :
    ¬ SlepianWolfAchievable ((PMF.uniformOfFintype Bool).map fun b => (b, ())) 0 1 := fun h => by
  have hmem := h.mem_slepianWolfRegion
  simp only [mem_slepianWolfRegion] at hmem
  have hswap : ((PMF.uniformOfFintype Bool).map fun b => (b, ())).map Prod.swap =
      (PMF.uniformOfFintype Bool).map ((), ·) :=
    map_map_eq_map _ fun _ => rfl
  have hH : conditionalEntropy (((PMF.uniformOfFintype Bool).map fun b => (b, ())).map Prod.swap) =
      1 := by
    rw [hswap, conditionalEntropy_map_const, entropy_uniform]
    norm_num
  linarith

-- Unbounded rate sequences (`M n = 2 ^ (n ^ 2)`) do not falsely achieve rate `0` under the
-- `EReal`-valued `limsup`.
private example :
    ¬ Filter.limsup
        (fun n : ℕ => ((Real.logb 2 ((2 ^ (n ^ 2) : ℕ) : ℝ) / n : ℝ) : EReal)) Filter.atTop ≤
      (0 : EReal) := fun h => by
  obtain ⟨n, hn2, hle⟩ :=
    ((eventually_ge_atTop 2).and ((limsup_coe_le_iff _ 0).mp h 1 zero_lt_one)).exists
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hval : Real.logb 2 ((2 ^ (n ^ 2) : ℕ) : ℝ) / n = n := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
      Nat.cast_pow, sq, mul_div_cancel_right₀ _ hn0]
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  linarith

end Cslib.Probability.Coding
