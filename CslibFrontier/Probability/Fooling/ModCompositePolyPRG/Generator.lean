/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Fooling.ModCompositePolyPRG.FourierGrowth
public import CslibFrontier.Probability.PMF
public import CslibFrontier.Probability.SmallBias.Modular
import CslibFrontier.Foundations.Algebra.BigOperators.Intervals
import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.ComplexExpect
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.StatisticalDistance.UniformMod
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary-seeded PRG for degree-`d` modular polynomials

Original clean-room formalization of a binary-seeded pseudorandom generator construction after the
public ECCC TR26-251 abstract of Lee, Lovett, Nareddy, and Viola [LeeLovettNareddyViola2026]: for
every modulus `m ≥ 2` (prime or composite), prime alphabet `r ≤ m.minFac` (in particular `r = 2`),
degree `d`, length `n`, and accuracy parameter `K`, constructs a binary-seeded generator

```
  modPolyPRG : BitString (modPolyPRGSeedLen r m d n K) → (Fin n → ZMod r)
```

whose uniform pushforward `(1 / 2) ^ K`-fools `x ↦ ZMod.stdAddChar (P x)` for every
`P ∈ modLowDegree r m (Fin n) d`, with seed length

```
  modPolyPRGSeedLen r m d n K ≤ 2 ^ (10 * m ^ 2 * d) * (Nat.clog 2 (n + 1) + K + 4),
```

giving `2 ^ (O(d * m ^ 2)) * log(n / ε)` seed bits. Both `smallBiasModGen` and `modPolyPRG` are
defined noncomputably using `Module.finBasisOfFinrankEq` and `Fintype.equivOfCardEq` on
`GaloisField p s` (matching `ViolaLowDegree.violaGen`: machine-level polynomial-time
constructibility / `ComputableInPolyTime` requires explicit finite-field arithmetic and is not
certified here).

## Proof architecture

1. **Binary-seeded small-bias generators over `Fin n → ZMod p`** (`smallBiasModGen`):
   instantiates `Cslib.Probability.poweringField` (`SmallBias.Modular`) on `GaloisField p s` and
   samples the uniform field pair `(x, y) ∈ F × F` from binary bits via modular reduction
   (`Cslib.Probability.PMF.dist_map_natCast_uniformOfFintype_le_div`), using
   `O(p * (log n + K))` bits for `(1 / 2) ^ K`-bias.
2. **Modulus reduction for PRGs** (`modulus_reduction_foolsPhase`): delegates to
   `Cslib.Probability.viola_iter_foolsPhase` (`SmallBias.Modular`) to show that adding `d`
   independent `λ`-biased distributions over `ZMod p` to a distribution `Y` that `λ`-fools
   `modLowDegree p (m / p) ι (d * (p - 1))` yields a `(16 * λ ^ (1 / 2 ^ d))`-fooling distribution
   for `modLowDegree p m ι d`.
3. **Domain reduction for PRGs** (`domain_reduction_foolsPhase`): by the Fourier growth bound
   (`levelOneNorm_modLowDegree_le`), adding `t = p * (2 * m ^ 2 * d + 1)` independent truncated
   uniform draws `truncMod p r ∘ U_j` to a `(1 / 2) ^ (K + 1)`-biased distribution over `ZMod r`
   gives `(1 / 2) ^ (K + 1)` error. A `t`-step hybrid argument replaces each `U_j` with a PRG
   fooling `modLowDegree p m ι (d * (p - 1))`.
4. **Well-founded recursion** (`modPolyPRGSeedLen`, `modPolyPRG`): alternates domain reduction
   (`r < m.minFac ↦ m.minFac`) and modulus reduction (`m ↦ m / m.minFac`), terminating by
   `2 * m + (if r < m.minFac then 1 else 0)`.

## Main definitions

* `Cslib.Probability.ModCompositePolyPRG.smallBiasModSeedLen`,
  `Cslib.Probability.ModCompositePolyPRG.smallBiasModGen`: noncomputable binary-seeded small-bias
  generator over `Fin n → ZMod p` (polynomial-time constructibility is not certified here).
* `Cslib.Probability.ModCompositePolyPRG.modPolyPRGSeedLen`,
  `Cslib.Probability.ModCompositePolyPRG.modPolyPRG`: recursive binary-seeded PRG (noncomputable;
  polynomial-time constructibility is not certified here).

## Main results

* `Cslib.Probability.ModCompositePolyPRG.isModSmallBias_smallBiasModGen`,
  `Cslib.Probability.ModCompositePolyPRG.smallBiasModSeedLen_le`: small-bias guarantee and seed
  length for `smallBiasModGen`.
* `Cslib.Probability.ModCompositePolyPRG.modulus_reduction_foolsPhase`: modulus reduction for PRGs.
* `Cslib.Probability.ModCompositePolyPRG.smallBias_add_truncNoise_foolsPhase`,
  `Cslib.Probability.ModCompositePolyPRG.domain_reduction_foolsPhase`: Fourier-growth noise and
  domain reduction for PRGs.
* `Cslib.Probability.ModCompositePolyPRG.modPolyPRG_foolsPhase`: PRG fooling theorem.
* `Cslib.Probability.ModCompositePolyPRG.modPolyPRGSeedLen_minFac_le`,
  `Cslib.Probability.ModCompositePolyPRG.modPolyPRGSeedLen_le`:
  `2 ^ (O(d * m ^ 2)) * (log n + K)` seed-length bounds.

## References

* [C. H. Lee, S. Lovett, T. Nareddy, E. Viola, *Pseudorandom Bits for Low-Degree Modular
  Polynomials*][LeeLovettNareddyViola2026], ECCC TR26-251 (2026).
-/

public section

namespace Cslib.Probability.ModCompositePolyPRG

open Finset Cslib.Fourier Cslib.Probability Cslib.Probability.PMF
open Cslib.BitString hiding fourierCoeff
open scoped BigOperators ComplexConjugate Cslib.Probability.PMF

/-! ### 1. Binary-seeded small-bias generator over `Fin n → ZMod p` -/

/-- Extension degree `s` over `𝔽_p` for `(1 / 2) ^ (K + 1)`-biased powering on `n` coordinates. -/
private def smallBiasExtDeg (n K : ℕ) : ℕ :=
  Nat.clog 2 (n + 1) + K + 1

/-- Binary seed length for `(1 / 2) ^ K`-biased generator on `Fin n → ZMod p`. -/
def smallBiasModSeedLen (p n K : ℕ) : ℕ :=
  2 * smallBiasExtDeg n K * Nat.clog 2 (p + 1) + K + 2

/-- Binary-seeded `(1 / 2) ^ K`-biased generator over `Fin n → ZMod p` for prime `p`
(defined noncomputably via `Module.finBasisOfFinrankEq` and `Fintype.equivOfCardEq` on
`GaloisField p s`; polynomial-time constructibility is not certified here). -/
noncomputable def smallBiasModGen (p n K : ℕ) [Fact p.Prime] :
    BitString (smallBiasModSeedLen p n K) → (Fin n → ZMod p) :=
  let s := smallBiasExtDeg n K
  have hs : s ≠ 0 := by simp [s, smallBiasExtDeg]
  let F := GaloisField p s
  letI : Fintype F := Fintype.ofFinite F
  have hrank : Module.finrank (ZMod p) F = s := GaloisField.finrank p hs
  let coords : F ≃ₗ[ZMod p] (Fin s → ZMod p) :=
    (Module.finBasisOfFinrankEq (ZMod p) F hrank).equivFun
  let M := Fintype.card (F × F)
  haveI : NeZero M := ⟨Fintype.card_pos.ne'⟩
  let eFF : ZMod M ≃ F × F := Fintype.equivOfCardEq (ZMod.card M)
  let eBit : BitString (smallBiasModSeedLen p n K) ≃ Fin (2 ^ smallBiasModSeedLen p n K) :=
    Fintype.equivFinOfCardEq (by simp)
  fun seed => poweringField coords n (eFF ((eBit seed).val : ZMod M))

private theorem div_le_half_pow_of_mul_le {a b k : ℕ} (hb : 0 < b) (h : a * 2 ^ k ≤ b) :
    (a : ℝ) / (b : ℝ) ≤ (1 / 2 : ℝ) ^ k := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hR : (a : ℝ) * (2 : ℝ) ^ k ≤ (b : ℝ) := by exact_mod_cast h
  rw [one_div, inv_pow, div_le_iff₀ hbR, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact hR

/-- `smallBiasModGen p n K` produces a `(1 / 2) ^ K`-biased distribution on `Fin n → ZMod p`. -/
theorem isModSmallBias_smallBiasModGen (p n K : ℕ) [Fact p.Prime] :
    IsModSmallBias p ((1 / 2 : ℝ) ^ K)
      ((PMF.uniformOfFintype (BitString (smallBiasModSeedLen p n K))).map
        (smallBiasModGen p n K)) := by
  classical
  let s := smallBiasExtDeg n K
  have hs : s ≠ 0 := by simp [s, smallBiasExtDeg]
  let F := GaloisField p s
  let : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p ^ s := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p s hs]
  let coords : F ≃ₗ[ZMod p] (Fin s → ZMod p) :=
    (Module.finBasisOfFinrankEq (ZMod p) F (GaloisField.finrank p hs)).equivFun
  let M := Fintype.card (F × F)
  have hM_eq : M = p ^ (2 * s) := by
    simp only [M, Fintype.card_prod, hcardF, ← pow_add, two_mul]
  have : NeZero M := ⟨Fintype.card_pos.ne'⟩
  let b := smallBiasModSeedLen p n K
  have : NeZero (2 ^ b) := ⟨by positivity⟩
  let eFF : ZMod M ≃ F × F := Fintype.equivOfCardEq (ZMod.card M)
  let eBit : BitString b ≃ Fin (2 ^ b) := Fintype.equivFinOfCardEq (by simp)
  let Dseed : PMF (F × F) :=
    ((PMF.uniformOfFintype (Fin (2 ^ b))).map fun u : Fin (2 ^ b) => (u.val : ZMod M)).map eFF
  have hmap_eq :
      (PMF.uniformOfFintype (BitString b)).map (smallBiasModGen p n K) =
        Dseed.map (poweringField coords n) := by
    simp only [Dseed, pmf_norm]
    relabel_uniform eBit
  have hdist_seed : dist Dseed (PMF.uniformOfFintype (F × F)) ≤ (M : ℝ) / (2 : ℝ) ^ b := by
    rw [← uniformOfFintype_map_equiv eFF]
    exact (dist_map_le _ _ eFF).trans
      (by simpa using dist_map_natCast_uniformOfFintype_le_div (2 ^ b) M)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hM_div : (M : ℝ) / (2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ (K + 2) := by
    have hM_le : M * 2 ^ (K + 2) ≤ 2 ^ b := by
      have hp_clog := Nat.le_trans (Nat.le_succ p) (Nat.le_pow_clog (b := 2) (by decide) (p + 1))
      rw [hM_eq]
      calc p ^ (2 * s) * 2 ^ (K + 2)
          ≤ (2 ^ Nat.clog 2 (p + 1)) ^ (2 * s) * 2 ^ (K + 2) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp_clog _)
        _ = 2 ^ b := by
            rw [← pow_mul, mul_comm (Nat.clog 2 (p + 1)), ← pow_add]
            exact congrArg (2 ^ ·) (by dsimp only [b, smallBiasModSeedLen]; ring)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      div_le_half_pow_of_mul_le (Nat.two_pow_pos b) hM_le
  have hpow_div : ((n - 1 : ℕ) : ℝ) / Fintype.card F ≤ (1 / 2 : ℝ) ^ (K + 1) := by
    have hn_clog :=
      Nat.le_trans (by omega : n - 1 ≤ n + 1) (Nat.le_pow_clog (b := 2) (by decide) (n + 1))
    have hle : (n - 1) * 2 ^ (K + 1) ≤ Fintype.card F := by
      rw [hcardF]
      calc (n - 1) * 2 ^ (K + 1) ≤ 2 ^ Nat.clog 2 (n + 1) * 2 ^ (K + 1) :=
            Nat.mul_le_mul_right _ hn_clog
        _ = 2 ^ s := by rw [← pow_add]; simp [s, smallBiasExtDeg, add_assoc]
        _ ≤ p ^ s := Nat.pow_le_pow_left hp2 s
    exact div_le_half_pow_of_mul_le Fintype.card_pos hle
  intro α hα
  rw [hmap_eq, sum_map_mul_complex]
  have hdiff := norm_sum_toReal_mul_sub_le_two_mul_dist Dseed (PMF.uniformOfFintype (F × F))
    (fun z => zmodPiChar α (poweringField coords n z))
    (fun z => (AddChar.norm_apply (zmodPiChar α) _).le)
  have hbase := ((isFieldSmallBias_iff_isModSmallBias p _ _).mp
    (isFieldSmallBias_poweringField coords n)) α hα
  rw [sum_map_mul_complex] at hbase
  have htri := norm_add_le
    ((∑ a : F × F, ((Dseed a).toReal : ℂ) * zmodPiChar α (poweringField coords n a)) -
      ∑ a : F × F, (((PMF.uniformOfFintype (F × F)) a).toReal : ℂ) *
        zmodPiChar α (poweringField coords n a))
    (∑ a : F × F, (((PMF.uniformOfFintype (F × F)) a).toReal : ℂ) *
      zmodPiChar α (poweringField coords n a))
  rw [sub_add_cancel] at htri
  have hpow_half : (2 : ℝ) * (1 / 2 : ℝ) ^ (K + 2) + (1 / 2 : ℝ) ^ (K + 1) = (1 / 2 : ℝ) ^ K := by
    rw [pow_succ, pow_succ]
    ring
  linarith [htri, hdiff, hdist_seed, hM_div, hbase, hpow_div]

private theorem clog_two_add_one_le {p : ℕ} (hp : 1 ≤ p) : Nat.clog 2 (p + 1) ≤ p := by
  have hle : p + 1 ≤ 2 ^ p := by
    induction p with
    | zero => omega
    | succ k ih =>
      rcases le_or_gt 1 k with hk | hk
      · have := ih hk
        rw [pow_succ]
        omega
      · have hk0 : k = 0 := by omega
        subst hk0
        norm_num
  exact Nat.clog_le_of_le_pow hle

/-- Seed-length upper bound `smallBiasModSeedLen p n K ≤ 3 * p * (⌈log₂(n + 1)⌉ + K + 2)`
for all `1 ≤ p`. -/
theorem smallBiasModSeedLen_le {p : ℕ} (hp : 1 ≤ p) (n K : ℕ) :
    smallBiasModSeedLen p n K ≤ 3 * p * (Nat.clog 2 (n + 1) + K + 2) := by
  have hc : Nat.clog 2 (p + 1) ≤ p := clog_two_add_one_le hp
  dsimp only [smallBiasModSeedLen, smallBiasExtDeg]
  nlinarith

/-! ### 2. Modulus reduction for PRGs -/

/-- **Modulus reduction for PRGs** (original clean-room proof after the abstract of
[LeeLovettNareddyViola2026]):
for nonzero `m = p * m'` (`p = m.minFac`, `1 ≤ p`, `1 ≤ m'`), set `K' = (K + 4) * 2 ^ d`. If `Y`
`((1 / 2) ^ K')`-fools `e_{m'}(modLowDegree p m' ι (d * (p - 1)))` and `S_0, …, S_{d-1}` are
`((1 / 2) ^ K')`-biased on `ι → ZMod p`, then `modBindAdd (modSumDist S) Y`
`((1 / 2) ^ K)`-fools `e_m(modLowDegree p m ι d)`. -/
theorem modulus_reduction_foolsPhase {m p m' : ℕ} [NeZero m] [NeZero p] [NeZero m']
    (hp : p = m.minFac) (hmp : m = p * m') {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d K : ℕ} {Y : PMF (ι → ZMod p)} {S : Fin d → PMF (ι → ZMod p)}
    (hY : ∀ R ∈ modLowDegree p m' ι (d * (p - 1)),
      FoolsPhase Y ((1 / 2 : ℝ) ^ ((K + 4) * 2 ^ d)) (fun x => ZMod.stdAddChar (R x)))
    (hS : ∀ j : Fin d, IsModSmallBias p ((1 / 2 : ℝ) ^ ((K + 4) * 2 ^ d)) (S j))
    {P : (ι → ZMod p) → ZMod m} (hP : P ∈ modLowDegree p m ι d) :
    FoolsPhase (modBindAdd (modSumDist S) Y) ((1 / 2 : ℝ) ^ K)
      (fun x => ZMod.stdAddChar (P x)) := by
  by_cases hm : 2 ≤ m
  · let lam : ℝ := (1 / 2 : ℝ) ^ ((K + 4) * 2 ^ d)
    let ℱ : Fin (d + 1) → Set ((ι → ZMod p) → ℂ) := fun t =>
      {G | ∃ (k : ℕ) (_ : k + t.val = d) (y : Fin k → ι → ZMod p) (z : ι → ZMod p),
        G = fun x => ZMod.stdAddChar (iterAddDeriv y P (x + z))}
    have hnorm : ∀ t (G : (ι → ZMod p) → ℂ), G ∈ ℱ t → ∀ x, ‖G x‖ ≤ 1 := by
      rintro t _ ⟨_, _, _, _, rfl⟩ x
      exact (AddChar.norm_apply (ZMod.stdAddChar (N := m)) _).le
    have hshift : ∀ t (G : (ι → ZMod p) → ℂ), G ∈ ℱ t → ∀ w, (fun x => G (w + x)) ∈ ℱ t := by
      rintro t _ ⟨k, hk, y, z, rfl⟩ w
      exact ⟨k, hk, y, w + z, funext fun x =>
        congrArg (fun v => ZMod.stdAddChar (iterAddDeriv y P v)) (by abel)⟩
    have hderiv : ∀ (t : Fin d) (G : (ι → ZMod p) → ℂ), G ∈ ℱ t.succ → ∀ v,
        (fun x => G (x + v) * star (G x)) ∈ ℱ t.castSucc := by
      rintro t _ ⟨k, hk, y, z, rfl⟩ v
      have hk' : k + (t.val + 1) = d := by simpa using hk
      refine ⟨k + 1, by simpa using (by omega : k + 1 + t.val = d), Fin.cons v y, z,
        funext fun x => ?_⟩
      rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
      congr 1
      simp only [iterAddDeriv_succ, Fin.cons_zero, Fin.cons_succ, fwdDiff, add_right_comm]
    have hY0 : ∀ G ∈ ℱ 0, FoolsPhase Y ((4 : ℝ) ^ 2 * lam) G := by
      rintro _ ⟨k, hk, y, z, rfl⟩
      obtain rfl : k = d := by simpa using hk
      obtain ⟨c, R, hR, hReq⟩ := iterDeriv_eq_const_add_mul_modLowDegree hm hp hmp hP y z
      have hfun : (fun x : ι → ZMod p => (ZMod.stdAddChar (iterAddDeriv y P (x + z)) : ℂ)) =
          fun x => ZMod.stdAddChar c * ZMod.stdAddChar (R x) := funext fun x => by
        rw [hReq, AddChar.map_add_eq_mul, stdAddChar_mul_liftMod hmp]
      rw [hfun, FoolsPhase]
      have hpull :
          (∑ x, ((Y x).toReal : ℂ) * (ZMod.stdAddChar c * ZMod.stdAddChar (R x))) -
            (Fintype.card (ι → ZMod p) : ℂ)⁻¹ *
              ∑ x, (ZMod.stdAddChar c * ZMod.stdAddChar (R x)) =
          ZMod.stdAddChar c *
            ((∑ x, ((Y x).toReal : ℂ) * ZMod.stdAddChar (R x)) -
              (Fintype.card (ι → ZMod p) : ℂ)⁻¹ * ∑ x, ZMod.stdAddChar (R x)) := by
        conv_rhs =>
          rw [mul_sub, Finset.mul_sum, ← mul_assoc, mul_comm (ZMod.stdAddChar c), mul_assoc,
            Finset.mul_sum]
        exact congrArg₂ (· - ·) (sum_congr rfl fun _ _ => by ring) rfl
      rw [hpull, norm_mul, AddChar.norm_apply, one_mul]
      exact (hY R hR).trans (by dsimp only [lam]; linarith [show (0 : ℝ) ≤ lam by positivity])
    have hres := viola_iter_foolsPhase 4 (by norm_num) d ℱ hnorm hshift hderiv Y S hY0 hS _
      ⟨0, by simp, Fin.elim0, 0, funext fun x => by rw [iterAddDeriv_zero, add_zero]⟩
    refine hres.mono (le_of_eq ?_)
    dsimp only [lam]
    rw [show (4 : ℝ) ^ 2 = 16 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : (((K + 4) * 2 ^ d : ℕ) : ℝ) * (1 / 2 : ℝ) ^ d = (K + 4 : ℕ) := by
      push_cast
      rw [mul_assoc, ← mul_pow]
      norm_num
    rw [hexp, Real.rpow_natCast, pow_add]
    norm_num
    ring
  · have hm1 : m = 1 := by have := NeZero.one_le (n := m); omega
    subst hm1
    simpa only [show ∀ x : ι → ZMod p, P x = 0 from fun x => Subsingleton.elim (P x) 0]
      using FoolsPhase.const _ (by positivity) (ZMod.stdAddChar (0 : ZMod 1))

/-! ### 3. Domain reduction for PRGs (pseudorandomness plus noise + hybrid) -/

private theorem sum_modBindAdd_zmodPiChar {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} [NeZero r] (D₁ D₂ : PMF (ι → ZMod r)) (α : ι → ZMod r) :
    ∑ w : ι → ZMod r, ((modBindAdd D₁ D₂ w).toReal : ℂ) * zmodPiChar α w =
      (∑ x : ι → ZMod r, ((D₁ x).toReal : ℂ) * zmodPiChar α x) *
        ∑ y : ι → ZMod r, ((D₂ y).toReal : ℂ) * zmodPiChar α y := by
  rw [sum_modBindAdd_mul_complex, Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact sum_congr rfl fun y _ => by
    rw [AddChar.map_add_eq_mul]
    ring

/-- **Pseudorandomness plus truncated noise**: if `D` is `lam`-biased on `ι → ZMod r`,
`1 ≤ r ≤ p`, `F : (ι → ZMod r) → ℂ` satisfies `levelL1 F k ≤ (2 ^ e) ^ k` for all `k ≥ 1`,
and `t = p * (e + 1)`, then `D` plus `t` independent copies of `truncMod p r ∘ U_p` `lam`-fools
`F`. -/
theorem smallBias_add_truncNoise_foolsPhase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p r : ℕ} [NeZero p] [NeZero r] (hrp : r ≤ p)
    {D : PMF (ι → ZMod r)} {lam : ℝ} (hlam : 0 ≤ lam) (hD : IsModSmallBias r lam D)
    {F : (ι → ZMod r) → ℂ} {e : ℕ}
    (hFG : ∀ k, 1 ≤ k → levelL1 F k ≤ ((2 : ℝ) ^ e) ^ k) :
    let t := p * (e + 1)
    let U : PMF (ι → ZMod r) :=
      (PMF.uniformOfFintype (ι → ZMod p)).map fun u i => truncMod p r (u i)
    FoolsPhase (modBindAdd D (modSumDist fun _ : Fin t => U)) lam F := by
  intro t U
  have hchar_U (α : ι → ZMod r) :
      ∑ y : ι → ZMod r, ((U y).toReal : ℂ) * zmodPiChar α y =
        (((p - r : ℕ) : ℂ) / p) ^ #(freqSupp α) := by
    rw [sum_map_mul_complex, sum_uniformOfFintype_mul_complex,
      show ∑ u : ι → ZMod p, zmodPiChar α (fun i => truncMod p r (u i)) =
          ∏ i : ι, ∑ a : ZMod p, ZMod.stdAddChar (α i * truncMod p r a) by
        simp_rw [zmodPiChar_eq_prod]
        exact (Fintype.prod_sum fun i a => ZMod.stdAddChar (α i * truncMod p r a)).symm,
      show (Fintype.card (ι → ZMod p) : ℂ) = (p : ℂ) ^ Fintype.card ι by simp [Fintype.card_pi],
      ← inv_pow, ← card_univ, ← prod_const, ← Finset.prod_mul_distrib,
      ← Finset.prod_filter_mul_prod_filter_not univ (fun i => α i ≠ 0),
      prod_eq_one (s := univ.filter fun i => ¬α i ≠ 0) fun i hi => by
        simp [not_not.1 (mem_filter.1 hi).2, ZMod.card,
          inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℂ).mpr (NeZero.ne p))],
      mul_one, ← prod_const]
    exact prod_congr rfl fun i hi => by
      rw [sum_stdAddChar_truncMod hrp (mem_filter.1 hi).2, div_eq_inv_mul]
  have hchar_sum (s : ℕ) (α : ι → ZMod r) :
      ∑ y : ι → ZMod r, ((modSumDist (fun _ : Fin s => U) y).toReal : ℂ) * zmodPiChar α y =
        ((((p - r : ℕ) : ℂ) / p) ^ #(freqSupp α)) ^ s := by
    induction s with
    | zero => rw [modSumDist_zero, sum_pure_mul_complex, pow_zero, AddChar.map_zero_eq_one]
    | succ s ih => rw [modSumDist_succ, sum_modBindAdd_zmodPiChar, hchar_U, ih, pow_succ']
  rw [FoolsPhase]
  have hexp_F :
      (∑ x, ((modBindAdd D (modSumDist fun _ : Fin t => U) x).toReal : ℂ) * F x) -
        (Fintype.card (ι → ZMod r) : ℂ)⁻¹ * ∑ x, F x =
      ∑ α ∈ univ.erase (0 : ι → ZMod r),
        fourierCoeff F (zmodPiChar α) * (∑ w, ((D w).toReal : ℂ) * zmodPiChar α w) *
          ((((p - r : ℕ) : ℂ) / p) ^ #(freqSupp α)) ^ t := by
    have hswap : ∑ x, ((modBindAdd D (modSumDist fun _ : Fin t => U) x).toReal : ℂ) * F x =
        ∑ α : ι → ZMod r, fourierCoeff F (zmodPiChar α) *
          (∑ w, ((D w).toReal : ℂ) * zmodPiChar α w) *
          ((((p - r : ℕ) : ℂ) / p) ^ #(freqSupp α)) ^ t := by
      calc ∑ x, ((modBindAdd D (modSumDist fun _ : Fin t => U) x).toReal : ℂ) * F x
          = ∑ x, ∑ α : ι → ZMod r, ((modBindAdd D (modSumDist fun _ : Fin t => U) x).toReal : ℂ) *
              (fourierCoeff F (zmodPiChar α) * zmodPiChar α x) :=
            sum_congr rfl fun x _ => by rw [← sum_fourierCoeff_mul_zmodPiChar F x, Finset.mul_sum]
        _ = ∑ α : ι → ZMod r, ∑ x, ((modBindAdd D (modSumDist fun _ : Fin t => U) x).toReal : ℂ) *
              (fourierCoeff F (zmodPiChar α) * zmodPiChar α x) := Finset.sum_comm
        _ = _ := sum_congr rfl fun α _ => by
            rw [mul_assoc, ← hchar_sum t α, ← sum_modBindAdd_zmodPiChar, Finset.mul_sum]
            exact sum_congr rfl fun _ _ => by ring
    rw [hswap, ← Finset.add_sum_erase univ _ (mem_univ 0)]
    simp [map_zero, fourierCoeff_eq_inv_mul_sum, sum_toReal_complex, freqSupp]
  have hrho : (((p - r : ℕ) : ℝ) / p) ^ t ≤ (1 / 2 : ℝ) ^ (e + 1) := by
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
    have hr1 : 1 ≤ r := NeZero.one_le
    have hbase : ((p - r : ℕ) : ℝ) / p ≤ Real.exp (-(1 / (p : ℝ))) := by
      rw [Nat.cast_sub hrp, sub_div, div_self hp_pos.ne']
      have : (1 : ℝ) / p ≤ (r : ℝ) / p := by gcongr; exact_mod_cast hr1
      linarith [Real.add_one_le_exp (-(1 / (p : ℝ)))]
    have hbern : (((p - r : ℕ) : ℝ) / p) ^ p ≤ 1 / 2 :=
      (pow_le_pow_left₀ (by positivity) hbase p).trans (by
        rw [← Real.exp_natCast_mul, show (p : ℝ) * -(1 / (p : ℝ)) = -1 by field_simp]
        linarith [Real.exp_neg_one_lt_d9])
    rw [show t = p * (e + 1) from rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hbern (e + 1)
  have hmaps : ∀ α ∈ univ.erase (0 : ι → ZMod r), #(freqSupp α) ∈ Icc 1 (Fintype.card ι) := by
    intro α hα
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (mem_erase.1 hα).1
    exact mem_Icc.2 ⟨card_pos.2 ⟨i, mem_freqSupp.2 hi⟩, (card_le_univ _).trans_eq card_univ⟩
  rw [hexp_F]
  calc ‖∑ α ∈ univ.erase (0 : ι → ZMod r),
          fourierCoeff F (zmodPiChar α) * (∑ w, ((D w).toReal : ℂ) * zmodPiChar α w) *
            ((((p - r : ℕ) : ℂ) / p) ^ #(freqSupp α)) ^ t‖
      ≤ ∑ α ∈ univ.erase (0 : ι → ZMod r),
          ‖fourierCoeff F (zmodPiChar α)‖ * lam * ((1 / 2 : ℝ) ^ (e + 1)) ^ #(freqSupp α) :=
        (norm_sum_le _ _).trans (sum_le_sum fun α hα => by
          rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_div, Complex.norm_natCast,
            Complex.norm_natCast, ← pow_mul, mul_comm #(freqSupp α) t, pow_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hD α (mem_erase.1 hα).1) (norm_nonneg _))
            (pow_le_pow_left₀ (by positivity) hrho _) (by positivity)
            (mul_nonneg (norm_nonneg _) hlam))
    _ = lam * ∑ k ∈ Icc 1 (Fintype.card ι), levelL1 F k * ((1 / 2 : ℝ) ^ (e + 1)) ^ k := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
        refine sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
        have hfilt : (univ.erase (0 : ι → ZMod r)).filter (fun α => #(freqSupp α) = k) =
            univ.filter (fun α => #(freqSupp α) = k) := by
          ext α
          simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
          exact ⟨And.right, fun h => ⟨fun h0 => by
            simp [h0, freqSupp] at h
            omega, h⟩⟩
        rw [hfilt, levelL1_eq_sum, Finset.sum_mul, Finset.mul_sum]
        exact sum_congr rfl fun α hα => by
          rw [(mem_filter.1 hα).2]
          ring
    _ ≤ lam * ∑ k ∈ Icc 1 (Fintype.card ι), (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k hk =>
          (mul_le_mul_of_nonneg_right (hFG k (mem_Icc.1 hk).1) (by positivity)).trans_eq (by
            rw [← mul_pow, pow_succ, ← mul_assoc, ← mul_pow]
            norm_num)) hlam
    _ ≤ lam := (mul_le_mul_of_nonneg_left
        ((Finset.sum_Icc_half_pow _).trans_le (sub_le_self 1 (by positivity))) hlam).trans_eq
        (mul_one lam)

/-- Hybrid derandomization step replacing `t` independent uniform draws over `ι → ZMod p` by `t`
independent copies of a distribution `X` fooling `modLowDegree p m ι (d * (p - 1))`. -/
private theorem hybrid_truncMod_le {m p r : ℕ} [NeZero m] [NeZero p] [NeZero r]
    (hp : p = m.minFac) {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {X : PMF (ι → ZMod p)} {η : ℝ} (hη : 0 ≤ η)
    (hX : ∀ Q ∈ modLowDegree p m ι (d * (p - 1)), FoolsPhase X η (fun u => ZMod.stdAddChar (Q u))) :
    ∀ (t : ℕ) (D : PMF (ι → ZMod r)) (P : (ι → ZMod r) → ZMod m),
      P ∈ modLowDegree r m ι d →
      ‖(∑ x : ι → ZMod r,
          ((modBindAdd D
              (modSumDist fun _ : Fin t => X.map fun u i => truncMod p r (u i)) x).toReal : ℂ) *
            ZMod.stdAddChar (P x)) -
        (∑ x : ι → ZMod r,
          ((modBindAdd D (modSumDist fun _ : Fin t =>
            (PMF.uniformOfFintype (ι → ZMod p)).map fun u i => truncMod p r (u i)) x).toReal : ℂ) *
            ZMod.stdAddChar (P x))‖ ≤ t * η
  | 0, _, _, _ => by simp
  | t + 1, D, P, hP => by
    let φX : PMF (ι → ZMod r) := X.map fun u i => truncMod p r (u i)
    let φU : PMF (ι → ZMod r) :=
      (PMF.uniformOfFintype (ι → ZMod p)).map fun u i => truncMod p r (u i)
    let A : ℂ := ∑ x, ((modBindAdd D (modSumDist fun _ : Fin (t + 1) => φX) x).toReal : ℂ) *
      ZMod.stdAddChar (P x)
    let B : ℂ := ∑ x,
      ((modBindAdd (modBindAdd D φU) (modSumDist fun _ : Fin t => φX) x).toReal : ℂ) *
      ZMod.stdAddChar (P x)
    let C : ℂ := ∑ x, ((modBindAdd D (modSumDist fun _ : Fin (t + 1) => φU) x).toReal : ℂ) *
      ZMod.stdAddChar (P x)
    have hAB : ‖A - B‖ ≤ η := by
      have hreord (Z : PMF (ι → ZMod p)) :
          ∑ x, ((modBindAdd (modBindAdd D (Z.map fun u i => truncMod p r (u i)))
              (modSumDist fun _ : Fin t => φX) x).toReal : ℂ) * ZMod.stdAddChar (P x) =
          ∑ w, ((D w).toReal : ℂ) * ∑ y, ((modSumDist (fun _ : Fin t => φX) y).toReal : ℂ) *
            ∑ u, ((Z u).toReal : ℂ) *
              ZMod.stdAddChar (P (w + (fun i => truncMod p r (u i)) + y)) := by
        rw [sum_modBindAdd_mul_complex, sum_modBindAdd_mul_complex]
        refine sum_congr rfl fun w _ => congrArg _ ?_
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [sum_map_mul_complex Z (fun u i => truncMod p r (u i))]
        exact sum_congr rfl fun _ _ => by ring
      have hA_eq : A = ∑ w, ((D w).toReal : ℂ) *
          ∑ y, ((modSumDist (fun _ : Fin t => φX) y).toReal : ℂ) *
            ∑ u, ((X u).toReal : ℂ) *
              ZMod.stdAddChar (P (w + (fun i => truncMod p r (u i)) + y)) := by
        dsimp only [A]
        rw [modSumDist_succ, modBindAdd_assoc]
        exact hreord X
      have hB_eq : B = ∑ w, ((D w).toReal : ℂ) *
          ∑ y, ((modSumDist (fun _ : Fin t => φX) y).toReal : ℂ) *
            ((Fintype.card (ι → ZMod p) : ℂ)⁻¹ *
              ∑ u : ι → ZMod p, ZMod.stdAddChar (P (w + (fun i => truncMod p r (u i)) + y))) := by
        dsimp only [B]
        rw [hreord (PMF.uniformOfFintype (ι → ZMod p))]
        simp_rw [sum_uniformOfFintype_mul_complex]
      rw [hA_eq, hB_eq]
      refine norm_sum_toReal_mul_sub_le D _ _ fun w =>
        norm_sum_toReal_mul_sub_le (modSumDist fun _ : Fin t => φX) _ _ fun y => hX _ ?_
      exact comp_coordwise_mem_modLowDegree (r := r) (m := m) (p := p) hp.le
        (fun i a => w i + truncMod p r a + y i) hP
    have hBC : ‖B - C‖ ≤ t * η := by
      have hC_eq : C = ∑ x,
          ((modBindAdd (modBindAdd D φU) (modSumDist fun _ : Fin t => φU) x).toReal : ℂ) *
            ZMod.stdAddChar (P x) := by
        dsimp only [C]
        rw [modSumDist_succ, modBindAdd_assoc]
      rw [hC_eq]
      exact hybrid_truncMod_le hp hη hX t (modBindAdd D φU) P hP
    have htri : ‖A - C‖ ≤ ‖A - B‖ + ‖B - C‖ := by
      rw [show A - C = (A - B) + (B - C) by ring]
      exact norm_add_le _ _
    have hcast : ((t + 1 : ℕ) : ℝ) * η = η + (t : ℝ) * η := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    linarith

/-- **Domain reduction for PRGs** (original clean-room proof after the abstract of
[LeeLovettNareddyViola2026]):
for nonzero `m`, `p = m.minFac`, `1 ≤ r ≤ p`, degree `d`, and `K : ℕ`, set
`t = p * (2 * m ^ 2 * d + 1)` and `K' = K + 1 + Nat.clog 2 (t + 1)`. If `D` is
`((1 / 2) ^ (K + 1))`-biased on `ι → ZMod r` and `X` `((1 / 2) ^ K')`-fools
`e_m(modLowDegree p m ι (d * (p - 1)))`, then `D` plus `t` independent truncated copies of `X`
`((1 / 2) ^ K)`-fools `e_m(modLowDegree r m ι d)`. -/
theorem domain_reduction_foolsPhase {m p r : ℕ} [NeZero m] [NeZero p] [NeZero r]
    (hp : p = m.minFac) (hrp : r ≤ p)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {d K : ℕ}
    {D : PMF (ι → ZMod r)} {X : PMF (ι → ZMod p)}
    (hD : IsModSmallBias r ((1 / 2 : ℝ) ^ (K + 1)) D)
    (hX : ∀ Q ∈ modLowDegree p m ι (d * (p - 1)),
      FoolsPhase X ((1 / 2 : ℝ) ^ (K + 1 + Nat.clog 2 (p * (2 * m ^ 2 * d + 1) + 1)))
        (fun u => ZMod.stdAddChar (Q u)))
    {P : (ι → ZMod r) → ZMod m} (hP : P ∈ modLowDegree r m ι d) :
    let t := p * (2 * m ^ 2 * d + 1)
    FoolsPhase (modBindAdd D (modSumDist fun _ : Fin t => X.map fun u i => truncMod p r (u i)))
      ((1 / 2 : ℝ) ^ K) (fun x => ZMod.stdAddChar (P x)) := by
  intro t
  by_cases hr : 2 ≤ r
  · have hm : 2 ≤ m := by
      have hm1 : m ≠ 1 := fun h1 => by rw [h1, Nat.minFac_one] at hp; omega
      have := NeZero.one_le (n := m)
      omega
    have hFG : ∀ k, 1 ≤ k →
        levelL1 (fun x => ZMod.stdAddChar (P x)) k ≤ ((2 : ℝ) ^ (2 * m ^ 2 * d)) ^ k :=
      fun k _ => by
        have hrm : (r : ℝ) ≤ m := by exact_mod_cast hrp.trans (hp ▸ Nat.minFac_le (by omega))
        have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
        have hratio : ((r : ℝ) - 1) / (m : ℝ) ≤ 1 :=
          (div_le_one (by exact_mod_cast (by omega : 0 < m))).2 (by linarith)
        refine (levelOneNorm_modLowDegree_le hP k).trans
          (pow_le_pow_left₀ (mul_nonneg (div_nonneg (by linarith) (by positivity)) (by positivity))
            ?_ k)
        exact (mul_le_of_le_one_left (by positivity) hratio).trans
          (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right d (by omega)))
    have hnoise := smallBias_add_truncNoise_foolsPhase (p := p) (r := r) hrp (by positivity) hD hFG
    have hhyb := hybrid_truncMod_le (m := m) (p := p) (r := r) hp (by positivity) hX t D P hP
    have ht_le : (t : ℝ) * (1 / 2 : ℝ) ^ (K + 1 + Nat.clog 2 (t + 1)) ≤ (1 / 2 : ℝ) ^ (K + 1) := by
      have hclog : (t : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (t + 1) := by
        exact_mod_cast Nat.le_trans (Nat.le_succ t) (Nat.le_pow_clog (b := 2) (by decide) (t + 1))
      rw [pow_add, ← mul_assoc, mul_comm (t : ℝ), mul_assoc]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [one_div, inv_pow, mul_inv_le_iff₀ (by positivity), one_mul]
      exact hclog
    rw [FoolsPhase] at hnoise ⊢
    have htri := norm_add_le
      ((∑ x, ((modBindAdd D (modSumDist fun _ : Fin t =>
          X.map fun u i => truncMod p r (u i)) x).toReal : ℂ) * ZMod.stdAddChar (P x)) -
        (∑ x, ((modBindAdd D (modSumDist fun _ : Fin t =>
          (PMF.uniformOfFintype (ι → ZMod p)).map fun u i => truncMod p r (u i)) x).toReal : ℂ) *
          ZMod.stdAddChar (P x)))
      ((∑ x, ((modBindAdd D (modSumDist fun _ : Fin t =>
          (PMF.uniformOfFintype (ι → ZMod p)).map fun u i => truncMod p r (u i)) x).toReal : ℂ) *
          ZMod.stdAddChar (P x)) -
        (Fintype.card (ι → ZMod r) : ℂ)⁻¹ * ∑ x, ZMod.stdAddChar (P x))
    rw [sub_add_sub_cancel] at htri
    have hsum_half : (1 / 2 : ℝ) ^ (K + 1) + (1 / 2 : ℝ) ^ (K + 1) = (1 / 2 : ℝ) ^ K := by
      rw [pow_succ]
      ring
    linarith [htri, hhyb, ht_le, hnoise]
  · have hr1 : r = 1 := by have := NeZero.one_le (n := r); omega
    subst hr1
    simpa only [show ∀ x : ι → ZMod 1, P x = P 0 from fun x => congrArg P (Subsingleton.elim x 0)]
      using FoolsPhase.const _ (by positivity) (ZMod.stdAddChar (P 0))

/-! ### 4. Binary-seeded recursive PRG and `2 ^ (O(d m ^ 2)) * log(n / ε)` seed length -/

private theorem map_uniform_finCongr {a b : ℕ} {α : Type*} (h : a = b) (f : BitString b → α) :
    (PMF.uniformOfFintype (BitString a)).map (fun s => f (s ∘ finCongr h.symm)) =
      (PMF.uniformOfFintype (BitString b)).map f := by
  relabel_uniform (Equiv.arrowCongr (finCongr h) (Equiv.refl Bool))

private theorem map_add_appendEquiv {G : Type*} [Add G] {a b : ℕ}
    (g₁ : BitString a → G) (g₂ : BitString b → G) :
    (PMF.uniformOfFintype (BitString (a + b))).map
      (fun s => g₁ ((Fin.appendEquiv a b).symm s).1 + g₂ ((Fin.appendEquiv a b).symm s).2) =
      modBindAdd ((PMF.uniformOfFintype (BitString a)).map g₁)
        ((PMF.uniformOfFintype (BitString b)).map g₂) := by
  rw [modBindAdd]
  simp only [pmf_norm]
  relabel_uniform (Fin.appendEquiv a b).symm

private theorem map_sum_blocksEquiv {G : Type*} [AddCommMonoid G] {t s : ℕ}
    (g : BitString s → G) :
    (PMF.uniformOfFintype (BitString (t * s))).map
      (fun seed => ∑ j : Fin t, g (blocksEquiv (m := t) (k := s) seed j)) =
      modSumDist (fun _ : Fin t => (PMF.uniformOfFintype (BitString s)).map g) := by
  have hcomp :
      (PMF.uniformOfFintype (BitString (t * s))).map
        (fun seed => ∑ j : Fin t, g (blocksEquiv (m := t) (k := s) seed j)) =
      (PMF.uniformOfFintype (Fin t → BitString s)).map fun f => ∑ j : Fin t, g (f j) := by
    relabel_uniform (blocksEquiv (m := t) (k := s))
  rw [hcomp]
  clear hcomp
  induction t with
  | zero =>
    classical
    ext x
    rw [PMF.map_apply, modSumDist_zero, PMF.pure_apply, tsum_fintype]
    simp [Finset.univ_unique, PMF.uniformOfFintype_apply]
  | succ k ih =>
    rw [uniformOfFintype_fin_succ k, modSumDist_succ, modBindAdd]
    simp only [pmf_norm]
    refine congrArg ((PMF.uniformOfFintype (BitString s)).bind ·) (funext fun s₀ => ?_)
    rw [← ih]
    simp only [pmf_norm, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- Termination measure for the recursive modular-polynomial PRG:
`2 * m + (if r < m.minFac then 1 else 0)`. -/
private def prgMeasure (r m : ℕ) : ℕ :=
  2 * m + if r < m.minFac then 1 else 0

/-- Binary seed length of the recursive PRG `modPolyPRG r m d n K`. -/
def modPolyPRGSeedLen (r m d n K : ℕ) : ℕ :=
  if h0 : d = 0 ∨ m < 2 then 0
  else if hdom : r < m.minFac then
    let p := m.minFac
    let t := p * (2 * m ^ 2 * d + 1)
    let K' := K + 1 + Nat.clog 2 (t + 1)
    smallBiasModSeedLen r n (K + 1) + t * modPolyPRGSeedLen p m (d * (p - 1)) n K'
  else
    let p := m.minFac
    let m' := m / p
    let K' := (K + 4) * 2 ^ d
    if _hm' : m' ≤ 1 then
      d * smallBiasModSeedLen p n K'
    else
      d * smallBiasModSeedLen p n K' + modPolyPRGSeedLen p m' (d * (p - 1)) n K'
termination_by prgMeasure r m
decreasing_by
  · simp only [prgMeasure, lt_self_iff_false, ↓reduceIte, add_zero, hdom, ↓reduceIte]
    omega
  · have hm2 : 2 ≤ m := by omega
    have hp_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hmp : m = m.minFac * (m / m.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
    have hp2 : 2 ≤ m.minFac := hp_prime.two_le
    simp only [prgMeasure]
    have hlt : 2 * (m / m.minFac) + 1 < 2 * m := by nlinarith
    split_ifs <;> omega

/-- Binary-seeded PRG `modPolyPRG` fooling `modLowDegree r m (Fin n) d` within `(1 / 2) ^ K`
(original clean-room construction after the abstract of [LeeLovettNareddyViola2026]; defined
noncomputably via `smallBiasModGen`, so polynomial-time constructibility is not certified here). -/
noncomputable def modPolyPRG (r m d n K : ℕ) (hm : 2 ≤ m) (hrp : r.Prime) (hrle : r ≤ m.minFac) :
    BitString (modPolyPRGSeedLen r m d n K) → (Fin n → ZMod r) :=
  if hd : d = 0 then
    fun _ => 0
  else if hdom : r < m.minFac then
    let p := m.minFac
    let t := p * (2 * m ^ 2 * d + 1)
    let K' := K + 1 + Nat.clog 2 (t + 1)
    have hlen : modPolyPRGSeedLen r m d n K =
        smallBiasModSeedLen r n (K + 1) + t * modPolyPRGSeedLen p m (d * (p - 1)) n K' := by
      rw [modPolyPRGSeedLen]
      have h0 : ¬(d = 0 ∨ m < 2) := by omega
      simp only [h0, ↓reduceDIte, hdom, p, t, K']
    haveI : Fact r.Prime := ⟨hrp⟩
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    let genD := smallBiasModGen r n (K + 1)
    let genX := modPolyPRG p m (d * (p - 1)) n K' hm hp_prime le_rfl
    fun seed =>
      let pair := (Fin.appendEquiv _ _).symm (seed ∘ finCongr hlen.symm)
      genD pair.1 + ∑ j : Fin t, fun i => truncMod p r (genX (blocksEquiv (m := t) pair.2 j) i)
  else
    let p := m.minFac
    let m' := m / p
    let K' := (K + 4) * 2 ^ d
    have hrp_eq : r = p := le_antisymm hrle (not_lt.1 hdom)
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    haveI : Fact p.Prime := ⟨hp_prime⟩
    if hm' : m' ≤ 1 then
      have hlen : modPolyPRGSeedLen r m d n K = d * smallBiasModSeedLen p n K' := by
        rw [modPolyPRGSeedLen]
        have h0 : ¬(d = 0 ∨ m < 2) := by omega
        simp only [h0, ↓reduceDIte, hdom, hm', p, m', K']
      fun seed =>
        let outP : Fin n → ZMod p :=
          ∑ j : Fin d, smallBiasModGen p n K' (blocksEquiv (m := d) (seed ∘ finCongr hlen.symm) j)
        hrp_eq ▸ outP
    else
      have hlen : modPolyPRGSeedLen r m d n K =
          d * smallBiasModSeedLen p n K' + modPolyPRGSeedLen p m' (d * (p - 1)) n K' := by
        rw [modPolyPRGSeedLen]
        have h0 : ¬(d = 0 ∨ m < 2) := by omega
        simp only [h0, ↓reduceDIte, hdom, hm', p, m', K']
      have hm'2 : 2 ≤ m' := by omega
      have hmp : m = p * m' := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
      have hp_le_m' : p ≤ m'.minFac :=
        Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
          ((Nat.minFac_dvd m').trans (hmp ▸ dvd_mul_left m' p))
      let genY := modPolyPRG p m' (d * (p - 1)) n K' hm'2 hp_prime hp_le_m'
      fun seed =>
        let pair := (Fin.appendEquiv _ _).symm (seed ∘ finCongr hlen.symm)
        let outP : Fin n → ZMod p :=
          (∑ j : Fin d, smallBiasModGen p n K' (blocksEquiv (m := d) pair.1 j)) + genY pair.2
        hrp_eq ▸ outP
termination_by prgMeasure r m
decreasing_by
  · simp only [prgMeasure, lt_self_iff_false, ↓reduceIte, add_zero, hdom, ↓reduceIte]
    omega
  · have hp_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hmp : m = m.minFac * (m / m.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
    have hp2 : 2 ≤ m.minFac := hp_prime.two_le
    simp only [prgMeasure]
    have hlt : 2 * (m / m.minFac) + 1 < 2 * m := by nlinarith
    split_ifs <;> omega

/-- **PRG correctness (phase fooling)** (original clean-room proof after the abstract of
[LeeLovettNareddyViola2026]):
for every `m ≥ 2`, prime `r ≤ m.minFac`, degree `d`, length `n`, and accuracy `K`,
`modPolyPRG r m d n K` fools `x ↦ ZMod.stdAddChar (P x)` within `(1 / 2) ^ K` for every
`P ∈ modLowDegree r m (Fin n) d`. -/
theorem modPolyPRG_foolsPhase (r m d n K : ℕ) (hm : 2 ≤ m) (hrp : r.Prime) (hrle : r ≤ m.minFac)
    [NeZero m] [NeZero r] {P : (Fin n → ZMod r) → ZMod m} (hP : P ∈ modLowDegree r m (Fin n) d) :
    FoolsPhase
      ((PMF.uniformOfFintype (BitString (modPolyPRGSeedLen r m d n K))).map
        (modPolyPRG r m d n K hm hrp hrle))
      ((1 / 2 : ℝ) ^ K) (fun x => ZMod.stdAddChar (P x)) := by
  induction hM : prgMeasure r m using Nat.strong_induction_on generalizing r m d n K with
  | ind M ih =>
    rw [modPolyPRG]
    by_cases hd : d = 0
    · subst hd
      simp only [↓reduceDIte]
      obtain ⟨c, hc⟩ := modLowDegree_zero_const hP
      simpa only [hc] using FoolsPhase.const _ (by positivity) (ZMod.stdAddChar c)
    · simp only [hd, ↓reduceDIte]
      by_cases hdom : r < m.minFac
      · simp only [hdom, ↓reduceDIte]
        set p := m.minFac
        set t := p * (2 * m ^ 2 * d + 1)
        set K' := K + 1 + Nat.clog 2 (t + 1)
        have hp_prime : p.Prime := Nat.minFac_prime (by omega)
        have : NeZero p := ⟨hp_prime.ne_zero⟩
        have : Fact r.Prime := ⟨hrp⟩
        let genX := modPolyPRG p m (d * (p - 1)) n K' hm hp_prime le_rfl
        have hlen : modPolyPRGSeedLen r m d n K =
            smallBiasModSeedLen r n (K + 1) + t * modPolyPRGSeedLen p m (d * (p - 1)) n K' := by
          rw [modPolyPRGSeedLen]
          simp only [show ¬(d = 0 ∨ m < 2) by omega, ↓reduceDIte, hdom, p, t, K']
        rw [map_uniform_finCongr hlen (f := fun s =>
            smallBiasModGen r n (K + 1) ((Fin.appendEquiv _ _).symm s).1 +
              ∑ j : Fin t, fun i => truncMod p r
                (genX (blocksEquiv ((Fin.appendEquiv _ _).symm s).2 j) i)),
          map_add_appendEquiv (g₁ := smallBiasModGen r n (K + 1))
            (g₂ := fun s => ∑ j : Fin t, fun i => truncMod p r (genX (blocksEquiv s j) i)),
          map_sum_blocksEquiv (g := fun s i => truncMod p r (genX s i))]
        simp_rw [show (fun _ : Fin t => (PMF.uniformOfFintype _).map fun s i =>
            truncMod p r (genX s i)) =
          fun _ : Fin t => ((PMF.uniformOfFintype _).map genX).map fun u i =>
            truncMod p r (u i) from funext fun _ => by
              rw [PMF.map_comp]
              rfl]
        exact domain_reduction_foolsPhase (m := m) (p := p) (r := r) rfl hdom.le
          (isModSmallBias_smallBiasModGen r n (K + 1))
          (fun Q hQ => ih (prgMeasure p m) (by
            simp only [← hM, prgMeasure, p, lt_self_iff_false, ↓reduceIte, add_zero, hdom]
            omega) p m (d * (p - 1)) n K' hm hp_prime le_rfl hQ rfl)
          hP
      · simp only [hdom, ↓reduceDIte]
        obtain rfl : r = m.minFac := le_antisymm hrle (not_lt.1 hdom)
        set m' := m / m.minFac
        set K' := (K + 4) * 2 ^ d
        have : Fact m.minFac.Prime := ⟨hrp⟩
        have hmp : m = m.minFac * m' := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
        have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.minFac_le (by omega)) hrp.pos
        have : NeZero m' := ⟨by omega⟩
        by_cases hm' : m / m.minFac ≤ 1
        · simp only [hm', ↓reduceDIte]
          have hlen : modPolyPRGSeedLen m.minFac m d n K =
              d * smallBiasModSeedLen m.minFac n K' := by
            rw [modPolyPRGSeedLen]
            simp only [show ¬(d = 0 ∨ m < 2) by omega, ↓reduceDIte, lt_irrefl, hm', K']
          rw [map_uniform_finCongr hlen (f := fun s =>
              ∑ j : Fin d, smallBiasModGen m.minFac n K' (blocksEquiv s j)),
            map_sum_blocksEquiv,
            show (modSumDist fun _ : Fin d =>
                (PMF.uniformOfFintype _).map (smallBiasModGen m.minFac n K')) =
              modBindAdd (modSumDist fun _ : Fin d =>
                (PMF.uniformOfFintype _).map (smallBiasModGen m.minFac n K')) (PMF.pure 0) by
              simp only [modBindAdd, PMF.pure_map, add_zero, PMF.bind_pure]]
          have : Subsingleton (ZMod m') :=
            Fintype.card_le_one_iff_subsingleton.1 ((ZMod.card m').le.trans hm')
          exact modulus_reduction_foolsPhase (m := m) (p := m.minFac) (m' := m') rfl hmp
            (fun R _ => by
              simpa only [show ∀ x, R x = 0 from fun x => Subsingleton.elim _ 0] using
                FoolsPhase.const (PMF.pure 0) (by positivity) (ZMod.stdAddChar (0 : ZMod m')))
            (fun _ => isModSmallBias_smallBiasModGen m.minFac n K') hP
        · simp only [hm', ↓reduceDIte]
          have hm'2 : 2 ≤ m' := by omega
          have hp_le_m' : m.minFac ≤ m'.minFac :=
            Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
              ((Nat.minFac_dvd m').trans (hmp ▸ dvd_mul_left m' m.minFac))
          let genY := modPolyPRG m.minFac m' (d * (m.minFac - 1)) n K' hm'2 hrp hp_le_m'
          have hlen : modPolyPRGSeedLen m.minFac m d n K =
              d * smallBiasModSeedLen m.minFac n K' +
                modPolyPRGSeedLen m.minFac m' (d * (m.minFac - 1)) n K' := by
            rw [modPolyPRGSeedLen]
            simp only [show ¬(d = 0 ∨ m < 2) by omega, ↓reduceDIte, lt_irrefl, hm', K', m']
          rw [map_uniform_finCongr hlen (f := fun s =>
              (∑ j : Fin d, smallBiasModGen m.minFac n K'
                (blocksEquiv ((Fin.appendEquiv _ _).symm s).1 j)) +
                genY ((Fin.appendEquiv _ _).symm s).2),
            map_add_appendEquiv
              (g₁ := fun s => ∑ j : Fin d, smallBiasModGen m.minFac n K' (blocksEquiv s j))
              (g₂ := genY),
            map_sum_blocksEquiv]
          exact modulus_reduction_foolsPhase (m := m) (p := m.minFac) (m' := m') rfl hmp
            (fun R hR => ih (prgMeasure m.minFac m') (by
              have hr2 : 2 ≤ m.minFac := hrp.two_le
              have : 2 * m' + 1 < 2 * m := by nlinarith
              simp only [← hM, prgMeasure]
              split_ifs <;> omega) m.minFac m' (d * (m.minFac - 1)) n K' hm'2 hrp hp_le_m' hR rfl)
            (fun _ => isModSmallBias_smallBiasModGen m.minFac n K') hP

/-- Domain-reduction seed-length step: lifts the `r = m.minFac` bound to any `r : ℕ`. -/
private theorem modPolyPRGSeedLen_domain_step {m : ℕ} (hm : 2 ≤ m)
    (hmin : ∀ d n K,
      modPolyPRGSeedLen m.minFac m d n K ≤
        2 ^ (10 * m * (m / m.minFac) * d) * (Nat.clog 2 (n + 1) + K + 4))
    (r d n K : ℕ) :
    modPolyPRGSeedLen r m d n K ≤
      2 ^ (10 * m ^ 2 * d) * (Nat.clog 2 (n + 1) + K + 4) := by
  set p := m.minFac
  set m' := m / p
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hmp : m = p * m' := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.minFac_le (by omega)) hp_prime.pos
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [modPolyPRGSeedLen]
    simp
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    by_cases hr_lt : r < p
    · rw [modPolyPRGSeedLen]
      simp only [show ¬(d = 0 ∨ m < 2) by omega, ↓reduceDIte, show r < m.minFac from hr_lt]
      set t := p * (2 * m ^ 2 * d + 1)
      set K' := K + 1 + Nat.clog 2 (t + 1)
      have hp_le_m : p ≤ m := Nat.minFac_le (by omega)
      have ht_ge1 : 1 ≤ t := Nat.mul_pos hp_prime.pos (Nat.succ_pos _)
      have ht_ub : t ≤ 3 * p * m ^ 2 * d := by
        have : 1 ≤ m ^ 2 * d := Nat.mul_pos (by nlinarith) hd1
        dsimp only [t]
        nlinarith
      have hsb_le_t2 : smallBiasModSeedLen r n (K + 1) ≤
          t ^ 2 * (Nat.clog 2 (n + 1) + K + 4) := by
        have ht9 : 9 ≤ t := by
          have : 1 ≤ m ^ 2 * d := Nat.mul_pos (by nlinarith) hd1
          dsimp only [t]
          nlinarith [hp_prime.two_le]
        have hpt : p ≤ t := Nat.le_mul_of_pos_right p (by omega)
        rcases Nat.eq_zero_or_pos r with rfl | hr1
        · dsimp only [smallBiasModSeedLen, smallBiasExtDeg]
          simp only [Nat.clog_one_right, mul_zero, zero_add]
          have : 1 ≤ t ^ 2 := by nlinarith
          nlinarith
        · have := smallBiasModSeedLen_le hr1 n (K + 1)
          have h6r_le_t2 : 6 * r ≤ t ^ 2 := by nlinarith
          nlinarith
      have hL_step : Nat.clog 2 (n + 1) + K' + 4 ≤ 2 * t * (Nat.clog 2 (n + 1) + K + 4) := by
        have := clog_two_add_one_le ht_ge1
        dsimp only [K']
        nlinarith
      have hrec' : t * modPolyPRGSeedLen p m (d * (p - 1)) n K' ≤
          (2 * t ^ 2 * 2 ^ (10 * m * m' * (d * (p - 1)))) * (Nat.clog 2 (n + 1) + K + 4) :=
        (Nat.mul_le_mul_left t ((hmin (d * (p - 1)) n K').trans
          (Nat.mul_le_mul_left _ hL_step))).trans_eq (by ring)
      have h3t2 : 3 * t ^ 2 ≤ 2 ^ (10 * m * m' * d) := by
        have hpow_ub : 3 * t ^ 2 ≤ 2 ^ (5 + 6 * m + 2 * d) :=
          calc 3 * t ^ 2 ≤ 3 * (3 * p * m ^ 2 * d) ^ 2 :=
                Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left ht_ub 2)
            _ = 27 * p ^ 2 * m ^ 4 * d ^ 2 := by ring
            _ ≤ 2 ^ 5 * (2 ^ m) ^ 2 * (2 ^ m) ^ 4 * (2 ^ d) ^ 2 := by
                gcongr
                · norm_num
                · exact hp_le_m.trans Nat.lt_two_pow_self.le
                · exact Nat.lt_two_pow_self.le
                · exact Nat.lt_two_pow_self.le
            _ = 2 ^ (5 + 6 * m + 2 * d) := by
                simp only [← pow_mul, ← pow_add]; congr 1; omega
        have hmd : 10 * m * d ≤ 10 * m * m' * d :=
          Nat.mul_le_mul_right d (Nat.le_mul_of_pos_right (10 * m) hm'_pos)
        exact hpow_ub.trans (Nat.pow_le_pow_right two_pos (by nlinarith))
      have hsplit : 10 * m ^ 2 * d = 10 * m * m' * (d * (p - 1)) + 10 * m * m' * d := by
        have hp_eq : p = (p - 1) + 1 := by omega
        calc 10 * m ^ 2 * d = 10 * m * (((p - 1) + 1) * m') * d := by
              rw [sq, ← hp_eq, ← hmp]; ring
          _ = 10 * m * m' * (d * (p - 1)) + 10 * m * m' * d := by ring
      have ht2_le : t ^ 2 ≤ t ^ 2 * 2 ^ (10 * m * m' * (d * (p - 1))) :=
        Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      calc smallBiasModSeedLen r n (K + 1) + t * modPolyPRGSeedLen p m (d * (p - 1)) n K'
          ≤ (t ^ 2 + 2 * t ^ 2 * 2 ^ (10 * m * m' * (d * (p - 1)))) *
              (Nat.clog 2 (n + 1) + K + 4) := by rw [add_mul]; exact Nat.add_le_add hsb_le_t2 hrec'
        _ ≤ (3 * t ^ 2 * 2 ^ (10 * m * m' * (d * (p - 1)))) * (Nat.clog 2 (n + 1) + K + 4) :=
            Nat.mul_le_mul_right _ (by linarith)
        _ ≤ (2 ^ (10 * m * m' * d) * 2 ^ (10 * m * m' * (d * (p - 1)))) *
              (Nat.clog 2 (n + 1) + K + 4) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3t2)
        _ = 2 ^ (10 * m ^ 2 * d) * (Nat.clog 2 (n + 1) + K + 4) := by
            rw [← pow_add, add_comm, ← hsplit]
    · have heq : modPolyPRGSeedLen r m d n K = modPolyPRGSeedLen m.minFac m d n K := by
        rw [modPolyPRGSeedLen, modPolyPRGSeedLen]
        simp only [show ¬(d = 0 ∨ m < 2) by omega, ↓reduceDIte, show ¬(r < m.minFac) from hr_lt,
          lt_irrefl]
      rw [heq]
      refine (hmin d n K).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos ?_))
      rw [sq, ← mul_assoc 10 m m]
      exact Nat.mul_le_mul_right d (Nat.mul_le_mul_left (10 * m) (Nat.div_le_self m p))

/-- **Seed-length upper bound at the minimal prime factor (`r = m.minFac`)**:
for every `m, d, n, K : ℕ`,
`modPolyPRGSeedLen m.minFac m d n K ≤
  2 ^ (10 * m * (m / m.minFac) * d) * (⌈log₂(n + 1)⌉ + K + 4)`. -/
theorem modPolyPRGSeedLen_minFac_le (m d n K : ℕ) :
    modPolyPRGSeedLen m.minFac m d n K ≤
      2 ^ (10 * m * (m / m.minFac) * d) * (Nat.clog 2 (n + 1) + K + 4) := by
  induction m using Nat.strong_induction_on generalizing d n K with
  | ind m ih =>
    by_cases hm : 2 ≤ m
    · set p := m.minFac
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      have hp2 : 2 ≤ p := hp_prime.two_le
      set m' := m / p
      have hmp : m = p * m' := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
      have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.minFac_le (by omega)) hp_prime.pos
      rw [modPolyPRGSeedLen]
      by_cases hd : d = 0
      · simp [hd]
      · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
        simp only [show ¬(d = 0 ∨ m < 2) by omega, ↓reduceDIte,
          show ¬(p < m.minFac) from lt_irrefl p]
        set K' := (K + 4) * 2 ^ d
        have hL_step : Nat.clog 2 (n + 1) + K' + 4 ≤
            2 ^ (d + 1) * (Nat.clog 2 (n + 1) + K + 4) := by
          have h2d : 2 ≤ 2 ^ d :=
            (by norm_num : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right two_pos hd1)
          dsimp only [K']
          rw [pow_succ']
          nlinarith
        have hsb_term : d * smallBiasModSeedLen p n K' ≤
            2 ^ (2 * d + p + 3) * (Nat.clog 2 (n + 1) + K + 4) := by
          have h3dp : 3 * d * p * 2 ^ (d + 1) ≤ 2 ^ (2 * d + p + 3) :=
            calc 3 * d * p * 2 ^ (d + 1) ≤ 2 ^ 2 * 2 ^ d * 2 ^ p * 2 ^ (d + 1) := by
                  gcongr
                  · norm_num
                  · exact Nat.lt_two_pow_self.le
                  · exact Nat.lt_two_pow_self.le
              _ = 2 ^ (2 * d + p + 3) := by simp only [← pow_add]; congr 1; omega
          calc d * smallBiasModSeedLen p n K'
              ≤ 3 * d * p * (Nat.clog 2 (n + 1) + K' + 4) := by
                have := smallBiasModSeedLen_le (by omega : 1 ≤ p) n K'; nlinarith
            _ ≤ (3 * d * p * 2 ^ (d + 1)) * (Nat.clog 2 (n + 1) + K + 4) := by
                have := Nat.mul_le_mul_left (3 * d * p) hL_step; linarith
            _ ≤ 2 ^ (2 * d + p + 3) * (Nat.clog 2 (n + 1) + K + 4) := Nat.mul_le_mul_right _ h3dp
        by_cases hm'1 : m / m.minFac ≤ 1
        · simp only [hm'1, ↓reduceDIte]
          change m' ≤ 1 at hm'1
          refine hsb_term.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos ?_))
          have hm'_eq : m' = 1 := by omega
          have hpm_eq : m = p := by rw [hmp, hm'_eq, mul_one]
          rw [hpm_eq, hm'_eq, mul_one]
          nlinarith
        · simp only [hm'1, ↓reduceDIte]
          change ¬m' ≤ 1 at hm'1
          have hm'2 : 2 ≤ m' := by omega
          have hrec := modPolyPRGSeedLen_domain_step hm'2
            (fun d' n' K'' => ih m' (by nlinarith) d' n' K'') p (d * (p - 1)) n K'
          have hrec' : modPolyPRGSeedLen p m' (d * (p - 1)) n K' ≤
              2 ^ (10 * m' ^ 2 * (d * (p - 1)) + (d + 1)) * (Nat.clog 2 (n + 1) + K + 4) :=
            (hrec.trans (Nat.mul_le_mul_left _ hL_step)).trans_eq (by rw [← mul_assoc, ← pow_add])
          have hE_pos : 1 ≤ 10 * m * m' * d := Nat.one_le_iff_ne_zero.2 (by positivity)
          have hp_le_m : p ≤ m := Nat.minFac_le (by omega)
          have hexp1 : 2 * d + p + 3 ≤ 10 * m * m' * d - 1 := by
            have hmd : 10 * m * d ≤ 10 * m * m' * d :=
              Nat.mul_le_mul_right d (Nat.le_mul_of_pos_right (10 * m) hm'_pos)
            have : 2 * d + p + 4 ≤ 10 * m * m' * d := by nlinarith
            omega
          have hexp2 : 10 * m' ^ 2 * (d * (p - 1)) + (d + 1) ≤ 10 * m * m' * d - 1 := by
            have hsplit : 10 * m * m' * d = 10 * m' ^ 2 * (d * (p - 1)) + 10 * m' ^ 2 * d := by
              have hp_eq : p = (p - 1) + 1 := by omega
              calc 10 * m * m' * d = 10 * ((p - 1) + 1) * m' * m' * d := by rw [hmp, ← hp_eq]; ring
                _ = 10 * m' ^ 2 * (d * (p - 1)) + 10 * m' ^ 2 * d := by ring
            have : 40 * d ≤ 10 * m' ^ 2 * d := by
              calc 40 * d = 10 * 4 * d := by ring
                _ ≤ 10 * m' ^ 2 * d := by gcongr; nlinarith
            omega
          calc d * smallBiasModSeedLen p n K' + modPolyPRGSeedLen p m' (d * (p - 1)) n K'
              ≤ 2 ^ (10 * m * m' * d - 1) * (Nat.clog 2 (n + 1) + K + 4) +
                  2 ^ (10 * m * m' * d - 1) * (Nat.clog 2 (n + 1) + K + 4) :=
                Nat.add_le_add
                  (hsb_term.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hexp1)))
                  (hrec'.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hexp2)))
            _ = (2 * 2 ^ (10 * m * m' * d - 1)) * (Nat.clog 2 (n + 1) + K + 4) := by ring
            _ = 2 ^ (10 * m * m' * d) * (Nat.clog 2 (n + 1) + K + 4) := by
                rw [← pow_succ', Nat.sub_add_cancel hE_pos]
    · rw [modPolyPRGSeedLen]
      simp [show m < 2 by omega]

/-- **Seed-length upper bound (`2 ^ (O(d m ^ 2)) * (log n + K)`)** (original clean-room proof after
the abstract of [LeeLovettNareddyViola2026]):
for every `r, m, d, n, K : ℕ`,
`modPolyPRGSeedLen r m d n K ≤ 2 ^ (10 * m ^ 2 * d) * (Nat.clog 2 (n + 1) + K + 4)`. -/
theorem modPolyPRGSeedLen_le (r m d n K : ℕ) :
    modPolyPRGSeedLen r m d n K ≤
      2 ^ (10 * m ^ 2 * d) * (Nat.clog 2 (n + 1) + K + 4) := by
  by_cases hm : 2 ≤ m
  · exact modPolyPRGSeedLen_domain_step hm (modPolyPRGSeedLen_minFac_le m) r d n K
  · rw [modPolyPRGSeedLen]
    simp [show m < 2 by omega]

end Cslib.Probability.ModCompositePolyPRG
