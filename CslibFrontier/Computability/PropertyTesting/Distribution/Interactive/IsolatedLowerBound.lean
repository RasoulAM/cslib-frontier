/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PropertyTesting.Distribution.Basic
public import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.IsolatedElements
public import CslibFrontier.Probability.PMF.Mix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Log
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Computability.Communication.QuantumFingerprinting.PrivateCoinSMP
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Foundations.Data.Code.GilbertVarshamov
import CslibFrontier.Foundations.Probability.BinaryEntropy
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SuppCases
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample-complexity lower bound for testing the isolated-elements property

This module formalizes the `Ω(√n / log n)` sample-complexity lower bound for proof-free
distribution testers of `isolatedProperty n` from Chiesa and Gur
[ChiesaGur2018, Theorem 4 and Section 5.2, pp. 53:5, 53:8-53:9].

Given a block count `m` with `3 * m ≤ n` and a binary codeword `c : Fin m → Bool`, `codewordDist`
places uniform mass `1 / m` on the `m` isolated block positions `3 * j + (c j).toNat`. Because
consecutive blocks are separated by at least one unused index (`3 * j + 2`), every single codeword
distribution belongs to `isolatedProperty n` (`codewordDist_mem_isolatedProperty`), whereas the
50-50 mixture of two codewords `c₁, c₂` places mass `1 / (2 * m)` on both `3 * j` and `3 * j + 1`
at every disagreement coordinate `j`, making it `hammingDist c₁ c₂ / (2 * m)`-far from
`isolatedProperty n` (`farFrom_isolatedProperty_mix_codewordDist`).

Using the finite Gilbert-Varshamov bound (`Cslib.Code.exists_linearCode_of_le_entropyRate`) over
`ZMod 2` at relative distance `1 / 10` (and rate `4 / 25` via
`Cslib.Probability.binaryEntropy_le_one_sub_sq_div_four`), any `s`-sample distribution tester for
`isolatedProperty n` at proximity `ε ≤ 1 / 20` induces a private-coin SMP protocol for
`Cslib.Communication.equality` on `BitString d` (`d = 4 * (n / 3) / 25`) with
`s * Nat.clog 2 n`-bit messages: Alice and Bob independently draw `s` samples from their codeword
distributions, encode each sample in `Nat.clog 2 n` bits, and the referee merges each coordinate
with a fresh fair coin before running the tester. Invoking the Babai-Kimmel private-coin SMP lower
bound (`Cslib.Communication.PrivateCoinSMP.sqrt_lower_bound_equality`) yields
`n ≤ 257 * (s * Nat.clog 2 n + 1) ^ 2` (`bpp_lower_bound_isolatedProperty`) and hence
`s = Ω(√n / log n)` (`sqrt_div_log_le_of_isTester_isolatedProperty`).

## Main definitions

* `Cslib.DistributionTesting.Interactive.blockIndex`: injective block embedding
  `j ↦ 3 * j + (c j).toNat` into `Fin n`.
* `Cslib.DistributionTesting.Interactive.codewordDist`: uniform distribution on the `m` isolated
  block indices selected by a binary codeword `c : Fin m → Bool`.

## Main results

* `Cslib.DistributionTesting.Interactive.codewordDist_mem_isolatedProperty`: every codeword
  distribution belongs to `isolatedProperty n`.
* `Cslib.DistributionTesting.Interactive.farFrom_isolatedProperty_mix_codewordDist`: the 50-50
  mixture of two codeword distributions is `hammingDist c₁ c₂ / (2 * m)`-far from
  `isolatedProperty n`.
* `Cslib.DistributionTesting.Interactive.bpp_lower_bound_isolatedProperty`: Chiesa-Gur Theorem 4
  item 2 (squared form): every `s`-sample tester for `isolatedProperty n` at `ε ≤ 1 / 20`
  satisfies `n ≤ 257 * (s * Nat.clog 2 n + 1) ^ 2`.
* `Cslib.DistributionTesting.Interactive.sqrt_div_log_le_of_isTester_isolatedProperty`: explicit
  `Ω(√n / log n)` sample lower bound `(√n / 17 - 1) / Nat.clog 2 n ≤ s` for `2 ≤ n`.

## References

* [L. Babai, P. G. Kimmel, *Randomized Simultaneous Messages: Solution of a Problem of Yao in
  Communication Complexity*, CCC 1997][BabaiKimmel1997].
* [A. Chiesa, T. Gur, *Proofs of Proximity for Distribution Testing*, ITCS 2018, LIPIcs Vol. 94,
  Art. 53, pp. 53:1-53:14][ChiesaGur2018].

Reuses `CslibFrontier.Computability.Communication.QuantumFingerprinting.PrivateCoinSMP`
(authors: Karn Seth, Phillipp Schoppmann, Samuel Schlesinger),
`CslibFrontier.Foundations.Data.Code.GilbertVarshamov` (authors: Sam McGuire, Brandon Weeks),
and `CslibFrontier.Probability.PMF.Mix` (authors: Matthew Doty, Vinicius de Padua,
Pierre Tholoniat).
-/

public section

namespace Cslib.DistributionTesting.Interactive

open Cslib.BitString Cslib.Code Cslib.Communication Cslib.DistributionTesting
open Cslib.Probability Cslib.Probability.PMF Finset
open scoped ENNReal unitInterval

/-! ### Codeword distributions on isolated 3-element blocks -/

/-- Map block coordinate `j : Fin m` to index `3 * j + (c j).toNat` inside `Fin n` (`3 * m ≤ n`). -/
@[expose] def blockIndex {n m : ℕ} (hm : 3 * m ≤ n) (c : Fin m → Bool) (j : Fin m) : Fin n :=
  ⟨3 * j.val + (c j).toNat, by cases c j <;> simp <;> omega⟩

/-- The underlying natural value of `blockIndex hm c j` is `3 * j.val + (c j).toNat`. -/
@[simp, scoped grind =] theorem blockIndex_val {n m : ℕ} (hm : 3 * m ≤ n) (c : Fin m → Bool)
    (j : Fin m) : (blockIndex hm c j).val = 3 * j.val + (c j).toNat := rfl

/-- Distinct block coordinates always land in distinct indices of `Fin n`, even across different
codewords `c₁` and `c₂`. -/
theorem blockIndex_ne_of_ne {n m : ℕ} (hm : 3 * m ≤ n) (c₁ c₂ : Fin m → Bool) {j₁ j₂ : Fin m}
    (hne : j₁ ≠ j₂) : blockIndex hm c₁ j₁ ≠ blockIndex hm c₂ j₂ := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [blockIndex_val] at hval
  have h1 : (c₁ j₁).toNat ≤ 1 := by cases c₁ j₁ <;> decide
  have h2 : (c₂ j₂).toNat ≤ 1 := by cases c₂ j₂ <;> decide
  exact hne (Fin.ext (by omega))

/-- For any fixed codeword `c`, `blockIndex hm c` is injective. -/
theorem blockIndex_injective {n m : ℕ} (hm : 3 * m ≤ n) (c : Fin m → Bool) :
    Function.Injective (blockIndex hm c) :=
  fun _ _ h => by_contra fun hne => blockIndex_ne_of_ne hm c c hne h

/-- The uniform distribution on the `m` isolated block positions `{3 * j + (c j).toNat | j : Fin m}`
determined by a binary codeword `c : Fin m → Bool`. -/
@[expose] noncomputable def codewordDist {n m : ℕ} (hm : 3 * m ≤ n) (hm0 : 0 < m)
    (c : Fin m → Bool) : PMF (Fin n) :=
  letI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm0
  (uniformOfFintype (Fin m)).map (blockIndex hm c)

/-- Every selected block position `blockIndex hm c j` has probability mass `m⁻¹`. -/
@[simp, scoped grind =] theorem codewordDist_apply_blockIndex {n m : ℕ} (hm : 3 * m ≤ n)
    (hm0 : 0 < m) (c : Fin m → Bool) (j : Fin m) :
    codewordDist hm hm0 c (blockIndex hm c j) = (m : ℝ≥0∞)⁻¹ := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm0
  dsimp only [codewordDist]
  rw [PMF.map_apply, tsum_eq_single j]
  · rw [ite_eq_left rfl, uniformOfFintype_apply, Fintype.card_fin]
  · intro j' hj'
    exact ite_eq_right fun h => hj' (blockIndex_injective hm c h.symm)

/-- Any index outside the image of `blockIndex hm c` has probability mass `0`. -/
theorem codewordDist_apply_eq_zero {n m : ℕ} (hm : 3 * m ≤ n) (hm0 : 0 < m)
    (c : Fin m → Bool) {a : Fin n} (ha : ∀ j : Fin m, blockIndex hm c j ≠ a) :
    codewordDist hm hm0 c a = 0 := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm0
  rw [PMF.apply_eq_zero_iff]
  intro hmem
  supp_cases hmem [codewordDist] with ⟨j, hj⟩
  exact ha j hj

/-- Every codeword distribution lies in `isolatedProperty n`. -/
theorem codewordDist_mem_isolatedProperty {n m : ℕ} (hm : 3 * m ≤ n) (hm0 : 0 < m)
    (c : Fin m → Bool) : codewordDist hm hm0 c ∈ isolatedProperty n := by
  intro i hi
  by_contra hboth
  push Not at hboth
  have h1 : i ∈ (codewordDist hm hm0 c).support := (PMF.mem_support_iff _ _).mpr hboth.1
  have h2 : (⟨i.val + 1, hi⟩ : Fin n) ∈ (codewordDist hm hm0 c).support :=
    (PMF.mem_support_iff _ _).mpr hboth.2
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm0
  supp_cases h1 [codewordDist] with ⟨j₁, hj₁⟩
  supp_cases h2 [codewordDist] with ⟨j₂, hj₂⟩
  have hv1 := congrArg Fin.val hj₁
  have hv2 := congrArg Fin.val hj₂
  simp only [blockIndex_val] at hv1 hv2
  have hb1 : (c j₁).toNat ≤ 1 := by cases c j₁ <;> decide
  have hb2 : (c j₂).toNat ≤ 1 := by cases c j₂ <;> decide
  by_cases hjeq : j₁ = j₂
  · subst hjeq
    omega
  · have : j₁.val ≠ j₂.val := fun h => hjeq (Fin.ext h)
    omega

/-- **TV distance of a 50-50 codeword mixture from `isolatedProperty n`**: for any two codewords
`c₁, c₂ : Fin m → Bool`, mixing `codewordDist hm hm0 c₁` and `codewordDist hm hm0 c₂` with equal
weights `1 / 2` yields a distribution at distance at least `hammingDist c₁ c₂ / (2 * m)` from
`isolatedProperty n`. -/
theorem farFrom_isolatedProperty_mix_codewordDist {n m : ℕ} (hm : 3 * m ≤ n) (hm0 : 0 < m)
    (c₁ c₂ : Fin m → Bool) :
    FarFrom (mix ⟨1 / 2, by norm_num, by norm_num⟩
        (codewordDist hm hm0 c₁) (codewordDist hm hm0 c₂))
      (isolatedProperty n) ((hammingDist c₁ c₂ : ℝ) / (2 * (m : ℝ))) := by
  classical
  set half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  set p : PMF (Fin n) := mix half (codewordDist hm hm0 c₁) (codewordDist hm hm0 c₂)
  intro q hq
  let slot : Fin m → Bool → Fin n := fun j b => ⟨3 * j.val + b.toNat, by cases b <;> simp <;> omega⟩
  let pick : Fin m → Fin n := fun j => if q (slot j false) = 0 then slot j false else slot j true
  have hpick_inj : Function.Injective pick := by
    intro j₁ j₂ heq
    have hval := congrArg Fin.val heq
    have hb (j : Fin m) : (pick j).val = 3 * j.val ∨ (pick j).val = 3 * j.val + 1 := by
      dsimp only [pick, slot]
      split_ifs <;> simp
    rcases hb j₁ with h1 | h1 <;> rcases hb j₂ with h2 | h2 <;> exact Fin.ext (by omega)
  have hslot (c : Fin m → Bool) (j : Fin m) (b : Bool) :
      codewordDist hm hm0 c (slot j b) = if c j = b then (m : ℝ≥0∞)⁻¹ else 0 := by
    by_cases hcb : c j = b
    · rw [ite_eq_left hcb, show slot j b = blockIndex hm c j from Fin.ext (by simp [slot, hcb]),
        codewordDist_apply_blockIndex]
    · rw [ite_eq_right hcb]
      refine codewordDist_apply_eq_zero hm hm0 c fun j' h => ?_
      have hval := congrArg Fin.val h
      simp only [blockIndex_val, slot] at hval
      have h1 : (c j').toNat ≤ 1 := by cases c j' <;> decide
      have h2 : b.toNat ≤ 1 := by cases b <;> decide
      have hjj : j' = j := Fin.ext (by omega)
      subst hjj
      cases hc : c j' <;> cases b <;> simp [hc] at hval hcb
  let S : Finset (Fin m) := Finset.univ.filter fun j => c₁ j ≠ c₂ j
  have hmass (j : Fin m) (hj : j ∈ S) : (p (pick j)).toReal = (2 * (m : ℝ))⁻¹ := by
    have hne : c₁ j ≠ c₂ j := (mem_filter.mp hj).2
    have hbit (b : Bool) : (p (slot j b)).toReal = (2 * (m : ℝ))⁻¹ := by
      rw [show p = mix half (codewordDist hm hm0 c₁) (codewordDist hm hm0 c₂) from rfl,
        mix_apply_toReal, hslot c₁ j b, hslot c₂ j b]
      cases hc1 : c₁ j <;> cases hc2 : c₂ j <;> cases b <;>
        simp [half, hc1, hc2] at hne ⊢ <;> ring
    dsimp only [pick]
    split_ifs
    · exact hbit false
    · exact hbit true
  have hq0 (j : Fin m) : q (pick j) = 0 := by
    dsimp only [pick]
    split_ifs with h0
    · exact h0
    · have hlt : (slot j false).val + 1 < n := by
        simp only [slot, Bool.toNat_false, add_zero]
        omega
      exact (hq (slot j false) hlt).resolve_left h0
  have htv := abs_sum_sub_le_dist_finset p q (S.image pick)
  have hsum : ∑ a ∈ S.image pick, ((p a).toReal - (q a).toReal) =
      (hammingDist c₁ c₂ : ℝ) / (2 * (m : ℝ)) := by
    rw [Finset.sum_image (fun _ _ _ _ h => hpick_inj h)]
    calc ∑ j ∈ S, ((p (pick j)).toReal - (q (pick j)).toReal)
        = ∑ _j ∈ S, (2 * (m : ℝ))⁻¹ :=
          Finset.sum_congr rfl fun j hj => by rw [hmass j hj, hq0 j, ENNReal.toReal_zero, sub_zero]
      _ = (S.card : ℝ) * (2 * (m : ℝ))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (hammingDist c₁ c₂ : ℝ) / (2 * (m : ℝ)) := by
          rw [div_eq_mul_inv]
          rfl
  rw [hsum, abs_of_nonneg (by positivity)] at htv
  exact htv

/-! ### Gilbert-Varshamov binary code and SMP reduction -/

/-- Binary Gilbert-Varshamov code at relative distance `> 1 / 10` and rate `4 / 25`. -/
private theorem exists_binary_code_tenth (m : ℕ) :
    ∃ enc : BitString ((4 * m) / 25) → (Fin m → Bool),
      ∀ x y, x ≠ y → ⌊(1 / 10 : ℝ) * m⌋₊ < hammingDist (enc x) (enc y) := by
  classical
  have hθ : (1 / 10 : ℝ) ∈ Set.Icc 0 (1 - 1 / (Fintype.card (ZMod 2) : ℝ)) := by
    simp only [ZMod.card, Nat.cast_ofNat, Set.mem_Icc]
    norm_num
  have hbin := binaryEntropy_le_one_sub_sq_div_four (p := (1 / 10 : ℝ)) (by norm_num) (by norm_num)
  have hent : Real.qaryEntropy (Fintype.card (ZMod 2)) (1 / 10) /
      Real.log (Fintype.card (ZMod 2)) ≤ 21 / 25 := by
    simp only [ZMod.card, Nat.cast_ofNat, Real.qaryEntropy_two]
    linarith [show binaryEntropy (1 / 10 : ℝ) = Real.binEntropy (1 / 10) / Real.log 2 from rfl]
  have hk : (((4 * m) / 25 : ℕ) : ℝ) <
      (m : ℝ) * (1 - Real.qaryEntropy (Fintype.card (ZMod 2)) (1 / 10) /
        Real.log (Fintype.card (ZMod 2))) + 1 := by
    cast_nlinarith [Nat.div_mul_le_self (4 * m) 25, hent]
  obtain ⟨C, hrank, hdist⟩ := exists_linearCode_of_le_entropyRate (ZMod 2) hθ hk
  let e : BitString ((4 * m) / 25) ≃ C := Fintype.equivOfCardEq <| by
    rw [BitString.card, ← Nat.card_eq_fintype_card, card_linearCode_eq_pow_finrank,
      ZMod.card, hrank]
  refine ⟨fun x j => bitEquiv ((e x : Fin m → ZMod 2) j), fun x y hxy => ?_⟩
  have hlt := natCast_lt_minDist_iff.mp hdist (e x) (e x).property (e y) (e y).property
    fun h => hxy (e.injective (Subtype.ext h))
  rwa [← hammingDist_comp (fun _ => (bitEquiv : ZMod 2 → Bool))
    (fun _ => bitEquiv.injective)] at hlt

/-- Merging `s` i.i.d. draws from `p` and `s` i.i.d. draws from `q` coordinatewise with `s`
independent `coin γ` bits produces `iid (mix γ p q) s`. -/
private theorem iid_mix_eq_bind {α : Type*} (γ : I) (p q : PMF α) (s : ℕ) :
    (iid p s).bind (fun a => (iid q s).bind fun b =>
      (iid (coin γ) s).map fun r i => if r i then a i else b i) =
      iid (mix γ p q) s := by
  have hone : p.bind (fun a => q.bind fun b => (coin γ).map fun r => if r then a else b) =
      mix γ p q := by
    classical
    ext x
    have hconst (a : α) : (∑' b : α, if x = a then q b * ENNReal.ofReal γ else 0) =
        if x = a then ENNReal.ofReal γ else 0 := by
      split_ifs <;> simp [ENNReal.tsum_mul_right]
    simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype, Fintype.univ_bool, mem_singleton,
      Bool.true_eq_false, not_false_eq_true, sum_insert, ↓reduceIte, sum_singleton,
      Bool.false_eq_true, coin_apply, mix_apply, mul_add, tsum_add, mul_ite, mul_zero, hconst]
    simp [ENNReal.tsum_mul_right, mul_comm]
  rw [← piFin_const p s, ← piFin_const q s, ← piFin_const (coin γ) s, ← piFin_const (mix γ p q) s]
  have h1 (a b : Fin s → α) :
      (piFin fun _ : Fin s => coin γ).map (fun r i => if r i then a i else b i) =
        piFin fun i => (coin γ).map fun r => if r then a i else b i :=
    (piFin_map (fun _ : Fin s => coin γ) (fun i r => if r then a i else b i)).symm
  simp_rw [h1]
  have h2 (a : Fin s → α) :=
    piFin_bind (fun _ : Fin s => q) (fun i x => (coin γ).map fun r => if r then a i else x)
  simp_rw [h2]
  rw [piFin_bind (fun _ : Fin s => p)
    (fun _ x => q.bind fun b => (coin γ).map fun r => if r then x else b)]
  simp_rw [hone]

/-- Encode an `s`-tuple of elements of `Fin n` into `s * Nat.clog 2 n` bits using `indexBits`. -/
private def encodeSamples {n s : ℕ} (v : Fin s → Fin n) : BitString (s * Nat.clog 2 n) :=
  fun p => indexBits (v (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2

private theorem encodeSamples_injective {n s : ℕ} :
    Function.Injective (encodeSamples (n := n) (s := s)) := fun _ _ h =>
  funext fun i => indexBits_injective (funext fun j => by
    simpa only [encodeSamples, Equiv.symm_apply_apply] using congrFun h (finProdFinEquiv (i, j)))

/-- Build a private-coin SMP protocol for `equality` on `BitString d` from an `s`-sample tester
`T` on `Fin n` and a binary code `enc : BitString d → (Fin m → Bool)`. -/
private noncomputable def smpOfIsolatedTester {n m d s : ℕ} (hm : 3 * m ≤ n) (hm0 : 0 < m)
    (enc : BitString d → (Fin m → Bool)) (T : (Fin s → Fin n) → PMF Bool) :
    PrivateCoinSMP (BitString d) (BitString d) (s * Nat.clog 2 n) :=
  letI : Nonempty (Fin s → Fin n) := ⟨fun _ => ⟨0, by omega⟩⟩
  let decode : BitString (s * Nat.clog 2 n) → (Fin s → Fin n) := Function.invFun encodeSamples
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  { alice := fun x => (iid (codewordDist hm hm0 (enc x)) s).map encodeSamples
    bob := fun y => (iid (codewordDist hm hm0 (enc y)) s).map encodeSamples
    referee := fun u w =>
      (((iid (coin half) s).bind fun r =>
        T fun i => if r i then decode u i else decode w i) true).toReal
    referee_mem := fun _ _ => ⟨ENNReal.toReal_nonneg, toReal_apply_le_one _ true⟩ }

/-- The SMP protocol `smpOfIsolatedTester` accepts `(x, y)` with the exact acceptance probability of
`T` on the 50-50 mixture of Alice's and Bob's codeword distributions. -/
private theorem acceptProb_smpOfIsolatedTester {n m d s : ℕ} (hm : 3 * m ≤ n) (hm0 : 0 < m)
    (enc : BitString d → (Fin m → Bool)) (T : (Fin s → Fin n) → PMF Bool)
    (x y : BitString d) :
    (smpOfIsolatedTester hm hm0 enc T).acceptProb x y =
      Cslib.DistributionTesting.acceptProb T
        (mix ⟨1 / 2, by norm_num, by norm_num⟩
          (codewordDist hm hm0 (enc x)) (codewordDist hm hm0 (enc y))) := by
  have : Nonempty (Fin s → Fin n) := ⟨fun _ => ⟨0, by omega⟩⟩
  set half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  set px := codewordDist hm hm0 (enc x)
  set py := codewordDist hm hm0 (enc y)
  have hdec (v : Fin s → Fin n) : Function.invFun encodeSamples (encodeSamples v) = v :=
    Function.leftInverse_invFun encodeSamples_injective v
  have hlaw :
      (((iid px s).map encodeSamples).bind fun u =>
        ((iid py s).map encodeSamples).bind fun w =>
          (iid (coin half) s).bind fun r =>
            T fun i => if r i then Function.invFun encodeSamples u i
              else Function.invFun encodeSamples w i) = (iid (mix half px py) s).bind T := by
    rw [← iid_mix_eq_bind half px py s]
    simp only [pmf_norm, hdec]
  rw [PrivateCoinSMP.acceptProb, Cslib.DistributionTesting.acceptProb_eq, ← hlaw, bind_apply_toReal]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [bind_apply_toReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  dsimp only [smpOfIsolatedTester]
  ring

/-- **Chiesa-Gur Theorem 4, item 2 (squared form)** [ChiesaGur2018, p. 53:5 and Section 5.2,
pp. 53:8-53:9]: every `s`-sample distribution tester for `isolatedProperty n` at proximity
`ε ≤ 1 / 20` satisfies `n ≤ 257 * (s * Nat.clog 2 n + 1) ^ 2`. -/
theorem bpp_lower_bound_isolatedProperty {n s : ℕ} {T : (Fin s → Fin n) → PMF Bool} {ε : ℝ}
    (hT : IsTester T (isolatedProperty n) ε) (hε : ε ≤ 1 / 20) :
    (n : ℝ) ≤ 257 * ((s * Nat.clog 2 n + 1 : ℕ) : ℝ) ^ 2 := by
  by_cases hn : n ≤ 256
  · have h1 : 1 ≤ s * Nat.clog 2 n + 1 := Nat.succ_pos _
    cast_nlinarith [hn, h1]
  · set m : ℕ := n / 3
    have hm : 3 * m ≤ n := Nat.mul_div_le n 3
    have hm0 : 0 < m := by omega
    obtain ⟨enc, henc⟩ := exists_binary_code_tenth m
    let P := smpOfIsolatedTester hm hm0 enc T
    have hcomp : P.Computes equality (1 / 3) := fun x y => by
      rw [show P.acceptProb x y = _ from acceptProb_smpOfIsolatedTester hm hm0 enc T x y]
      refine ⟨fun hxy => ?_, fun hxy => ?_⟩
      · rcases (by simpa [equality] using hxy : x = y) with rfl
        rw [mix_self]
        linarith [hT.accept _ (codewordDist_mem_isolatedProperty hm hm0 (enc x))]
      · refine hT.reject _ fun q hq => (hε.trans ?_).trans
          (farFrom_isolatedProperty_mix_codewordDist hm hm0 (enc x) (enc y) q hq)
        have hlt := Nat.lt_of_floor_lt (henc x y (by simpa [equality] using hxy))
        have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
        linarith
    have hbk := P.sqrt_lower_bound_equality hcomp (by norm_num : (1 / 3 : ℝ) < 1 / 2)
    have hnat_nd : 4 * n ≤ 75 * ((4 * m) / 25) + 80 := by omega
    have h1 : 1 ≤ s * Nat.clog 2 n + 1 := Nat.succ_pos _
    have hlog2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
    cast_nlinarith [hbk, hnat_nd, h1, hlog2]

/-- **Chiesa-Gur Theorem 4, item 2 (explicit `Ω(√n / log n)` form)** [ChiesaGur2018, p. 53:5]:
for every `n ≥ 2` and `ε ≤ 1 / 20`, any `s`-sample distribution tester for `isolatedProperty n`
requires `(√n / 17 - 1) / Nat.clog 2 n ≤ s`. -/
theorem sqrt_div_log_le_of_isTester_isolatedProperty {n s : ℕ}
    {T : (Fin s → Fin n) → PMF Bool} {ε : ℝ}
    (hT : IsTester T (isolatedProperty n) ε) (hε : ε ≤ 1 / 20) (hn : 2 ≤ n) :
    (Real.sqrt (n : ℝ) / 17 - 1) / (Nat.clog 2 n : ℝ) ≤ (s : ℝ) := by
  have hsq := bpp_lower_bound_isolatedProperty hT hε
  have hlog1 : 1 ≤ Nat.clog 2 n := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    have hle := Nat.le_pow_clog one_lt_two n
    rw [h0, pow_zero] at hle
    omega
  have hlog_pos : (0 : ℝ) < (Nat.clog 2 n : ℝ) := Nat.cast_pos.mpr hlog1
  have hsqrt : Real.sqrt (n : ℝ) ≤ 17 * ((s * Nat.clog 2 n + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg ((s * Nat.clog 2 n + 1 : ℕ) : ℝ)]
  rw [div_le_iff₀ hlog_pos]
  cast_linarith [hsqrt]

/-! ### Concrete witnesses -/

/-- Concrete codeword-mixture witness on `Fin 6` (`m = 2`): two codewords at Hamming distance `1`
individually lie in `isolatedProperty 6`, while their 50-50 mixture is `(1 / 4)`-far from
`isolatedProperty 6`. -/
private example :
    let hm : 3 * 2 ≤ 6 := by omega
    let c₁ : Fin 2 → Bool := fun _ => false
    let c₂ : Fin 2 → Bool := fun j => decide (j.val = 0)
    codewordDist hm (by omega) c₁ ∈ isolatedProperty 6 ∧
      FarFrom (mix ⟨1 / 2, by norm_num, by norm_num⟩
        (codewordDist hm (by omega) c₁) (codewordDist hm (by omega) c₂))
        (isolatedProperty 6) (1 / 4) := by
  intro hm c₁ c₂
  refine ⟨codewordDist_mem_isolatedProperty hm (by omega) c₁, ?_⟩
  have hdist : hammingDist c₁ c₂ = 1 := by decide
  simpa only [hdist, Nat.cast_one, Nat.cast_ofNat, show (1 : ℝ) / (2 * 2) = 1 / 4 by norm_num] using
    farFrom_isolatedProperty_mix_codewordDist hm (by omega) c₁ c₂

/-- Concrete lower-bound witness on `Fin 258`: no `0`-sample tester can test `isolatedProperty 258`
at proximity `1 / 20`. -/
private example :
    ¬ ∃ T : (Fin 0 → Fin 258) → PMF Bool, IsTester T (isolatedProperty 258) (1 / 20) := by
  rintro ⟨T, hT⟩
  have h := bpp_lower_bound_isolatedProperty hT le_rfl
  norm_num at h

end Cslib.DistributionTesting.Interactive
