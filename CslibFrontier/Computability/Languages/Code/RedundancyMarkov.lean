/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Redundancy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import CslibFrontier.Foundations.Data.BitString.List.RankCode
import CslibFrontier.Foundations.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Finite.List

/-!
# Markov's prefix codes: counting, completeness, and redundancy `(3/2) log₂ log₂ n`

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §11, p. 591] describe Markov's
languages `K(i, n)` and `K(n) = ⋃ᵢ K(i, n)` over `{0, 1}` (`Cslib.Language.MarkovLayer`,
`Cslib.Language.markovCode`) and state, besides the facts proved in
`CslibFrontier.Computability.Languages.Code.Redundancy`, that "every word is a prefix of some word
in `K(n)`", that `|K(i, n)| = binom(n i + 1, i) / (n i + 1)`, and that for an injective,
length-monotonic `κ` with `K_κ = K(2)` one computes `lim ϱ_κ(i) / ((3/2) log₂ log₂ i) ≤ 1`,
which gives Theorem 11.5(2) (p. 590): for `r = 2` there is an injective, length-monotonic `κ`
with `K_κ ∈ L_p ∩ L_ol-free` and `ϱ_κ(n) ≲ (3/2) log₂ log₂ n`, where `f ≲ g` means
`limsup f(n) / g(n) ≤ 1`. The chapter gives no proofs; the proofs here are original.

This module proves:

* the count for `n = 2`: `|K(i, 2)|` is the Catalan number `binom(2i + 1, i) / (2i + 1)`
  (`Cslib.Language.ncard_markovLayer_two`);
* the completeness claim, corrected: read literally it is false, since `00` is a prefix of no
  word of `K(n)` (`Cslib.Language.not_forall_exists_prefix_markovCode`); every word is a prefix
  of a concatenation of words of `K(n)`, i.e. of a word of `K(n)*`
  (`Cslib.Language.exists_prefix_flatten_markovCode`);
* the redundancy bound `ϱ_κ(n) ≤ (3/2) log₂ log₂ n + 7` for `n ≥ 8` and every length-monotonic
  `κ` with `K_κ = K(2)` (`Cslib.Language.redundancy_le_of_range_eq_markovCode`);
* Theorem 11.5(2) (`Cslib.Language.exists_isPrefixFree_isOverlapFree_redundancy_le`).

The bound uses that the `n` code words `κ(0), …, κ(n - 1)` include all of `K(k, 2)` when
`|κ(n)| = 2k + 3`, so the Catalan number `C_k` is at most `n`, together with the elementary
estimate `16^k ≤ (4k + 1) binom(2k, k)²` (`Nat.sixteen_pow_le_mul_centralBinom_sq`).

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open InformationTheory Filter Topology Finset

private theorem markovLayer_zero_iff {n : ℕ} {w : List Bool} :
    MarkovLayer n 0 w ↔ w = [false] := by
  refine ⟨fun h => ?_, fun h => h ▸ .zero⟩
  generalize hi : 0 = i at h
  cases h with
  | zero => rfl
  | cons => omega

private theorem markovLayer_two_succ_iff {i : ℕ} {w : List Bool} :
    MarkovLayer 2 (i + 1) w ↔ ∃ j₁ j₂ u v, j₁ + j₂ = i ∧ MarkovLayer 2 j₁ u ∧
      MarkovLayer 2 j₂ v ∧ w = true :: (u ++ v) := by
  constructor
  · intro h
    generalize hi : i + 1 = k at h
    cases h with
    | zero => omega
    | cons j ws hw =>
      refine ⟨j 0, j 1, ws 0, ws 1, ?_, hw 0, hw 1, by simp [List.ofFn_succ]⟩
      simp only [Fin.sum_univ_two] at hi
      omega
  · rintro ⟨j₁, j₂, u, v, rfl, hu, hv, rfl⟩
    simpa [Fin.sum_univ_two, List.ofFn_succ] using
      MarkovLayer.cons ![j₁, j₂] ![u, v] (Fin.forall_fin_two.2 ⟨hu, hv⟩)

private theorem finite_setOf_markovLayer (n i : ℕ) : {w | MarkovLayer n i w}.Finite :=
  (List.finite_length_eq Bool (n * i + 1)).subset fun _ hw => MarkovLayer.length_eq hw

/-- The words of `K(i, 2)`, as a finset. -/
private noncomputable def layerTwo (i : ℕ) : Finset (List Bool) :=
  (finite_setOf_markovLayer 2 i).toFinset

private theorem mem_layerTwo {i : ℕ} {w : List Bool} : w ∈ layerTwo i ↔ MarkovLayer 2 i w :=
  Set.Finite.mem_toFinset _

/-- Words `1uv` with `u, v ∈ K(2)` determine `u` and `v`. -/
private theorem cons_append_inj {u v u' v' : List Bool} (hu : u ∈ markovCode 2)
    (hu' : u' ∈ markovCode 2) (h : true :: (u ++ v) = true :: (u' ++ v')) : u = u' ∧ v = v' :=
  Cslib.BitString.append_inj_of_isPrefixFree (isPrefixFree_markovCode 2) hu hu'
    (List.cons_injective h)

private theorem card_layerTwo (i : ℕ) : (layerTwo i).card = catalan i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  rcases i with _ | m
  · have : layerTwo 0 = {[false]} := by ext w; simp [mem_layerTwo, markovLayer_zero_iff]
    simp [this]
  have hT : layerTwo (m + 1) = (antidiagonal m).biUnion fun p =>
      (layerTwo p.1 ×ˢ layerTwo p.2).image fun x => true :: (x.1 ++ x.2) := by
    ext w
    simp only [mem_layerTwo, markovLayer_two_succ_iff, mem_biUnion, mem_antidiagonal, mem_image,
      mem_product]
    constructor
    · rintro ⟨j₁, j₂, u, v, h, hu, hv, rfl⟩
      exact ⟨(j₁, j₂), h, (u, v), ⟨hu, hv⟩, rfl⟩
    · rintro ⟨⟨j₁, j₂⟩, h, ⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      exact ⟨j₁, j₂, u, v, h, hu, hv, rfl⟩
  rw [hT, card_biUnion, catalan_succ']
  · refine sum_congr rfl fun p hp => ?_
    have hp' := mem_antidiagonal.1 hp
    rw [card_image_of_injOn, card_product, ih _ (by omega), ih _ (by omega)]
    rintro ⟨u, v⟩ huv ⟨u', v'⟩ huv' h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_layerTwo] at huv huv'
    obtain ⟨rfl, rfl⟩ := cons_append_inj ⟨_, huv.1⟩ ⟨_, huv'.1⟩ h
    rfl
  · intro p hp q hq hpq
    refine disjoint_left.2 fun w hw hw' => hpq ?_
    simp only [mem_image, mem_product, mem_layerTwo, Prod.exists] at hw hw'
    obtain ⟨u, v, ⟨hu, -⟩, rfl⟩ := hw
    obtain ⟨u', v', ⟨hu', -⟩, h⟩ := hw'
    obtain ⟨rfl, -⟩ := cons_append_inj ⟨_, hu'⟩ ⟨_, hu⟩ h
    have h1 := hu.length_eq.symm.trans hu'.length_eq
    have hp' := mem_antidiagonal.1 (mem_coe.1 hp)
    have hq' := mem_antidiagonal.1 (mem_coe.1 hq)
    ext <;> omega

/-- [JurgensenKonstantinidis1997, p. 591] for `n = 2`: `K(i, 2)` has
`binom(2i + 1, i) / (2i + 1)` words, the Catalan number `C_i`. -/
theorem ncard_markovLayer_two (i : ℕ) : {w | MarkovLayer 2 i w}.ncard = catalan i := by
  rw [Set.ncard_eq_toFinset_card _ (finite_setOf_markovLayer 2 i)]
  exact card_layerTwo i

/-- The completeness claim of [JurgensenKonstantinidis1997, p. 591], "every word is a prefix of
some word in `K(n)`", is false as printed: `00` is a prefix of no word of `K(n)`, since the
prefix code `K(n)` contains `0`. See `exists_prefix_flatten_markovCode` for the corrected
statement. -/
theorem not_forall_exists_prefix_markovCode (n : ℕ) :
    ¬ ∀ u : List Bool, ∃ w ∈ markovCode n, u <+: w := by
  intro h
  obtain ⟨w, hw, hp⟩ := h [false, false]
  obtain rfl : [false] = w :=
    isPrefixFree_markovCode n _ ⟨0, .zero⟩ _ hw ((List.prefix_append [false] [false]).trans hp)
  simpa using hp.length_le

/-- `1 w₁ ⋯ wₙ ∈ K(n)` for `w₁, …, wₙ ∈ K(n)`. -/
private theorem cons_flatten_mem_markovCode {v : List (List Bool)} {n : ℕ}
    (hv : ∀ w ∈ v, w ∈ markovCode n) (hlen : v.length = n) :
    true :: v.flatten ∈ markovCode n := by
  subst hlen
  choose idx hidx using fun k : Fin v.length => hv _ (List.get_mem v k)
  have h := MarkovLayer.cons idx v.get hidx
  rw [List.ofFn_get] at h
  exact ⟨_, h⟩

/-- The completeness claim of [JurgensenKonstantinidis1997, p. 591], corrected: every word over
`{0, 1}` is a prefix of a concatenation of words of `K(n)`, that is, of a word of `K(n)*`. -/
theorem exists_prefix_flatten_markovCode (n : ℕ) (u : List Bool) :
    ∃ ws : List (List Bool), (∀ w ∈ ws, w ∈ markovCode n) ∧ u <+: ws.flatten := by
  induction u with
  | nil => exact ⟨[], by simp, List.nil_prefix⟩
  | cons b u ih =>
    obtain ⟨ws, hws, hu⟩ := ih
    have h0 : [false] ∈ markovCode n := ⟨0, .zero⟩
    cases b
    · refine ⟨[false] :: ws, ?_, by simpa using hu⟩
      simpa [h0] using hws
    · set ws' := ws ++ List.replicate n [false]
      have hws' : ∀ w ∈ ws', w ∈ markovCode n := by
        simp only [ws', List.mem_append, List.mem_replicate]
        rintro w (hw | ⟨-, rfl⟩)
        exacts [hws w hw, h0]
      refine ⟨(true :: (ws'.take n).flatten) :: ws'.drop n, ?_, ?_⟩
      · simp only [List.mem_cons]
        rintro w (rfl | hw)
        · exact cons_flatten_mem_markovCode (fun w hw => hws' w (List.mem_of_mem_take hw))
            (by simp [ws'])
        · exact hws' w (List.mem_of_mem_drop hw)
      · rw [List.flatten_cons, List.cons_append, ← List.flatten_append, List.take_append_drop]
        simpa [ws'] using hu.trans (List.prefix_append _ _)

/-- If `C_k ≤ n`, then `16^k ≤ 4 (k + 1)³ n²` and `2^k ≤ 32 n²`. -/
private theorem pow_le_of_catalan_le {k n : ℕ} (h : catalan k ≤ n) :
    2 ^ (4 * k) ≤ 2 ^ 2 * (k + 1) ^ 3 * n ^ 2 ∧ 2 ^ k ≤ 2 ^ 5 * n ^ 2 := by
  have hc : k.centralBinom ≤ (k + 1) * n := by
    rw [← succ_mul_catalan_eq_centralBinom]
    exact Nat.mul_le_mul_left _ h
  have h16 : 2 ^ (4 * k) ≤ 2 ^ 2 * (k + 1) ^ 3 * n ^ 2 := by
    calc 2 ^ (4 * k) = 16 ^ k := by rw [pow_mul]; norm_num
      _ ≤ (4 * k + 1) * k.centralBinom ^ 2 := Nat.sixteen_pow_le_mul_centralBinom_sq k
      _ ≤ (4 * k + 4) * ((k + 1) * n) ^ 2 := by gcongr; omega
      _ = 2 ^ 2 * (k + 1) ^ 3 * n ^ 2 := by ring
  refine ⟨h16, Nat.le_of_mul_le_mul_right (c := 8 ^ k) ?_ (by positivity)⟩
  have hk : (k + 1) ^ 3 ≤ 8 ^ (k + 1) := by
    calc (k + 1) ^ 3 ≤ (2 ^ (k + 1)) ^ 3 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 3
      _ = 8 ^ (k + 1) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc 2 ^ k * 8 ^ k = 2 ^ (4 * k) := by rw [show 8 = 2 ^ 3 by rfl, ← pow_mul, ← pow_add]; ring_nf
    _ ≤ 2 ^ 2 * 8 ^ (k + 1) * n ^ 2 := h16.trans (by gcongr)
    _ = 2 ^ 5 * n ^ 2 * 8 ^ k := by ring

/-- The real-logarithm form of `pow_le_of_catalan_le`. -/
private theorem logb_bounds_of_catalan_le {k n : ℕ} (h : catalan k ≤ n) (hn : 1 ≤ n) :
    (4 * k : ℝ) ≤ 2 + 3 * Real.logb 2 (k + 1) + 2 * Real.logb 2 n ∧
      (k : ℝ) ≤ 5 + 2 * Real.logb 2 n := by
  obtain ⟨h1, h2⟩ := pow_le_of_catalan_le h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : ∀ m : ℕ, Real.logb 2 ((2 : ℝ) ^ m) = m := fun m => by
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hlog {a b : ℕ} (hab : a ≤ b) (ha : 0 < a) : Real.logb 2 a ≤ Real.logb 2 b :=
    Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast ha) (by exact_mod_cast hab)
  have e1 := hlog h1 (by positivity)
  have e2 := hlog h2 (by positivity)
  simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at e1 e2
  rw [hl, Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity)
    (by positivity), hl, Real.logb_pow, Real.logb_pow] at e1
  rw [hl, Real.logb_mul (by positivity) (by positivity), hl, Real.logb_pow] at e2
  push_cast at e1 e2
  constructor <;> linarith

/-- [JurgensenKonstantinidis1997, p. 591]: if `κ` is length-monotonic and `K_κ = K(2)`, then
`ϱ_κ(n) ≤ (3/2) log₂ log₂ n + 7` for `n ≥ 8`. The source states the consequence
`lim ϱ_κ(n) / ((3/2) log₂ log₂ n) ≤ 1` for injective `κ`; injectivity is not needed. -/
theorem redundancy_le_of_range_eq_markovCode {κ : ℕ → List Bool}
    (hmono : Monotone fun i => (κ i).length) (hrange : Set.range κ = markovCode 2) {n : ℕ}
    (hn : 8 ≤ n) :
    (redundancy κ n : ℝ) ≤ 3 / 2 * Real.logb 2 (Real.logb 2 n) + 7 := by
  obtain ⟨M, hM⟩ : κ n ∈ markovCode 2 := hrange ▸ ⟨n, rfl⟩
  have hred : (redundancy κ n : ℝ) = 2 * M - Nat.log 2 n := by
    simp only [redundancy, Fintype.card_bool, hM.length_eq]
    push_cast
    ring
  set y := Real.logb 2 n
  have hy3 : (3 : ℝ) ≤ y := by
    have : 3 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two (by simpa using hn)
    exact (by exact_mod_cast this : (3 : ℝ) ≤ Nat.log 2 n).trans (Real.natLog_le_logb n 2)
  have hyn : y < Nat.log 2 n + 1 := by
    rw [← Real.natFloor_logb_natCast]
    exact Nat.lt_floor_add_one _
  have hLL : 0 ≤ Real.logb 2 y := Real.logb_nonneg one_lt_two (by linarith)
  rcases M with _ | k
  · rw [hred]
    have := (Nat.cast_nonneg (Nat.log 2 n) : (0 : ℝ) ≤ _)
    push_cast
    linarith
  -- all of `K(k, 2)` occurs among `κ 0, …, κ (n - 1)`
  have hcat : catalan k ≤ n := by
    rw [← card_layerTwo]
    refine (card_le_card (t := (range n).image κ) fun w hw => ?_).trans
      (card_image_le.trans (card_range n).le)
    obtain ⟨m, rfl⟩ : w ∈ Set.range κ := hrange ▸ ⟨k, mem_layerTwo.1 hw⟩
    refine mem_image.2 ⟨m, mem_range.2 (lt_of_not_ge fun hnm => ?_), rfl⟩
    have := hmono hnm
    simp only [hM.length_eq, (mem_layerTwo.1 hw).length_eq] at this
    omega
  obtain ⟨h1, h2⟩ := logb_bounds_of_catalan_le hcat (by omega)
  have hk : Real.logb 2 ((k : ℝ) + 1) ≤ 2 + Real.logb 2 y := by
    have : Real.logb 2 ((k : ℝ) + 1) ≤ Real.logb 2 (2 ^ 2 * y) :=
      Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
    rwa [Real.logb_mul (by positivity) (by linarith), Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_ofNat] at this
  rw [hred]
  push_cast
  linarith

/-- An injective, length-monotonic enumeration of `K(2)`. -/
private theorem exists_enum_markovCode :
    ∃ κ : ℕ → List Bool, Function.Injective κ ∧ Monotone (fun i => (κ i).length) ∧
      Set.range κ = markovCode 2 := by
  open Cslib.BitString in
  let p : ℕ → Prop := fun m => rankEncode m ∈ markovCode 2
  let wit : ℕ → List Bool := fun i => Nat.rec [false] (fun _ w => true :: ([false] ++ w)) i
  have hwit : ∀ i, MarkovLayer 2 i (wit i) := by
    intro i
    induction i with
    | zero => exact .zero
    | succ i ih =>
      exact (markovLayer_two_succ_iff (i := i)).2 ⟨0, i, [false], wit i, zero_add i, .zero, ih, rfl⟩
  have hinf : (Set.ofPred p).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun i => rankDecode (wit i)) ?_ ?_
    · intro i j h
      have := congrArg List.length (rankEquiv.symm.injective h)
      rw [(hwit i).length_eq, (hwit j).length_eq] at this
      omega
    · intro i
      exact ⟨i, by simpa [p, rankEncode_rankDecode] using hwit i⟩
  refine ⟨fun n => rankEncode (Nat.nth p n), rankEquiv.injective.comp (Nat.nth_injective hinf),
    fun a b h => ?_, ?_⟩
  · simp only [length_rankEncode]
    exact Nat.log_mono_right (Nat.succ_le_succ (Nat.nth_monotone hinf h))
  · ext w
    refine ⟨fun ⟨n, hn⟩ => hn ▸ Nat.nth_mem_of_infinite hinf n, fun hw => ?_⟩
    obtain ⟨n, hn⟩ : rankDecode w ∈ Set.range (Nat.nth p) := by
      rw [Nat.range_nth_of_infinite hinf]
      simpa [p, rankEncode_rankDecode] using hw
    exact ⟨n, by simp [hn, rankEncode_rankDecode]⟩

/-- [JurgensenKonstantinidis1997, Theorem 11.5(2), p. 590]: over `{0, 1}` there is an injective,
length-monotonic `κ : ℕ → {0, 1}*` whose image (here Markov's `K(2)`) is an overlap-free prefix
code and whose redundancy satisfies `ϱ_κ(n) ≲ (3/2) log₂ log₂ n`: for every `ε > 0`, eventually
`ϱ_κ(n) ≤ (1 + ε) (3/2) log₂ log₂ n`. The proof is original. -/
theorem exists_isPrefixFree_isOverlapFree_redundancy_le :
    ∃ κ : ℕ → List Bool, Function.Injective κ ∧ Monotone (fun i => (κ i).length) ∧
      IsPrefixFree (Set.range κ) ∧ IsOverlapFree (Set.range κ) ∧
      ∀ ε > 0, ∀ᶠ n in atTop,
        (redundancy κ n : ℝ) ≤ (1 + ε) * (3 / 2 * Real.logb 2 (Real.logb 2 n)) := by
  obtain ⟨κ, hinj, hmono, hrange⟩ := exists_enum_markovCode
  refine ⟨κ, hinj, hmono, hrange ▸ isPrefixFree_markovCode 2,
    hrange ▸ isOverlapFree_markovCode 2, fun ε hε => ?_⟩
  have hX : Tendsto (fun n : ℕ => Real.logb 2 (Real.logb 2 n)) atTop atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp
      ((Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 8, hX.eventually_ge_atTop (14 / (3 * ε))] with n hn hX'
  have h := redundancy_le_of_range_eq_markovCode hmono hrange hn
  have : 14 / 3 ≤ ε * Real.logb 2 (Real.logb 2 n) := by
    rw [div_le_iff₀ (by positivity)] at hX'
    linarith
  nlinarith

end Cslib.Language
