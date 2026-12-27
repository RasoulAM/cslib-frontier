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
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Data.List.CycleLemma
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

* the count `(n i + 1) |K(i, n)| = binom(n i + 1, i)` (`Cslib.Language.mul_ncard_markovLayer`),
  by the cycle lemma (`Cslib.ForMathlib.List.exists_rotate_forall_sum_take_nonneg`,
  `Cslib.ForMathlib.List.not_forall_sum_take_rotate_nonneg`): every word of length `n i + 1` with
  `i` letters `1` has weight `-1`, exactly one of its rotations satisfies the characterization
  `Cslib.Language.mem_markovCode_iff`, and the rotations of a word of `K(i, n)` are distinct; for
  `n = 2` this gives the Catalan number `|K(i, 2)| = C_i` (`Cslib.Language.ncard_markovLayer_two`);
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

/-- The words of `K(i, n)`, as a finset. -/
private noncomputable def layer (n i : ℕ) : Finset (List Bool) :=
  (finite_setOf_markovLayer n i).toFinset

private theorem mem_layer {n i : ℕ} {w : List Bool} : w ∈ layer n i ↔ MarkovLayer n i w :=
  Set.Finite.mem_toFinset _

/-- The weight of a word in terms of its length and its number of `1`s. -/
private theorem sum_map_weight (n : ℕ) (u : List Bool) :
    (u.map fun b => if b then (n : ℤ) - 1 else -1).sum = n * u.count true - u.length := by
  induction u with
  | nil => simp
  | cons b u ih => cases b <;> simp [ih] <;> ring

/-- The `n i + 1` rotations of the words of `K(i, n)` are pairwise distinct (the uniqueness half
of the cycle lemma). -/
private theorem rotate_injOn_layer {n i : ℕ} :
    Set.InjOn (fun x : List Bool × ℕ => x.1.rotate x.2) ↑(layer n i ×ˢ range (n * i + 1)) := by
  rintro ⟨w, k⟩ hwk ⟨w', k'⟩ hwk' h
  simp only [coe_product, Set.mem_prod, mem_coe, mem_range, mem_layer] at hwk hwk' h
  wlog hle : k ≤ k' generalizing w w' k k'
  · exact (this w' k' w k h.symm hwk' hwk (by omega)).symm
  obtain ⟨⟨hw, hk⟩, hw', hk'⟩ := And.intro hwk hwk'
  have hl := hw.length_eq
  have hl' := hw'.length_eq
  have hrot : w = w'.rotate (k' - k) := by
    have := congrArg (List.rotate · (w.length - k)) h
    simp only [List.rotate_rotate] at this
    rwa [Nat.add_sub_cancel' (show k ≤ w.length by omega), List.rotate_length,
      show k' + (w.length - k) = k' - k + w'.length by omega, ← List.rotate_rotate,
      ← List.length_rotate w' (k' - k), List.rotate_length] at this
  obtain rfl : k = k' := by
    by_contra hne
    obtain ⟨h1, h2⟩ := mem_markovCode_iff.1 (⟨i, hw'⟩ : w' ∈ markovCode n)
    have h3 := (mem_markovCode_iff.1 (⟨i, hw⟩ : w ∈ markovCode n)).2
    rw [hrot, List.map_rotate, List.length_rotate] at h3
    exact Cslib.ForMathlib.List.not_forall_sum_take_rotate_nonneg (by omega)
      (fun j hj => h2 j (by simpa using hj)) (d := k' - k) (by omega) (by simp; omega)
      (fun j hj => h3 j (by simpa using hj))
  rw [List.rotate_eq_rotate] at h
  rw [h]

/-- [JurgensenKonstantinidis1997, p. 591]: `K(i, n)` has `binom(n i + 1, i) / (n i + 1)` words,
stated without division: `(n i + 1) |K(i, n)| = binom(n i + 1, i)`. The proof is the cycle lemma:
each word of length `n i + 1` with `i` letters `1` has exactly one rotation in `K(i, n)`, and the
`n i + 1` rotations of a word of `K(i, n)` are distinct. -/
theorem mul_ncard_markovLayer (n i : ℕ) :
    (n * i + 1) * {w | MarkovLayer n i w}.ncard = (n * i + 1).choose i := by
  classical
  set N := n * i + 1
  have hW : ∀ u : List Bool, u ∈ (Cslib.BitString.weightLayer N i).image List.ofFn ↔
      u.length = N ∧ u.count true = i := fun u => by
    refine ⟨fun hu => ?_, fun ⟨hl, hc⟩ => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
      exact ⟨List.length_ofFn, by rw [Cslib.BitString.count_true_ofFn]; simpa using hx⟩
    · obtain ⟨x, rfl⟩ : ∃ x : Fin N → Bool, List.ofFn x = u :=
        ⟨fun j => u.get (j.cast hl.symm), List.ext_get (by rw [List.length_ofFn, hl])
          fun m _ _ => by rw [List.get_ofFn]; rfl⟩
      exact mem_image.2 ⟨x, Cslib.BitString.mem_weightLayer.2
        (by rwa [Cslib.BitString.count_true_ofFn] at hc), rfl⟩
  have himage : (layer n i ×ˢ range N).image (fun x => x.1.rotate x.2) =
      (Cslib.BitString.weightLayer N i).image List.ofFn := by
    ext u
    rw [hW, mem_image]
    constructor
    · rintro ⟨⟨w, k⟩, hwk, rfl⟩
      obtain ⟨hw, -⟩ := mem_product.1 hwk
      exact ⟨by rw [List.length_rotate, (mem_layer.1 hw).length_eq], by
        rw [(List.rotate_perm w k).count_eq, (mem_layer.1 hw).count_true]⟩
    · rintro ⟨hl, hc⟩
      have hsum : (u.map fun b => if b then (n : ℤ) - 1 else -1).sum = -1 := by
        rw [sum_map_weight, hc, hl]
        push_cast [N]
        ring
      obtain ⟨k, hk1, hkN, hk⟩ := Cslib.ForMathlib.List.exists_rotate_forall_sum_take_nonneg hsum
      rw [List.length_map] at hkN
      obtain ⟨j, hj⟩ : u.rotate k ∈ markovCode n := mem_markovCode_iff.2
        ⟨by rw [List.map_rotate, (List.rotate_perm _ k).sum_eq, hsum],
          fun j hj => by simpa [List.map_rotate] using hk j (by simpa using hj)⟩
      obtain rfl : j = i := by rw [← hj.count_true, (List.rotate_perm u k).count_eq, hc]
      refine ⟨(u.rotate k, N - k), mem_product.2 ⟨mem_layer.2 hj, mem_range.2 (by omega)⟩, ?_⟩
      dsimp only
      rw [List.rotate_rotate, ← hl, Nat.add_sub_cancel' (hl ▸ hkN), List.rotate_length]
  have hcard := card_image_of_injOn (rotate_injOn_layer (n := n) (i := i))
  rw [himage, card_image_of_injective _ List.ofFn_injective, Cslib.BitString.card_weightLayer,
    card_product, card_range] at hcard
  rw [Set.ncard_eq_toFinset_card _ (finite_setOf_markovLayer n i)]
  change N * #(layer n i) = _
  rw [hcard, mul_comm]

/-- [JurgensenKonstantinidis1997, p. 591] for `n = 2`: `K(i, 2)` has
`binom(2i + 1, i) / (2i + 1)` words, the Catalan number `C_i`. -/
theorem ncard_markovLayer_two (i : ℕ) : {w | MarkovLayer 2 i w}.ncard = catalan i := by
  have h2 := Nat.add_one_mul_choose_eq (2 * i) i
  rw [Nat.choose_symm_half] at h2
  have h3 := succ_mul_catalan_eq_centralBinom i
  rw [Nat.centralBinom_eq_two_mul_choose] at h3
  refine Nat.eq_of_mul_eq_mul_left (show 0 < (2 * i + 1) * (i + 1) by positivity) ?_
  calc (2 * i + 1) * (i + 1) * {w | MarkovLayer 2 i w}.ncard
      = (2 * i + 1) * {w | MarkovLayer 2 i w}.ncard * (i + 1) := by ring
    _ = (2 * i + 1) * (2 * i).choose i := by rw [mul_ncard_markovLayer, h2]
    _ = (2 * i + 1) * ((i + 1) * catalan i) := by rw [h3]
    _ = (2 * i + 1) * (i + 1) * catalan i := by ring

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
    rw [← ncard_markovLayer_two, Set.ncard_eq_toFinset_card _ (finite_setOf_markovLayer 2 k)]
    change #(layer 2 k) ≤ n
    refine (card_le_card (t := (range n).image κ) fun w hw => ?_).trans
      (card_image_le.trans (card_range n).le)
    obtain ⟨m, rfl⟩ : w ∈ Set.range κ := hrange ▸ ⟨k, mem_layer.1 hw⟩
    refine mem_image.2 ⟨m, mem_range.2 (lt_of_not_ge fun hnm => ?_), rfl⟩
    have := hmono hnm
    simp only [hM.length_eq, (mem_layer.1 hw).length_eq] at this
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
