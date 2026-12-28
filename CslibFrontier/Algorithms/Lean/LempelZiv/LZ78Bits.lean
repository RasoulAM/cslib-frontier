/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.LempelZiv.LZ78Count
public import CslibFrontier.Foundations.Data.BitString.Counter
public import CslibFrontier.Foundations.Data.BitString.List.Binary

import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Tactic.LinarithCast

/-!
# The LZ78 bit code and its length

`encodeBits e x` writes the LZ78 (pointer, symbol) pairs of `x` as bits ([ZivLempel1978];
[CoverThomas2006], Ch. 13). The `i`-th pair (counting from `1`) has a pointer in
`{0, …, i - 1}`, written in `⌈log₂ i⌉` bits, and a symbol, written in `⌈log₂ k⌉` bits through a
fixed numbering `e : α ≃ Fin k` of the alphabet; numbers are written least significant bit first
(`Cslib.BitString.lowBits`). The widths depend only on the position, so the decoder needs no
separators. For `k ≥ 2` every pair has at least one bit and `decodeBits` recovers the input.

The length of the code of an input of length `n` with `c` phrases is exactly
`∑_{i=1}^{c} (⌈log₂ i⌉ + ⌈log₂ k⌉) ≤ c (⌈log₂ c⌉ + ⌈log₂ k⌉)`. With the distinct-parsing bound
`c log_k c ≤ n + 2c` this gives `⌈log₂ k⌉ (n + 4c)`, and with `c ≤ n / ((1 - ε_n) log_k n)`
the worst-case length `⌈log₂ k⌉ n (1 + 4 / ((1 - ε_n) log_k n)) = ⌈log₂ k⌉ n (1 + o(1))`: LZ78
never expands its input by more than a vanishing fraction over the fixed-length code of
`⌈log₂ k⌉ n` bits.

## Main definitions

* `Cslib.Algorithms.Lean.LempelZiv.LZ78.pairsToBits`,
  `Cslib.Algorithms.Lean.LempelZiv.LZ78.bitsToPairs`: the bit code of (pointer, symbol) pairs.
* `Cslib.Algorithms.Lean.LempelZiv.LZ78.PointersLt`: the dictionary-bounds invariant on pairs.
* `Cslib.Algorithms.Lean.LempelZiv.LZ78.encodeBits`,
  `Cslib.Algorithms.Lean.LempelZiv.LZ78.decodeBits`: the LZ78 bit code.
* `Cslib.Algorithms.Lean.LempelZiv.LZ78.bitsToPairsImpl`,
  `Cslib.Algorithms.Lean.LempelZiv.LZ78.decodeBitsImpl`: single-pass and array-backed compiler
  implementations of `bitsToPairs` and `decodeBits` (no formal running-time theorem is claimed).

## Main results

* `Cslib.Algorithms.Lean.LempelZiv.LZ78.bitsToPairs_pointersLt`: every pair list accepted by
  `bitsToPairs` satisfies `PointersLt`.
* `Cslib.Algorithms.Lean.LempelZiv.LZ78.pairsToBits_of_bitsToPairs`: re-encoding any pair list
  accepted by `bitsToPairs` recovers the exact input bitstring.
* `Cslib.Algorithms.Lean.LempelZiv.LZ78.decodeBits_encodeBits`: the bit code is lossless.
* `Cslib.Algorithms.Lean.LempelZiv.LZ78.bitsToPairs_eq_bitsToPairsImpl`,
  `Cslib.Algorithms.Lean.LempelZiv.LZ78.decodeBits_eq_decodeBitsImpl`: proved `@[csimp]`
  replacements of `bitsToPairs` and `decodeBits`.
* `Cslib.Algorithms.Lean.LempelZiv.LZ78.length_encodeBits`: the exact length.
* `Cslib.Algorithms.Lean.LempelZiv.LZ78.length_encodeBits_le`: at most
  `c (⌈log₂ c⌉ + ⌈log₂ k⌉)`.
* `Cslib.Algorithms.Lean.LempelZiv.LZ78.length_encodeBits_le_mul_add`: at most
  `⌈log₂ k⌉ (n + 4c)`.
* `Cslib.Algorithms.Lean.LempelZiv.LZ78.length_encodeBits_le_mul_one_add`,
  `Cslib.Algorithms.Lean.LempelZiv.LZ78.tendsto_four_div_one_sub_epsilon_mul_logb`,
  `Cslib.Algorithms.Lean.LempelZiv.LZ78.exists_length_encodeBits_le`: the worst-case length is
  `⌈log₂ k⌉ n (1 + o(1))`.

## References

* [ZivLempel1978] J. Ziv and A. Lempel, *Compression of individual sequences via variable-rate
  coding*, IEEE Trans. Inf. Theory 24(5), 1978.
* [CoverThomas2006] T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed.,
  2006, Ch. 13.
-/

public section

namespace Cslib.Algorithms.Lean.LempelZiv.LZ78

open Cslib.BitString
open Cslib.Algorithms.Lean.LempelZiv.DistinctParsing (epsilon tendsto_epsilon)

variable {α : Type*} {k : ℕ}

/-- Write (pointer, symbol) pairs as bits, the pair at position `i` (counting from `0`) with a
pointer of `⌈log₂ (i + 1)⌉` bits and a symbol of `⌈log₂ k⌉` bits. -/
@[expose] def pairsToBits (e : α ≃ Fin k) : ℕ → List (ℕ × α) → List Bool
  | _, [] => []
  | i, (j, a) :: ps =>
    lowBits (Nat.clog 2 (i + 1)) j ++ lowBits (Nat.clog 2 k) (e a) ++ pairsToBits e (i + 1) ps

/-- Read (pointer, symbol) pairs written by `pairsToBits`, starting at position `i`, with `fuel`
steps. Fails on exhausted `fuel`, a truncated pair, a pointer `≥ i + 1`, or a symbol number
`≥ k`. -/
@[expose] def bitsToPairs (e : α ≃ Fin k) : ℕ → ℕ → List Bool → Option (List (ℕ × α))
  | 0, _, _ => none
  | fuel + 1, i, bs =>
    if bs = [] then some []
    else
      let w := Nat.clog 2 (i + 1)
      let b := Nat.clog 2 k
      if w + b ≤ bs.length then
        let j := lsbValue (bs.take w)
        let v := lsbValue ((bs.drop w).take b)
        if j < i + 1 then
          if hv : v < k then
            (bitsToPairs e fuel (i + 1) (bs.drop (w + b))).map
              fun ps => (j, e.symm ⟨v, hv⟩) :: ps
          else none
        else none
      else none

/-- **LZ78 bit encoder.** -/
@[expose] def encodeBits [DecidableEq α] (e : α ≃ Fin k) (x : List α) : List Bool :=
  pairsToBits e 0 (encode x)

/-- **LZ78 bit decoder.** -/
@[expose] def decodeBits (e : α ≃ Fin k) (bs : List Bool) : Option (List α) :=
  (bitsToPairs e (bs.length + 1) 0 bs).map decode

/-- The exact length of `pairsToBits`. -/
theorem length_pairsToBits (e : α ≃ Fin k) (i : ℕ) (ps : List (ℕ × α)) :
    (pairsToBits e i ps).length =
      ∑ j ∈ Finset.range ps.length, (Nat.clog 2 (i + j + 1) + Nat.clog 2 k) := by
  induction ps generalizing i with
  | nil => simp [pairsToBits]
  | cons p ps ih =>
    simp only [pairsToBits, List.length_append, length_lowBits, ih, List.length_cons,
      Finset.sum_range_succ', Nat.add_zero]
    rw [Finset.sum_congr rfl fun x _ => by rw [show i + 1 + x + 1 = i + (x + 1) + 1 by omega]]
    omega

/-- The pointers are in range: the pair at position `i` points below `i + 1`. -/
def PointersLt : ℕ → List (ℕ × α) → Prop
  | _, [] => True
  | i, (j, _) :: ps => j < i + 1 ∧ PointersLt (i + 1) ps

/-- The empty pair list has in-range pointers at every position. -/
@[simp] theorem pointersLt_nil (i : ℕ) : PointersLt i ([] : List (ℕ × α)) := trivial

/-- Cons characterization of `PointersLt`. -/
@[simp] theorem pointersLt_cons (i j : ℕ) (a : α) (ps : List (ℕ × α)) :
    PointersLt i ((j, a) :: ps) ↔ j < i + 1 ∧ PointersLt (i + 1) ps :=
  Iff.rfl

/-- Every pair list accepted by `bitsToPairs` satisfies `PointersLt`. -/
theorem bitsToPairs_pointersLt (e : α ≃ Fin k) (fuel i : ℕ) (bs : List Bool)
    {ps : List (ℕ × α)} (h : bitsToPairs e fuel i bs = some ps) : PointersLt i ps := by
  induction fuel generalizing i bs ps with
  | zero => simp [bitsToPairs] at h
  | succ fuel ih =>
    dsimp only [bitsToPairs] at h
    split_ifs at h with hnil hlen hj hv
    · obtain rfl := Option.some.inj h
      simp
    · rcases Option.map_eq_some_iff.1 h with ⟨ps', hps', rfl⟩
      exact (pointersLt_cons i _ _ _).2 ⟨hj, ih (i + 1) (bs.drop _) hps'⟩

/-- Re-encoding any pair list accepted by `bitsToPairs` recovers the exact input bitstring. -/
theorem pairsToBits_of_bitsToPairs (e : α ≃ Fin k) (fuel i : ℕ) (bs : List Bool)
    {ps : List (ℕ × α)} (h : bitsToPairs e fuel i bs = some ps) : pairsToBits e i ps = bs := by
  induction fuel generalizing i bs ps with
  | zero => simp [bitsToPairs] at h
  | succ fuel ih =>
    dsimp only [bitsToPairs] at h
    split_ifs at h with hnil hlen hj hv
    · obtain rfl := Option.some.inj h
      simp [pairsToBits, hnil]
    · rcases Option.map_eq_some_iff.1 h with ⟨ps', hps', rfl⟩
      have hwlen : (bs.take (Nat.clog 2 (i + 1))).length = Nat.clog 2 (i + 1) :=
        List.length_take_of_le (by omega)
      have hblen : ((bs.drop (Nat.clog 2 (i + 1))).take (Nat.clog 2 k)).length = Nat.clog 2 k :=
        List.length_take_of_le (by simp only [List.length_drop]; omega)
      have htake_w :
          lowBits (Nat.clog 2 (i + 1)) (lsbValue (bs.take (Nat.clog 2 (i + 1)))) =
            bs.take (Nat.clog 2 (i + 1)) := by
        simpa only [hwlen] using lowBits_lsbValue (bs.take (Nat.clog 2 (i + 1)))
      have htake_b :
          lowBits (Nat.clog 2 k)
              (lsbValue ((bs.drop (Nat.clog 2 (i + 1))).take (Nat.clog 2 k))) =
            (bs.drop (Nat.clog 2 (i + 1))).take (Nat.clog 2 k) := by
        simpa only [hblen] using
          lowBits_lsbValue ((bs.drop (Nat.clog 2 (i + 1))).take (Nat.clog 2 k))
      simp only [pairsToBits, Equiv.apply_symm_apply, Fin.val_mk, htake_w, htake_b,
        ih (i + 1) (bs.drop _) hps', ← List.drop_drop, List.append_assoc, List.take_append_drop]

private theorem pointersLt_encodePhrases [DecidableEq α] (dict ws : List (List α))
    (ht : IsTreeStructured dict ws) : PointersLt dict.length (encodePhrases dict ws) := by
  induction ws generalizing dict with
  | nil => simp [encodePhrases]
  | cons w ws ih =>
    obtain ⟨⟨q, hq, a, rfl⟩, ht⟩ := (isTreeStructured_cons _ _ _).1 ht
    simp only [encodePhrases, List.getLast?_concat, List.dropLast_concat, PointersLt]
    exact ⟨by simpa using List.idxOf_lt_length_of_mem hq, by simpa using ih _ ht⟩

private theorem length_lt_length_pairsToBits (e : α ≃ Fin k) (hk : 2 ≤ k) (i : ℕ)
    (ps : List (ℕ × α)) : ps.length ≤ (pairsToBits e i ps).length := by
  have hb : 1 ≤ Nat.clog 2 k := Nat.clog_pos (by norm_num) hk
  rw [length_pairsToBits]
  calc ps.length = ∑ _j ∈ Finset.range ps.length, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun _ _ => by omega

private theorem bitsToPairs_pairsToBits (e : α ≃ Fin k) (hk : 2 ≤ k) (ps : List (ℕ × α))
    (i fuel : ℕ) (hp : PointersLt i ps) (hfuel : ps.length < fuel) :
    bitsToPairs e fuel i (pairsToBits e i ps) = some ps := by
  induction ps generalizing i fuel with
  | nil =>
    rcases fuel with _ | fuel
    · simp at hfuel
    · simp [pairsToBits, bitsToPairs]
  | cons p ps ih =>
    rcases p, fuel with ⟨⟨j, a⟩, _ | fuel⟩
    · simp at hfuel
    obtain ⟨hj, hp⟩ := hp
    have hb : 1 ≤ Nat.clog 2 k := Nat.clog_pos (by norm_num) hk
    set w := Nat.clog 2 (i + 1)
    set b := Nat.clog 2 k
    set rest := pairsToBits e (i + 1) ps
    have hdrop : (lowBits w j ++ lowBits b (e a) ++ rest).drop w = lowBits b (e a) ++ rest := by
      rw [List.append_assoc, List.drop_left' (length_lowBits w j)]
    have hv : lsbValue (((lowBits w j ++ lowBits b (e a) ++ rest).drop w).take b) = e a := by
      rw [hdrop, List.take_left' (length_lowBits b _),
        lsbValue_lowBits ((e a).isLt.trans_le (Nat.le_pow_clog (by norm_num) _))]
    have hne : lowBits w j ++ lowBits b (e a) ++ rest ≠ [] :=
      List.ne_nil_of_length_pos (by simp [length_lowBits]; omega)
    have hlen : w + b ≤ (lowBits w j ++ lowBits b (e a) ++ rest).length := by
      simp [length_lowBits]
    have hj_val : lsbValue ((lowBits w j ++ lowBits b (e a) ++ rest).take w) = j := by
      rw [List.append_assoc, List.take_left' (length_lowBits w j),
        lsbValue_lowBits (hj.trans_le (Nat.le_pow_clog (by norm_num) _))]
    have hji : lsbValue ((lowBits w j ++ lowBits b (e a) ++ rest).take w) < i + 1 := by
      rwa [hj_val]
    have hvk : lsbValue (((lowBits w j ++ lowBits b (e a) ++ rest).drop w).take b) < k := by
      rw [hv]; exact (e a).isLt
    have hsa : e.symm ⟨_, hvk⟩ = a := (Equiv.symm_apply_eq e).2 (Fin.ext hv)
    rw [pairsToBits, bitsToPairs, ite_eq_right hne, ite_eq_left hlen, ite_eq_left hji,
      dite_eq_left hvk, hsa, ← List.drop_drop, hdrop, List.drop_left' (length_lowBits b _),
      ih (i + 1) fuel hp (Nat.lt_of_succ_lt_succ hfuel), Option.map_some, hj_val]

/-- **The LZ78 bit code is lossless** for an alphabet of size `k ≥ 2`. -/
theorem decodeBits_encodeBits [DecidableEq α] (e : α ≃ Fin k) (hk : 2 ≤ k) (x : List α) :
    decodeBits e (encodeBits e x) = some x := by
  have hp : PointersLt 0 (encode x) :=
    pointersLt_encodePhrases [] (parse x) (isTreeStructured_parse x)
  rw [decodeBits, encodeBits, bitsToPairs_pairsToBits e hk _ 0 _ hp
    (Nat.lt_succ_of_le (length_lt_length_pairsToBits e hk 0 _)), Option.map_some, decode_encode]

/-- **The exact length of the LZ78 bit code**: `∑_{i=1}^{c} (⌈log₂ i⌉ + ⌈log₂ k⌉)`, where `c` is
the number of phrases. -/
theorem length_encodeBits [DecidableEq α] (e : α ≃ Fin k) (x : List α) :
    (encodeBits e x).length =
      ∑ i ∈ Finset.range (parse x).length, (Nat.clog 2 (i + 1) + Nat.clog 2 k) := by
  simp [encodeBits, length_pairsToBits, length_encode]

/-- The LZ78 bit code of an input with `c` phrases has at most `c (⌈log₂ c⌉ + ⌈log₂ k⌉)` bits. -/
theorem length_encodeBits_le [DecidableEq α] (e : α ≃ Fin k) (x : List α) :
    (encodeBits e x).length ≤
      (parse x).length * (Nat.clog 2 (parse x).length + Nat.clog 2 k) := by
  rw [length_encodeBits]
  simpa using Finset.sum_le_sum fun i (hi : i ∈ Finset.range (parse x).length) =>
    Nat.add_le_add_right (Nat.clog_mono_right 2 (Finset.mem_range.1 hi)) (Nat.clog 2 k)

/-- **Finite length bound.** For an alphabet of size `k ≥ 2`, the LZ78 bit code of an input of
length `n` with `c` phrases has at most `⌈log₂ k⌉ (n + 4c)` bits. -/
theorem length_encodeBits_le_mul_add [DecidableEq α] (e : α ≃ Fin k) (hk : 2 ≤ k)
    (x : List α) :
    (encodeBits e x).length ≤ Nat.clog 2 k * (x.length + 4 * (parse x).length) := by
  let _ : Fintype α := Fintype.ofEquiv (Fin k) e.symm
  have hcard : Fintype.card α = k := by rw [Fintype.card_congr e, Fintype.card_fin]
  set c := (parse x).length
  set b := Nat.clog 2 k
  set L := Nat.log k c
  have hlog : c * L ≤ x.length + 2 * c := by
    simpa only [L, c, hcard] using length_parse_mul_log_le x
  -- `⌈log₂ c⌉ ≤ b (L + 1)`, since `c < k ^ (L + 1) ≤ 2 ^ (b (L + 1))`.
  have hclog : Nat.clog 2 c ≤ b * (L + 1) := Nat.clog_le_of_le_pow <| calc
    c ≤ k ^ (L + 1) := (Nat.lt_pow_succ_log_self (by omega) c).le
    _ ≤ (2 ^ b) ^ (L + 1) := Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) k) _
    _ = 2 ^ (b * (L + 1)) := by rw [← pow_mul]
  calc (encodeBits e x).length ≤ c * (Nat.clog 2 c + b) := length_encodeBits_le e x
    _ ≤ c * (b * (L + 1) + b) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hclog _)
    _ = b * (c * L) + 2 * b * c := by ring
    _ ≤ b * (x.length + 2 * c) + 2 * b * c := Nat.add_le_add_right (Nat.mul_le_mul_left _ hlog) _
    _ = b * (x.length + 4 * c) := by ring

/-- **Worst-case length `n (1 + o(1))`.** For an alphabet of size `k ≥ 2` and an input of length
`n ≥ 2` with `ε_n < 1`, the LZ78 bit code has at most
`⌈log₂ k⌉ n (1 + 4 / ((1 - ε_n) log_k n))` bits; the overhead factor tends to `0`
(`tendsto_four_div_one_sub_epsilon_mul_logb`). -/
theorem length_encodeBits_le_mul_one_add [DecidableEq α] (e : α ≃ Fin k) (hk : 2 ≤ k)
    (x : List α) (hn : 2 ≤ x.length) (hε : epsilon k x.length < 1) :
    ((encodeBits e x).length : ℝ) ≤
      Nat.clog 2 k * x.length * (1 + 4 / ((1 - epsilon k x.length) * Real.logb k x.length)) := by
  let _ : Fintype α := Fintype.ofEquiv (Fin k) e.symm
  have hcard : Fintype.card α = k := by rw [Fintype.card_congr e, Fintype.card_fin]
  have hD : 0 < (1 - epsilon k x.length) * Real.logb k x.length :=
    mul_pos (by linarith) (Real.logb_pos (by exact_mod_cast hk) (by exact_mod_cast hn))
  have hc : ((parse x).length : ℝ) ≤
      x.length / ((1 - epsilon k x.length) * Real.logb k x.length) := by
    simpa only [hcard] using length_parse_le_div (hcard ▸ hk) x hn (hcard.symm ▸ hε)
  calc ((encodeBits e x).length : ℝ) ≤ Nat.clog 2 k * (x.length + 4 * (parse x).length) := by
        exact_mod_cast length_encodeBits_le_mul_add e hk x
    _ ≤ Nat.clog 2 k * (x.length + 4 * (x.length /
          ((1 - epsilon k x.length) * Real.logb k x.length))) := by gcongr
    _ = _ := by field_simp

/-- The overhead factor `4 / ((1 - ε_n) log_k n)` of the worst-case LZ78 length tends to `0`. -/
theorem tendsto_four_div_one_sub_epsilon_mul_logb (hk : 2 ≤ k) :
    Filter.Tendsto (fun n : ℕ => 4 / ((1 - epsilon k n) * Real.logb k n))
      Filter.atTop (nhds 0) := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have h1 : Filter.Tendsto (fun n : ℕ => 1 - epsilon k n) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_epsilon hk)
  have hL : Filter.Tendsto (fun n : ℕ => Real.logb k n) Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop hk1).comp tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop (h1.pos_mul_atTop one_pos hL)

/-- **The LZ78 code length is `⌈log₂ k⌉ n (1 + o(1))` in the worst case**: there is a sequence
`δ n → 0` such that every input of length `n` over an alphabet of size `k ≥ 2` has a bit code of
at most `⌈log₂ k⌉ n (1 + δ n)` bits. -/
theorem exists_length_encodeBits_le [DecidableEq α] (e : α ≃ Fin k) (hk : 2 ≤ k) :
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ x : List α, ((encodeBits e x).length : ℝ) ≤
        Nat.clog 2 k * x.length * (1 + δ x.length) := by
  classical
  refine ⟨fun n => if 2 ≤ n ∧ epsilon k n < 1 then
    4 / ((1 - epsilon k n) * Real.logb k n) else 4, ?_, fun x => ?_⟩
  · refine (tendsto_four_div_one_sub_epsilon_mul_logb hk).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2,
      (tendsto_epsilon hk).eventually (gt_mem_nhds one_pos)] with n hn hε
    simp only [hn, hε, and_self, ↓reduceIte]
  · by_cases h : 2 ≤ x.length ∧ epsilon k x.length < 1
    · simp only [h, and_self, ↓reduceIte]
      exact length_encodeBits_le_mul_one_add e hk x h.1 h.2
    · simp only [h, ↓reduceIte]
      cast_nlinarith only [length_encodeBits_le_mul_add e hk x, length_parse_le x]

/-! ## Compiled bit-stream decoder -/

private def readLsb : ℕ → List Bool → ℕ → ℕ → ℕ × List Bool
  | 0, bs, _, acc => (acc, bs)
  | _ + 1, [], _, acc => (acc, [])
  | n + 1, bit :: bs, pow2, acc =>
    readLsb n bs (pow2 + pow2) (if bit then acc + pow2 else acc)

private theorem readLsb_eq (n : ℕ) (bs : List Bool) (pow2 acc : ℕ) :
    readLsb n bs pow2 acc = (acc + pow2 * lsbValue (bs.take n), bs.drop n) := by
  induction n generalizing bs pow2 acc with
  | zero => simp [readLsb, lsbValue]
  | succ n ih =>
    rcases bs with _ | ⟨bit, bs⟩
    · simp [readLsb, lsbValue]
    · simp only [readLsb, ih, List.take_succ_cons, lsbValue, List.drop_succ_cons]
      cases bit <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true] <;> ring_nf

private def bitsToPairsLoop (e : α ≃ Fin k) (b : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → List Bool → List (ℕ × α) → Option (List (ℕ × α))
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, i, w, cap, rem, bs, acc =>
    if bs.isEmpty then some acc.reverse
    else if w + b ≤ rem then
      let (j, bs1) := readLsb w bs 1 0
      if j < i + 1 then
        let (v, bs2) := readLsb b bs1 1 0
        if hv : v < k then
          let nextI := i + 1
          let (nextW, nextCap) := if nextI < cap then (w, cap) else (w + 1, cap + cap)
          bitsToPairsLoop e b fuel nextI nextW nextCap (rem - (w + b)) bs2
            ((j, e.symm ⟨v, hv⟩) :: acc)
        else none
      else none
    else none

private theorem bitsToPairsLoop_eq (e : α ≃ Fin k) (fuel : ℕ) :
    ∀ (i w cap rem : ℕ) (bs : List Bool) (acc : List (ℕ × α)),
      w = Nat.clog 2 (i + 1) → cap = 2 ^ w → rem = bs.length →
      bitsToPairsLoop e (Nat.clog 2 k) fuel i w cap rem bs acc =
        (bitsToPairs e fuel i bs).map (acc.reverse ++ ·) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _; rfl
  | succ fuel ih =>
    intro i w cap rem bs acc hw hcap hrem
    subst hw hcap hrem
    dsimp only [bitsToPairsLoop, bitsToPairs]
    rcases bs with _ | ⟨hd, tl⟩
    · simp
    · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.cons_ne_nil]
      set bs := hd :: tl
      set w := Nat.clog 2 (i + 1)
      set b := Nat.clog 2 k
      by_cases hlen : w + b ≤ bs.length
      · simp only [hlen, ↓reduceIte, readLsb_eq, Nat.zero_add, Nat.one_mul]
        by_cases hj : lsbValue (bs.take w) < i + 1
        · simp only [hj, ↓reduceIte]
          by_cases hv : lsbValue ((bs.drop w).take b) < k
          · simp only [hv, ↓reduceDIte]
            have hdrop : (bs.drop w).drop b = bs.drop (w + b) := by
              rw [List.drop_drop, Nat.add_comm]
            have hnext :
                (if i + 1 < 2 ^ w then (w, 2 ^ w) else (w + 1, 2 ^ w + 2 ^ w)) =
                (Nat.clog 2 (i + 1 + 1), 2 ^ Nat.clog 2 (i + 1 + 1)) := by
              rw [Cslib.ForMathlib.Nat.clog_succ Nat.one_lt_two]
              split_ifs
              · rfl
              · simp only [w, Nat.pow_succ, Nat.mul_two]
            rw [hnext, ih (i + 1) _ _ _ _ _ rfl rfl (by rw [hdrop, List.length_drop])]
            simp only [hdrop, Option.map_map]
            congr 1
            funext ps
            simp [List.reverse_cons, List.append_assoc]
          · simp [hv]
        · simp [hj]
      · simp [hlen]

/-- Compiler implementation of `bitsToPairs` that tracks the remaining bit count and incremental
pointer width `⌈log₂ (i + 1)⌉` while consuming each codeword in a single tail-recursive pass. -/
def bitsToPairsImpl (e : α ≃ Fin k) (fuel i : ℕ) (bs : List Bool) : Option (List (ℕ × α)) :=
  let w := Nat.clog 2 (i + 1)
  bitsToPairsLoop e (Nat.clog 2 k) fuel i w (2 ^ w) bs.length bs []

/-- Proved compiler replacement of `bitsToPairs` by `bitsToPairsImpl`. -/
@[csimp] theorem bitsToPairs_eq_bitsToPairsImpl : @bitsToPairs = @bitsToPairsImpl := by
  funext α k e fuel i bs
  rw [bitsToPairsImpl, bitsToPairsLoop_eq e fuel i _ _ _ bs [] rfl rfl rfl]
  simp

/-- Compiler implementation of `decodeBits` combining `bitsToPairsImpl` with `decodeImpl` while
measuring `bs.length` once. -/
def decodeBitsImpl (e : α ≃ Fin k) (bs : List Bool) : Option (List α) :=
  let len := bs.length
  (bitsToPairsLoop e (Nat.clog 2 k) (len + 1) 0 0 1 len bs []).map decodeImpl

/-- Proved compiler replacement of `decodeBits` by `decodeBitsImpl`. -/
@[csimp] theorem decodeBits_eq_decodeBitsImpl : @decodeBits = @decodeBitsImpl := by
  funext α k e bs
  dsimp only [decodeBits, decodeBitsImpl]
  rw [bitsToPairsLoop_eq e (bs.length + 1) 0 0 1 bs.length bs [] (by decide) rfl rfl,
    decode_eq_decodeImpl]
  simp

end Cslib.Algorithms.Lean.LempelZiv.LZ78
