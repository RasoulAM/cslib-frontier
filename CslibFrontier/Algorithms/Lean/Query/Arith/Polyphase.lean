/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Query.Arith.MatMul
public import CslibFrontier.Foundations.Analysis.Fourier.Polyphase
import CslibFrontier.Algorithms.Lean.Query.FreeM.MOfFn

/-!
# Arithmetic costs of polyphase FIR filtering

Compare the same interval of `M` consecutive high-rate samples for a filter supported on
`[0,N)`. The dense implementation computes `M` dot products of length `N`. Splitting taps by
residue uses each tap once. This also works when the phases have unequal lengths.

* `compare_compress` retains just the first output. Combining the nonempty phases takes
  `min N M - 1` additions **per retained output**, hence `N - 1` additions including the
  dot products. For positive `N` this averages to `(N - 1) / M` per high-rate input.
* `compare_expand` produces all `M` outputs by interleaving. Each output comes from one
  phase, so there are just `N - M` additions in total, with natural subtraction.

These are derived counts for [Oppenheim and Schafer, third edition][OppenheimSchafer2026],
§§4.7.4–5, Figures 4.38–4.43, pp. 199–201. On p. 199 the combining additions need the
same rate division as the branch work. On p. 201 dense interpolation uses `M * (N - 1)`
additions since each dot product starts with its own first product. The interleaver skips
the additions of inserted zeros in Figure 4.43. We count complex arithmetic queries with
supplied taps and input samples. Indexing, storage and clock scheduling are uncharged.
-/

public section

open scoped DiscreteConvolution

namespace Cslib.Query.Polyphase

open DiscreteTime Finset

/-- Number of taps in residue class `k`. The first `N % M` phases take one extra tap. -/
def taps {M : ℕ} (N : ℕ) (k : Fin M) := N / M + if k.val < N % M then 1 else 0

/-- The phases partition the original taps. -/
theorem sum_taps (M N : ℕ) [NeZero M] : ∑ k : Fin M, taps N k = N := by
  let r : Fin M := ⟨N % M, Nat.mod_lt N (NeZero.pos M)⟩
  have e : univ.filter (fun k : Fin M => k.val < N % M) = Iio r := by
    ext i
    simp [r, Fin.lt_def]
  simp only [taps, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, sum_boole, e, Fin.card_Iio]
  exact Nat.div_add_mod N M

private theorem pred_taps {M N : ℕ} (k : Fin M) : taps N k - 1 = taps (N - M) k := by
  have hm := k.isLt
  by_cases h : M ≤ N
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, taps, taps, Nat.add_comm M, Nat.add_mod_right,
      Nat.add_div_right _ (by omega)]
    rw [Nat.add_right_comm, Nat.add_sub_cancel]
  · simp only [taps, Nat.div_eq_of_lt (show N < M by omega),
      Nat.sub_eq_zero_of_le (by omega : N ≤ M), Nat.zero_div, Nat.zero_mod, Nat.not_lt_zero,
      ite_false]
    split <;> omega

/-- Filter one low-rate sample from each branch, allowing distinct inputs for decimation. -/
def block (M N : ℕ) (h : ℤ → ℂ) (x : Fin M → ℤ → ℂ) (q : ℤ) :=
  List.Vector.mOfFn fun k : Fin M =>
    schoolbookDot (taps N k) (fun i => h ((i.val : ℤ) * M + k.val)) (fun i => x k (q - i.val))

variable (M N : ℕ) (h : ℤ → ℂ) (x : Fin M → ℤ → ℂ) (q : ℤ)
  (oracle : {ι : Type} → ArithQuery ℂ ι → ι)

/-- Across all branches the multiplications use every tap once. Each nonempty branch
saves one addition relative to its tap count. -/
theorem cost_block [NeZero M] (a b : ℕ) :
    (block M N h x q).cost oracle (ArithQuery.weight a b) =
      N * b + (N - M) * a := by
  simp only [block, FreeM.cost_mOfFn, cost_schoolbookDot, pred_taps, sum_add_distrib,
    ← sum_mul, sum_taps]

private theorem support_polyphase (hf : ∀ n : ℤ, n < 0 ∨ (N : ℤ) ≤ n → h n = 0)
    (k : Fin M) (i : ℤ) (hi : i < 0 ∨ (taps N k : ℤ) ≤ i) :
    polyphase M h k i = 0 := by
  rw [polyphase, hf]
  have hk := k.isLt
  by_cases hn : i < 0
  · left
    have := mul_le_mul_of_nonneg_right (show i ≤ -1 by omega) (Nat.cast_nonneg (α := ℤ) M)
    simp only [neg_mul, one_mul] at this
    omega
  right
  have hi' : (taps N k : ℤ) ≤ i := by omega
  have hl := mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg (α := ℤ) M)
  have e := Nat.div_add_mod N M
  rw [taps] at hl
  split at hl <;> push_cast at hl <;> simp only [add_mul, one_mul] at hl
  all_goals
    have he : (M : ℤ) * (N / M : ℕ) + (N % M : ℕ) = N := by exact_mod_cast e
    push_cast at he
    rw [mul_comm (M : ℤ)] at he
    have := Nat.mod_lt N (show 0 < M by omega)
    omega

private theorem eval_dot (y : ℤ → ℂ)
    (hf : ∀ n : ℤ, n < 0 ∨ (N : ℤ) ≤ n → h n = 0) :
    (schoolbookDot N (fun i => h i.val) (fun i => y (q - i.val))).eval ArithQuery.honest =
      (h ⋆ᵣ₊ y) q := by
  rw [eval_schoolbookDot ArithQuery.honest (fun _ _ => rfl) (fun _ _ => rfl), convolution_apply,
    Fin.sum_univ_eq_sum_range (fun i => h (i : ℤ) * y (q - i)) N,
    tsum_eq_sum (s := (range N).map (Nat.castEmbedding : ℕ ↪ ℤ)) ?_, sum_map]
  · simp
  intro i hi
  rw [hf, zero_mul]
  by_contra! hh
  exact hi (mem_map.2 ⟨i.toNat, mem_range.2 (by omega), by simp [hh.1]⟩)

/-- Each vector entry equals the corresponding low-rate convolution. -/
theorem eval_block (hf : ∀ n : ℤ, n < 0 ∨ (N : ℤ) ≤ n → h n = 0) :
    (block M N h x q).eval ArithQuery.honest =
      List.Vector.ofFn (fun k : Fin M => (polyphase M h k ⋆ᵣ₊ x k) q) := by
  rw [block, FreeM.eval_mOfFn]
  congr 1
  funext k
  exact eval_dot _ _ _ _ (support_polyphase M N h hf k)

private def reduceSum : (n : ℕ) → (Fin n → ℂ) → FreeM (ArithQuery ℂ) ℂ
  | 0, _ => pure 0
  | 1, x => pure (x 0)
  | n + 2, x => do
    let y ← reduceSum (n + 1) (fun i => x i.succ)
    ArithQuery.doAdd (x 0) y

private theorem eval_reduceSum :
    ∀ n (y : Fin n → ℂ), (reduceSum n y).eval ArithQuery.honest = ∑ k, y k
  | 0, y => by simp [reduceSum]
  | 1, y => by simp [reduceSum]
  | n + 2, y => by
    rw [Fin.sum_univ_succ]
    simp only [reduceSum, FreeM.eval_bind, FreeM.eval_lift, ArithQuery.honest,
      eval_reduceSum (n + 1)]

private theorem cost_reduceSum (a b : ℕ) :
    ∀ n (y : Fin n → ℂ), (reduceSum n y).cost oracle (ArithQuery.weight a b) = (n - 1) * a
  | 0, y => by simp [reduceSum]
  | 1, y => by simp [reduceSum]
  | n + 2, y => by
    simp only [reduceSum, FreeM.cost_bind, FreeM.cost_lift, ArithQuery.weight,
      cost_reduceSum a b (n + 1), Nat.add_sub_cancel]
    exact (Nat.succ_mul n a).symm

variable (y : ℤ → ℂ) [NeZero M]

/-- Compute one retained sample, combining only phases that have at least one tap. -/
def compress (M N : ℕ) (h y : ℤ → ℂ) (q : ℤ) := do
  let v ← block M N h (fun k => decimate M (fun n => y (n - k.val))) q
  reduceSum (min N M) (fun k => v.get (Fin.castLE (min_le_right _ _) k))

/-- Cost per output of the decimator, including the final reduction. -/
theorem cost_compress (a b : ℕ) :
    (compress M N h y q).cost oracle (ArithQuery.weight a b) =
      N * b + (N - 1) * a := by
  rw [compress, FreeM.cost_bind, cost_block, cost_reduceSum, add_assoc, ← add_mul]
  have := NeZero.pos M
  rw [show N - M + (min N M - 1)=N - 1 by omega]

/-- Delayed and decimated inputs give precisely the sample retained after filtering. -/
theorem eval_compress (hf : ∀ n : ℤ, n < 0 ∨ (N : ℤ) ≤ n → h n = 0) :
    (compress M N h y q).eval ArithQuery.honest = decimate M (h ⋆ᵣ₊ y) q := by
  have hs (n : ℤ) : Summable fun j => h j * y (M * n - j) := by
    apply summable_of_ne_finset_zero (s := Ico (0 : ℤ) N)
    intro i hi
    rw [hf, zero_mul]
    simp only [mem_Ico, not_and, not_lt] at hi
    omega
  rw [compress, FreeM.eval_bind, eval_block _ _ _ _ _ hf, eval_reduceSum,
    decimate_convolution_polyphase M h y hs, Finset.sum_apply]
  simp only [List.Vector.get_ofFn]
  let e : Fin (min N M) ↪ Fin M :=
    ⟨Fin.castLE (min_le_right N M), Fin.castLE_injective _⟩
  refine Eq.trans ?_ (sum_subset (subset_univ (univ.map e)) ?_)
  · rw [sum_map]
    rfl
  intro k _ hk
  have hnk : N ≤ k.val := by
    by_contra! hl
    exact hk (mem_map.mpr ⟨⟨k.val, by omega⟩, mem_univ _, rfl⟩)
  rw [convolution_apply, ← tsum_zero (β := ℤ) (α := ℂ)]
  refine tsum_congr fun i => ?_
  have ht : taps N k = 0 := by
    simp [taps, Nat.div_eq_of_lt (hnk.trans_lt k.isLt),
      Nat.mod_eq_of_lt (hnk.trans_lt k.isLt), not_lt.mpr hnk]
  rw [support_polyphase M N h hf k i (by rw [ht]; omega), zero_mul]

omit [NeZero M] in
/-- Feeding every branch the same input yields a whole block of interpolated samples. -/
theorem eval_interpolate (hf : ∀ n : ℤ, n < 0 ∨ (N : ℤ) ≤ n → h n = 0) :
    (block M N h (fun _ => y) q).eval ArithQuery.honest =
      List.Vector.ofFn (fun k : Fin M => (h ⋆ᵣ₊ expand M y) (q * M + k.val)) := by
  rw [eval_block _ _ _ _ _ hf]
  simp_rw [← polyphase_interpolate M h y, polyphase]

/-- Compute every high-rate output in the block, even if some will be discarded. -/
def dense (M N : ℕ) (h y : ℤ → ℂ) (q : ℤ) :=
  List.Vector.mOfFn fun k : Fin M =>
    schoolbookDot N (fun i => h i.val) (fun i => y (q * M + k.val - i.val))

omit [NeZero M] in
/-- A separate length-`N` dot product for each of `M` outputs. -/
theorem cost_dense (a b : ℕ) :
    (dense M N h y q).cost oracle (ArithQuery.weight a b) =
      M * (N * b + (N - 1) * a) := by
  simp [dense, cost_schoolbookDot]

omit [NeZero M] in
/-- The dense program returns the consecutive convolution samples starting at `q * M`. -/
theorem eval_dense (hf : ∀ n : ℤ, n < 0 ∨ (N : ℤ) ≤ n → h n = 0) :
    (dense M N h y q).eval ArithQuery.honest =
      List.Vector.ofFn (fun k : Fin M => (h ⋆ᵣ₊ y) (q * M + k.val)) := by
  rw [dense, FreeM.eval_mOfFn]
  congr 1
  funext k
  exact eval_dot _ _ _ _ hf

/-- Interleaving preserves every sample. In addition to dropping `M - 1` full dot products,
it saves the additions that would combine distinct nonempty phases. -/
theorem compare_expand (hf : ∀ n : ℤ, n < 0 ∨ (N : ℤ) ≤ n → h n = 0)
    (a b : ℕ) :
    (dense M N h (expand M y) q).eval ArithQuery.honest =
      (block M N h (fun _ => y) q).eval ArithQuery.honest ∧
    (dense M N h (expand M y) q).cost oracle (ArithQuery.weight a b) =
      (block M N h (fun _ => y) q).cost oracle (ArithQuery.weight a b) +
      (M - 1) * (N * b + (N - 1) * a) + (min N M - 1) * a := by
  rw [eval_dense _ _ _ _ _ hf, eval_interpolate _ _ _ _ _ hf,
    cost_dense, cost_block]
  have hm := NeZero.pos M
  have h₀ : N - 1 = (N - M) + (min N M - 1) := by omega
  rw [h₀, Nat.sub_mul M 1, one_mul]
  have hl : N * b + (N - M + (min N M - 1)) * a ≤ M * (N * b + (N - M + (min N M - 1)) * a) :=
    Nat.le_mul_of_pos_left _ hm
  simp only [Nat.add_mul] at *
  exact ⟨trivial, by omega⟩

/-- The decimator agrees on the retained sample at exactly a factor of `M` lower cost. -/
theorem compare_compress (hf : ∀ n : ℤ, n < 0 ∨ (N : ℤ) ≤ n → h n = 0)
    (a b : ℕ) :
    ((dense M N h y q).eval ArithQuery.honest).get 0 =
      (compress M N h y q).eval ArithQuery.honest ∧
    (dense M N h y q).cost oracle (ArithQuery.weight a b) =
      M * (compress M N h y q).cost oracle (ArithQuery.weight a b) := by
  rw [eval_dense _ _ _ _ _ hf, eval_compress _ _ _ _ _ hf,
    cost_dense, cost_compress]
  constructor
  · simp only [List.Vector.get_ofFn, Fin.val_zero, Nat.cast_zero, add_zero, decimate, mul_comm q]
  · rfl

end Cslib.Query.Polyphase
