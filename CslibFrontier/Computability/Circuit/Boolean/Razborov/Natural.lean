/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.NaturalProof
public import CslibFrontier.Computability.Circuit.Boolean.Razborov.RankProperty
import CslibFrontier.Computability.Circuit.Boolean.GF2Rank
import CslibFrontier.Computability.Circuit.Boolean.MulmuleyRank
import CslibFrontier.Computability.Circuit.Boolean.Simps

/-!
# The rank property is `NC²`-natural

The rank test of `Cslib.Circuits.Boolean.Razborov.rankTest` is decided from truth tables of length
`N = 2 ^ n` in two ways:

1. **Parallel `NC²` circuits (`truthTableLanguage_rankProperty_mem_NC_two`)**: evaluating each
   entry of the symmetric `ZMod 2` zero-sum matrix by a balanced XOR tree and feeding the resulting
   entry bits into `Cslib.Circuits.Boolean.mulmuleyRankCircuit` (built from
   `Cslib.ForMathlib.Matrix.le_rank_iff_exists_principalMinorSum_ne_zero` and
   `Cslib.Circuits.Boolean.Berkowitz.berkCore`) decides `truthTableTest (rankTest n a)` in depth
   `O((n + 1)²)` = `O(log² N)` and size `O(N ^ 16)`. Hence along any level function `a`,
   `truthTableLanguage (rankProperty a) ∈ NC 2` and `IsNatural (NC 2) (rankProperty a)`.
2. **Cubic-size sequential Gauss-Jordan synthesis (`synthesis_truthTableTest_rankTest`)**: each
   entry of the zero-sum matrix is an exclusive or of truth-table bits, and
   `Cslib.Circuits.Boolean.synthesis_le_rank_of_synthesis` gives a De Morgan circuit of size
   `173 · 8 ^ n`, yielding `truthTableLanguage_rankProperty_mem_PPoly` and
   `isNatural_PPoly_rankProperty`.

This is the constructive and large half of a natural proof. Usefulness against `AC⁰[2]` along the
middle level is `Cslib.Circuits.Boolean.Razborov.isUseful_AC0Mod_two_rankProperty`, in
`CslibFrontier.Computability.Circuit.Boolean.Razborov.Useful`.

## Main definitions

* `Cslib.Circuits.Boolean.Razborov.rankProperty a`: the rank test at level `a n` on `n` inputs
  (`rankProperty_apply`).

## Main results

* `Cslib.Circuits.Boolean.Razborov.truthTableLanguage_rankProperty_mem_NC_two`: `NC²`
  constructivity.
* `Cslib.Circuits.Boolean.Razborov.isNatural_NC_two_rankProperty`: the rank property is
  `NC²`-natural.
* `Cslib.Circuits.Boolean.Razborov.synthesis_truthTableTest_rankTest`: the rank test from truth
  tables within `173 · 8 ^ n` gates.
* `Cslib.Circuits.Boolean.Razborov.truthTableLanguage_rankProperty_mem_PPoly`: `P/poly`
  constructivity.
* `Cslib.Circuits.Boolean.Razborov.isLarge_rankProperty`: largeness (from the exact `≥ 1/2`
  density `two_pow_two_pow_le_two_mul_ncard_rankTest`).
* `Cslib.Circuits.Boolean.Razborov.isNatural_PPoly_rankProperty`: the rank property is
  `P/poly`-natural.

## References

* [A. A. Razborov, S. Rudich, *Natural proofs*, §3.2, p. 27][RazborovRudich1997]
* [M. L. Carmosino, R. Impagliazzo, V. Kabanets, A. Kolokolova, *Learning algorithms from natural
  proofs*, Theorem 5.3, pp. 10:19-10:20][CarmosinoImpagliazzoKabanetsKolokolova2016]
* K. Mulmuley, *A fast parallel algorithm to compute the rank of a matrix over an arbitrary
  field*, Combinatorica 7(1):101-104, 1987
* [S. J. Berkowitz, *On computing the determinant in small parallel time using a small number of
  processors*][Berkowitz1984]
-/

public section

namespace Cslib.Circuits.Boolean.Razborov

open Finset Matrix BitString MCSP NaturalProof Filter

variable {n : ℕ}

/-! ### The zero-sum matrix of a truth table -/

/-- The `a`-subsets of `Fin n`, numbered. -/
private noncomputable def subsetEquiv (n a : ℕ) :
    {I : Finset (Fin n) // #I = a} ≃ Fin (n.choose a) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_finset_len, Fintype.card_fin])

/-- The zero-sum matrix of the function with truth table `T`, with numbered rows and columns. -/
private noncomputable def truthTableMatrix (n a : ℕ) (T : BitString (2 ^ n)) :
    Matrix (Fin (n.choose a)) (Fin (n.choose a)) (ZMod 2) :=
  (zeroSumMatrix a fun x => bitVal (ZMod 2) ((truthTable n).symm T x)).reindex
    (subsetEquiv n a) (subsetEquiv n a)

private theorem rank_truthTableMatrix (n a : ℕ) (T : BitString (2 ^ n)) :
    (truthTableMatrix n a T).rank =
      (zeroSumMatrix a fun x => bitVal (ZMod 2) ((truthTable n).symm T x)).rank :=
  rank_reindex _ _ _

/-- An entry of the matrix is an exclusive or of truth-table bits. -/
private theorem bitEquiv_truthTableMatrix (n a : ℕ) (T : BitString (2 ^ n))
    (i j : Fin (n.choose a)) :
    bitEquiv (truthTableMatrix n a T i j) =
      ∑ x with ∀ k ∈ ((subsetEquiv n a).symm i).val ∪ ((subsetEquiv n a).symm j).val, x k = false,
        T (BitString.equivFin n x) := by
  simp only [truthTableMatrix, reindex_apply, submatrix_apply, zeroSumMatrix_apply, map_sum,
    ← bitEquiv_symm_apply, RingEquiv.apply_symm_apply, truthTable_symm_apply]
  exact sum_congr (by ext; simp) fun _ _ => rfl

/-- The entries cost `4 · 2 ^ n + 1` gates each. -/
private theorem synthesis_entryBits_truthTableMatrix (n a : ℕ) :
    Synthesis interpretation (inputs (2 ^ n)) (entryBits (truthTableMatrix n a))
      (n.choose a * n.choose a * (4 * 2 ^ n + 1)) := by
  set e := subsetEquiv n a
  let S : Fin (n.choose a) × Fin (n.choose a) → Finset (BitString n) := fun p =>
    univ.filter fun x => ∀ k ∈ (e.symm p.1).val ∪ (e.symm p.2).val, x k = false
  have h := Synthesis.family (I := interpretation) (s := inputs (2 ^ n))
    (fun p (T : BitString (2 ^ n)) => ∑ x ∈ S p, T (BitString.equivFin n x))
    (fun _ => 4 * 2 ^ n + 1) fun p => by
      refine (Synthesis.sum (S p) (fun x (T : BitString (2 ^ n)) => T (BitString.equivFin n x))
        (fun _ => 0) fun x _ =>
          Synthesis.of_mem (s := inputs (2 ^ n)) ⟨BitString.equivFin n x, rfl⟩).mono
        Set.Subset.rfl Set.Subset.rfl ?_
      have hS : (S p).card ≤ 2 ^ n := (card_filter_le _ _).trans (by simp [BitString])
      simp only [zero_add, sum_const, smul_eq_mul]
      omega
  refine h.mono Set.Subset.rfl ?_ (by simp [mul_comm])
  intro f hf
  obtain ⟨i, j, rfl⟩ := mem_entryBits.mp hf
  exact ⟨(i, j), funext fun T => (bitEquiv_truthTableMatrix n a T i j).symm⟩

/-! ### Constructivity -/

/-- **The rank test from truth tables**: De Morgan circuits with `173 · 8 ^ n` gates decide the rank
test at any level from the truth table, of length `2 ^ n`. Only the number of gates is bounded;
depth is not certified. -/
theorem synthesis_truthTableTest_rankTest (n a : ℕ) :
    Synthesis interpretation (inputs (2 ^ n)) {truthTableTest (rankTest n a)} (173 * 8 ^ n) := by
  set N := n.choose a
  have h := synthesis_le_rank_of_synthesis (truthTableMatrix n a)
    (synthesis_entryBits_truthTableMatrix n a) ((N + 1) / 2)
  refine (Synthesis.congr_iff h fun T => ?_).mono Set.Subset.rfl Set.Subset.rfl ?_
  · rw [truthTableTest_eq_true_iff, mem_rankTest, decide_eq_true_iff, rank_truthTableMatrix]
    omega
  · have hN : N ≤ 2 ^ n := Nat.choose_le_two_pow n a
    have hM : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h8 : 8 ^ n = 2 ^ n * 2 ^ n * 2 ^ n := by
      rw [← mul_pow, ← mul_pow]
      norm_num
    rw [h8]
    calc N * N * (4 * 2 ^ n + 1) + 14 * (N + 1) * (N + 1) * (N + N + 1)
        ≤ 2 ^ n * 2 ^ n * (4 * 2 ^ n + 1) +
            14 * (2 ^ n + 2 ^ n) * (2 ^ n + 2 ^ n) * (2 ^ n + 2 ^ n + 2 ^ n) := by
          gcongr
      _ ≤ 173 * (2 ^ n * 2 ^ n * 2 ^ n) := by
          have hsq : 2 ^ n * 2 ^ n ≤ 2 ^ n * 2 ^ n * 2 ^ n := Nat.le_mul_of_pos_right _ hM
          nlinarith

/-- The circuit complexity of the rank test from truth tables is at most `173 · 8 ^ n`. -/
theorem complexity_truthTableTest_rankTest_le (n a : ℕ) :
    complexity interpretation (single (truthTableTest (rankTest n a))) ≤ 173 * 8 ^ n :=
  (synthesis_truthTableTest_rankTest n a).complexity_le

/-- The **rank property** along a level function `a`: on `n` inputs, the rank test at level
`a n`. -/
def rankProperty (a : ℕ → ℕ) : ∀ n, Set (BooleanFunction n) := fun n => rankTest n (a n)

/-- On `n` inputs, the rank property is the rank test at level `a n`. -/
@[simp] theorem rankProperty_apply (a : ℕ → ℕ) (n : ℕ) : rankProperty a n = rankTest n (a n) :=
  (rfl)

/-- **Constructivity**: along any level function, the truth tables of the rank property form a
language in `P/poly`, decided with at most `173 N ^ 3` gates at length `N = 2 ^ n`. -/
theorem truthTableLanguage_rankProperty_mem_PPoly (a : ℕ → ℕ) :
    truthTableLanguage (rankProperty a) ∈ PPoly :=
  truthTableLanguage_mem_PPoly_of_synthesis _ (cost := fun N => 173 * N ^ 3)
    ((PolynomiallyBounded.const 173).mul (PolynomiallyBounded.id.pow 3)) fun n =>
      (synthesis_truthTableTest_rankTest n (a n)).mono Set.Subset.rfl Set.Subset.rfl
        (le_of_eq (by rw [← pow_mul, mul_comm n 3, pow_mul]; norm_num))

/-- **Largeness**: along any level function, at least half of the Boolean functions on `n` inputs
have the rank property, so it is large with `c = 1`. -/
theorem isLarge_rankProperty (a : ℕ → ℕ) : IsLarge (rankProperty a) := by
  refine ⟨1, (eventually_ge_atTop 1).mono fun n hn => ?_⟩
  have h2 : 2 ≤ 2 ^ (1 * n) := by
    rw [one_mul]
    exact Nat.le_self_pow (by omega) 2
  exact (two_pow_two_pow_le_two_mul_ncard_rankTest n (a n)).trans (Nat.mul_le_mul_right _ h2)

/-- **The rank property is `P/poly`-natural** along any level function: it is large, and its truth
tables are decided by polynomial-size circuits. Along the middle level it is also useful against
`AC⁰[2]`
(`Cslib.Circuits.Boolean.Razborov.isNatural_PPoly_and_isUseful_AC0Mod_two_rankProperty`). -/
theorem isNatural_PPoly_rankProperty (a : ℕ → ℕ) : IsNatural PPoly (rankProperty a) :=
  ⟨rankProperty a, fun _ => le_rfl, isLarge_rankProperty a,
    truthTableLanguage_rankProperty_mem_PPoly a⟩

/-! ### `NC²` circuit for the rank test from truth tables -/

private theorem truthTableMatrix_transpose (n a : ℕ) (T : BitString (2 ^ n)) :
    (truthTableMatrix n a T)ᵀ = truthTableMatrix n a T := by
  ext i j
  simp only [truthTableMatrix, transpose_apply, reindex_apply, submatrix_apply]
  exact congrFun (congrFun (zeroSumMatrix_transpose a _) _) _

/-- Truth-table indices summed for entry `p` of `truthTableMatrix n a`. -/
private noncomputable def entryIdxs (n a : ℕ) (p : Fin (n.choose a * n.choose a)) :
    List (Fin (2 ^ n)) :=
  (List.finRange (2 ^ n)).filter fun idx =>
    decide (∀ k ∈ ((subsetEquiv n a).symm (finProdFinEquiv.symm p).1).val ∪
      ((subsetEquiv n a).symm (finProdFinEquiv.symm p).2).val,
      (BitString.equivFin n).symm idx k = false)

/-- Stage 1: balanced XOR trees computing all `m * m` entries of `truthTableMatrix n a T`. -/
private noncomputable def entryCircuit (n a : ℕ) :
    Circuit signature (2 ^ n) (n.choose a * n.choose a) :=
  Circuit.pi fun p : Fin (n.choose a * n.choose a) =>
    Circuit.balanced (Formula.xor (Formula.input 0) (Formula.input 1)).toCircuit
      (Circuit.oneGate (Op.const false) Fin.elim0)
      ((entryIdxs n a p).map fun idx => Circuit.wiring signature fun _ : Fin 1 => idx)

private theorem eval_entryCircuit (n a : ℕ) (T : BitString (2 ^ n))
    (i j : Fin (n.choose a)) :
    (entryCircuit n a).eval interpretation T (finProdFinEquiv (i, j)) =
      bitEquiv (truthTableMatrix n a T i j) := by
  simp only [entryCircuit, entryIdxs, Circuit.eval_pi, Equiv.symm_apply_apply,
    Circuit.eval_balanced]
  let P : Fin (2 ^ n) → Bool := fun idx =>
    decide (∀ k ∈ ((subsetEquiv n a).symm i).val ∪ ((subsetEquiv n a).symm j).val,
      (BitString.equivFin n).symm idx k = false)
  let idxs := (List.finRange (2 ^ n)).filter P
  have hfold (l : List (Fin (2 ^ n))) :
      (l.map fun idx => Circuit.wiring signature fun _ : Fin 1 => idx).balancedFold
        (fun u v => (Formula.xor (Formula.input 0) (Formula.input 1)).toCircuit.eval
          interpretation (Fin.append u v))
        ((Circuit.oneGate (Op.const false) Fin.elim0).eval interpretation T)
        (fun C => C.eval interpretation T) 0 = (l.map T).sum := by
    rw [List.balancedFold_hom (fun w : BitString 1 => w 0) (op' := xor) (fun u v => by
      simp only [circuit_simps]
      exact congrArg₂ xor (Fin.append_left u v 0) (Fin.append_right u v 0))]
    have : Std.Associative xor := ⟨Bool.xor_assoc⟩
    have : Std.LawfulIdentity xor false := ⟨⟩
    rw [show (Circuit.oneGate (Op.const false) Fin.elim0).eval interpretation T 0 = false from rfl,
      List.balancedFold_eq_foldr, List.map_map]
    induction l with
    | nil => rfl
    | cons h t ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons, Bool.add_eq_xor] at ih ⊢
      rw [ih]
      rfl
  rw [hfold idxs, bitEquiv_truthTableMatrix,
    ← List.sum_toFinset _ ((List.nodup_finRange (2 ^ n)).filter P)]
  refine Finset.sum_bij (fun idx _ => (BitString.equivFin n).symm idx)
    (fun idx hidx => by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, P,
        decide_eq_true_eq] at hidx
      exact mem_filter.mpr ⟨mem_univ _, hidx⟩)
    (fun _ _ _ _ h => (BitString.equivFin n).symm.injective h)
    (fun x hx => ⟨BitString.equivFin n x, by
      simp only [mem_filter, mem_univ, true_and] at hx
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, P,
        Equiv.symm_apply_apply, decide_eq_true_eq]
      exact hx, (BitString.equivFin n).symm_apply_apply x⟩)
    (fun idx _ => by simp)

private theorem size_entryCircuit_le (n a : ℕ) :
    (entryCircuit n a).size ≤ n.choose a * n.choose a * (5 * 2 ^ n + 1) := by
  simp only [entryCircuit, Circuit.size_pi]
  refine (Finset.sum_le_card_nsmul _ _ (5 * 2 ^ n + 1) fun p _ => ?_).trans (by simp)
  have hbal := Circuit.size_balanced_le (n := 2 ^ n)
    (Formula.xor (Formula.input 0) (Formula.input 1)).toCircuit
    (Circuit.oneGate (Op.const false) Fin.elim0)
    ((entryIdxs n a p).map fun idx => Circuit.wiring signature fun _ : Fin 1 => idx)
  have hlen : (entryIdxs n a p).length ≤ 2 ^ n :=
    (List.length_filter_le _ _).trans (by simp)
  have hmap : (((entryIdxs n a p).map fun idx => Circuit.wiring signature fun _ : Fin 1 => idx).map
      Circuit.size).sum = 0 := by
    simp [List.map_map, Function.comp_def]
  have hxor : (Formula.xor (Formula.input (σ := signature) (n := 1 + 1) 0)
      (Formula.input 1)).toCircuit.size = 5 := by simp [circuit_simps]
  simp only [Circuit.size_oneGate, List.length_map, hmap, hxor, add_zero] at hbal
  exact hbal.trans (by omega)

private theorem depth_entryCircuit_le (n a : ℕ) :
    (entryCircuit n a).depth ≤ 3 * n + 1 := by
  refine Circuit.depth_pi_le _ fun p => ?_
  have hbal := Circuit.depth_balanced_le (n := 2 ^ n)
    (Formula.xor (Formula.input 0) (Formula.input 1)).toCircuit
    (Circuit.oneGate (Op.const false) Fin.elim0)
    (l := (entryIdxs n a p).map fun idx => Circuit.wiring signature fun _ : Fin 1 => idx)
    (D := 1) (fun C hC => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hC; simp) (fun _ => by simp)
  have hclog : Nat.clog 2
      ((entryIdxs n a p).map fun idx => Circuit.wiring signature fun _ : Fin 1 => idx).length ≤ n :=
    Nat.clog_le_of_le_pow ((List.length_map ..).symm ▸ (List.length_filter_le _ _).trans (by simp))
  have hxor : (Formula.xor (Formula.input (σ := signature) (n := 1 + 1) 0)
      (Formula.input 1)).toCircuit.depth ≤ 3 :=
    (Formula.depth_toCircuit_le _).trans (by circuit_bound)
  have := Nat.mul_le_mul hxor hclog
  exact hbal.trans (by omega)

/-- Explicit `NC²` De Morgan circuit deciding `truthTableTest (rankTest n a)` from truth tables of
length `2 ^ n`. -/
private noncomputable def rankTestCircuit (n a : ℕ) : Circuit signature (2 ^ n) 1 :=
  (mulmuleyRankCircuit (n.choose a) ((n.choose a + 1) / 2)).comp (entryCircuit n a)

private theorem computes_rankTestCircuit (n a : ℕ) :
    (rankTestCircuit n a).Computes interpretation (single (truthTableTest (rankTest n a))) := by
  intro T
  ext o
  have ho : o = 0 := Fin.eq_zero o
  subst ho
  simp only [rankTestCircuit, Circuit.eval_comp, single]
  rw [eval_mulmuleyRankCircuit (truthTableMatrix n a T) (truthTableMatrix_transpose n a T)
    ((n.choose a + 1) / 2) _ (eval_entryCircuit n a T), Bool.eq_iff_iff, decide_eq_true_eq,
    truthTableTest_eq_true_iff, mem_rankTest, rank_truthTableMatrix]
  omega

private theorem depth_rankTestCircuit_le (n a : ℕ) :
    (rankTestCircuit n a).depth ≤ 280 * (n + 1) ^ 2 := by
  have h1 : (rankTestCircuit n a).depth ≤
      (mulmuleyRankCircuit (n.choose a) ((n.choose a + 1) / 2)).depth + (entryCircuit n a).depth :=
    by circuit_bound [rankTestCircuit]
  have hcl : Nat.clog 2 (n.choose a) ≤ n := Nat.clog_le_of_le_pow (Nat.choose_le_two_pow n a)
  have h2 := (depth_mulmuleyRankCircuit_le (n.choose a) ((n.choose a + 1) / 2)).trans
    (Nat.mul_le_mul_left 270
      (Nat.pow_le_pow_left (show Nat.clog 2 (n.choose a) + 1 ≤ n + 1 by omega) 2))
  have h3 := depth_entryCircuit_le n a
  nlinarith

private theorem size_rankTestCircuit_le (n a : ℕ) :
    (rankTestCircuit n a).size ≤ 14000000 * (2 ^ n) ^ 16 := by
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hm : n.choose a ≤ 2 ^ n := Nat.choose_le_two_pow n a
  have h1 := (size_mulmuleyRankCircuit_le (n.choose a) ((n.choose a + 1) / 2)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 13000000 (Nat.pow_le_pow_left hm 16)) 1)
  have h2 : (entryCircuit n a).size ≤ 6 * (2 ^ n) ^ 3 := by
    have he := size_entryCircuit_le n a
    have hsq : n.choose a * n.choose a ≤ (2 ^ n) ^ 2 :=
      sq (2 ^ n) ▸ Nat.mul_le_mul hm hm
    have := Nat.mul_le_mul hsq (le_refl (5 * 2 ^ n + 1))
    nlinarith
  have hpow3 : (2 ^ n) ^ 3 ≤ (2 ^ n) ^ 16 := Nat.pow_le_pow_right hN (by decide)
  have hpow1 : 1 ≤ (2 ^ n) ^ 16 := Nat.one_le_pow 16 _ hN
  rw [rankTestCircuit, Circuit.size_comp]
  omega

/-- **`NC²` constructivity**: along any level function `a`, the truth-table language of the GF(2)
rank property lies in `NC 2`, decided on truth tables of length `N = 2 ^ n` by De Morgan circuits
of depth `O(log² N)` and polynomial size `O(N ^ 16)`. -/
theorem truthTableLanguage_rankProperty_mem_NC_two (a : ℕ → ℕ) :
    truthTableLanguage (rankProperty a) ∈ NC 2 := by
  refine ⟨280, fun N => 14000000 * N ^ 16 + 1,
    ((PolynomiallyBounded.const 14000000).mul (PolynomiallyBounded.id.pow 16)).add (.const 1),
    fun N => ?_⟩
  rcases Classical.em (∃ n, N = 2 ^ n) with ⟨n, rfl⟩ | hN
  · refine ⟨rankTestCircuit n (a n), ?_, ?_, ?_⟩
    · rw [slice_truthTableLanguage, rankProperty_apply]
      exact computes_rankTestCircuit n (a n)
    · dsimp only
      rw [Nat.log_pow one_lt_two n]
      exact (depth_rankTestCircuit_le n (a n)).trans (Nat.le_add_right _ _)
    · exact (size_rankTestCircuit_le n (a n)).trans (Nat.le_add_right _ _)
  · refine ⟨Circuit.oneGate (Op.const false) Fin.elim0, fun x => ?_, by simp, by simp⟩
    ext o
    fin_cases o
    simp only [Circuit.eval_oneGate, interpretation, single, Bool.false_eq]
    rw [Bool.eq_false_iff, ne_eq, Language.slice_eq_true_iff]
    rintro ⟨m, hm, -⟩
    exact hN ⟨m, by simpa using hm⟩

/-- **The rank property is `NC²`-natural** along any level function: it has density at least `1/2`
(`two_pow_two_pow_le_two_mul_ncard_rankTest`, hence `isLarge_rankProperty`), and its truth tables
are decided in `NC 2`. Along the middle level it is also useful against `AC⁰[2]`
(`Cslib.Circuits.Boolean.Razborov.isNatural_NC_two_and_isUseful_AC0Mod_two_rankProperty`). -/
theorem isNatural_NC_two_rankProperty (a : ℕ → ℕ) : IsNatural (NC 2) (rankProperty a) :=
  ⟨rankProperty a, fun _ => le_rfl, isLarge_rankProperty a,
    truthTableLanguage_rankProperty_mem_NC_two a⟩

/-! ### Concrete regression witnesses -/

-- Non-vacuous `NC²` circuit witness on `n = 3, a = 1`: accepts the identity witness `exactWeight 2`
-- and rejects the constant-false function within the certified depth and size bounds.
private example :
    (rankTestCircuit 3 1).eval interpretation (truthTable 3 (exactWeight 2)) 0 = true := by
  have h := congrFun (computes_rankTestCircuit 3 1 (truthTable 3 (exactWeight 2))) 0
  simpa [single, truthTableTest_truthTable_eq_true_iff] using h.trans
    (truthTableTest_truthTable_eq_true_iff.mpr (exactWeight_mem_rankTest 1))

private example :
    (rankTestCircuit 3 1).eval interpretation (truthTable 3 fun _ => false) 0 = false := by
  have h := congrFun (computes_rankTestCircuit 3 1 (truthTable 3 fun _ => false)) 0
  rw [h, single, Bool.eq_false_iff, ne_eq, truthTableTest_truthTable_eq_true_iff, mem_rankTest]
  have hz : (zeroSumMatrix 1 fun x => bitVal (ZMod 2) ((fun _ => false : BooleanFunction 3) x)) =
      0 := by
    ext I J
    simp only [zeroSumMatrix_apply, bitVal_false, Finset.sum_const_zero, Matrix.zero_apply]
  rw [hz, Matrix.rank_zero]
  decide

-- Concrete depth and size witness for `rankTestCircuit 3 1`.
private example :
    (rankTestCircuit 3 1).depth ≤ 280 * (3 + 1) ^ 2 ∧
    (rankTestCircuit 3 1).size ≤ 14000000 * (2 ^ 3) ^ 16 :=
  ⟨depth_rankTestCircuit_le 3 1, size_rankTestCircuit_le 3 1⟩

end Cslib.Circuits.Boolean.Razborov
