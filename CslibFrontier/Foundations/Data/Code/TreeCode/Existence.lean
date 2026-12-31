/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.TreeCode.Convolutional
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Foundations.Algebra.BigOperators.Intervals
import CslibFrontier.Foundations.Data.Code.BallVolume
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Existence of infinite constant-alphabet and binary block tree codes

This module proves the existence of infinite-depth tree codes with constant alphabet size and
constant relative distance, entirely inside `Foundations/` via finite `Finset.card` counting,
Bertrand's postulate, the Hamming-ball entropy bound
(`CslibFrontier.Foundations.Data.Code.BallVolume`), and Tychonoff compactness on infinite product
spaces (with zero `Probability/` imports):

1. **Finite-depth Toeplitz union bound**
   (`Cslib.Code.TreeCode.exists_toeplitzTreeCode_hasDistanceUpTo`): for any nonempty finite input
   alphabet `α`, `δ ∈ [0, 1)`, and prime `p ≥ (4 * (2 * |α| - 1)) ^ (1 / (1 - δ))`, there exist
   an injective embedding `emb : α → ZMod p` and a generator stream `g : ℕ → ZMod p` whose
   convolutional tree code satisfies `HasDistanceUpTo δ N`. Note that coordinate differences
   `emb a - emb b` of `{0, ..., |α| - 1}` in `ZMod p` range over `2 * |α| - 1` values rather than
   `|α|` (correcting the difference-alphabet count in [Gelles2017], Theorem 2.2, p. 10).
2. **Schulman's infinite constant-alphabet tree code**
   (`Cslib.Code.TreeCode.exists_treeCode_constant_alphabet`, [Schulman1993; Schulman1996;
   BravermanRao2014, Theorem 3; Gelles2017, Theorem 2.2]): combining Bertrand's postulate
   (`Nat.exists_prime_lt_and_le_two_mul`) with Tychonoff compactness on `ℕ → ZMod p` produces an
   infinite tree code `T : TreeCode α (Fin q)` with `T.HasDistance δ` and constant alphabet size
   `q ≤ 2 * (4 * (2 * |α| - 1)) ^ (1 / (1 - δ)) + 2`.
3. **Braverman-Rao infinite binary block tree code**
   (`Cslib.Code.TreeCode.exists_binaryBlockTreeCode`, [BravermanRao2014, Section 7, Theorem 11]):
   for any finite input alphabet `α` and `δ ∈ [0, 1 / 2)`, combining block-matrix convolutional
   counting (`Cslib.Code.TreeCode.card_filter_blockToeplitzApply_mem`) with the binary Hamming-ball
   volume bound (`Cslib.Code.card_filter_hammingDist_le_le_exp_mul_qaryEntropy`) and Tychonoff
   compactness yields an infinite binary block tree code `T : TreeCode α (Fin b → Bool)` with
   `T.HasBlockDistance δ` and constant block length
   `b ≤ (Nat.clog 2 |α| + 1) * log 2 / (log 2 - binEntropy δ) + 1`.

## Main results

* `Cslib.Code.TreeCode.exists_toeplitzTreeCode_hasDistanceUpTo`: finite-depth union bound for
  scalar Toeplitz tree codes over `ZMod p`.
* `Cslib.Code.TreeCode.exists_toeplitzTreeCode_hasDistance`: infinite-depth Toeplitz tree code
  over `ZMod p` via Tychonoff compactness.
* `Cslib.Code.TreeCode.exists_treeCode_constant_alphabet`: Schulman's infinite constant-alphabet
  tree-code existence theorem [Schulman1993; Schulman1996; BravermanRao2014, Theorem 3;
  Gelles2017, Theorem 2.2].
* `Cslib.Code.TreeCode.exists_blockToeplitzTreeCode_hasBlockDistanceUpTo`: finite-depth union
  bound for binary block-matrix convolutional tree codes.
* `Cslib.Code.TreeCode.exists_binaryBlockTreeCode`: Braverman-Rao infinite binary block tree-code
  existence theorem [BravermanRao2014, Section 7, Theorem 11].

## References

* [M. Braverman, A. Rao, *Toward Coding for Maximum Errors in Interactive Communication*]
  [BravermanRao2014], Theorem 3 (p. 3) and Section 7, Theorem 11 (p. 10).
* [R. Gelles, *Coding for Interactive Communication: A Survey*][Gelles2017], Theorem 2.2
  (v1.3, pp. 10-11).
* [L. J. Schulman, *Deterministic Coding for Interactive Communication*][Schulman1993].
* [L. J. Schulman, *Coding for Interactive Communication*][Schulman1996].
* In-repo interval geometric sum from `CslibFrontier.Foundations.Algebra.BigOperators.Intervals`
  (Davide Paglieri, Samuel Schlesinger), Hamming-sphere counting from
  `CslibFrontier.Foundations.Data.Code.HammingBound` (Samuel Schlesinger, Karn Seth), and
  Hamming-ball entropy volume from `CslibFrontier.Foundations.Data.Code.BallVolume` (Samuel
  Schlesinger).
-/

public section

namespace Cslib.Code.TreeCode

open Finset

/-! ### Shared union-bound, Tychonoff compactness, and output-transport helpers -/

/-- Abstract finite union bound with uniform fiber scaling: if for every length `l ∈ Icc 1 N`
each bad pattern `v ∈ VS l` hits the bad output set `BS l` on exact fraction `#(BS l) / outCard l`
of a nonempty finite parameter space `Ω`, and `(#(VS l) : ℝ) * (#(BS l) : ℝ) ≤ (1/2)^l * outCard l`,
then some parameter `ω : Ω` avoids `BS l` simultaneously for all `l ∈ Icc 1 N` and `v ∈ VS l`. -/
private theorem exists_good_of_uniform_union_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N : ℕ}
    {V Out : ℕ → Type*} [∀ l, DecidableEq (Out l)]
    (VS : ∀ l, Finset (V l)) (BS : ∀ l, Finset (Out l))
    (F : ∀ l, V l → Ω → Out l) (outCard : ℕ → ℕ)
    (hout_pos : ∀ l ∈ Icc 1 N, 0 < outCard l)
    (hfiber : ∀ l ∈ Icc 1 N, ∀ v ∈ VS l,
      #{ω : Ω | F l v ω ∈ BS l} * outCard l = #(BS l) * Fintype.card Ω)
    (hbound : ∀ l ∈ Icc 1 N,
      (#(VS l) : ℝ) * (#(BS l) : ℝ) ≤ (1 / 2 : ℝ) ^ l * (outCard l : ℝ)) :
    ∃ ω : Ω, ∀ l ∈ Icc 1 N, ∀ v ∈ VS l, F l v ω ∉ BS l := by
  classical
  let badAt (l : ℕ) : Finset Ω := (VS l).biUnion fun v => univ.filter fun ω => F l v ω ∈ BS l
  have hper : ∀ l ∈ Icc 1 N, (#(badAt l) : ℝ) ≤ (1 / 2 : ℝ) ^ l * (Fintype.card Ω : ℝ) := by
    intro l hl
    have hout : (0 : ℝ) < (outCard l : ℝ) := Nat.cast_pos.mpr (hout_pos l hl)
    have hmul : (#(badAt l) : ℝ) * (outCard l : ℝ) ≤
        ((1 / 2 : ℝ) ^ l * (Fintype.card Ω : ℝ)) * (outCard l : ℝ) := calc
      (#(badAt l) : ℝ) * (outCard l : ℝ)
          ≤ (∑ v ∈ VS l, (#{ω : Ω | F l v ω ∈ BS l} : ℝ)) * (outCard l : ℝ) := by
        gcongr
        exact_mod_cast card_biUnion_le
      _ = ∑ v ∈ VS l, (#{ω : Ω | F l v ω ∈ BS l} : ℝ) * (outCard l : ℝ) := sum_mul ..
      _ = ∑ _v ∈ VS l, (#(BS l) : ℝ) * (Fintype.card Ω : ℝ) :=
        sum_congr rfl fun v hv => by exact_mod_cast hfiber l hl v hv
      _ = (#(VS l) : ℝ) * (#(BS l) : ℝ) * (Fintype.card Ω : ℝ) := by simp [mul_assoc]
      _ ≤ ((1 / 2 : ℝ) ^ l * (outCard l : ℝ)) * (Fintype.card Ω : ℝ) :=
        mul_le_mul_of_nonneg_right (hbound l hl) (Nat.cast_nonneg _)
      _ = ((1 / 2 : ℝ) ^ l * (Fintype.card Ω : ℝ)) * (outCard l : ℝ) := by ring
    exact le_of_mul_le_mul_right hmul hout
  have hsum_lt : ∑ l ∈ Icc 1 N, ((1 / 2 : ℝ) ^ l) < 1 := by
    rw [Finset.sum_Icc_half_pow]
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ N by positivity]
  have hlt : #((Icc 1 N).biUnion badAt) < #(univ : Finset Ω) := by
    have hΩ : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hR : (#((Icc 1 N).biUnion badAt) : ℝ) < (Fintype.card Ω : ℝ) := calc
      (#((Icc 1 N).biUnion badAt) : ℝ) ≤ ∑ l ∈ Icc 1 N, (#(badAt l) : ℝ) := by
        exact_mod_cast card_biUnion_le
      _ ≤ ∑ l ∈ Icc 1 N, (1 / 2 : ℝ) ^ l * (Fintype.card Ω : ℝ) := sum_le_sum hper
      _ = (∑ l ∈ Icc 1 N, (1 / 2 : ℝ) ^ l) * (Fintype.card Ω : ℝ) := (sum_mul ..).symm
      _ < 1 * (Fintype.card Ω : ℝ) := mul_lt_mul_of_pos_right hsum_lt hΩ
      _ = (Fintype.card Ω : ℝ) := one_mul _
    exact_mod_cast (show (#((Icc 1 N).biUnion badAt) : ℝ) < (#(univ : Finset Ω) : ℝ) by
      simpa using hR)
  obtain ⟨ω, -, hω⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨ω, fun l hl v hv hbad => hω ?_⟩
  exact mem_biUnion.mpr ⟨l, hl, mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨mem_univ ω, hbad⟩⟩⟩

/-- Tychonoff compactness on infinite streams over a finite alphabet: if a horizon-indexed
property `P N g` is antitone in `N`, depends at horizon `N` only on the first `N` entries of `g`,
and is satisfiable at every finite horizon `N`, then some infinite stream satisfies `∀ N, P N g`.
-/
private theorem exists_stream_of_forall_finite_prefix {γ : Type*} [Finite γ]
    (P : ℕ → (ℕ → γ) → Prop)
    (hmono : ∀ N g, P (N + 1) g → P N g)
    (hdep : ∀ N g₁ g₂, (∀ i < N, g₁ i = g₂ i) → (P N g₁ ↔ P N g₂))
    (hne : ∀ N, ∃ g, P N g) :
    ∃ g : ℕ → γ, ∀ N, P N g := by
  obtain ⟨g₀, _⟩ := hne 0
  let x₀ : γ := g₀ 0
  let _ : TopologicalSpace γ := ⊥
  have : DiscreteTopology γ := ⟨rfl⟩
  have : CompactSpace γ := Finite.compactSpace
  let S : ℕ → Set (ℕ → γ) := fun N => {g | P N g}
  have hclosed : ∀ N, IsClosed (S N) := by
    intro N
    let proj : (ℕ → γ) → (Fin N → γ) := fun g i => g i.val
    let ext : (Fin N → γ) → (ℕ → γ) := fun f i => if h : i < N then f ⟨i, h⟩ else x₀
    have hpre : S N = proj ⁻¹' {f : Fin N → γ | P N (ext f)} := by
      ext g
      exact hdep N g (ext (proj g)) fun i hi => by simp [ext, proj, hi]
    rw [hpre]
    exact (isClosed_discrete _).preimage (continuous_pi fun i => continuous_apply i.val)
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S (fun N g hg => hmono N g hg) hne (hclosed 0).isCompact hclosed
  exact ⟨g, Set.mem_iInter.mp hg⟩

/-- Post-composing a tree code's output alphabet with an injective map preserves `HasDistance`. -/
private theorem hasDistance_mapOutput {α β β' : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq β'] {T : TreeCode α β} {δ : ℝ} (f : β → β') (hf : Function.Injective f)
    (hT : T.HasDistance δ) :
    (⟨fun hist a => f (T.edgeLabel hist a)⟩ : TreeCode α β').HasDistance δ := by
  intro n u v hne
  have hcomp : ∀ w : Fin n → α,
      (⟨fun hist a => f (T.edgeLabel hist a)⟩ : TreeCode α β').encodeVec w =
        fun i => f (T.encodeVec w i) := fun w => funext fun i => by
    rw [encodeVec_apply, encodeVec_apply]
  rw [hcomp u, hcomp v, hammingDist_comp (fun _ => f) (fun _ => hf)]
  exact hT n u v hne

/-- Post-composing each block coordinate with an injective map preserves `HasBlockDistance`. -/
private theorem hasBlockDistance_mapCoord {α κ γ γ' : Type*} [DecidableEq α] [Fintype κ]
    [DecidableEq γ] [DecidableEq γ'] {T : TreeCode α (κ → γ)} {δ : ℝ} (f : γ → γ')
    (hf : Function.Injective f) (hT : T.HasBlockDistance δ) :
    (⟨fun hist a c => f (T.edgeLabel hist a c)⟩ : TreeCode α (κ → γ')).HasBlockDistance δ := by
  intro n u v hne
  have hcomp : ∀ w : Fin n → α,
      Function.uncurry
          ((⟨fun hist a c => f (T.edgeLabel hist a c)⟩ : TreeCode α (κ → γ')).encodeVec w) =
        fun p => f (Function.uncurry (T.encodeVec w) p) := fun w => funext fun ⟨i, c⟩ => by
    simp only [Function.uncurry, encodeVec_apply]
  rw [hcomp u, hcomp v, hammingDist_comp (fun _ => f) (fun _ => hf)]
  exact hT n u v hne

/-! ### Scalar Toeplitz Hamming-ball bound and finite-depth union bound -/

/-- Direct Hamming-ball volume bound in `(Fin l → ZMod p)`: the number of words of Hamming weight
strictly below `δ * l` is at most `2 ^ l * p ^ (δ * l)`. -/
private theorem card_filter_hammingNorm_lt_le_two_pow_mul_rpow {p l : ℕ} [NeZero p] {δ : ℝ} :
    (#{y : Fin l → ZMod p | (hammingNorm y : ℝ) < δ * (l : ℝ)} : ℝ) ≤
      (2 : ℝ) ^ l * (p : ℝ) ^ (δ * (l : ℝ)) := by
  let S : Finset (Fin l → ZMod p) := univ.filter fun y => (hammingNorm y : ℝ) < δ * (l : ℝ)
  let t : Finset ℕ := (range (l + 1)).filter fun j => (j : ℝ) < δ * (l : ℝ)
  have hfib : #S = ∑ j ∈ t, #{y : Fin l → ZMod p | hammingNorm y = j} := by
    rw [card_eq_sum_card_fiberwise (f := hammingNorm) (t := t)]
    · refine sum_congr rfl fun j hj => congrArg card ?_
      ext y
      simp only [S, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      rintro rfl
      exact (mem_filter.mp hj).right
    · intro y hy
      have hle : hammingNorm y ≤ l := by simpa using hammingNorm_le_card_fintype (x := y)
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), (mem_filter.mp hy).right⟩
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  have hterm : ∀ j ∈ t, (#{y : Fin l → ZMod p | hammingNorm y = j} : ℝ) ≤
      (l.choose j : ℝ) * (p : ℝ) ^ (δ * (l : ℝ)) := by
    intro j hj
    rw [Cslib.Code.card_filter_hammingNorm_eq_choose_mul_pow, Fintype.card_fin, ZMod.card]
    push_cast
    have hpow1 : ((p - 1 : ℕ) : ℝ) ^ j ≤ (p : ℝ) ^ j :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le p 1) j
    have hpow2 : (p : ℝ) ^ j ≤ (p : ℝ) ^ (δ * (l : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hp1 (mem_filter.mp hj).right.le
    exact mul_le_mul_of_nonneg_left (hpow1.trans hpow2) (Nat.cast_nonneg _)
  calc
    (#S : ℝ) = ∑ j ∈ t, (#{y : Fin l → ZMod p | hammingNorm y = j} : ℝ) := by
      rw [hfib, Nat.cast_sum]
    _ ≤ ∑ j ∈ t, (l.choose j : ℝ) * (p : ℝ) ^ (δ * (l : ℝ)) := sum_le_sum hterm
    _ ≤ ∑ j ∈ range (l + 1), (l.choose j : ℝ) * (p : ℝ) ^ (δ * (l : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = (2 : ℝ) ^ l * (p : ℝ) ^ (δ * (l : ℝ)) := by
      rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

/-- Canonical injective embedding of a nonempty finite alphabet `α` into `ZMod p` (when `|α| ≤ p`)
whose pairwise differences lie in a set `D` of size at most `2 * |α| - 1`. -/
private theorem exists_inj_diff_card_le {α : Type*} [Fintype α] [Nonempty α] {p : ℕ}
    (hp : Fintype.card α ≤ p) :
    ∃ (emb : α → ZMod p) (D : Finset (ZMod p)),
      Function.Injective emb ∧
      #D ≤ 2 * Fintype.card α - 1 ∧
      ∀ a b : α, emb a - emb b ∈ D := by
  let d := Fintype.card α
  have hd : 1 ≤ d := Fintype.card_pos
  have : NeZero p := ⟨by omega⟩
  let e : α ≃ Fin d := Fintype.equivFin α
  let emb : α → ZMod p := fun a => ((e a).val : ZMod p)
  let I : Finset ℤ := Icc (-((d - 1 : ℕ) : ℤ)) ((d - 1 : ℕ) : ℤ)
  let D : Finset (ZMod p) := I.image (Int.cast : ℤ → ZMod p)
  refine ⟨emb, D, ?_, ?_, ?_⟩
  · intro a b hab
    have hval := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (e a).isLt hp),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le (e b).isLt hp)] at hval
    exact e.injective (Fin.ext hval)
  · refine card_image_le.trans ?_
    rw [Int.card_Icc]
    omega
  · intro a b
    refine mem_image.mpr ⟨((e a).val : ℤ) - ((e b).val : ℤ), mem_Icc.mpr ⟨?_, ?_⟩, by simp [emb]⟩
    · have := (e b).isLt
      omega
    · have := (e a).isLt
      omega

/-- Finite-depth union bound for a fixed embedding `emb : α → ZMod p` whose pairwise differences
lie in a set `D` of size at most `m`. -/
private theorem exists_toeplitzTreeCode_hasDistanceUpTo_of_diffSet {α : Type*} [DecidableEq α]
    {p m : ℕ} [Fact p.Prime] {δ : ℝ} {emb : α → ZMod p}
    (hemb : Function.Injective emb) {D : Finset (ZMod p)} (hD : #D ≤ m)
    (hdiff : ∀ a b : α, emb a - emb b ∈ D)
    (hp : ((4 * m : ℕ) : ℝ) ≤ (p : ℝ) ^ (1 - δ)) (N : ℕ) :
    ∃ g : ℕ → ZMod p, (toeplitzTreeCode emb g).HasDistanceUpTo δ N := by
  let VS (l : ℕ) : Finset (Fin l → ZMod p) :=
    if h : 1 ≤ l then (Fintype.piFinset fun _ : Fin l => D).filter fun v => v ⟨0, h⟩ ≠ 0 else ∅
  let BS (l : ℕ) : Finset (Fin l → ZMod p) :=
    univ.filter fun y => (hammingNorm y : ℝ) < δ * (l : ℝ)
  let F (l : ℕ) (v : Fin l → ZMod p) (g : Fin N → ZMod p) : Fin l → ZMod p :=
    if h : l ≤ N then toeplitzApply v (g ∘ Fin.castLE h) else 0
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨g₀, hg₀⟩ := exists_good_of_uniform_union_bound (Ω := Fin N → ZMod p) (N := N)
    VS BS F (fun l => p ^ l)
    (fun l _ => pow_pos (Fact.out : p.Prime).pos l)
    (fun l hl v hv => by
      obtain ⟨hl1, hlN⟩ := mem_Icc.mp hl
      simp only [VS, hl1, ↓reduceDIte, mem_filter] at hv
      simpa [F, hlN, Fintype.card_pi, ZMod.card] using
        card_filter_toeplitzApply_mem hlN (fun _ => hv.right) (BS l))
    (fun l hl => by
      obtain ⟨hl1, _⟩ := mem_Icc.mp hl
      have hcardV : (#(VS l) : ℝ) ≤ (m : ℝ) ^ l := by
        simp only [VS, hl1, ↓reduceDIte]
        exact_mod_cast (card_le_card (filter_subset _ _)).trans
          (by simpa [Fintype.card_piFinset] using Nat.pow_le_pow_left hD l)
      have h2m : (2 : ℝ) * (m : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) ^ (1 - δ) := by cast_linarith
      have hexp : ((p : ℝ) ^ (1 - δ)) ^ l * (p : ℝ) ^ (δ * (l : ℝ)) = (p : ℝ) ^ l := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ (1 - δ)) l, ← Real.rpow_mul hp_pos.le,
          ← Real.rpow_add hp_pos, show (1 - δ) * (l : ℝ) + δ * (l : ℝ) = (l : ℝ) by ring,
          Real.rpow_natCast]
      calc
        (#(VS l) : ℝ) * (#(BS l) : ℝ)
            ≤ (m : ℝ) ^ l * ((2 : ℝ) ^ l * (p : ℝ) ^ (δ * (l : ℝ))) :=
          mul_le_mul hcardV card_filter_hammingNorm_lt_le_two_pow_mul_rpow
            (Nat.cast_nonneg _) (by positivity)
        _ = ((2 : ℝ) * (m : ℝ)) ^ l * (p : ℝ) ^ (δ * (l : ℝ)) := by
          rw [mul_pow]
          ring
        _ ≤ ((1 / 2 : ℝ) * (p : ℝ) ^ (1 - δ)) ^ l * (p : ℝ) ^ (δ * (l : ℝ)) := by gcongr
        _ = (1 / 2 : ℝ) ^ l * (((p : ℝ) ^ (1 - δ)) ^ l * (p : ℝ) ^ (δ * (l : ℝ))) := by
          rw [mul_pow]
          ring
        _ = (1 / 2 : ℝ) ^ l * ((p ^ l : ℕ) : ℝ) := by rw [hexp, Nat.cast_pow])
  let g : ℕ → ZMod p := fun i => if hi : i < N then g₀ ⟨i, hi⟩ else 0
  refine ⟨g, fun n hn u v hne => ?_⟩
  set l := divergenceLen u v hne
  have hl0 : 1 ≤ l := divergenceLen_pos u v hne
  have hlN : l ≤ N := le_trans (divergenceLen_le u v hne) hn
  have hv_mem : suffixDiff emb u v hne ∈ VS l := by
    simp only [VS, hl0, ↓reduceDIte, mem_filter]
    refine ⟨Fintype.mem_piFinset.mpr fun r => ?_, suffixDiff_zero_ne_zero hemb hne⟩
    rw [suffixDiff_apply]
    exact hdiff _ _
  have hnot := hg₀ l (mem_Icc.mpr ⟨hl0, hlN⟩) (suffixDiff emb u v hne) hv_mem
  simp only [F, BS, hlN, ↓reduceDIte, mem_filter, mem_univ, true_and, not_lt] at hnot
  have hpref : (fun t : Fin l => g t.val) = g₀ ∘ Fin.castLE hlN := by
    funext t
    simp only [g, lt_of_lt_of_le t.isLt hlN, ↓reduceDIte, Function.comp_apply]
    rfl
  rw [hammingDist_encodeVec_toeplitzTreeCode emb g hne, hpref]
  exact hnot

/-- Extracting `4 * (2 * |α| - 1) ≤ p ^ (1 - δ)` and `|α| ≤ p` from the threshold inequality on
`p`. -/
private theorem prime_threshold_bounds {d p : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hp : ((4 * (2 * d - 1) : ℕ) : ℝ) ^ (1 / (1 - δ)) ≤ (p : ℝ)) :
    ((4 * (2 * d - 1) : ℕ) : ℝ) ≤ (p : ℝ) ^ (1 - δ) ∧ d ≤ p := by
  have h1δ : 0 < 1 - δ := by linarith
  have hpow : ((4 * (2 * d - 1) : ℕ) : ℝ) ≤ (p : ℝ) ^ (1 - δ) := by
    have h := Real.rpow_le_rpow (by positivity) hp h1δ.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1δ.ne', Real.rpow_one] at h
    exact h
  have hbase : (1 : ℝ) ≤ ((4 * (2 * d - 1) : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ 4 * (2 * d - 1) by omega)
  have hexp : (1 : ℝ) ≤ 1 / (1 - δ) := (one_le_div h1δ).mpr (by linarith)
  have h4le : ((4 * (2 * d - 1) : ℕ) : ℝ) ≤ (p : ℝ) := by
    calc
      ((4 * (2 * d - 1) : ℕ) : ℝ) = ((4 * (2 * d - 1) : ℕ) : ℝ) ^ (1 : ℝ) :=
        (Real.rpow_one _).symm
      _ ≤ ((4 * (2 * d - 1) : ℕ) : ℝ) ^ (1 / (1 - δ)) :=
        Real.rpow_le_rpow_of_exponent_le hbase hexp
      _ ≤ (p : ℝ) := hp
  have h4nat : 4 * (2 * d - 1) ≤ p := by exact_mod_cast h4le
  exact ⟨hpow, by omega⟩

/-- **Finite-depth Toeplitz tree-code existence** [Gelles2017, Theorem 2.2]: for any nonempty
finite input alphabet `α`, `δ ∈ [0, 1)`, prime `p ≥ (4 * (2 * |α| - 1)) ^ (1 / (1 - δ))`, and
depth bound `N`, there exist an injective embedding `emb : α → ZMod p` and a generator stream
`g : ℕ → ZMod p` whose Toeplitz tree code satisfies `HasDistanceUpTo δ N`. -/
theorem exists_toeplitzTreeCode_hasDistanceUpTo {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {p : ℕ} [Fact p.Prime]
    (hp : ((4 * (2 * Fintype.card α - 1) : ℕ) : ℝ) ^ (1 / (1 - δ)) ≤ (p : ℝ)) (N : ℕ) :
    ∃ (emb : α → ZMod p) (g : ℕ → ZMod p),
      Function.Injective emb ∧ (toeplitzTreeCode emb g).HasDistanceUpTo δ N := by
  obtain ⟨hp_pow, hd_le⟩ := prime_threshold_bounds Fintype.card_pos hδ0 hδ1 hp
  obtain ⟨emb, D, hemb, hD, hdiff⟩ := exists_inj_diff_card_le (α := α) (p := p) hd_le
  obtain ⟨g, hg⟩ :=
    exists_toeplitzTreeCode_hasDistanceUpTo_of_diffSet hemb hD hdiff hp_pow N
  exact ⟨emb, g, hemb, hg⟩

/-- **Infinite-depth Toeplitz tree-code existence over `ZMod p`** [Gelles2017, Theorem 2.2]: for
any nonempty finite input alphabet `α`, `δ ∈ [0, 1)`, and prime
`p ≥ (4 * (2 * |α| - 1)) ^ (1 / (1 - δ))`, Tychonoff compactness on `ℕ → ZMod p` yields an
infinite-depth Toeplitz tree code with `HasDistance δ`. -/
theorem exists_toeplitzTreeCode_hasDistance {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {p : ℕ} [Fact p.Prime]
    (hp : ((4 * (2 * Fintype.card α - 1) : ℕ) : ℝ) ^ (1 / (1 - δ)) ≤ (p : ℝ)) :
    ∃ (emb : α → ZMod p) (g : ℕ → ZMod p),
      Function.Injective emb ∧ (toeplitzTreeCode emb g).HasDistance δ := by
  obtain ⟨hp_pow, hd_le⟩ := prime_threshold_bounds Fintype.card_pos hδ0 hδ1 hp
  obtain ⟨emb, D, hemb, hD, hdiff⟩ := exists_inj_diff_card_le (α := α) (p := p) hd_le
  obtain ⟨g, hg⟩ := exists_stream_of_forall_finite_prefix
    (fun N g => (toeplitzTreeCode emb g).HasDistanceUpTo δ N)
    (fun N _ hT => hT.mono_depth (Nat.le_succ N))
    (fun _ _ _ h => hasDistanceUpTo_toeplitzTreeCode_congr emb h)
    (fun N => exists_toeplitzTreeCode_hasDistanceUpTo_of_diffSet hemb hD hdiff hp_pow N)
  exact ⟨emb, g, hemb, hasDistance_iff_forall_hasDistanceUpTo.mpr hg⟩

/-- **Schulman's infinite constant-alphabet tree-code existence theorem** [Schulman1993;
Schulman1996; BravermanRao2014, Theorem 3; Gelles2017, Theorem 2.2]: for any nonempty finite input
alphabet `α` and `δ ∈ [0, 1)`, there exist a positive constant alphabet size
`q ≤ 2 * (4 * (2 * |α| - 1)) ^ (1 / (1 - δ)) + 2` (independent of depth) and an infinite tree code
`T : TreeCode α (Fin q)` with relative distance `δ`. -/
theorem exists_treeCode_constant_alphabet {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ∃ (q : ℕ) (T : TreeCode α (Fin q)),
      0 < q ∧
      (q : ℝ) ≤ 2 * ((4 * (2 * Fintype.card α - 1) : ℕ) : ℝ) ^ (1 / (1 - δ)) + 2 ∧
      T.HasDistance δ := by
  let X : ℝ := ((4 * (2 * Fintype.card α - 1) : ℕ) : ℝ) ^ (1 / (1 - δ))
  have hXpos : 0 < X := by
    have hd : 1 ≤ Fintype.card α := Fintype.card_pos
    have hbase : (0 : ℝ) < ((4 * (2 * Fintype.card α - 1) : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 4 * (2 * Fintype.card α - 1) by omega)
    exact Real.rpow_pos_of_pos hbase _
  let B : ℕ := Nat.ceil X
  have hBne : B ≠ 0 := (Nat.ceil_pos.mpr hXpos).ne'
  obtain ⟨p, hp_prime, hBp, hp2B⟩ := Nat.exists_prime_lt_and_le_two_mul B hBne
  have : Fact p.Prime := ⟨hp_prime⟩
  have hXp : X ≤ (p : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast hBp.le)
  have hp_ub : (p : ℝ) ≤ 2 * X + 2 := by
    have hB_lt : (B : ℝ) < X + 1 := Nat.ceil_lt_add_one hXpos.le
    cast_linarith
  obtain ⟨emb, g, -, hT⟩ := exists_toeplitzTreeCode_hasDistance (α := α) hδ0 hδ1 hXp
  let f : ZMod p → Fin p := fun x => ⟨x.val, ZMod.val_lt x⟩
  have hf : Function.Injective f := fun x y hxy => ZMod.val_injective p (congrArg Fin.val hxy)
  exact ⟨p, ⟨fun hist a => f ((toeplitzTreeCode emb g).edgeLabel hist a)⟩,
    hp_prime.pos, hp_ub, hasDistance_mapOutput f hf hT⟩

/-! ### Binary block-matrix convolutional tree codes (Braverman-Rao Theorem 11) -/

/-- Binary Hamming-ball volume bound on block sequences `Fin l → Fin b → ZMod 2`, reusing
`Cslib.Code.card_filter_hammingDist_le_le_exp_mul_qaryEntropy`. -/
private theorem card_filter_block_hammingNorm_lt_le {b l : ℕ} (hb : 0 < b) (hl : 0 < l) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    (#{y : Fin l → Fin b → ZMod 2 |
        (hammingNorm (Function.uncurry y) : ℝ) < δ * ((b * l : ℕ) : ℝ)} : ℝ) ≤
      Real.exp (((b * l : ℕ) : ℝ) * Real.binEntropy δ) := by
  let r : ℕ := Nat.floor (δ * ((b * l : ℕ) : ℝ))
  have : Nonempty (Fin l × Fin b) := ⟨(⟨0, hl⟩, ⟨0, hb⟩)⟩
  have hcard_le :
      #{y : Fin l → Fin b → ZMod 2 |
          (hammingNorm (Function.uncurry y) : ℝ) < δ * ((b * l : ℕ) : ℝ)} ≤
        #{z : Fin l × Fin b → ZMod 2 | hammingDist (0 : Fin l × Fin b → ZMod 2) z ≤ r} := by
    refine card_le_card_of_injOn Function.uncurry (fun y hy => ?_)
      (fun y₁ _ y₂ _ heq => Function.uncurry_injective heq)
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [hammingDist_zero_left]
    exact Nat.le_floor (mem_filter.mp hy).right.le
  have hvol := Cslib.Code.card_filter_hammingDist_le_le_exp_mul_qaryEntropy
    (ι := Fin l × Fin b) (β := fun _ => ZMod 2) (q := 2) (fun _ => ZMod.card 2) 0
    (r := r) (α := δ) (by norm_num [hδ1]) (by
      have hfl : (r : ℝ) ≤ δ * ((b * l : ℕ) : ℝ) := Nat.floor_le (by positivity)
      simpa [Fintype.card_prod, mul_comm] using hfl)
  rw [Real.qaryEntropy_two] at hvol
  have hcard_prod : (Fintype.card (Fin l × Fin b) : ℝ) = ((b * l : ℕ) : ℝ) := by
    simp [Fintype.card_prod, mul_comm]
  rw [hcard_prod] at hvol
  exact (Nat.cast_le.mpr hcard_le).trans hvol

/-- **Finite-depth binary block-matrix convolutional tree-code existence**
[BravermanRao2014, Section 7, Theorem 11]: given an injective embedding `emb : α → Fin k → ZMod 2`,
`δ ∈ [0, 1 / 2]`, and a block length `b` satisfying
`(k + 1) * log 2 ≤ b * (log 2 - binEntropy δ)`, there exists a matrix stream `M` up to any finite
horizon `N` achieving `HasBlockDistanceUpTo δ N`. -/
theorem exists_blockToeplitzTreeCode_hasBlockDistanceUpTo {α : Type*} [DecidableEq α] {k b : ℕ}
    {emb : α → Fin k → ZMod 2} (hemb : Function.Injective emb) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 2)
    (hb : ((k + 1 : ℕ) : ℝ) * Real.log 2 ≤ (b : ℝ) * (Real.log 2 - Real.binEntropy δ)) (N : ℕ) :
    ∃ M : ℕ → Matrix (Fin b) (Fin k) (ZMod 2),
      (blockToeplitzTreeCode emb M).HasBlockDistanceUpTo δ N := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hb
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2),
      (by exact_mod_cast Nat.succ_pos k : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let VS (l : ℕ) : Finset (Fin l → Fin k → ZMod 2) :=
    if h : 1 ≤ l then univ.filter fun v => v ⟨0, h⟩ ≠ 0 else ∅
  let BS (l : ℕ) : Finset (Fin l → Fin b → ZMod 2) :=
    univ.filter fun y => (hammingNorm (Function.uncurry y) : ℝ) < δ * ((b * l : ℕ) : ℝ)
  let F (l : ℕ) (v : Fin l → Fin k → ZMod 2) (M : Fin N → Matrix (Fin b) (Fin k) (ZMod 2)) :
      Fin l → Fin b → ZMod 2 :=
    if h : l ≤ N then blockToeplitzApply v (M ∘ Fin.castLE h) else 0
  have hcardΩ : Fintype.card (Fin N → Matrix (Fin b) (Fin k) (ZMod 2)) = 2 ^ (N * (b * k)) := by
    change Fintype.card (Fin N → Fin b → Fin k → ZMod 2) = 2 ^ (N * (b * k))
    simp [Fintype.card_pi, ZMod.card, ← pow_mul, mul_comm]
  obtain ⟨M₀, hM₀⟩ := exists_good_of_uniform_union_bound
    (Ω := Fin N → Matrix (Fin b) (Fin k) (ZMod 2)) (N := N) VS BS F (fun l => 2 ^ (l * b))
    (fun l _ => pow_pos (by decide) _)
    (fun l hl v hv => by
      obtain ⟨hl1, hlN⟩ := mem_Icc.mp hl
      simp only [VS, hl1, ↓reduceDIte, mem_filter] at hv
      simpa [F, hlN, hcardΩ, ZMod.card] using
        card_filter_blockToeplitzApply_mem hlN (fun _ => hv.right) (BS l))
    (fun l hl => by
      obtain ⟨hl1, _⟩ := mem_Icc.mp hl
      have hcardV : (#(VS l) : ℝ) ≤ (2 : ℝ) ^ (l * k) := by
        exact_mod_cast (card_le_univ (VS l)).trans
          (by simp [Fintype.card_pi, ZMod.card, ← pow_mul, mul_comm])
      have h2pow : ∀ m : ℕ, (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := fun m => by
        rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
      have hhalf : (1 / 2 : ℝ) ^ l = Real.exp (-((l : ℝ) * Real.log 2)) := by
        rw [one_div, inv_pow, h2pow l, Real.exp_neg]
      have hexp :
          (2 : ℝ) ^ (l * k) * Real.exp (((b * l : ℕ) : ℝ) * Real.binEntropy δ) ≤
            (1 / 2 : ℝ) ^ l * ((2 ^ (l * b) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, h2pow (l * k), hhalf, h2pow (l * b),
          ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hscaled := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg l)
        cast_linarith
      exact (mul_le_mul hcardV (card_filter_block_hammingNorm_lt_le hb0 hl1 hδ0 hδ1)
        (Nat.cast_nonneg _) (by positivity)).trans hexp)
  let M : ℕ → Matrix (Fin b) (Fin k) (ZMod 2) := fun i => if hi : i < N then M₀ ⟨i, hi⟩ else 0
  refine ⟨M, fun n hn u v hne => ?_⟩
  set l := divergenceLen u v hne
  have hl0 : 1 ≤ l := divergenceLen_pos u v hne
  have hlN : l ≤ N := le_trans (divergenceLen_le u v hne) hn
  have hv_mem : suffixDiff emb u v hne ∈ VS l := by
    simp only [VS, hl0, ↓reduceDIte, mem_filter, mem_univ, true_and]
    exact suffixDiff_zero_ne_zero hemb hne
  have hnot := hM₀ l (mem_Icc.mpr ⟨hl0, hlN⟩) (suffixDiff emb u v hne) hv_mem
  simp only [F, BS, hlN, ↓reduceDIte, mem_filter, mem_univ, true_and, not_lt] at hnot
  have hpref : (fun t : Fin l => M t.val) = M₀ ∘ Fin.castLE hlN := by
    funext t
    simp only [M, lt_of_lt_of_le t.isLt hlN, ↓reduceDIte, Function.comp_apply]
    rfl
  rw [hammingDist_encodeVec_blockToeplitzTreeCode emb M hne, hpref, Fintype.card_fin]
  exact hnot

/-- **Braverman-Rao infinite binary block tree-code existence theorem** [BravermanRao2014,
Section 7, Theorem 11]: for every finite input alphabet `α` and relative distance `δ ∈ [0, 1 / 2)`,
there exist a positive constant block length
`b ≤ (Nat.clog 2 |α| + 1) * log 2 / (log 2 - binEntropy δ) + 1` and an infinite binary block tree
code `T : TreeCode α (Fin b → Bool)` satisfying `T.HasBlockDistance δ`. -/
theorem exists_binaryBlockTreeCode {α : Type*} [Fintype α] [DecidableEq α]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    ∃ (b : ℕ) (T : TreeCode α (Fin b → Bool)),
      0 < b ∧
      (b : ℝ) ≤ ((Nat.clog 2 (Fintype.card α) + 1 : ℕ) : ℝ) * Real.log 2 /
        (Real.log 2 - Real.binEntropy δ) + 1 ∧
      T.HasBlockDistance δ := by
  let k := Nat.clog 2 (Fintype.card α)
  have hcard_le : Fintype.card α ≤ Fintype.card (Fin k → ZMod 2) := by
    rw [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, ZMod.card]
    exact Nat.le_pow_clog (by decide) (Fintype.card α)
  obtain ⟨emb_e⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  let gap : ℝ := Real.log 2 - Real.binEntropy δ
  have hgap_pos : 0 < gap := sub_pos.mpr (Real.binEntropy_lt_log_two.mpr (by linarith))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : ℝ := ((k + 1 : ℕ) : ℝ) * Real.log 2 / gap
  have hB_pos : 0 < B := by positivity
  let b : ℕ := Nat.ceil B
  have hb0 : 0 < b := Nat.ceil_pos.mpr hB_pos
  have hb_req : ((k + 1 : ℕ) : ℝ) * Real.log 2 ≤ (b : ℝ) * gap :=
    (div_le_iff₀ hgap_pos).mp (Nat.le_ceil B)
  have hb_ub : (b : ℝ) ≤ B + 1 := (Nat.ceil_lt_add_one hB_pos.le).le
  obtain ⟨M, hM⟩ := exists_stream_of_forall_finite_prefix
    (fun N M => (blockToeplitzTreeCode emb_e M).HasBlockDistanceUpTo δ N)
    (fun N _ hT n hn => hT n (le_trans hn (Nat.le_succ N)))
    (fun _ _ _ h => hasBlockDistanceUpTo_blockToeplitzTreeCode_congr emb_e h)
    (fun N => exists_blockToeplitzTreeCode_hasBlockDistanceUpTo emb_e.injective hδ0 hδ1.le
      hb_req N)
  have hT : (blockToeplitzTreeCode emb_e M).HasBlockDistance δ :=
    fun n => hM n n le_rfl
  let toBool : ZMod 2 → Bool := fun x => decide (x ≠ 0)
  have htoBool_inj : Function.Injective toBool := by
    decide
  exact ⟨b, ⟨fun hist a c => toBool ((blockToeplitzTreeCode emb_e M).edgeLabel hist a c)⟩,
    hb0, hb_ub, hasBlockDistance_mapCoord toBool htoBool_inj hT⟩

/-! ### Inline non-vacuity and concrete small-parameter evaluation witnesses -/

-- Concrete small-parameter witness for `exists_treeCode_constant_alphabet`: for binary inputs
-- (`|Bool| = 2`) and `δ = 1 / 2`, the explicit formula evaluates to a finite alphabet of size
-- `q ≤ 2 * 12 ^ 2 + 2 = 290`.
private example :
    ∃ (q : ℕ) (T : TreeCode Bool (Fin q)), 0 < q ∧ q ≤ 290 ∧ T.HasDistance (1 / 2) := by
  obtain ⟨q, T, hq0, hqub, hT⟩ :=
    exists_treeCode_constant_alphabet (α := Bool) (δ := 1 / 2) (by norm_num) (by norm_num)
  have h290 : (q : ℝ) ≤ (290 : ℕ) := by
    have heval :
        2 * ((4 * (2 * Fintype.card Bool - 1) : ℕ) : ℝ) ^ (1 / (1 - (1 / 2 : ℝ))) + 2 = 290 := by
      rw [Fintype.card_bool]
      norm_num
    rw [heval] at hqub
    exact_mod_cast hqub
  exact ⟨q, T, hq0, by exact_mod_cast h290, hT⟩

-- Concrete small-parameter witness for `exists_binaryBlockTreeCode`: at `α = Bool`, `δ = 0`, the
-- explicit block-length bound evaluates to `b ≤ 3`, and at `α = Fin 4`, `δ = 1 / 4`, a positive
-- constant block length achieves `HasBlockDistance (1 / 4)`.
private example :
    (∃ (b : ℕ) (T : TreeCode Bool (Fin b → Bool)), 0 < b ∧ b ≤ 3 ∧ T.HasBlockDistance 0) ∧
      (∃ (b : ℕ) (T : TreeCode (Fin 4) (Fin b → Bool)), 0 < b ∧ T.HasBlockDistance (1 / 4)) := by
  constructor
  · obtain ⟨b, T, hb0, hbub, hT⟩ :=
      exists_binaryBlockTreeCode (α := Bool) (δ := 0) le_rfl (by norm_num)
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hclog : Nat.clog 2 (Fintype.card Bool) = 1 := by decide
    rw [hclog, Real.binEntropy_zero, sub_zero] at hbub
    have hb3 : (b : ℝ) ≤ (3 : ℕ) := by
      have hrhs : (((1 + 1 : ℕ) : ℝ) * Real.log 2 / Real.log 2 + 1) = 3 := by
        rw [mul_div_cancel_right₀ _ hlog2]
        norm_num
      rw [hrhs] at hbub
      exact_mod_cast hbub
    exact ⟨b, T, hb0, by exact_mod_cast hb3, hT⟩
  · obtain ⟨b, T, hb0, -, hT⟩ :=
      exists_binaryBlockTreeCode (α := Fin 4) (δ := 1 / 4) (by norm_num) (by norm_num)
    exact ⟨b, T, hb0, hT⟩

end Cslib.Code.TreeCode
