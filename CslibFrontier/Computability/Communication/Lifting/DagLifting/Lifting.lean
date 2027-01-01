/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.Density
public import CslibFrontier.Computability.Communication.Lifting.DagLifting.Defs
public import CslibFrontier.Logics.Propositional.Resolution.ExistentialPebble
public import CslibFrontier.Computability.Communication.Lifting.DagLifting.ErrorSets
import CslibFrontier.Computability.Communication.Lifting.TriangleSplit
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GGKS Bottom-Up Error-Stripping and DAG-like Lifting

Proves the core DAG-like query-to-communication lifting theorem of Garg, Göös, Kamath, and Sokolov
[GargGoosKamathSokolov2020]: any Resolution width lower bound (expressed as a Duplicator strategy
in the existential pebble game [AtseriasDalmau2008]) lifts through the index gadget `ind` of
polynomial block size `m = 2 ^ (1000 * ⌈log₂ n⌉)` to exponential size lower bounds for binary
triangle-DAGs (`TriangleDag`), binary rectangle-DAGs (`RectangleDag`), and dag-like protocols
(`Cslib.Communication.DagProtocol`) solving `CnfSearch φ m`.

## Main definitions

* `DenseBox` records the rectangle left after fixing the exposed rows.

## Main results

* `two_pow_lt_triangleDag_of_denseBox` permits answer-specific rectangle
  obstructions even when every logical string has an accepting lift.

* `Cslib.Communication.Lifting.two_pow_lt_triangleDag_of_duplicatorStrategy`: **GGKS DAG-like
  lifting** from `CNF.DuplicatorStrategy φ (w₀ + 1)` to `TriangleDag` size `> 2 ^ (⌈log₂ n⌉ * d)`.
* `Cslib.Communication.Lifting.two_pow_lt_triangleDag_of_not_refutableInWidth`: corollary stated
  directly in terms of Resolution refutation width (`¬ φ.RefutableInWidth w₀`).
* `Cslib.Communication.Lifting.two_pow_lt_rectangleDag_of_duplicatorStrategy`: corollary for
  combinatorial `RectangleDag`s.
* `Cslib.Communication.Lifting.two_pow_lt_dagProtocol_of_duplicatorStrategy`: corollary for
  `DagProtocol`s of `k` inner nodes and depth `t`.

## Implementation notes

The proof proceeds in two phases:

1. **Bottom-up error-stripping (`DagLifting.ErrorSets`):** Walking along topological order
   `u = 0, …, s - 1`, `cumErrors` strips Alice's outer/inner peeling error sets and Bob's
   quantile-threshold error sets over `ConditioningAssignment` triples, keeping cumulative error
   sets below `1 / 4` of the domain whenever `s ≤ 2 ^ (K * d)` (`cumErrors_card_le`).
2. **Top-down invariant descent (`GoodState`):** Starting from the root (outside the cumulative
   error sets), each internal node step picks a dense subrectangle inside one child triangle via
   median thresholding (`exists_subrectangle_of_triangle_union`), finds a surviving `(x, y)` pair
   matching a Duplicator extension via `exists_fix_blocks` and `exists_forall_eq_of_isDense`, and
   descends to a strictly smaller node index. At a leaf the rectangle has enough density for one
   further bit of table deficiency. For logical-output avoidance the full-range
   lemma then gives a contradiction. Other applications can instead use the
   entire rectangle (`Stage.leaf_false`).

## References

* [A. Atserias and V. Dalmau, *A combinatorial characterization of resolution
  width*][AtseriasDalmau2008]
* [A. Garg, M. Göös, P. Kamath, and D. Sokolov, *Monotone Circuit Lower Bounds from
  Resolution*][GargGoosKamathSokolov2020]
-/

public section

namespace Cslib.Communication.Lifting

open Cslib Cslib.Communication Cslib.Logic.PL
open Finset

/-! ### Top-down invariant descent and GGKS lifting theorems -/

section TopDownDescent

/-- A GGKS descent state with explicit exclusions and predicate. Keeping
these separate permits a change of budget at a conditional proof boundary. -/
structure Stage {n m w₀ : ℕ} (K d : ℕ) {φ : CNF (Fin n)}
    (S : CNF.DuplicatorStrategy φ (w₀ + 1)) (E : ErrorPair n m)
    (T : (Fin n → Fin m) → (Fin n → Fin m → Bool) → Prop) where
  /-- Pinned rows. -/
  I : Finset (Fin n)
  /-- Pin budget. -/
  hI : I.card ≤ d / 46
  /-- Pinned addresses. -/
  α : Fin n → Fin m
  /-- Logical values on the pins. -/
  ρ : Fin n → Bool
  /-- Duplicator accepts the partial assignment. -/
  hMem : S.Mem ρ I
  /-- Address side. -/
  P : Finset (Fin n → Fin m)
  /-- The address side is nonempty. -/
  hPne : P.Nonempty
  /-- Addresses avoid previous errors. -/
  hPsub : P ⊆ univ \ E.alice
  /-- Each address agrees with the pins. -/
  hPfix : ∀ x ∈ P, ∀ i ∈ I, x i = α i
  /-- Min-entropy on the remaining rows. -/
  hPdense : IsDense ((3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K)) Iᶜ P
  /-- Table side. -/
  Q : Finset (Fin n → Fin m → Bool)
  /-- Tables avoid previous errors. -/
  hQsub : Q ⊆ univ \ E.bob
  /-- Lookups respect all pins. -/
  hQallow : ∀ y ∈ Q, ∀ i ∈ I, y i (α i) = ρ i
  /-- Maximum table deficiency. -/
  hQcard : 2 ^ (m * n) ≤ 2 ^ (40 * K * d) * Q.card
  /-- The whole rectangle lies in the predicate. -/
  hTri : ∀ x ∈ P, ∀ y ∈ Q, T x y

/-- The table side of a stage is nonempty: its size bound excludes the empty set. -/
theorem Stage.q_nonempty {n m w₀ K d : ℕ} {φ : CNF (Fin n)} {S : CNF.DuplicatorStrategy φ (w₀ + 1)}
    {E : ErrorPair n m} {T : (Fin n → Fin m) → (Fin n → Fin m → Bool) → Prop}
    (st : Stage K d S E T) : st.Q.Nonempty := by
  by_contra! h
  have := st.hQcard
  rw [h, card_empty, mul_zero] at this
  exact (Nat.two_pow_pos _).not_ge this

/-- A stage stays a stage for smaller error sets and a weaker rectangle predicate. -/
def Stage.weaken {n m w₀ K d : ℕ} {φ : CNF (Fin n)} {S : CNF.DuplicatorStrategy φ (w₀ + 1)}
    {E E' : ErrorPair n m} {T T' : (Fin n → Fin m) → (Fin n → Fin m → Bool) → Prop}
    (st : Stage K d S E T) (ha : E'.alice ⊆ E.alice) (hb : E'.bob ⊆ E.bob)
    (hT : ∀ x ∈ st.P, ∀ y ∈ st.Q, T' x y) : Stage K d S E' T' :=
  { st with
    hPsub := st.hPsub.trans (sdiff_subset_sdiff Subset.rfl ha)
    hQsub := st.hQsub.trans (sdiff_subset_sdiff Subset.rfl hb)
    hTri := hT }

private abbrev GoodState {n m K s w₀ : ℕ} (d : ℕ) (φ : CNF (Fin n))
    (S : CNF.DuplicatorStrategy φ (w₀ + 1)) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K))
    {O : Type} {R : (Fin n → Fin m) → (Fin n → Fin m → Bool) → O → Prop}
    (D : TriangleDag R s) (v : Fin s) :=
  Stage K d S (cumErrors d hK hm D v.val) (fun x y => D.aliceWeight v x < D.bobWeight v y)

private theorem spread_condition {n K d : ℕ} (hn : n ≤ 2 ^ K) (hK : 1 ≤ K) (hd : d ≤ n) :
    16 * (n : ℝ) * ((40 * K * d + 1 : ℕ) + 1 : ℝ) ≤
      (3 : ℝ) / 8 * (2 : ℝ) ^ (20 * K) := by
  have hd2K : d ≤ 2 ^ K := hd.trans hn
  have hK2K : K ≤ 2 ^ K := (Nat.lt_pow_self (a := 2) (n := K) (by decide)).le
  have h1_le : 1 ≤ 2 ^ K * 2 ^ K :=
    (Nat.one_le_pow K 2 (by decide)).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos K))
  have hKd : K * d ≤ 2 ^ K * 2 ^ K := Nat.mul_le_mul hK2K hd2K
  have h40 : 40 * K * d + 2 ≤ 42 * (2 ^ K * 2 ^ K) := by nlinarith
  have hnat : 8 * (16 * n * (40 * K * d + 2)) ≤ 3 * 2 ^ (20 * K) := by
    have h13 : 16 * n * (40 * K * d + 2) ≤ 2 ^ (13 * K) :=
      calc 16 * n * (40 * K * d + 2)
          ≤ 16 * 2 ^ K * (42 * (2 ^ K * 2 ^ K)) := by gcongr
        _ = 672 * 2 ^ (3 * K) := by ring
        _ ≤ 2 ^ 10 * 2 ^ (3 * K) := Nat.mul_le_mul_right _ (by decide)
        _ ≤ 2 ^ (10 * K) * 2 ^ (3 * K) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 2 ^ (13 * K) := by
            rw [← pow_add]
            congr 1
            ring
    have hpow : 8 * 2 ^ (13 * K) ≤ 2 ^ (20 * K) := by
      calc 8 * 2 ^ (13 * K) = 2 ^ 3 * 2 ^ (13 * K) := by norm_num
        _ = 2 ^ (3 + 13 * K) := (pow_add 2 3 (13 * K)).symm
        _ ≤ 2 ^ (20 * K) := Nat.pow_le_pow_right (by decide) (by omega)
    calc 8 * (16 * n * (40 * K * d + 2))
        ≤ 8 * 2 ^ (13 * K) := Nat.mul_le_mul_left 8 h13
      _ ≤ 2 ^ (20 * K) := hpow
      _ ≤ 3 * 2 ^ (20 * K) := by omega
  have hR : (8 : ℝ) * (16 * (n : ℝ) * ((40 * K * d + 1 : ℕ) + 1 : ℝ)) ≤
      3 * (2 : ℝ) ^ (20 * K) := by
    push_cast
    cast_linarith [hnat]
  linarith

private theorem isDense_mono_rate {n m : ℕ} {τ τ' : ℝ} {F : Finset (Fin n)}
    {X : Finset (Fin n → Fin m)} (h : τ' ≤ τ) (h0 : 0 ≤ τ') (hd : IsDense τ F X) :
    IsDense τ' F X := by
  intro J hJ hJne α
  have h1 := hd J hJ hJne α
  have h2 : τ' ^ J.card ≤ τ ^ J.card := pow_le_pow_left₀ h0 h _
  have h3 : (0 : ℝ) ≤ ((X.filter fun x => ∀ i ∈ J, x i = α i).card : ℝ) := Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_left h2 h3).trans h1

private theorem exists_fix_blocks_of_card_ge {n m : ℕ}
    (B : Finset (Fin n → Fin m → Bool)) (I : Finset (Fin n))
    (α : Fin n → Fin m) (ρ : Fin n → Bool) (D_Q : ℕ)
    (hBallow : ∀ y ∈ B, ∀ i ∈ I, y i (α i) = ρ i)
    (hBcard : 2 ^ (m * n) ≤ 2 ^ D_Q * B.card) :
    ∃ Yf ⊆ B, (∀ y ∈ Yf, ∀ y' ∈ Yf, ∀ i ∉ Iᶜ, y i = y' i) ∧
      (2 : ℝ) ^ (Iᶜ.card * m) ≤ (2 : ℝ) ^ D_Q * Yf.card := by
  classical
  have hB_eq : allowing B I α ρ = B := filter_true_of_mem hBallow
  obtain ⟨η, _, hYf_card⟩ := exists_fix_blocks B I α ρ
  let Yf := B.filter fun y => ∀ i ∈ I, y i = η i
  rw [hB_eq] at hYf_card
  refine ⟨Yf, filter_subset _ _, fun y hy y' hy' i hi => ?_, ?_⟩
  · simp only [mem_compl, not_not] at hi
    rw [(mem_filter.1 hy).2 i hi, (mem_filter.1 hy').2 i hi]
  · have hsplit : m * n = Iᶜ.card * m + I.card * m := by
      have : Iᶜ.card + I.card = n := by rw [card_compl_add_card, Fintype.card_fin]
      calc m * n = n * m := mul_comm _ _
        _ = (Iᶜ.card + I.card) * m := by rw [this]
        _ = Iᶜ.card * m + I.card * m := add_mul _ _ _
    have h1 : (2 : ℝ) ^ (Iᶜ.card * m) * (2 : ℝ) ^ (I.card * m) ≤
        (2 : ℝ) ^ D_Q * (Yf.card * (2 : ℝ) ^ (m * I.card)) := by
      have hA : (2 : ℝ) ^ (m * n) ≤ (2 : ℝ) ^ D_Q * B.card := by exact_mod_cast hBcard
      have hC : (B.card : ℝ) ≤ (Yf.card : ℝ) * (2 : ℝ) ^ (m * I.card) := by
        simpa only [Yf] using hYf_card
      rw [← pow_add, ← hsplit]
      exact hA.trans (mul_le_mul_of_nonneg_left hC (by positivity))
    rw [mul_comm m I.card] at h1
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (I.card * m) := by positivity
    nlinarith

/-- A rectangle obtained by fixing all table entries outside the free
rows in a state of the lifting descent. The spare bit of deficiency permits
discarding up to half of the tables before invoking the full-range lemma. -/
structure DenseBox {n : ℕ} (m : ℕ) (U : Finset (Fin n)) (D : ℕ) where
  /-- Alice's addresses. -/
  X : Finset (Fin n → Fin m)
  /-- Bob's tables. -/
  Y : Finset (Fin n → Fin m → Bool)
  /-- Min-entropy rate in multiplicative form. -/
  rate : ℝ
  /-- The rate is positive even with no free rows. -/
  pos : 0 < rate
  /-- Alice has at least one choice. -/
  nonempty : X.Nonempty
  /-- Addresses outside the free rows are fixed. -/
  alice : ∀ x ∈ X, ∀ x' ∈ X, ∀ i ∉ U, x i = x' i
  /-- Tables outside the free rows are fixed. -/
  bob : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ i ∉ U, y i = y' i
  /-- Alice has high min-entropy on every nonempty projection. -/
  dense : IsDense rate U X
  /-- Table deficiency. -/
  large : (2 : ℝ) ^ (U.card * m) ≤ 2 ^ D * Y.card
  /-- Density needed after pruning. -/
  space : 16 * (U.card : ℝ) * ((D : ℝ) + 1 + 1) ≤ rate

/-- The table deficiency bound excludes an empty Bob side. -/
theorem DenseBox.tables_nonempty {m n D : ℕ} {U : Finset (Fin n)}
    (box : DenseBox m U D) : box.Y.Nonempty := by
  by_contra! h
  have := box.large
  rw [h, card_empty, Nat.cast_zero, mul_zero] at this
  exact (not_lt_of_ge this) (by positivity)

/-- Fix one table message without changing the address set. Each bit of
the message costs at most one extra bit of table deficiency. -/
theorem DenseBox.fix_message {m n D l : ℕ} {U : Finset (Fin n)} (box : DenseBox m U D)
    (msg : (Fin n → Fin m → Bool) → Fin (2 ^ l))
    (room : 16 * (U.card : ℝ) * ((D + l : ℕ) + 1 + 1) ≤ box.rate) :
    ∃ B : DenseBox m U (D + l), B.X = box.X ∧ B.Y ⊆ box.Y ∧ ∃ c, ∀ y ∈ B.Y, msg y = c := by
  obtain ⟨c, _, hc⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := box.Y) (t := univ) (f := msg) (fun _ _ => mem_univ _) univ_nonempty
    (b := (box.Y.card : ℝ) / 2 ^ l) (by
      rw [nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        mul_div_cancel₀ _ (by positivity)])
  let Y := box.Y.filter fun y => msg y = c
  have sub : Y ⊆ box.Y := filter_subset _ _
  have large : (2 : ℝ) ^ (U.card * m) ≤ 2 ^ (D + l) * Y.card := by
    rw [pow_add, mul_assoc]
    exact box.large.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀' (by positivity)).mp hc)
      (by positivity))
  exact ⟨⟨box.X, Y, _, box.pos, box.nonempty, box.alice, fun y hy z hz =>
    box.bob y (sub hy) z (sub hz), box.dense, large, room⟩, rfl, sub, c,
    fun _ hy => (mem_filter.mp hy).2⟩

/-- A leaf compatible with the dense-rectangle avoidance condition cannot
contain a descent state. The rate allows another table restriction costing
at most the original table deficiency budget. -/
theorem Stage.leaf_false {n K w₀ d : ℕ} {φ : CNF (Fin n)}
    {S : CNF.DuplicatorStrategy φ (w₀ + 1)} (hn : n ≤ 2 ^ K) (hK : 1 ≤ K)
    (hd : d ≤ n) {O : Type}
    {R : (Fin n → Fin (2 ^ (1000 * K))) → (Fin n → Fin (2 ^ (1000 * K)) → Bool) → O → Prop}
    {E : ErrorPair n (2 ^ (1000 * K))} {T}
    (hv : Stage K d S E T) {o : O}
    (avoid : ∀ o σ U, S.Mem σ U → U.card ≤ d / 46 →
      ∀ box : DenseBox (2 ^ (1000 * K)) Uᶜ (40 * K * d),
      16 * (Uᶜ.card : ℝ) * (2 * (40 * K * d : ℕ) + 1 + 1) ≤ box.rate →
      (∀ x ∈ box.X, ∀ y ∈ box.Y, ∀ i ∈ U, ind x y i = σ i) →
      ∃ x ∈ box.X, ∃ y ∈ box.Y, ¬ R x y o)
    (hcLeaf : ∀ x y, T x y → R x y o) :
    False := by
  classical
  obtain ⟨Yf, hYf_sub, hYf_fix, hYf_card⟩ :=
    exists_fix_blocks_of_card_ge hv.Q hv.I hv.α hv.ρ (40 * K * d) hv.hQallow hv.hQcard
  have hXfix : ∀ x ∈ hv.P, ∀ x' ∈ hv.P, ∀ i ∉ hv.Iᶜ, x i = x' i := fun x hx x' hx' i hi => by
    simp only [mem_compl, not_not] at hi
    rw [hv.hPfix x hx i hi, hv.hPfix x' hx' i hi]
  have hrD : 16 * (hv.Iᶜ.card : ℝ) * (2 * (40 * K * d : ℕ) + 1 + 1 : ℝ) ≤
      (3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K) := by
    have h1 : hv.Iᶜ.card ≤ n := (card_le_univ hv.Iᶜ).trans_eq (Fintype.card_fin n)
    have h2 := spread_condition (d := d) hn hK hd
    push_cast at h2 ⊢
    have h3 : 16 * (hv.Iᶜ.card : ℝ) * ((40:ℝ) * K * d + 1 + 1) ≤
        16 * (n : ℝ) * (40 * K * d + 1 + 1) := by gcongr
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (20 * K) by positivity]
  let box : DenseBox (2 ^ (1000 * K)) hv.Iᶜ (40 * K * d) :=
    ⟨hv.P, Yf, _, by positivity, hv.hPne, hXfix, hYf_fix, hv.hPdense, hYf_card,
      le_trans (by gcongr; linarith) hrD⟩
  have pins : ∀ x ∈ box.X, ∀ y ∈ box.Y, ∀ i ∈ hv.I, ind x y i = hv.ρ i := by
    intro x hx y hy i hi
    rw [ind_apply, hv.hPfix x hx i hi, hv.hQallow y (hYf_sub hy) i hi]
  obtain ⟨x, hx, y, hy, no⟩ := avoid o _ _ hv.hMem hv.hI box hrD pins
  exact no (hcLeaf _ _ (hv.hTri x hx y (hYf_sub hy)))

private theorem goodState_choose_child {n K s w₀ d : ℕ} {φ : CNF (Fin n)}
    {S : CNF.DuplicatorStrategy φ (w₀ + 1)} {hK : 1 ≤ K}
    {O : Type}
    {R : (Fin n → Fin (2 ^ (1000 * K))) → (Fin n → Fin (2 ^ (1000 * K)) → Bool) → O → Prop}
    {D : TriangleDag R s} {v : Fin s}
    (hv : GoodState d φ S hK rfl D v) {i₁ i₂ : Fin v.val}
    (hcov : ∀ x y, D.aliceWeight v x < D.bobWeight v y →
      D.aliceWeight (Fin.castLE v.isLt.le i₁) x < D.bobWeight (Fin.castLE v.isLt.le i₁) y ∨
      D.aliceWeight (Fin.castLE v.isLt.le i₂) x < D.bobWeight (Fin.castLE v.isLt.le i₂) y) :
    ∃ (u : Fin s) (A' : Finset (Fin n → Fin (2 ^ (1000 * K))))
      (B' : Finset (Fin n → Fin (2 ^ (1000 * K)) → Bool)),
      u.val < v.val ∧ A' ⊆ hv.P ∧ B' ⊆ hv.Q ∧ A'.Nonempty ∧
      IsDense ((3 : ℝ) / 8 * (2 : ℝ) ^ (20 * K)) hv.Iᶜ A' ∧
      2 ^ (2 ^ (1000 * K) * n) ≤ 2 ^ (40 * K * d + 1) * B'.card ∧
      ∀ x ∈ A', ∀ y ∈ B', D.aliceWeight u x < D.bobWeight u y := by
  obtain ⟨useFirst, A', B', hA'P, hB'Q, hPA', hQB', hAB⟩ :=
    exists_subrectangle_of_triangle_union
      (D.aliceWeight (Fin.castLE v.isLt.le i₁)) (D.aliceWeight (Fin.castLE v.isLt.le i₂))
      (D.bobWeight (Fin.castLE v.isLt.le i₁)) (D.bobWeight (Fin.castLE v.isLt.le i₂))
      (fun x hx y hy => hcov x y (hv.hTri x hx y hy))
  let u : Fin s := if useFirst then Fin.castLE v.isLt.le i₁ else Fin.castLE v.isLt.le i₂
  have hA'ne : A'.Nonempty := by
    refine card_pos.1 ?_
    have := hv.hPne.card_pos
    omega
  have huv : u.val < v.val := by
    dsimp only [u]
    split_ifs
    · exact i₁.isLt
    · exact i₂.isLt
  refine ⟨u, A', B', huv, hA'P, hB'Q, hA'ne, ?_, ?_, ?_⟩
  · have hsub := hv.hPdense.of_subset (τ := (3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K))
      (c := 2) (by positivity) (by norm_num) hA'P (by exact_mod_cast hPA')
    have hrate : ((3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K)) / 2 = (3 : ℝ) / 8 * (2 : ℝ) ^ (20 * K) := by
      ring
    rwa [hrate] at hsub
  · calc 2 ^ (2 ^ (1000 * K) * n) ≤ 2 ^ (40 * K * d) * hv.Q.card := hv.hQcard
      _ ≤ 2 ^ (40 * K * d) * (2 * B'.card) := Nat.mul_le_mul_left _ hQB'
      _ = 2 ^ (40 * K * d + 1) * B'.card := by
          rw [pow_succ]
          ring
  · intro x hx y hy
    have h := hAB x hx y hy
    dsimp only [u]
    cases useFirst <;> simpa using h

/-- Restore a dense child state on a new budget `r`. The hypotheses on
`E` pay the single-node errors computed relative to `E₀`. -/
theorem Stage.restore {n K w₀ d r : ℕ} {φ : CNF (Fin n)}
    {S : CNF.DuplicatorStrategy φ (w₀ + 1)} (hn : n ≤ 2 ^ K) (hK : 1 ≤ K)
    (hd : d ≤ n) (room : d / 46 + r / 46 ≤ w₀ + 1)
    {E E₀ : ErrorPair n (2 ^ (1000 * K))} {T}
    (hv : Stage K d S E T)
    (a : (Fin n → Fin (2 ^ (1000 * K))) → ℤ)
    (b : (Fin n → Fin (2 ^ (1000 * K)) → Bool) → ℤ)
    (oldX : E₀.alice ⊆ E.alice) (oldY : E₀.bob ⊆ E.bob)
    (payX : stepNodeXSet r hK rfl a E₀.alice ⊆ E.alice)
    (payY : stepNodeYSet (K := K) r b E₀.bob ⊆ E.bob)
    {A' B'} (hA'P : A' ⊆ hv.P) (hB'Q : B' ⊆ hv.Q) (hA'ne : A'.Nonempty)
    (hA'dense : IsDense ((3 : ℝ) / 8 * (2 : ℝ) ^ (20 * K)) hv.Iᶜ A')
    (hB'card : 2 ^ (2 ^ (1000 * K) * n) ≤ 2 ^ (40 * K * d + 1) * B'.card)
    (hAB' : ∀ x ∈ A', ∀ y ∈ B', a x < b y) :
    Nonempty (Stage K r S E₀ (fun x y => a x < b y)) := by
  classical
  -- Step 2: Look up each `x ∈ A'`'s dense `a_u`-maximal piece and extend the Duplicator state.
  have hxNode : ∀ x ∈ A', ∃ p : Piece n (2 ^ (1000 * K)),
      AlicePieceWitness (r / 46) ((2 : ℝ) ^ (20 * K)) a (univ \ E₀.alice) x p :=
    fun x hx =>
      stepNodeXSet_lookup r hK rfl a E₀.alice
        (fun h => (mem_sdiff.1 (hv.hPsub (hA'P hx))).2 (oldX h))
        (fun h => (mem_sdiff.1 (hv.hPsub (hA'P hx))).2 (payX h))
  have : Nonempty (Piece n (2 ^ (1000 * K))) := ⟨⟨∅, fun _ => ⟨0, by positivity⟩, ∅⟩⟩
  choose! p₁ hp₁ using hxNode
  have hρ_ext : ∀ x ∈ A', ∃ ρ' : Fin n → Bool,
      S.Mem ρ' (hv.I ∪ (p₁ x).I) ∧ ∀ i ∈ hv.I, ρ' i = hv.ρ i := fun x hx =>
    S.exists_extend_union hv.hMem (p₁ x).I (by
      have h1 := hv.hI
      have h2 := (hp₁ x hx).card_le
      omega)
  choose! ρ' hρ'_spec using hρ_ext
  -- Step 3: Fix Bob's blocks on `hv.I` and use full-range to pick a consistent `(x, y) ∈ A' × B'`.
  obtain ⟨Yf, hYf_sub, hYf_fix, hYf_card⟩ := exists_fix_blocks_of_card_ge B' hv.I hv.α hv.ρ
    (40 * K * d + 1) (fun y hy => hv.hQallow y (hB'Q hy)) hB'card
  have hXfix : ∀ x ∈ A', ∀ x' ∈ A', ∀ i ∉ hv.Iᶜ, x i = x' i := fun x hx x' hx' i hi => by
    simp only [mem_compl, not_not] at hi
    rw [hv.hPfix x (hA'P hx) i hi, hv.hPfix x' (hA'P hx') i hi]
  have hrD : 16 * (hv.Iᶜ.card : ℝ) * ((40 * K * d + 1 : ℕ) + 1 : ℝ) ≤
      (3 : ℝ) / 8 * (2 : ℝ) ^ (20 * K) := by
    have h1 : hv.Iᶜ.card ≤ n := (card_le_univ hv.Iᶜ).trans_eq (Fintype.card_fin n)
    exact (by gcongr : 16 * (hv.Iᶜ.card : ℝ) * ((40 * K * d + 1 : ℕ) + 1 : ℝ) ≤
      16 * (n : ℝ) * ((40 * K * d + 1 : ℕ) + 1 : ℝ)).trans (spread_condition hn hK hd)
  obtain ⟨x, hxA', y, hyYf, hind⟩ := exists_forall_eq_of_isDense (by positivity) hA'ne
    hXfix hA'dense hYf_fix hYf_card hrD (fun x i => ρ' x i)
  -- Step 4: Assemble the new `GoodState` at node `u` from `p₁ x` and Bob's suffix fiber above `y`.
  have hyB' : y ∈ B' := hYf_sub hyYf
  have hp := hp₁ x hxA'
  have hy_old : y ∉ E₀.bob := fun h => (mem_sdiff.1 (hv.hQsub (hB'Q hyB'))).2 (oldY h)
  have hy_paid : y ∉ stepNodeYSet (K := K) r b E₀.bob :=
    fun h => (mem_sdiff.1 (hv.hQsub (hB'Q hyB'))).2 (payY h)
  have hy_allow : ∀ i ∈ (p₁ x).I, y i ((p₁ x).α i) = ρ' x i := fun i hi => by
    rw [← hp.fixed x hp.mem i hi]
    by_cases hiv : i ∈ hv.I
    · rw [hv.hPfix x (hA'P hxA') i hiv, hv.hQallow y (hB'Q hyB') i hiv, (hρ'_spec x hxA').2 i hiv]
    · exact hind i (mem_compl.2 hiv)
  refine ⟨{
    I := (p₁ x).I, hI := hp.card_le, α := (p₁ x).α, ρ := ρ' x
    hMem := S.restrict (hρ'_spec x hxA').1 subset_union_right
    P := (p₁ x).P, hPne := ⟨x, hp.mem⟩, hPsub := hp.subset, hPfix := hp.fixed
    hPdense := isDense_mono_rate
      (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (20 * K) by positivity])
      (by positivity) hp.dense
    Q := (univ \ E₀.bob).filter fun y' =>
      (∀ i ∈ (p₁ x).I, y' i ((p₁ x).α i) = ρ' x i) ∧ b y ≤ b y'
    hQsub := filter_subset _ _
    hQallow := fun _ hy' => by
      obtain ⟨_, hallow, _⟩ := mem_filter.1 hy'
      exact hallow
    hQcard := stepNodeYSet_lower r b E₀.bob hp.card_le hy_old hy_paid hy_allow
    hTri := fun z hz y' hy' => by
      have h1 := hp.max_weight z hz
      have h2 := hAB' x hxA' y hyB'
      obtain ⟨_, _, h3⟩ := mem_filter.1 hy'
      omega }⟩

private theorem goodState_step_next {n K s w₀ cWidth d : ℕ} {φ : CNF (Fin n)}
    {S : CNF.DuplicatorStrategy φ (w₀ + 1)} (hn : n ≤ 2 ^ K) (hK : 1 ≤ K)
    (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1)
    {O : Type}
    {R : (Fin n → Fin (2 ^ (1000 * K))) → (Fin n → Fin (2 ^ (1000 * K)) → Bool) → O → Prop}
    {D : TriangleDag R s} {v : Fin s}
    (hv : GoodState d φ S hK rfl D v) {i₁ i₂ : Fin v.val}
    (hcov : ∀ x y, D.aliceWeight v x < D.bobWeight v y →
      D.aliceWeight (Fin.castLE v.isLt.le i₁) x < D.bobWeight (Fin.castLE v.isLt.le i₁) y ∨
      D.aliceWeight (Fin.castLE v.isLt.le i₂) x < D.bobWeight (Fin.castLE v.isLt.le i₂) y) :
    ∃ u : Fin s, u.val < v.val ∧ Nonempty (GoodState d φ S hK rfl D u) := by
  classical
  -- Step 1: Pick a dense subrectangle `A' × B'` contained in a child triangle `u < v`.
  obtain ⟨u, A', B', huv_lt, hA'P, hB'Q, hA'ne, hA'dense, hB'card, hAB'⟩ :=
    goodState_choose_child hv hcov
  have hcumX := (cumErrors_mono d hK rfl D huv_lt).1
  have hcumY := (cumErrors_mono d hK rfl D huv_lt).2
  have le : u.val ≤ v.val := huv_lt.le
  refine ⟨u, huv_lt, Stage.restore hn hK hd (by omega) hv
    (D.aliceWeight u) (D.bobWeight u)
    (cumErrors_mono d hK rfl D le).1 (cumErrors_mono d hK rfl D le).2
    ?_ ?_ hA'P hB'Q hA'ne hA'dense hB'card hAB'⟩
  · exact (stepNode_subset_cumErrors d hK rfl D u).1.trans hcumX
  · exact (stepNode_subset_cumErrors d hK rfl D u).2.trans hcumY

private theorem goodState_contradiction {n K s w₀ cWidth : ℕ} (d : ℕ) {φ : CNF (Fin n)}
    (S : CNF.DuplicatorStrategy φ (w₀ + 1)) (hn : n ≤ 2 ^ K) (hK : 1 ≤ K)
    (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1)
    {O : Type}
    {R : (Fin n → Fin (2 ^ (1000 * K))) → (Fin n → Fin (2 ^ (1000 * K)) → Bool) → O → Prop}
    (avoid : ∀ o σ U, S.Mem σ U → U.card ≤ d / 46 →
      ∀ box : DenseBox (2 ^ (1000 * K)) Uᶜ (40 * K * d),
      (∀ x ∈ box.X, ∀ y ∈ box.Y, ∀ i ∈ U, ind x y i = σ i) →
      ∃ x ∈ box.X, ∃ y ∈ box.Y, ¬ R x y o)
    (D : TriangleDag R s)
    (v : Fin s) (hv : GoodState d φ S hK rfl D v) : False := by
  have hmain : ∀ k (v : Fin s), v.val = k → GoodState d φ S hK rfl D v → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hvk hv
      rcases D.step v with ⟨c, hcLeaf⟩ | ⟨i₁, i₂, hcov⟩
      · exact Stage.leaf_false hn hK hd hv (fun o σ U mem size box _ =>
          avoid o σ U mem size box) hcLeaf
      · obtain ⟨u, huv_lt, ⟨hgood_u⟩⟩ := goodState_step_next hn hK hd hdc hv hcov
        exact ih u.val (hvk ▸ huv_lt) u rfl hgood_u
  exact hmain v.val v rfl hv

/-- Convert the cumulative charging inequality to a quarter-domain bound. -/
theorem four_mul_le_of_cumError_bound {c u K d M : ℕ} (e s₀ : ℕ)
    (hu : u ≤ 2 ^ (K * d)) (he : 2 + s₀ + K * d ≤ e * K * d)
    (hcum : c * 2 ^ (e * K * d) ≤ u * (2 ^ s₀ * M)) : 4 * c ≤ M := by
  have hpow : 4 * 2 ^ s₀ * 2 ^ (K * d) ≤ 2 ^ (e * K * d) := by
    calc 4 * 2 ^ s₀ * 2 ^ (K * d)
        = 2 ^ (2 + s₀ + K * d) := by
          rw [pow_add, pow_add]
          norm_num
      _ ≤ 2 ^ (e * K * d) := Nat.pow_le_pow_right (by decide) he
  have hmul : (4 * c) * (2 ^ s₀ * 2 ^ (K * d)) ≤ M * (2 ^ s₀ * 2 ^ (K * d)) := by
    calc (4 * c) * (2 ^ s₀ * 2 ^ (K * d))
        = c * (4 * 2 ^ s₀ * 2 ^ (K * d)) := by ring
      _ ≤ c * 2 ^ (e * K * d) := Nat.mul_le_mul_left c hpow
      _ ≤ u * (2 ^ s₀ * M) := hcum
      _ ≤ 2 ^ (K * d) * (2 ^ s₀ * M) := Nat.mul_le_mul_right _ hu
      _ = M * (2 ^ s₀ * 2 ^ (K * d)) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-- Density left after discarding up to one quarter of all addresses. -/
private theorem root_dense_sdiff {n K : ℕ}
    {E : Finset (Fin n → Fin (2 ^ (1000 * K)))}
    (hE : 4 * E.card ≤ (2 ^ (1000 * K)) ^ n) :
    IsDense ((3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K)) (∅ : Finset (Fin n))ᶜ (univ \ E) := by
  let m := 2 ^ (1000 * K)
  have hP₀_card : 3 * m ^ n ≤ 4 * (univ \ E).card := by
    have hE' : 4 * E.card ≤ m ^ n := hE
    have h1 : (univ \ E).card + E.card = m ^ n := by
      simpa [m, Fintype.card_fun] using card_sdiff_add_card_eq_card (subset_univ E)
    omega
  have hm_pos : (2 : ℝ) ^ (20 * K) ≤ m := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 20 * K ≤ 1000 * K)
  have hUdense : IsDense ((2 : ℝ) ^ (20 * K)) (∅ : Finset (Fin n))ᶜ
      (univ : Finset (Fin n → Fin m)) := by
    rw [compl_empty]
    exact isDense_univ (by positivity) hm_pos _
  have hsub := hUdense.of_subset (c := (4 : ℝ) / 3) (by positivity) (by norm_num)
    (subset_univ (univ \ E)) (by
      have hR : (3 : ℝ) * ((univ : Finset (Fin n → Fin m)).card : ℝ) ≤ 4 * (univ \ E).card := by
        have hmR : (3 * m ^ n : ℝ) ≤ 4 * (univ \ E).card := by exact_mod_cast hP₀_card
        simpa [Fintype.card_fun] using hmR
      linarith)
  have hrate : ((2 : ℝ) ^ (20 * K)) / ((4 : ℝ) / 3) = (3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K) := by
    ring
  rwa [hrate] at hsub

/-- The complements of small error sets support an initial descent
state in any universal root. -/
theorem Stage.initial {n m K d w : ℕ} {φ : CNF (Fin n)}
    (S : CNF.DuplicatorStrategy φ (w + 1)) (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (dp : 0 < d) {E : ErrorPair n m}
    (ex : 4 * E.alice.card ≤ m ^ n) (ey : 4 * E.bob.card ≤ 2 ^ (m * n))
    {T : (Fin n → Fin m) → (Fin n → Fin m → Bool) → Prop} (top : ∀ x y, T x y) :
    Nonempty (Stage K d S E T) := by
  classical
  obtain ⟨σ, U, mem⟩ := S.nonempty
  have xsize : #(univ \ E.alice) + #E.alice = m ^ n := by
    simpa [Fintype.card_fun] using card_sdiff_add_card_eq_card (subset_univ E.alice)
  have ysize : #(univ \ E.bob) + #E.bob = 2 ^ (m * n) := by
    simpa [Fintype.card_fun, ← pow_mul] using card_sdiff_add_card_eq_card (subset_univ E.bob)
  refine ⟨⟨∅, by simp, fun _ => ⟨0, by rw [hm]; positivity⟩, σ, S.restrict mem (empty_subset _),
    univ \ E.alice, card_pos.mp ?_, Subset.rfl, by simp, ?_,
    univ \ E.bob, Subset.rfl, by simp, ?_, fun x _ y _ => top x y⟩⟩
  · have : 0 < m ^ n := by rw [hm]; positivity
    omega
  · subst m
    exact root_dense_sdiff ex
  · have h : 2 ≤ 2 ^ (40 * K * d) := Nat.le_self_pow (by positivity) _
    exact le_trans (by omega) (Nat.mul_le_mul_right _ h)

/-- A small triangle DAG has a leaf answer holding throughout a dense
rectangle consistent with a reachable Duplicator assignment. -/
theorem two_pow_lt_triangleDag_of_denseBox {n w₀ d s : ℕ} {O : Type}
    {φ : CNF (Fin n)} (S : CNF.DuplicatorStrategy φ (w₀ + 1))
    (hn2 : 2 ≤ n) (hd1 : 1 ≤ d) (hd : d ≤ n) (room : d ≤ w₀ + 1)
    {R : (Fin n → Fin (2 ^ (1000 * Nat.clog 2 n))) →
      (Fin n → Fin (2 ^ (1000 * Nat.clog 2 n)) → Bool) → O → Prop}
    (avoid : ∀ o σ U, S.Mem σ U → U.card ≤ d / 46 →
      ∀ box : DenseBox (2 ^ (1000 * Nat.clog 2 n)) Uᶜ (40 * Nat.clog 2 n * d),
      (∀ x ∈ box.X, ∀ y ∈ box.Y, ∀ i ∈ U, ind x y i = σ i) →
      ∃ x ∈ box.X, ∃ y ∈ box.Y, ¬ R x y o)
    (D : TriangleDag R s) : 2 ^ (Nat.clog 2 n * d) < s := by
  classical
  by_contra hs
  push Not at hs
  let K := Nat.clog 2 n
  have hK : 1 ≤ K := Nat.clog_pos (by decide) (by omega)
  have hn : n ≤ 2 ^ K := Nat.le_pow_clog (by decide) n
  let m := 2 ^ (1000 * K)
  -- Bound the cumulative Alice and Bob error sets at the root by `1 / 4` of the domain.
  have hcum := cumErrors_card_le d hn hK (rfl : m = 2 ^ (1000 * K)) D D.root.val
  have hu : D.root.val ≤ 2 ^ (K * d) := (Nat.lt_of_lt_of_le D.root.isLt hs).le
  have hXerr4 : 4 * (cumErrors d hK rfl D D.root.val).alice.card ≤ m ^ n :=
    four_mul_le_of_cumError_bound 10 1 hu (by nlinarith) (by simpa using hcum.1)
  have hYerr4 : 4 * (cumErrors d hK rfl D D.root.val).bob.card ≤ 2 ^ (m * n) :=
    four_mul_le_of_cumError_bound 18 0 hu (by nlinarith) (by simpa using hcum.2)
  apply goodState_contradiction d S hn hK hd (cWidth := 0) room avoid D D.root
  exact (Stage.initial S hK rfl hd1 hXerr4 hYerr4 D.rootUniv).some

/-- DAG lifting for arbitrary leaf answers. Given any answer and any reachable
partial assignment of size at most `d`, Duplicator must be able to complete
the outputs so that no input pair with those outputs admits this answer. -/
theorem two_pow_lt_triangleDag_of_avoidance {n w₀ d s : ℕ} {O : Type}
    {φ : CNF (Fin n)} (S : CNF.DuplicatorStrategy φ (w₀ + 1))
    (hn2 : 2 ≤ n) (hd1 : 1 ≤ d) (hd : d ≤ n) (room : d ≤ w₀ + 1)
    {R : (Fin n → Fin (2 ^ (1000 * Nat.clog 2 n))) →
      (Fin n → Fin (2 ^ (1000 * Nat.clog 2 n)) → Bool) → O → Prop}
    (avoid : ∀ o, (∃ x y, R x y o) → ∀ σ U, S.Mem σ U → U.card ≤ d →
      ∃ z, (∀ i ∈ U, z i = σ i) ∧ ∀ x y, ind x y = z → ¬ R x y o)
    (D : TriangleDag R s) : 2 ^ (Nat.clog 2 n * d) < s := by
  classical
  refine two_pow_lt_triangleDag_of_denseBox S hn2 hd1 hd room ?_ D
  intro o σ U mem size box pins
  by_contra! h
  have ne := box.tables_nonempty
  obtain ⟨z, eq, no⟩ := avoid o
    ⟨_, _, h _ box.nonempty.choose_spec _ ne.choose_spec⟩ σ U mem (size.trans (Nat.div_le_self _ _))
  obtain ⟨x, hx, y, hy, hit⟩ := exists_forall_eq_of_isDense box.pos box.nonempty box.alice
    box.dense box.bob box.large (le_trans (by gcongr; linarith) box.space) (fun _ i => z i)
  apply no x y _ (h x hx y hy)
  funext i
  by_cases hi : i ∈ U
  · exact (pins x hx y hy i hi).trans (eq i hi).symm
  · exact hit i (mem_compl.mpr hi)

/-- **GGKS DAG-like lifting for `TriangleDag`**: if `S` is a Duplicator strategy for `φ` with
`w₀ + 1` pebbles, `2 ≤ n`, `1 ≤ d ≤ n`, `d + cWidth ≤ w₀ + 1`, and every clause of `φ` has width at
most `cWidth`, then every binary `TriangleDag` solving `CnfSearch φ (2 ^ (1000 * ⌈log₂ n⌉))` has
strictly more than `2 ^ (⌈log₂ n⌉ * d)` nodes. -/
theorem two_pow_lt_triangleDag_of_duplicatorStrategy {n w₀ d cWidth s : ℕ}
    {φ : CNF (Fin n)} (S : CNF.DuplicatorStrategy φ (w₀ + 1))
    (hn2 : 2 ≤ n) (hd1 : 1 ≤ d) (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1)
    (hcw : ∀ c ∈ φ, c.width ≤ cWidth)
    (D : TriangleDag (CnfSearch φ (2 ^ (1000 * Nat.clog 2 n))) s) :
    2 ^ (Nat.clog 2 n * d) < s := by
  classical
  apply two_pow_lt_triangleDag_of_avoidance S hn2 hd1 hd (by omega) _ D
  rintro c ⟨x, y, hc, _⟩ σ U mem size
  let V := c.toFinset.image Prod.fst
  have hV : V.card ≤ cWidth := card_image_le.trans (hcw c hc)
  obtain ⟨z, hz, eq⟩ := S.exists_extend_union mem V (by omega)
  refine ⟨z, eq, ?_⟩
  rintro x' y' rfl ⟨_, bad⟩
  apply S.not_falsifies hz c hc
  intro l hl
  refine ⟨mem_union_right _ (mem_image_of_mem _ (List.mem_toFinset.mpr hl)), fun e => ?_⟩
  exact Bool.false_ne_true (bad.symm.trans ((Clause.eval_eq_true_iff _ _).mpr ⟨l, hl, e⟩))

/-- GGKS DAG-like lifting from Resolution refutation width (`¬ φ.RefutableInWidth w₀`) to
`TriangleDag` size. -/
theorem two_pow_lt_triangleDag_of_not_refutableInWidth {n w₀ d cWidth s : ℕ}
    {φ : CNF (Fin n)} (hwidth : ¬ φ.RefutableInWidth w₀)
    (hn2 : 2 ≤ n) (hd1 : 1 ≤ d) (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1)
    (hcw : ∀ c ∈ φ, c.width ≤ cWidth)
    (D : TriangleDag (CnfSearch φ (2 ^ (1000 * Nat.clog 2 n))) s) :
    2 ^ (Nat.clog 2 n * d) < s := by
  have hne : ∀ c ∈ φ, c.width ≠ w₀ + 1 := by
    intro c hc
    have := hcw c hc
    omega
  exact two_pow_lt_triangleDag_of_duplicatorStrategy
    (CNF.DuplicatorStrategy.ofNotRefutableInWidth hne hwidth) hn2 hd1 hd hdc hcw D

/-- **GGKS DAG-like lifting for `RectangleDag`**: if `S` is a Duplicator strategy for `φ` with
`w₀ + 1` pebbles, `2 ≤ n`, `1 ≤ d ≤ n`, `d + cWidth ≤ w₀ + 1`, and every clause of `φ` has width at
most `cWidth`, then every binary `RectangleDag` solving `CnfSearch φ (2 ^ (1000 * ⌈log₂ n⌉))` has
strictly more than `2 ^ (⌈log₂ n⌉ * d)` nodes. -/
theorem two_pow_lt_rectangleDag_of_duplicatorStrategy {n w₀ d cWidth s : ℕ}
    {φ : CNF (Fin n)} (S : CNF.DuplicatorStrategy φ (w₀ + 1))
    (hn2 : 2 ≤ n) (hd1 : 1 ≤ d) (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1)
    (hcw : ∀ c ∈ φ, c.width ≤ cWidth)
    (D : RectangleDag (CnfSearch φ (2 ^ (1000 * Nat.clog 2 n))) s) :
    2 ^ (Nat.clog 2 n * d) < s := by
  classical
  exact two_pow_lt_triangleDag_of_duplicatorStrategy S hn2 hd1 hd hdc hcw D.toTriangleDag

/-- **GGKS DAG-like lifting for `DagProtocol`**: if `S` is a Duplicator strategy for `φ` with
`w₀ + 1` pebbles, `2 ≤ n`, `1 ≤ d ≤ n`, `d + cWidth ≤ w₀ + 1`, and every clause of `φ` has width at
most `cWidth`, then every dag-like protocol with `k` inner nodes and depth at most `t` solving
`CnfSearch φ (2 ^ (1000 * ⌈log₂ n⌉))` satisfies
`2 ^ (⌈log₂ n⌉ * d) < (k * 2 ^ t + 1) * 2 ^ (t + 1)`. -/
theorem two_pow_lt_dagProtocol_of_duplicatorStrategy {n w₀ d cWidth k t : ℕ}
    {φ : CNF (Fin n)} (S : CNF.DuplicatorStrategy φ (w₀ + 1))
    (hn2 : 2 ≤ n) (hd1 : 1 ≤ d) (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1)
    (hcw : ∀ c ∈ φ, c.width ≤ cWidth)
    {P : DagProtocol (Fin n → Fin (2 ^ (1000 * Nat.clog 2 n)))
      (Fin n → Fin (2 ^ (1000 * Nat.clog 2 n)) → Bool) (Clause (Fin n)) k}
    (hP : P.Solves (CnfSearch φ (2 ^ (1000 * Nat.clog 2 n))) Set.univ Set.univ)
    (ht : P.depth ≤ t) :
    2 ^ (Nat.clog 2 n * d) < (k * 2 ^ t + 1) * 2 ^ (t + 1) := by
  obtain ⟨s, D, hs⟩ := DagProtocol.Solves.exists_triangleDag hP ht
  exact (two_pow_lt_triangleDag_of_duplicatorStrategy S hn2 hd1 hd hdc hcw D).trans_le hs

end TopDownDescent

end Cslib.Communication.Lifting
