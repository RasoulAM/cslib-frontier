/-
Copyright (c) 2027 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Tseitin
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Combinatorics.Multigraph.BridgeCycleRank
import CslibFrontier.Probability.ApproximateCounting.Relative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local affine tests on doubled Tseitin instances

This is an original local obstruction used by the Res(LP) lower bound. If a disjunction
has many viable neighborhoods, greedy pinning fixes a common witness for many lines.
For a remaining line, remove its few usable neighborhoods and move a single defect
inside the giant component. Complementing the free parallel pairs preserves incidence
parities and gives a common midpoint for the different premises of an LP rule.

## Main results

* `Cslib.Logic.PL.ResLP.Tseitin.Model.local_lower`: the lower bound for localized scores.

-/

open Finset
noncomputable section

open Cslib.Multigraph

namespace Cslib.Logic.PL.ResLP.Tseitin

variable {A X : Type*} [DecidableEq A]

/-- A line is tested on full assignments with the single defect in its allowed region.
Only usable atoms count. An unusable atom can still be true at the defect. -/
public structure Tests (A X : Type*) where
  /-- Signed slack at a Boolean assignment. -/
  score : A → X → ℝ
  /-- Is this atom eligible as a local witness? -/
  use : A → Prop
  /-- Admissible assignments for this line. -/
  test : Finset A → X → Prop

namespace Tests

variable (T : Tests A X)

def Good (L : Finset A) : Prop :=
  ∀ x, T.test L x → ∃ a ∈ L, T.use a ∧ 0 ≤ T.score a x

/-- The assignments in a pair may vary with the premise. They agree on the
sign of every usable failed disjunct and have a fixed sum on every atom. -/
def Pair (L : Finset A) (m : A → ℝ) (y z : X) : Prop :=
  (∀ a, T.score a y + T.score a z = m a) ∧
  ∀ a ∈ L, T.use a → T.score a y < 0 ∧ T.score a z < 0

/-- At a failed line we can move the defect into any other line's test region
or away from the endpoints of any unusable inequality of the failed line. -/
def Moves (bank : Finset A → Prop) : Prop :=
  ∀ L, bank L → ¬ T.Good L → ∃ m : A → ℝ,
    (∀ K, bank K → ∃ y z, T.test K y ∧ T.test K z ∧ T.Pair L m y z) ∧
    ∀ a ∈ L, ¬ T.use a → ∃ y z, T.Pair L m y z ∧ T.score a y < 0 ∧ T.score a z < 0

variable {T} {bank : Finset A → Prop}

/-- One failed conclusion forces every earlier good premise to have a
nonnegative score outside the conclusion, all at the same pair sum. -/
theorem separate (move : T.Moves bank) {L : Finset A} (inL : bank L)
    (bad : ¬ T.Good L) :
    ∃ m : A → ℝ, (∀ a ∈ L, m a < 0) ∧
      (∀ K, bank K → T.Good K → ¬ K ⊆ L) ∧
      (∀ K, bank K → T.Good K → ∀ a, K ⊆ insert a L → 0 ≤ m a) ∧
      ∃ y z, ∀ a, T.score a y + T.score a z = m a := by
  obtain ⟨m, reach, away⟩ := move L inL bad
  obtain ⟨y, z, _, _, hp⟩ := reach L inL
  refine ⟨m, ?_, ?_, ?_, y, z, hp.1⟩
  · intro a ha
    by_cases h : T.use a
    · rw [← hp.1]
      exact add_neg (hp.2 a ha h).1 (hp.2 a ha h).2
    obtain ⟨u, v, p, hu, hv⟩ := away a ha h
    rw [← p.1]
    exact add_neg hu hv
  · intro K hk good sub
    obtain ⟨u, v, hu, _, p⟩ := reach K hk
    obtain ⟨a, ha, ok, ge⟩ := good u hu
    exact (p.2 a (sub ha) ok).1.not_ge ge
  · intro K hk good a sub
    obtain ⟨u, v, hu, hv, p⟩ := reach K hk
    obtain ⟨b, hb, ok, bge⟩ := good u hu
    obtain ⟨c, hc, oc, cge⟩ := good v hv
    have eb : b = a := (mem_insert.mp (sub hb)).resolve_right fun h =>
      (p.2 b h ok).1.not_ge bge
    have ec : c = a := (mem_insert.mp (sub hc)).resolve_right fun h =>
      (p.2 c h oc).2.not_ge cge
    subst b c
    rw [← p.1]
    exact add_nonneg bge cge

/-- Multipliers are arbitrary nonnegative reals. The number of premises
is unrestricted. Every other disjunct of a premise must persist. -/
theorem combine (move : T.Moves bank) {L : Finset A} (inL : bank L)
    {b : A} (hb : b ∈ L) {J : Type*} (s : Finset J) (a : J → A) (w : J → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (sum : ∀ x, T.score b x = ∑ i ∈ s, w i * T.score (a i) x)
    (prem : ∀ i ∈ s, ∃ K, bank K ∧ T.Good K ∧ K ⊆ insert (a i) L) :
    T.Good L := by
  by_contra bad
  obtain ⟨m, neg, _, pos, y, z, eq⟩ := separate move inL bad
  apply (neg b hb).not_ge
  rw [← eq, sum, sum, ← sum_add_distrib]
  refine sum_nonneg fun i hi => ?_
  obtain ⟨K, hk, good, sub⟩ := prem i hi
  rw [← mul_add, eq]
  exact mul_nonneg (hw i hi) (pos K hk good _ sub)

/-- Weakening and deletion of a false constant. -/
theorem structural (move : T.Moves bank) {L K : Finset A} (inL : bank L)
    (hk : bank K) (good : T.Good K)
    (step : K ⊆ L ∨ ∃ a, K ⊆ insert a L ∧ ∀ x, T.score a x < 0) :
    T.Good L := by
  by_contra bad
  obtain ⟨m, _, sub, pos, y, z, eq⟩ := separate move inL bad
  rcases step with h | ⟨a, h, neg⟩
  · exact sub K hk good h
  · exact (pos K hk good a h).not_gt (by rw [← eq]; exact add_neg (neg y) (neg z))

end Tests
end Cslib.Logic.PL.ResLP.Tseitin

namespace Cslib.Logic.PL.ResLP.Tseitin

variable {V E A : Type*} [DecidableEq V] [Fintype E] {ends : E → Sym2 V} {χ : V → Bool}

/-- An assignment violating exactly the equation at `r`. -/
@[expose] public def Defect (ends : E → Sym2 V) (χ : V → Bool) (x : E → Bool) (r : V) : Prop :=
  ∀ v, parityOn (Multigraph.incidence ends v) x = (decide (v = r) ^^ χ v)

/-- An undirected nonloop step using an edge in the mask. -/
def Link (ends : E → Sym2 V) (mask : E → Bool) (u v : V) : Prop :=
  u ≠ v ∧ ∃ e, mask e = true ∧ ends e = s(u, v)

theorem shift {r t : V} {x mask : E → Bool} (hx : Defect ends χ x r)
    (path : Relation.ReflTransGen (Link ends mask) r t) :
    ∃ y, Defect ends χ y t ∧ ∀ e, mask e = false → y e = x e := by
  classical
  induction path with
  | refl => exact ⟨x, hx, fun _ _ => rfl⟩
  | @tail u v _ step ih =>
    obtain ⟨y, hy, outside⟩ := ih
    obtain ⟨hne, e, he, eq⟩ := step
    refine ⟨Function.update y e (!y e), ?_, fun f hf => ?_⟩
    · intro w
      rw [Tseitin.parityOn_incidence_update_not, hy]
      by_cases a : w = u
      · subst w
        simp [Multigraph.mem_incidence_of_ends_eq eq, hne]
      · simp [Multigraph.mem_incidence_of_ends_eq eq, hne, a]
    · rw [Function.update_of_ne (show f ≠ e from fun h => by subst f; simp_all)]
      exact outside f hf

theorem flip {r : V} {x mask : E → Bool} (hx : Defect ends χ x r)
    (even : ∀ v, parityOn (Multigraph.incidence ends v) mask = false) :
    Defect ends χ (x + mask) r := by
  intro v
  rw [parityOn_add, even, Bool.xor_false, hx]

/-- Real affine functions on the Boolean cube, including the constant term. -/
@[expose] public def Affine (score : (E → Bool) → ℝ) : Prop :=
  ∃ (c : ℝ) (w : E → ℝ), ∀ z, score z = c + ∑ e, w e * (z e).toNat

theorem Affine.pair {score : (E → Bool) → ℝ} (h : Affine score)
    (x y mask : E → Bool) (fixed : ∀ e, mask e = false → y e = x e) :
    score y + score (y + mask) = score x + score (x + mask) := by
  obtain ⟨c, w, form⟩ := h
  simp only [form, add_add_add_comm c _ c, ← sum_add_distrib, Pi.add_apply]
  congr 1
  apply sum_congr rfl
  intro e _
  cases he : mask e with
  | false => rw [fixed e he]
  | true => cases y e <;> cases x e <;> simp [Bool.add_eq_xor]

/-- A line's region may depend on the line. Its movable edges must preserve
all usable failed atoms of the line. Only failing lines need a mask. -/
theorem moves_of_regions {T : Tests A (E → Bool)} {bank : Finset A → Prop}
    (region : Finset A → V → Prop) (lock : (E → Bool) → Prop)
    (aff : ∀ a, Affine (T.score a))
    (tests : ∀ L x, T.test L x ↔ ∃ r, region L r ∧ Defect ends χ x r ∧ lock x)
    (overlap : ∀ L, bank L → ∀ K, bank K → ∃ t, region L t ∧ region K t)
    (escape : ∀ L, bank L → ∀ a ∈ L, ¬ T.use a →
      ∃ t, region L t ∧ ∀ x, Defect ends χ x t → lock x → T.score a x < 0)
    (mobility : ∀ L, bank L → ¬ T.Good L → ∃ mask : E → Bool,
      (∀ v, parityOn (Multigraph.incidence ends v) mask = false) ∧
      (∀ r, region L r → ∀ t, region L t → Relation.ReflTransGen (Link ends mask) r t) ∧
      (∀ x y, (∀ e, mask e = false → y e = x e) → lock x → lock y) ∧
      ∀ a ∈ L, T.use a → ∀ x y, (∀ e, mask e = false → y e = x e) →
        T.score a x < 0 → T.score a y < 0) :
    T.Moves bank := by
  intro L hL bad
  obtain ⟨mask, even, path, fixed, keep⟩ := mobility L hL bad
  unfold Tests.Good at bad
  push Not at bad
  obtain ⟨x, xt, neg⟩ := bad
  obtain ⟨r, hr, hx, lx⟩ := (tests L x).mp xt
  let m := fun a => T.score a x + T.score a (x + mask)
  have relocate (t : V) (ht : region L t) :
      ∃ y z, Defect ends χ y t ∧ Defect ends χ z t ∧ lock y ∧ lock z ∧ T.Pair L m y z := by
    obtain ⟨y, hy, off⟩ := shift hx (path r hr t ht)
    have off' : ∀ e, mask e = false → (y + mask) e = x e := by
      intro e he
      simp [Pi.add_apply, he, off e he, Bool.add_eq_xor]
    refine ⟨y, y + mask, hy, flip hy even, fixed x y off lx, fixed x _ off' lx,
      fun a => (aff a).pair x y mask off, ?_⟩
    intro a ha live
    exact ⟨keep a ha live x y off (neg a ha live), keep a ha live x _ off' (neg a ha live)⟩
  refine ⟨m, ?_, ?_⟩
  · intro K hK
    obtain ⟨t, ht, ht'⟩ := overlap L hL K hK
    obtain ⟨y, z, hy, hz, ly, lz, hp⟩ := relocate t ht
    exact ⟨y, z, (tests K y).mpr ⟨t, ht', hy, ly⟩, (tests K z).mpr ⟨t, ht', hz, lz⟩, hp⟩
  · intro a ha h
    obtain ⟨t, ht, fail⟩ := escape L hL a ha h
    obtain ⟨y, z, hy, hz, ly, lz, hp⟩ := relocate t ht
    exact ⟨y, z, hp, fail y hy ly, fail z hz lz⟩

end Cslib.Logic.PL.ResLP.Tseitin

namespace Cslib.Logic.PL.ResLP.Tseitin.Tests

variable {A X : Type*} [DecidableEq A] (T : Tests A X)

/-- Rules for lines with real scores on the projected cube. The implication
hypothesis for the LP step is deliberately relaxed to inclusion of every
inactive disjunct in the conclusion. Axioms are specified separately. -/
@[expose] public def Valid (input : Finset A → Prop) (D : ℕ → Finset A) (n : ℕ) : Prop :=
  ∀ i < n, input (D i) ∨
    (∃ j < i, D j ⊆ D i ∨ ∃ a, D j ⊆ insert a (D i) ∧ ∀ x, T.score a x < 0) ∨
    ∃ b ∈ D i, ∃ (s : Finset ℕ) (u : ℕ → ℕ) (a : ℕ → A) (w : ℕ → ℝ),
      (∀ j ∈ s, u j < i ∧ 0 ≤ w j ∧ D (u j) ⊆ insert (a j) (D i)) ∧
      ∀ x, T.score b x = ∑ j ∈ s, w j * T.score (a j) x

theorem no_empty {input : Finset A → Prop} {D : ℕ → Finset A} {n : ℕ}
    (init : ∀ L, input L → T.Good L) (test : ∃ x, T.test ∅ x)
    (move : T.Moves (fun L => ∃ j < n, D j = L)) (valid : T.Valid input D n) :
    ∀ i < n, D i ≠ ∅ := by
  have good : ∀ i < n, T.Good (D i) := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have mem : ∃ j < n, D j = D i := ⟨i, hi, rfl⟩
      rcases valid i hi with ax | ⟨j, hj, h⟩ | ⟨b, hb, s, u, a, w, side, eq⟩
      · exact init _ ax
      · exact structural move mem ⟨j, hj.trans hi, rfl⟩ (ih j hj (hj.trans hi)) h
      · refine combine move mem hb s a w (fun j hj => (side j hj).2.1) eq ?_
        intro j hj
        have lt := (side j hj).1
        exact ⟨D (u j), ⟨u j, lt.trans hi, rfl⟩, ih _ lt (lt.trans hi), (side j hj).2.2⟩
  intro i hi he
  have h := good i hi
  rw [he] at h
  obtain ⟨x, hx⟩ := test
  obtain ⟨a, ha, _⟩ := h x hx
  exact Finset.notMem_empty a ha

end Cslib.Logic.PL.ResLP.Tseitin.Tests

namespace Cslib.Logic.PL.ResLP.Tseitin

structure Board (A I X Y : Type*) where
  /-- Location of the tested inequality. -/
  loc : A → I
  read : I → X → Y
  valid : Finset I → X → Prop
  hit : A → X → Prop
  mono : ∀ {S T x}, S ⊆ T → valid T x → valid S x
  same : ∀ {a x y}, read (loc a) x = read (loc a) y → hit a x → hit a y

namespace Board
variable {A I X Y : Type*} [DecidableEq I] (B : Board A I X Y)

def Agree (S : Finset I) (x y : X) := ∀ i ∈ S, B.read i x = B.read i y

def usable (S : Finset I) (x : X) (a : A) :=
  ∃ y, B.valid (insert (B.loc a) S) y ∧ B.Agree S x y ∧ B.hit a y

def won (S : Finset I) (x : X) (L : Finset A) :=
  ∃ a ∈ L, ∀ y, B.valid S y → B.Agree S x y → B.hit a y

open Classical in
def labels (S : Finset I) (x : X) (L : Finset A) :=
  (L.filter (B.usable S x)).image B.loc

open Classical in
def wide (bank : Finset (Finset A)) (b : ℕ) (S : Finset I) (x : X) :=
  bank.filter fun L => ¬ B.won S x L ∧ b ≤ (B.labels S x L).card

variable {B} {P : ℕ} {S T : Finset I} {x y : X} {bank : Finset (Finset A)} {b K : ℕ}

theorem shrink (inc : S ⊆ T) (eq : B.Agree S x y) :
    B.wide bank b T y ⊆ B.wide bank b S x := by
  classical
  intro L h
  obtain ⟨hl, hn, hb⟩ := mem_filter.mp h
  have tr {z} (e : B.Agree T y z) : B.Agree S x z :=
    fun i hi => (eq i hi).trans (e i (inc hi))
  refine mem_filter.mpr ⟨hl, ?_, hb.trans (card_le_card ?_)⟩
  · rintro ⟨a, ha, w⟩
    exact hn ⟨a, ha, fun z hz e => w z (B.mono inc hz) (tr e)⟩
  · apply image_mono
    intro a ha
    obtain ⟨ma, z, v, e, g⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ma, z, B.mono (insert_subset_insert _ inc) v, tr e, g⟩

omit [DecidableEq I] in
private theorem choose_many {U V : Type*} (L : Finset U) (C : Finset V) (r : U → V → Prop)
    [∀ u v, Decidable (r u v)]
    (ne : L.Nonempty) (pos : 0 < b) (small : C.card ≤ K * b)
    (hits : ∀ l ∈ L, b ≤ (C.filter (r l)).card) :
    ∃ c ∈ C, L.card ≤ K * (L.filter fun l => r l c).card := by
  obtain ⟨l, hl⟩ := ne
  have nc : C.Nonempty := card_pos.mp ((pos.trans_le (hits l hl)).trans_le (card_filter_le _ _))
  let count := fun c => (L.filter fun l => r l c).card
  obtain ⟨c, hc, mx⟩ := C.exists_max_image count nc
  refine ⟨c, hc, Nat.le_of_mul_le_mul_right ?_ pos⟩
  calc L.card * b ≤ C.card * count c := card_mul_le_card_mul r hits mx
    _ ≤ K * b * count c := Nat.mul_le_mul_right _ small
    _ = K * count c * b := by ring

variable [Fintype I] [Fintype X] [DecidableEq Y]

theorem step (h : B.valid S x) (hb : 0 < b)
    (cap : ∀ i, (univ.image (B.read i)).card ≤ P)
    (budget : Fintype.card I * P ≤ K * b) (bank : Finset (Finset A)) :
    ∃ T y, B.valid T y ∧ T.card ≤ S.card + 1 ∧
      (K + 1)*(B.wide bank b T y).card ≤ K * (B.wide bank b S x).card := by
  classical
  let L := B.wide bank b S x
  by_cases ne : L.Nonempty
  case neg =>
    exact ⟨S, x, h, by omega, by
      change (K + 1) * L.card ≤ K * L.card
      simp [not_nonempty_iff_eq_empty.mp ne]⟩
  let C := (univ : Finset I).biUnion fun i => (univ.image (B.read i)).image (Prod.mk i)
  have size : C.card ≤ K * b := by
    refine le_trans (card_biUnion_le_card_mul _ _ P fun i _ => card_image_le.trans (cap i)) ?_
    simpa using budget
  let r (l : Finset A) (c : I × Y) := ∃ a ∈ l, B.loc a = c.1 ∧
    ∃ y, B.valid (insert c.1 S) y ∧ B.Agree S x y ∧ B.hit a y ∧ B.read c.1 y = c.2
  have hit (l) (hl : l ∈ L) : b ≤ (C.filter (r l)).card := by
    refine (mem_filter.mp hl).2.2.trans ?_
    apply le_trans _ (card_image_le (s := C.filter (r l)) (f := Prod.fst))
    refine card_le_card ?_
    intro i hi
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
    obtain ⟨al, z, v, e, g⟩ := mem_filter.mp ha
    exact mem_image.mpr ⟨(B.loc a, B.read (B.loc a) z), mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨_, mem_univ _, mem_image_of_mem _ (mem_image_of_mem _ (mem_univ z))⟩,
      a, al, rfl, z, v, e, g, rfl⟩, rfl⟩
  obtain ⟨⟨i, u⟩, _, many⟩ := choose_many L C r ne hb size hit
  let D := L.filter fun l => r l (i, u)
  obtain ⟨l, hl⟩ : D.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (ne.card_pos.trans_le many))
  obtain ⟨a, _, _, y, v, e, _, tag⟩ := (mem_filter.mp hl).2
  refine ⟨insert i S, y, v, card_insert_le _ _, ?_⟩
  let W := B.wide bank b (insert i S) y
  have sub : W ⊆ L := shrink (subset_insert _ _) e
  have dis : Disjoint W D := by
    apply disjoint_left.mpr
    intro k wk dk
    obtain ⟨c, ck, loc, z, _, _, gz, tz⟩ := (mem_filter.mp dk).2
    apply (mem_filter.mp wk).2.1
    refine ⟨c, ck, fun w _ hw => B.same ?_ gz⟩
    rw [loc]
    exact (tz.trans tag.symm).trans (hw i (mem_insert_self ..))
  have card : W.card + D.card ≤ L.card := by
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset sub (filter_subset _ _))
  change (K + 1)*W.card ≤ K * L.card
  change L.card ≤ K * D.card at many
  have small := card_le_card sub
  nlinarith

theorem finish (h : B.valid ∅ x) (hb : 0 < b) (hK : 0 < K)
    (cap : ∀ i, (univ.image (B.read i)).card ≤ P)
    (budget : Fintype.card I * P ≤ K * b) (bank : Finset (Finset A))
    {t : ℕ} (size : bank.card < 2 ^ t) :
    ∃ S y, B.valid S y ∧ S.card ≤ K * t ∧
      ∀ L ∈ bank, ¬ B.won S y L → (B.labels S y L).card < b := by
  classical
  let m S z := (B.wide bank b S z).card
  have iter (l : ℕ) : ∃ S z, B.valid S z ∧ S.card ≤ l ∧
      (K + 1) ^ l * m S z ≤ K ^ l * bank.card := by
    induction l with
    | zero => exact ⟨∅, x, h, by simp, by simpa [m, wide] using
        (card_filter_le bank (fun L => ¬ B.won ∅ x L ∧ b ≤ (B.labels ∅ x L).card))⟩
    | succ l ih =>
      obtain ⟨S, z, v, d, a⟩ := ih
      obtain ⟨T, w, q, e, g⟩ := step v hb cap budget bank
      refine ⟨T, w, q, by omega, ?_⟩
      rw [pow_succ, pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_left _ g).trans (by
        change (K + 1) ^ l * (K * m S z) ≤ _
        rw [mul_left_comm, mul_assoc (K ^ l), mul_left_comm (K ^ l)]
        exact Nat.mul_le_mul_left K a)
  obtain ⟨S, z, v, d, a⟩ := iter (K * t)
  have small : K ^ (K * t) * bank.card < (K + 1) ^ (K * t) := by
    rw [mul_comm K t, mul_comm _ bank.card]
    exact (Nat.mul_lt_mul_of_pos_right size (by positivity)).trans_le
      (Cslib.Probability.ApproximateCounting.two_pow_mul_pow_le_add_one_pow t hK.ne')
  have empty : m S z = 0 := by
    by_contra hn
    exact (a.trans_lt small).not_ge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn))
  refine ⟨S, z, v, d, fun L inB nw => ?_⟩
  by_contra! hlarge
  have hit : L ∈ B.wide bank b S z := mem_filter.mpr ⟨inB, nw, hlarge⟩
  exact (card_pos.mpr ⟨L, hit⟩).ne' empty

end Board
end Cslib.Logic.PL.ResLP.Tseitin

namespace Cslib.Logic.PL.ResLP.Tseitin

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Assignments on a doubled edge set, indexed by edge and copy. -/
public abbrev Bits (E : Type) := E × Bool → Bool

/-- All edges sharing at least one endpoint with the given edge. -/
@[expose] public def patch (g : E → Sym2 V) (i : E) : Finset E :=
  univ.filter fun j => ∃ v, v ∈ g i ∧ v ∈ g j

def pins (g : E → Sym2 V) (S : Finset E) := S.biUnion (patch g)

/-- Duplicate an edge without changing its endpoints. -/
@[expose] public def twins (g : E → Sym2 V) (i : E × Bool) := g i.1

def big (g : E → Sym2 V) (S : Finset E) (r : V) :=
  2 * Fintype.card V < 3 * (compOf g (pins g S) r).card

def mask (g : E → Sym2 V) (S : Finset E) : Bits E :=
  fun i => decide (i.1 ∉ pins g S)

/-- The true variables in a doubled local neighborhood. -/
@[expose] public def read (g : E → Sym2 V) (i : E) (x : Bits E) :=
  ((patch g i) ×ˢ univ).filter fun j : E × Bool => x j

variable {g : E → Sym2 V} {S T : Finset E} {r t : V} {x y : Bits E}

omit [DecidableEq E] in
lemma card_patch {d : ℕ} (deg : ∀ v, (univ.filter fun e => v ∈ g e).card ≤ d) (i : E) :
    (patch g i).card ≤ 2 * d := by
  classical
  refine (card_le_card ?_).trans ((card_biUnion_le_card_mul (g i).toFinset
    (fun v => univ.filter fun e => v ∈ g e) d fun v _ => deg v).trans ?_)
  · intro j hj
    obtain ⟨v, hv, hj⟩ := (mem_filter.mp hj).2
    exact mem_biUnion.mpr ⟨v, Sym2.mem_toFinset.mpr hv, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  · apply Nat.mul_le_mul_right
    rw [Sym2.card_toFinset]
    split <;> decide

lemma card_read {d : ℕ} (deg : ∀ v, (univ.filter fun e => v ∈ g e).card ≤ d) (i : E) :
    (univ.image (read g i)).card ≤ 2 ^ (4 * d) := by
  have sub : univ.image (read g i) ⊆ ((patch g i) ×ˢ (univ : Finset Bool)).powerset := by
    intro w hw
    obtain ⟨z, _, rfl⟩ := mem_image.mp hw
    exact mem_powerset.mpr (filter_subset _ _)
  refine (card_le_card sub).trans ?_
  rw [card_powerset, card_product, card_univ, Fintype.card_bool]
  exact Nat.pow_le_pow_right (by decide) (by have := card_patch deg i; omega)

omit [DecidableEq E] in
/-- Agreement at one location is bitwise agreement on its two stars. -/
public lemma read_iff (i : E) : read g i x = read g i y ↔
    ∀ j : E × Bool, j.1 ∈ patch g i → x j = y j := by
  simp only [read, Finset.ext_iff, mem_filter, mem_product, mem_univ, and_true]
  exact forall_congr' fun j => by cases x j <;> cases y j <;> simp

lemma pins_mono (sub : S ⊆ T) : pins g S ⊆ pins g T :=
  by
    intro j h
    obtain ⟨i, hi, hj⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨i, sub hi, hj⟩

lemma big_mono (h : big g T r) (sub : S ⊆ T) : big g S r :=
  h.trans_le (Nat.mul_le_mul_left 3 (card_le_card (compOf_subset_of_subset (pins_mono sub) _)))

lemma big_path (hr : big g S r) (ht : big g S t) :
    Relation.ReflTransGen (Link (twins g) (mask g S)) r t := by
  have eq : compOf g (pins g S) r = compOf g (pins g S) t := by
    rcases compOf_eq_or_disjoint g (pins g S) r t with e|d
    · exact e
    have le := card_le_univ (compOf g (pins g S) r ∪ compOf g (pins g S) t)
    rw [card_union_of_disjoint d] at le
    unfold big at *
    omega
  have h : (graphWithout g (pins g S)).Reachable r t :=
    mem_compOf.mp (eq.symm ▸ self_mem_compOf g (pins g S) t : t ∈ compOf g (pins g S) r)
  apply Relation.ReflTransGen.mono (r := (graphWithout g (pins g S)).Adj) _ r t
    ((SimpleGraph.reachable_iff_reflTransGen ..).mp h)
  intro u v huv
  obtain ⟨hne, e, he, eq'⟩ := huv
  exact ⟨hne, (e, false), by simp [mask, he], eq'⟩

lemma even_mask (g : E → Sym2 V) (S : Finset E) (v : V) :
    parityOn (incidence (twins g) v) (mask g S) = false := by
  rw [parityOn_eq_sum, incidence, sum_filter, Fintype.sum_prod_type]
  refine sum_eq_zero fun e _ => ?_
  rw [Fintype.sum_bool]
  exact BooleanRing.add_self _

lemma read_fixed (fixed : ∀ j, mask g T j = false → y j = x j) {i : E} (hi : i ∈ T) :
    read g i x = read g i y := by
  apply (read_iff _).mpr
  intro j hj
  exact (fixed j (by simp [mask, show j.1 ∈ pins g T from mem_biUnion.mpr ⟨i, hi, hj⟩])).symm

lemma enough [Nonempty V] {d : ℕ} (deg : ∀ v, (univ.filter fun e => v ∈ g e).card ≤ d)
    (bound : ((S.card * (2 * d) : ℕ) : ℕ∞) < minBalancedCut g) :
    ∃ r, big g S r := by
  apply exists_giant_compOf
  exact lt_of_le_of_lt (ENat.natCast_le_natCast.mpr
    (card_biUnion_le_card_mul S (patch g) _ (fun i _ => card_patch deg i))) bound

end Cslib.Logic.PL.ResLP.Tseitin

namespace Cslib.Logic.PL.ResLP.Tseitin

variable {V E A : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Locality data for the projected affine tests on a doubled multigraph. -/
public structure Model (g : E → Sym2 V) (χ : V → Bool) (A : Type) where
  /-- Index of a neighborhood for each atom. -/
  loc : A → E
  /-- Projected affine slack. -/
  score : A → Bits E → ℝ
  /-- The score is affine before simplification. -/
  aff : ∀ a, Affine (score a)
  /-- The sign is determined by the local bits. -/
  locality : ∀ a x y, read g (loc a) x = read g (loc a) y →
    0 ≤ score a x → 0 ≤ score a y

namespace Model
variable {g : E → Sym2 V} {χ : V → Bool} (M : Model g χ A)
  (S : Finset E) (w : Bits E)

def board : Board A E (Bits E) (Finset (E × Bool)) where
  loc := M.loc
  read := read g
  valid U y := ∃ r, big g U r ∧ Defect (twins g) χ y r
  hit a x := 0 ≤ M.score a x
  mono sub := by
    rintro ⟨r, h, e⟩
    exact ⟨r, big_mono h sub, e⟩
  same := fun {a x y} => M.locality a x y

open Classical in
def locked (L : Finset A) :=
  if M.board.won S w L then S else S ∪ M.board.labels S w L

def tests : Tests A (Bits E) where
  score := M.score
  use := M.board.usable S w
  test L x := ∃ r, big g (M.locked S w L) r ∧ Defect (twins g) χ x r ∧ M.board.Agree S w x

theorem lock_sub (L : Finset A) : S ⊆ M.locked S w L := by
  unfold locked
  split
  · exact Subset.rfl
  · exact subset_union_left

theorem transport {T : Finset E} {r t : V} {x : Bits E}
    (hr : big g T r) (ht : big g T t) (hx : Defect (twins g) χ x r) :
    ∃ y, Defect (twins g) χ y t ∧ M.board.Agree T x y := by
  obtain ⟨y, h, f⟩ := shift hx (big_path hr ht)
  exact ⟨y, h, fun _ hi => read_fixed f hi⟩

/-- Deleting the neighborhoods of any `k` edges leaves a large component. -/
public def Room (g : E → Sym2 V) (k : ℕ) :=
  ∀ T : Finset E, T.card ≤ k → ∀ u : V, ∃ t, big g T t ∧ t ≠ u

variable {k : ℕ}

theorem win_good {L : Finset A} (room : Room g k) (sz : S.card + 1 ≤ k)
    (win : M.board.won S w L) : (M.tests S w).Good L := by
  rintro x ⟨r, hr, hx, ag⟩
  have gS := big_mono hr (M.lock_sub S w L)
  obtain ⟨a, ma, h⟩ := win
  have pos := h x ⟨r, gS, hx⟩ ag
  refine ⟨a, ma, ?_, pos⟩
  obtain ⟨t, ht, _⟩ := room (insert (M.loc a) S) ((card_insert_le ..).trans sz) r
  obtain ⟨y, hy, eq⟩ := M.transport gS (big_mono ht (subset_insert ..)) hx
  have wy : M.board.Agree S w y := fun i hi => (ag i hi).trans (eq i hi)
  exact ⟨y, ⟨t, ht, hy⟩, wy, h y ⟨t, big_mono ht (subset_insert ..), hy⟩ wy⟩

def Narrow (b : ℕ) (L : Finset A) :=
  ¬ M.board.won S w L → (M.board.labels S w L).card < b

theorem card_lock {L : Finset A} {b : ℕ} (nr : M.Narrow S w b L) :
    (M.locked S w L).card ≤ S.card + b := by
  unfold locked
  split
  · omega
  · rename_i h
    exact (card_union_le ..).trans (Nat.add_le_add_left (nr h).le _)

theorem mobile [Nonempty V] {b : ℕ} (room : Room g k) (sz : S.card + 2 * b + 2 ≤ k)
    (bank : Finset A → Prop) (nr : ∀ L, bank L → M.Narrow S w b L) :
    (M.tests S w).Moves bank := by
  classical
  refine moves_of_regions (ends := twins g) (χ := χ)
    (fun L => big g (M.locked S w L)) (M.board.Agree S w) M.aff
    (fun L x => Iff.rfl) ?_ ?_ ?_
  · intro L hl K hk
    have both : (M.locked S w L ∪ M.locked S w K).card ≤ k := by
      have l := M.card_lock S w (nr L hl)
      have r := M.card_lock S w (nr K hk)
      have inter := card_le_card (subset_inter (M.lock_sub S w L) (M.lock_sub S w K))
      have c := card_union_add_card_inter (M.locked S w L) (M.locked S w K)
      omega
    obtain ⟨t, h, _⟩ := room _ both (Classical.arbitrary V)
    exact ⟨t, big_mono h subset_union_left, big_mono h subset_union_right⟩
  · intro L hl a _ na
    have c := M.card_lock S w (nr L hl)
    obtain ⟨t, h, _⟩ := room (insert (M.loc a) (M.locked S w L))
      ((card_insert_le ..).trans (by omega)) (Classical.arbitrary V)
    refine ⟨t, big_mono h (subset_insert ..), ?_⟩
    intro x hx ag
    exact lt_of_not_ge fun pos =>
      na ⟨x, ⟨t, big_mono h (insert_subset_insert _ (M.lock_sub S w L)), hx⟩, ag, pos⟩
  · intro L _ bad
    have nw : ¬ M.board.won S w L := fun z => bad (M.win_good S w room (by omega) z)
    refine ⟨mask g (M.locked S w L), even_mask _ _, fun _ hr _ ht => big_path hr ht, ?_, ?_⟩
    · intro x y off eq i hi
      exact (eq i hi).trans (read_fixed off (M.lock_sub S w L hi))
    intro a ma ha x y off neg
    have mem : M.loc a ∈ M.locked S w L := by
      rw [locked, ite_eq_right nw]
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨ma, ha⟩))
    exact lt_of_not_ge fun h => neg.not_ge (M.locality a y x (read_fixed off mem).symm h)

/-- Small input line which holds unless a designated vertex is defective. -/
@[expose] public def Initial (L : Finset A) : Prop :=
  L.card ≤ 2 ∧ ∃ v, ∀ x t, Defect (twins g) χ x t → t ≠ v → ∃ a ∈ L, 0 ≤ M.score a x

theorem initial_good {L : Finset A} (room : Room g k) (sz : S.card + 2 ≤ k)
    (init : M.Initial L) : (M.tests S w).Good L := by
  classical
  rintro x ⟨r, hr, hx, ag⟩
  obtain ⟨c, v, good⟩ := init
  have size := card_union_le S (L.image M.loc)
  have size' : (S ∪ L.image M.loc).card ≤ k := by have := card_image_le (s := L) (f := M.loc); omega
  obtain ⟨t, ht, ne⟩ := room _ size' v
  have sub : M.locked S w L ⊆ S ∪ L.image M.loc := by
    unfold locked
    split
    · exact subset_union_left
    · exact union_subset_union Subset.rfl (image_mono M.loc (filter_subset _ _))
  obtain ⟨y, hy, eq⟩ := M.transport hr (big_mono ht sub) hx
  obtain ⟨a, ma, pos⟩ := good y t hy ne
  have use : M.board.usable S w a := by
    have inc : insert (M.loc a) S ⊆ S ∪ L.image M.loc :=
      insert_subset (mem_union_right _ (mem_image_of_mem _ ma)) subset_union_left
    exact ⟨y, ⟨t, big_mono ht inc, hy⟩,
      fun i hi => (ag i hi).trans (eq i (M.lock_sub S w L hi)), pos⟩
  by_cases win : M.board.won S w L
  · exact M.win_good S w room (by omega) win x ⟨r, hr, hx, ag⟩
  have mem : M.loc a ∈ M.locked S w L := by
    rw [locked, ite_eq_right win]
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨ma, use⟩))
  exact ⟨a, ma, use, M.locality a y x (eq _ mem).symm pos⟩

end Model
end Cslib.Logic.PL.ResLP.Tseitin

namespace Cslib.Logic.PL.ResLP.Tseitin
variable {V E A : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → Sym2 V} {χ : V → Bool}

/-- A balanced cut lower bound supplies room to move single defects. -/
public theorem room_of_cut {k d : ℕ} (nv : 2 ≤ Fintype.card V)
    (deg : ∀ v, (univ.filter fun e => v ∈ g e).card ≤ d)
    (cut : ((k * (2 * d) : ℕ) : ℕ∞) < minBalancedCut g) : Model.Room g k := by
  intro T ht v
  have : Nonempty V := ⟨v⟩
  obtain ⟨r, hr⟩ := enough (S := T) deg
    ((ENat.natCast_le_natCast.mpr (Nat.mul_le_mul_right _ ht)).trans_lt cut)
  have size : 1 < (compOf g (pins g T) r).card := by unfold big at hr; omega
  obtain ⟨a, ma, b, mb, ne⟩ := one_lt_card.mp size
  have move (t) (h : t ∈ compOf g (pins g T) r) : big g T t := by
    unfold big
    rw [compOf_eq_of_mem h]
    exact hr
  by_cases hv : a = v
  · exact ⟨b, move b mb, hv ▸ ne.symm⟩
  exact ⟨a, move a ma, hv⟩

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem twin_conn (hg : (toSimpleGraph g).Connected) : (toSimpleGraph (twins g)).Connected := by
  refine hg.mono ?_
  intro v w h
  obtain ⟨ne, e, eq⟩ := toSimpleGraph_adj.mp h
  exact toSimpleGraph_adj.mpr ⟨ne, (e, false), eq⟩

/-- Short DAGs cannot refute a doubled Tseitin system with only local truth tests. -/
public theorem Model.local_lower [DecidableEq A] (M : Model g χ A)
    {k d b K t n : ℕ} (room : Model.Room g k) (hg : (toSimpleGraph g).Connected)
    (odd : parityOn univ χ = true)
    (deg : ∀ v, (univ.filter fun e => v ∈ g e).card ≤ d)
    (budget : Fintype.card E * 2 ^ (4 * d) ≤ K * b)
    (bound : K * t + 2 * b + 2 ≤ k)
    {D : ℕ → Finset A} {input : Finset A → Prop} (start : ∀ L, input L → M.Initial L)
    (valid : ∀ (T : Tests A (Bits E)), T.score = M.score → T.Valid input D n)
    (bot : ∃ i < n, D i = ∅) : 2 ^ t ≤ n := by
  by_contra! h
  let bank := (range n).image D
  have size : bank.card < 2 ^ t := by
    exact (card_image_le.trans (card_range _).le).trans_lt h
  have : Nonempty V := hg.nonempty
  let v := Classical.arbitrary V
  obtain ⟨r, hr, ne⟩ := room ∅ (by simp) v
  obtain ⟨e, _⟩ := (connected_toSimpleGraph_iff g).mp hg |>.2 {v}
    (singleton_nonempty _) (fun h => ne (mem_singleton.mp (h.symm ▸ mem_univ r)))
  have live : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e⟩
  have pos : 0 < K * b := lt_of_lt_of_le (by positivity) budget
  have hb : 0 < b := Nat.pos_of_mul_pos_left pos
  have hK : 0 < K := Nat.pos_of_mul_pos_right pos
  obtain ⟨x, hx⟩ := Tseitin.exists_forall_parityOn_incidence_eq (twin_conn hg) χ r
  have vx : M.board.valid ∅ x := ⟨r, hr, fun v => by simpa [odd] using hx v⟩
  obtain ⟨S, w, hw, sz, nr⟩ := Board.finish vx hb hK (card_read deg) budget bank size
  let T := M.tests S w
  have init : ∀ L, input L → T.Good L :=
    fun L hl => M.initial_good S w room (by omega) (start L hl)
  have empty : ∃ x, T.test ∅ x := by
    obtain ⟨u, hu, q⟩ := hw
    have e : M.locked S w ∅ = S := by simp [Model.locked, Board.won, Board.labels]
    exact ⟨w, u, e.symm ▸ hu, q, fun _ _ => rfl⟩
  have ok : ∀ L, (∃ j < n, D j = L) → M.Narrow S w b L := by
    rintro L ⟨i, hi, rfl⟩
    exact nr _ (mem_image_of_mem _ (mem_range.mpr hi))
  obtain ⟨i, hi, e⟩ := bot
  exact T.no_empty init empty (M.mobile S w room (by omega) _ ok) (valid T rfl) i hi e

end Cslib.Logic.PL.ResLP.Tseitin
