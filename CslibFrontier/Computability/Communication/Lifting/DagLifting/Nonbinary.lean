/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.Gadget
public import CslibFrontier.Computability.Communication.Lifting.DagLifting.Defs
public import CslibFrontier.Computability.Communication.Lifting.SubcubeWidth
import CslibFrontier.Computability.Communication.Lifting.DagLifting.AlphabetPeeling
import CslibFrontier.Computability.Communication.Lifting.TriangleSplit
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Nonbinary index lifting for triangle DAGs

This gives an explicit finite version of the size bound (5) of
[DeRezendeVinyals2025, Theorem 11] for positive width, alphabet size and
table length. Equation (5) bounds the size of a triangle-DAG protocol for
the lifted problem below by (m / (A |Σ| w log(mn)))^w for an absolute
constant A. Our bound uses the bit length ⌊log₂(mn)⌋ + 1 of mn in place of
log(mn). For mn ≥ 2 the bit length is at most 2 log₂(mn), and 2 ≤ 2^w, so
`nonbinary_lifting` implies (5) with A = 288 and base-2 logarithms. For
mn = 1 the source denominator vanishes, while the bit length is 1. The
separate communication versus query complexity statement after (5) is
not formalized here.

We unfold subcube DAGs
as `Narrow` proofs and work by contraposition. At each node we discard a
small exceptional set on each side so that no rectangle with a hard
partial assignment fits inside any triangle processed so far.

The proof shares the triangle splitting lemma, the dense piece witness
and the upper-tail peeling with the binary proof. Restoration
uses a maximal address in a dense piece of the bad set, then realizes
an address-dependent assignment against a surviving table.
-/

namespace Cslib.Communication.Lifting

namespace Nonbinary
open Finset
noncomputable section

variable {n m c w r D s : ℕ} {O : Type} {S : (Fin n → Fin c) → O → Prop}

private abbrev Addr (n m : ℕ) := Fin n → Fin m

private structure Box (S : (Fin n → Fin c) → O → Prop) (w : ℕ) (rate : ℝ) (D : ℕ)
    (X : Finset (Addr n m)) (Y : Finset (ColorTable n m c)) where
  I : Finset (Fin n)
  α : Addr n m
  p : Fin n → Fin c
  size : #I ≤ w
  hard : ¬ Narrow S w I p
  P : Finset (Addr n m)
  Q : Finset (ColorTable n m c)
  sub : P ⊆ X
  inside : Q ⊆ Y
  ne : P.Nonempty
  fixed : ∀ x ∈ P, ∀ i ∈ I, x i = α i
  dense : IsDense rate Iᶜ P
  large : Fintype.card (ColorTable n m c) ≤ 2 ^ D * #Q
  agree : ∀ y ∈ Q, ∀ i ∈ I, y (i, α i) = p i

variable {X X' : Finset (Addr n m)} {Y Y' : Finset (ColorTable n m c)}
    {R : ℝ} {a : Addr n m → ℤ} {b : ColorTable n m c → ℤ}

private def Excludes (S : (Fin n → Fin c) → O → Prop) (w : ℕ) (R : ℝ) (D : ℕ)
    (X : Finset (Addr n m)) (Y : Finset (ColorTable n m c))
    (a : Addr n m → ℤ) (b : ColorTable n m c → ℤ) :=
  ∀ B : Box S w R D X Y, (∀ x ∈ B.P, ∀ y ∈ B.Q, a x < b y) → False

private theorem Excludes.shrink (h : Excludes S w R D X Y a b)
    (left : X' ⊆ X) (right : Y' ⊆ Y) : Excludes S w R D X' Y' a b :=
  fun B => h { B with sub := B.sub.trans left, inside := B.inside.trans right }

private theorem Box.realize (B : Box S w R D X Y) (hc : 0 < c)
    (room : 6 * ((Nat.log 2 (2 ^ D * n) + 1 : ℕ) : ℝ) * c ≤ R)
    (target : Addr n m → Fin n → Fin c) (ok : ∀ x ∈ B.P, ∀ i ∈ B.I, target x i = B.p i) :
    ∃ x ∈ B.P, ∃ y ∈ B.Q, ∀ i, y (i, x i) = target x i := by
  have fix : ∀ x ∈ B.P, ∀ z ∈ B.P, ∀ i ∉ B.Iᶜ, x i = z i := by
    intro x hx z hz i hi
    have mem : i ∈ B.I := by simpa using hi
    exact (B.fixed x hx _ mem).trans (B.fixed z hz _ mem).symm
  obtain ⟨x, hx, y, hy, hit⟩ :=
    alphabet_full_range hc B.ne fix B.dense B.Q B.large room target
  refine ⟨x, hx, y, hy, fun i => ?_⟩
  by_cases h : i ∈ B.I
  · rw [B.fixed x hx _ h, B.agree y hy _ h, ok x hx _ h]
  exact hit i (mem_compl.mpr h)

private theorem Excludes.split (pos : 0 < R)
    {a₁ a₂ : Addr n m → ℤ} {b₁ b₂ : ColorTable n m c → ℤ}
    (left : Excludes S w (R / 2) (D + 1) X Y a₁ b₁)
    (right : Excludes S w (R / 2) (D + 1) X Y a₂ b₂)
    (cover : ∀ x y, a x < b y → a₁ x < b₁ y ∨ a₂ x < b₂ y) :
    Excludes S w R D X Y a b := by
  intro B full
  obtain ⟨side, P, Q, hp, hq, px, qy, hit⟩ :=
    exists_subrectangle_of_triangle_union a₁ a₂ b₁ b₂
      (fun x hx y hy => cover _ _ (full x hx y hy))
  have ne : P.Nonempty := card_pos.mp (by
    have := B.ne.card_pos
    omega)
  let C : Box S w (R / 2) (D + 1) X Y :=
    { B with
      P := P
      Q := Q
      sub := hp.trans B.sub
      inside := hq.trans B.inside
      ne := ne
      fixed := fun x hx => B.fixed x (hp hx)
      dense := B.dense.of_subset pos.le (by norm_num) hp (by exact_mod_cast px)
      large := B.large.trans (by
        rw [pow_succ, mul_assoc]
        exact Nat.mul_le_mul_left _ qy)
      agree := fun y hy => B.agree y (hq hy) }
  cases side
  · exact right C (by simpa using hit)
  · exact left C (by simpa using hit)

private theorem prune (hc : 0 < c) (hr : 0 < r)
    (small : 2 * s * r ^ (w + 1) < m ^ (w + 1))
    (budget : 2 * s * Fintype.card (Pins n m c w) ≤ 2 ^ D)
    (room : 6 * ((Nat.log 2 (2 ^ (D + 1) * n) + 1 : ℕ) : ℝ) * c ≤ (r : ℝ) / 2)
    (h : Excludes S w r D X Y a b) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, 2 * s * (#X - #X') ≤ m ^ n ∧
      2 * s * (#Y - #Y') ≤ Fintype.card (ColorTable n m c) ∧
      Excludes S w ((r : ℝ) / 2) (D + 1) X' Y' a b := by
  classical
  obtain ⟨Z, sub, cost, secure⟩ := peel_addresses hr small X a
  obtain ⟨W, sub', cost', suffix⟩ := peel_tables budget Y b
  refine ⟨Z, sub, W, sub', cost, cost', ?_⟩
  intro B full
  have pieces (x) (hx : x ∈ B.P) := secure x (B.sub hx)
  have : Nonempty (Piece n m) := ⟨⟨∅, B.α, ∅⟩⟩
  choose! p hp using pieces
  have ext (x) (_ : x ∈ B.P) := exists_hard_extension (J := (p x).I) B.size B.hard
  have : Nonempty (Fin n → Fin c) := ⟨B.p⟩
  choose! target ht using ext
  obtain ⟨x, hx, y, hy, hit⟩ := B.realize hc room target (fun x hx => (ht x hx).1)
  have wit := hp x hx
  obtain ⟨Q, inside, large, keep⟩ := suffix y (B.inside hy) (p x).I (p x).α (target x) wit.card_le
    (fun i hi => by
      rw [← wit.fixed x wit.mem i hi]
      exact hit i)
  refine h ⟨(p x).I, (p x).α, target x, wit.card_le, (ht x hx).2, (p x).P, Q, wit.subset, inside,
    ⟨x, wit.mem⟩, wit.fixed, wit.dense, large, fun z hz => (keep z hz).1⟩ ?_
  exact fun u hu z hz =>
    lt_of_le_of_lt (wit.max_weight _ hu) ((full x hx y hy).trans_le (keep z hz).2)

private theorem total_loss {v u N j : ℕ} (a : 2 * s * (N - u) ≤ j * N)
    (b : 2 * s * (u - v) ≤ N) : 2 * s * (N - v) ≤ (j + 1) * N := by
  rw [Nat.add_mul, one_mul]
  exact (Nat.mul_le_mul_left _ (by omega : N - v ≤ (N - u) + (u - v))).trans
    ((Nat.mul_add _ _ _).trans_le (Nat.add_le_add a b))

private theorem survivors (dag : TriangleDag (lift (m := m) S) s)
    (hc : 0 < c) (hr : 0 < r) (small : 2 * s * r ^ (w + 1) < m ^ (w + 1))
    (budget : 2 * s * Fintype.card (Pins n m c w) ≤ 2 ^ D)
    (room : 6 * ((Nat.log 2 (2 ^ (D + 1) * n) + 1 : ℕ) : ℝ) * c ≤ (r : ℝ) / 2)
    (j : ℕ) (hj : j ≤ s) :
    ∃ (X : Finset (Addr n m)) (Y : Finset (ColorTable n m c)),
      2 * s * (m ^ n - #X) ≤ j * m ^ n ∧
      2 * s * (Fintype.card (ColorTable n m c) - #Y) ≤ j * Fintype.card (ColorTable n m c) ∧
      ∀ v : Fin s, v.val < j → Excludes S w ((r : ℝ) / 2) (D + 1) X Y
        (dag.aliceWeight v) (fun y => dag.bobWeight v (Function.curry y)) := by
  induction j with
  | zero => exact ⟨univ, univ, by simp [Addr], by simp, fun v h => False.elim (by omega)⟩
  | succ j ih =>
    obtain ⟨X, Y, lx, ly, old⟩ := ih (by omega)
    let v : Fin s := ⟨j, hj⟩
    have ban : Excludes S w r D X Y (dag.aliceWeight v)
        (fun y => dag.bobWeight v (Function.curry y)) := by
      rcases dag.step v with ⟨o, sound⟩ | ⟨l, u, cover⟩
      · intro B full
        have room' : 6 * ((Nat.log 2 (2 ^ D * n) + 1 : ℕ) : ℝ) * c ≤ r := by
          refine le_trans ?_ (room.trans (half_le_self (by positivity)))
          gcongr
          omega
        apply B.hard
        refine .answer B.size o (fun z hz => ?_)
        obtain ⟨x, hx, y, hy, hit⟩ := B.realize hc room' (fun _ => z)
          (fun _ _ => hz)
        have h := sound x (Function.curry y) (full x hx y hy)
        change S (fun i => y (i, x i)) o at h
        rwa [funext hit] at h
      · exact Excludes.split (by positivity) (old _ l.isLt) (old _ u.isLt)
          (fun x y => cover x (Function.curry y))
    obtain ⟨Z, sub, W, sub', dx, dy, here⟩ := prune hc hr small budget room ban
    refine ⟨Z, W, total_loss lx dx, total_loss ly dy, fun u hu => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with lt | eq
    · exact (old _ lt).shrink sub sub'
    · rwa [show u = v from Fin.ext eq]

private theorem half_left {a N : ℕ} (hs : 0 < s) (h : 2 * s * (N - a) ≤ s * N) :
    N ≤ 2 * a := by
  rw [mul_comm 2, mul_assoc] at h
  have := Nat.le_of_mul_le_mul_left h hs
  omega

private theorem lower_bound (dag : TriangleDag (lift (m := m) S) s)
    (hc : 0 < c) (hr : 0 < r) (le : r ≤ m)
    (budget : 2 * s * Fintype.card (Pins n m c w) ≤ 2 ^ D)
    (room : 6 * ((Nat.log 2 (2 ^ (D + 1) * n) + 1 : ℕ) : ℝ) * c ≤ (r : ℝ) / 2)
    (p : Fin n → Fin c) (hard : ¬ Narrow S w ∅ p) :
    m ^ (w + 1) ≤ 2 * s * r ^ (w + 1) := by
  by_contra! h
  have hs : 0 < s := Nat.zero_lt_of_lt dag.root.isLt
  have hm := hr.trans_le le
  obtain ⟨X, Y, lx, ly, bad⟩ := survivors dag hc hr h budget room s le_rfl
  have hx := half_left hs lx
  have hy := half_left hs ly
  have ne : X.Nonempty := card_pos.mp (by
    have : 0 < m ^ n := by positivity
    omega)
  have dense : IsDense ((r : ℝ) / 2) (∅ : Finset (Fin n))ᶜ X := by
    refine (isDense_univ (by positivity : 0 ≤ (r : ℝ)) (by exact_mod_cast le) _).of_subset
      (by positivity) (by norm_num) (subset_univ _) ?_
    simpa [Addr] using (show (m : ℝ) ^ n ≤ 2 * #X from by exact_mod_cast hx)
  have big := hy.trans (Nat.mul_le_mul_right _ (by
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := D)
    omega : 2 ≤ 2 ^ (D + 1)))
  exact bad dag.root dag.root.isLt
    ⟨∅, ne.choose, p, by simp, hard, X, Y, Subset.rfl, Subset.rfl, ne, by simp,
      dense, big, by simp⟩ (fun x _ y _ => dag.rootUniv x (Function.curry y))

private theorem counting {l : ℕ} (hn : 0 < n) (hm : 0 < m) (hc : 0 < c)
    (hw : 0 < w) (sm : 2 * s ≤ m ^ w) (cm : c ≤ m) (top : m * n < 2 ^ l) :
    2 * s * Fintype.card (Pins n m c (w - 1)) ≤ 2 ^ (4 * w * l) := by
  let u := 2 ^ l
  have nm : n + 1 ≤ u := (Nat.le_mul_of_pos_left _ hm).trans_lt top
  have mu : m ≤ u := (Nat.le_mul_of_pos_right _ hn).trans top.le
  have v := card_conditioningAssignment_le (univ : Finset (Fin n)) (m * c) (w - 1) n
    (by simp) (Nat.mul_pos hn (Nat.mul_pos hm hc))
  have f : n * (m * c) ≤ u * u := by
    rw [← mul_assoc, mul_comm n]
    exact Nat.mul_le_mul top.le (cm.trans mu)
  calc
    _ ≤ u ^ w * ((u ^ w) * (u * u) ^ w) :=
      Nat.mul_le_mul (sm.trans (Nat.pow_le_pow_left mu _)) (v.trans (Nat.mul_le_mul
        (nm.trans (Nat.le_self_pow hw.ne' u))
        ((Nat.pow_le_pow_left f _).trans (Nat.pow_le_pow_right (by
          unfold u
          positivity) (Nat.sub_le _ _)))))
    _ = _ := by
      rw [mul_pow, ← pow_add, ← pow_add, ← pow_add, show w + (w + (w + w)) = 4 * w by omega]
      unfold u
      rw [← pow_mul, mul_comm l]

end
end Nonbinary

open Nonbinary in
/-- Nonbinary index lifting. If no subcube proof uses width below w,
the number of triangle-DAG nodes is at least half the w-th power of the
table length divided by 72 times the alphabet size, w and the binary bit
length of the total number of cells. This is the size bound (5) of
[DeRezendeVinyals2025, Theorem 11] with an explicit constant and all
nodes counted. The bit length ⌊log₂(mn)⌋ + 1 replaces the source's
log(mn); for mn ≥ 2 it is at most 2 log₂(mn), which gives (5) with
A = 288. -/
public theorem nonbinary_lifting {n m c s w : ℕ} {O : Type} {S : (Fin n → Fin c) → O → Prop}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 < c) (hw : 0 < w)
    (p : Fin n → Fin c) (hard : ¬ Narrow S (w - 1) ∅ p)
    (dag : TriangleDag (lift (m := m) S) s) :
    m ^ w ≤ 2 * s * (72 * c * w * (Nat.log 2 (m * n) + 1)) ^ w := by
  let l := Nat.log 2 (m * n) + 1
  let r := 72 * c * w * l
  let D := 4 * w * l
  have hl : 0 < l := Nat.succ_pos _
  have hr : 0 < r := by
    unfold r
    positivity
  have hs : 0 < s := Nat.zero_lt_of_lt dag.root.isLt
  have top : m * n < 2 ^ l := Nat.lt_pow_succ_log_self (by decide) _
  by_contra! h
  have le : r ≤ m := le_of_not_gt fun lt =>
    h.not_ge ((Nat.pow_le_pow_left lt.le _).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have cm : c ≤ m := (show c ≤ r from by
    unfold r
    exact ((Nat.le_mul_of_pos_left _ (by decide : 0 < 72)).trans
      (Nat.le_mul_of_pos_right _ hw)).trans (Nat.le_mul_of_pos_right _ hl)).trans le
  have sm : 2 * s ≤ m ^ w := (Nat.le_mul_of_pos_right _ (pow_pos hr w)).trans h.le
  refine h.not_ge ?_
  have upgrade := lower_bound dag hc hr le (counting hn hm hc hw sm cm top)
  rw [Nat.sub_add_cancel hw] at upgrade
  refine upgrade ?_ p hard
  have ln : n < 2 ^ l := (Nat.le_mul_of_pos_left _ hm).trans_lt top
  have lg : Nat.log 2 (2 ^ (D + 1) * n) + 1 ≤ 6 * w * l := by
    have bd : 2 ^ (D + 1) * n < 2 ^ (D + 1 + l) := by
      rw [pow_add 2 (D + 1) l]
      exact Nat.mul_lt_mul_of_pos_left ln (by positivity)
    have low := Nat.log_lt_of_lt_pow (by positivity) bd
    have v := Nat.le_mul_of_pos_left l hw
    have hd : D = 4 * (w * l) := Nat.mul_assoc _ _ _
    rw [Nat.mul_assoc 6]
    omega
  have arith : 6 * (Nat.log 2 (2 ^ (D + 1) * n) + 1) * c * 2 ≤ r := by
    apply (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right c (Nat.mul_le_mul_left 6 lg))).trans
    unfold r
    exact le_of_eq (by ring)
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact_mod_cast arith

end Cslib.Communication.Lifting
