/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.QuickRemoval
public import CslibFrontier.Computability.WordRAM.Signed.WithTop
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# The values in the tables of the entry-removal program

This is the part of the correctness proof without a machine: a round adds one correct row to each
table (`Rounds.next`), and all values stay in `O(n M)` for `n` time-points and numbers of the
network up to `M` (`bd_nonnegDist`).
-/

@[expose] public section
namespace Cslib.Algorithms.WordRAM.EntryRemoval
open Cslib.Algorithms.ShortestPaths Cslib.Algorithms.TemporalNetworks
open Cslib.WordRAM.Signed (encodeDist)

variable {n m : ℕ}

/-! ### Bounded values -/

/-- `v` is `⊤` or an integer between `-b` and `b`. -/
def Bd (b : ℕ) (v : WithTop ℤ) : Prop := ∀ z : ℤ, v = z → -b ≤ z ∧ z ≤ b

theorem bd_coe {b : ℕ} {z : ℤ} : Bd b z ↔ -b ≤ z ∧ z ≤ b :=
  ⟨fun h => h z rfl, fun h y hy => by rwa [← WithTop.coe_injective hy]⟩

theorem bd_top {b : ℕ} : Bd b ⊤ := fun _ h => absurd h.symm (WithTop.coe_ne_top)

theorem bd_zero {b : ℕ} : Bd b 0 := by rw [← WithTop.coe_zero, bd_coe]; omega

theorem Bd.mono {b c : ℕ} {v : WithTop ℤ} (h : Bd b v) (hbc : b ≤ c) : Bd c v := fun z hz => by
  have := h z hz; omega

theorem Bd.inf {b : ℕ} {u v : WithTop ℤ} (hu : Bd b u) (hv : Bd b v) : Bd b (u ⊓ v) := by
  rcases le_total u v with h | h
  · rwa [inf_eq_left.mpr h]
  · rwa [inf_eq_right.mpr h]

theorem Bd.sup {b : ℕ} {u v : WithTop ℤ} (hu : Bd b u) (hv : Bd b v) : Bd b (u ⊔ v) := by
  rcases le_total u v with h | h
  · rwa [sup_eq_right.mpr h]
  · rwa [sup_eq_left.mpr h]

theorem Bd.add {b c : ℕ} {u v : WithTop ℤ} (hu : Bd b u) (hv : Bd c v) : Bd (b + c) (u + v) := by
  cases u with
  | top => simpa using bd_top
  | coe x => cases v with
    | top => simpa using bd_top
    | coe y =>
      rw [bd_coe] at hu hv
      rw [← WithTop.coe_add, bd_coe]; push_cast; omega

theorem Bd.encode_le {b : ℕ} {v : WithTop ℤ} (h : Bd b v) : encodeDist v ≤ 2 * b + 1 := by
  cases v with
  | top => simp
  | coe z =>
    rw [bd_coe] at h
    exact Cslib.WordRAM.Signed.encode_le_two_mul_add_one (by omega)

theorem bd_finset_inf {ι : Type*} {b : ℕ} (s : Finset ι) {f : ι → WithTop ℤ}
    (h : ∀ i ∈ s, Bd b (f i)) : Bd b (s.inf f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bd_top
  | insert a s _ ih =>
    rw [Finset.inf_insert]
    exact (h a (Finset.mem_insert_self a s)).inf (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ### Minima over the first indices -/

/-- The least value for the first `k` indices. -/
def pre (f : Fin n → WithTop ℤ) (k : ℕ) : WithTop ℤ := {z : Fin n | z.val < k}.toFinset.inf f

@[simp] theorem pre_zero (f : Fin n → WithTop ℤ) : pre f 0 = ⊤ := by simp [pre]
theorem pre_succ (f : Fin n → WithTop ℤ) {k : ℕ} (hk : k < n) :
    pre f (k + 1) = pre f k ⊓ f ⟨k, hk⟩ := by
  have : {z : Fin n | z.val < k + 1}.toFinset =
      insert ⟨k, hk⟩ {z : Fin n | z.val < k}.toFinset := by
    ext z; simp [Fin.ext_iff]; omega
  rw [pre, this, Finset.inf_insert, inf_comm, pre]

theorem pre_all (f : Fin n → WithTop ℤ) : pre f n = Finset.univ.inf f := by
  rw [pre]; congr 1; ext z; simp

theorem Bd.pre {b : ℕ} {f : Fin n → WithTop ℤ} (h : ∀ i, Bd b (f i)) (k : ℕ) :
    Bd b (EntryRemoval.pre f k) := bd_finset_inf _ fun i _ => h i

/-- The number of finite entries of a row in `S`. -/
def countOn (S : Finset (Fin n)) (f : Fin n → WithTop ℤ) : ℕ := (S.filter (f · ≠ ⊤)).card

/-- The number of finite entries of a row. -/
abbrev count (f : Fin n → WithTop ℤ) : ℕ := countOn Finset.univ f

theorem countOn_insert {S : Finset (Fin n)} {x : Fin n} (hx : x ∉ S) (f : Fin n → WithTop ℤ) :
    countOn (insert x S) f = countOn S f + if f x = ⊤ then 0 else 1 := by
  unfold countOn
  rw [Finset.filter_insert]
  by_cases h : f x = ⊤
  · simp [h]
  · rw [ite_eq_left h, ite_eq_right h, Finset.card_insert_of_notMem (by simp [hx])]

theorem countOn_le (S : Finset (Fin n)) (f : Fin n → WithTop ℤ) : countOn S f ≤ n :=
  (Finset.card_le_univ _).trans (Fintype.card_fin n).le

theorem sum_count_le {p : ℕ} (E : Fin p → Fin n → WithTop ℤ) : ∑ i, count (E i) ≤ p * n :=
  (Finset.sum_le_card_nsmul _ _ n fun _ _ => countOn_le _ _).trans_eq (by simp)

/-- The cost of a loop over a row that does more for finite entries. -/
theorem sum_count (f : Fin n → WithTop ℤ) (c d : ℕ) :
    ∑ z, (c + if f z = ⊤ then 0 else d) = c * n + d * count f := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_comm n]
  congr 1
  simp only [← ite_not (f _ = ⊤)]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm, count, countOn]

/-! ### Distances along nonnegative entries -/

/-- One more nonnegative entry at the end of a path. -/
theorem nonnegDist_le_add_nonnegPart (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (x y z : Fin n) :
    N.nonnegDist (List.finRange n) x y ≤
      N.nonnegDist (List.finRange n) x z + N.nonnegPart z y :=
  (ExtendedSTNU.nonnegDist_triangle (List.mem_finRange z)).trans
    (add_le_add le_rfl ExtendedSTNU.nonnegDist_le_nonnegPart)

/-- Finite distances are at most `n` times the greatest finite entry. -/
theorem bd_nonnegDist {N : ExtendedSTNU (Fin n) (Fin m) ℤ} {M : ℕ}
    (hM : ∀ x y, Bd M (N.nonnegPart x y)) (x y : Fin n) :
    Bd (n * M) (N.nonnegDist (List.finRange n) x y) := by
  classical
  let D := N.nonnegDist (List.finRange n)
  let S : ℕ → Finset (Fin n) := fun t => {y | D x y ≤ ((t * M : ℕ) : ℤ)}
  have mem {t y} : y ∈ S t ↔ D x y ≤ ((t * M : ℕ) : ℤ) := by simp [S]
  have hx (t) : x ∈ S t := mem.mpr (by
    simp only [D, ExtendedSTNU.nonnegDist, ite_true]; exact_mod_cast Nat.zero_le _)
  have mono {s t} (hst : s ≤ t) : S s ⊆ S t := fun y hy =>
    mem.mpr ((mem.mp hy).trans (by exact_mod_cast Nat.mul_le_mul_right M hst))
  obtain ⟨t, htn, ht⟩ : ∃ t < n, S (t + 1) ⊆ S t := by
    by_contra hcon
    push Not at hcon
    have : ∀ t, t ≤ n → t + 1 ≤ (S t).card := by
      intro t
      induction t with
      | zero => exact fun _ => Finset.card_pos.mpr ⟨x, hx 0⟩
      | succ t ih =>
        intro ht
        have h₁ := ih (by omega)
        have h₂ := Finset.card_lt_card ⟨mono (Nat.le_add_right t 1), hcon t (by omega)⟩
        omega
    have h₁ := this n le_rfl
    have h₂ := (S n).card_le_univ
    rw [Fintype.card_fin] at h₂; omega
  intro z hz
  obtain ⟨b, -, hw⟩ := ExtendedSTNU.exists_walk_of_nonnegDist hz.le
  have key {u v b} (hw : VeeWalk.Walk (fun i j => N.nonnegPart j i) (0 ≤ ·) u v b) :
      v = x → u ∈ S t := by
    induction hw with
    | nil => exact fun h => h ▸ hx t
    | @cons u a _ c _ hc _ _ ih =>
      intro h
      refine ht (mem.mpr ((nonnegDist_le_add_nonnegPart N x u a).trans
        ((add_le_add (mem.mp (ih h)) (hc.trans_le
          (WithTop.coe_le_coe.mpr (hM a u c hc).2))).trans_eq ?_)))
      rw [← WithTop.coe_add]
      exact congrArg _ (by push_cast; ring)
  have h₁ := mem.mp (key hw rfl)
  have h₀ : (0 : WithTop ℤ) ≤ z := hz ▸ ExtendedSTNU.nonnegDist_nonneg
  simp only [D, hz, WithTop.coe_le_coe] at h₁
  have : t * M ≤ n * M := Nat.mul_le_mul_right M htn.le
  have h₀ : 0 ≤ z := by exact_mod_cast h₀
  constructor <;> omega

/-! ### Rows of the current network -/

section Rows
variable (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (ω : Fin m → ℤ) (x z : Fin n)

/-- What link `k` adds to the entry from `x` to `z`. -/
def linkEntry (k : Fin m) : WithTop ℤ :=
  (if N.act k = x ∧ N.tgt k = z then (ω k : WithTop ℤ) else ⊤) ⊓
    if N.act k = z then
      (if N.tgt k = x then ((-ω k : ℤ) : WithTop ℤ) else ⊤) ⊓
        (N.wait x k ⊔ ((-ω k : ℤ) : WithTop ℤ))
    else ⊤

theorem projection_eq : N.projection ω x z = N.req x z ⊓ pre (linkEntry N ω x z) m := by
  rw [pre_all]; rfl

/-- All numbers of the network are between `-M` and `M`. -/
structure NetBd (M : ℕ) : Prop where
  req x z : Bd M (N.req x z)
  wait x k : Bd M (N.wait x k)
  lower k : Bd M (N.lower k)
  upper k : Bd M (N.upper k)

variable {N ω x z} {M : ℕ}

theorem bd_neg {z : ℤ} (h : Bd M z) : Bd M ((-z : ℤ) : WithTop ℤ) := by
  rw [bd_coe] at *; omega

private theorem bd_linkEntry (hw : ∀ x k, Bd M (N.wait x k)) (hω : ∀ k, Bd M (ω k)) (k : Fin m) :
    Bd M (linkEntry N ω x z k) := by
  unfold linkEntry
  refine Bd.inf ?_ ?_
  · split_ifs; exacts [hω k, bd_top]
  · split_ifs
    exacts [(bd_neg (hω k)).inf ((hw x k).sup (bd_neg (hω k))),
      bd_top.inf ((hw x k).sup (bd_neg (hω k))), bd_top]

private theorem bd_projection (hN : NetBd N M) (hω : ∀ k, Bd M (ω k)) :
    Bd M (N.projection ω x z) := by
  rw [projection_eq]; exact (hN.req x z).inf (Bd.pre (bd_linkEntry hN.wait hω) m)

theorem bd_negPart (hN : NetBd N M) : Bd M (N.negPart x z) := by
  unfold ExtendedSTNU.negPart; split_ifs; exacts [bd_projection hN hN.lower, bd_top]

theorem bd_nonnegPart (hN : NetBd N M) : Bd M (N.nonnegPart x z) := by
  unfold ExtendedSTNU.nonnegPart; split_ifs; exacts [bd_projection hN hN.upper, bd_top]

theorem NetBd.without (hN : NetBd N M) (e : Entry (Fin n) (Fin m)) : NetBd (N.without e) M where
  req x z := by simp only [ExtendedSTNU.without]; split_ifs; exacts [bd_top, hN.req x z]
  wait x k := by simp only [ExtendedSTNU.without]; split_ifs; exacts [bd_top, hN.wait x k]
  lower := hN.lower
  upper := hN.upper
end Rows

/-! ### Rounds -/

section Rounds
variable (N : ExtendedSTNU (Fin n) (Fin m) ℤ)

/-- The row of distances for `x`, from rows that are already there. -/
def nextT (T : Fin n → Fin n → WithTop ℤ) (x y : Fin n) : WithTop ℤ :=
  N.nonnegDist (List.finRange n) x y ⊓ (Finset.univ.inf fun z => N.negPart x z + T z y) ⊓
    Finset.univ.inf fun k =>
      N.nonnegDist (List.finRange n) (N.tgt k) y ⊔ (N.wait x k + T (N.act k) y)

/-- The row of waits for `x`, from rows that are already there. -/
def nextQ (Q : Fin n → Fin m → WithTop ℤ) (x : Fin n) (k : Fin m) : WithTop ℤ :=
  (N.wait x k ⊓ if N.tgt k = x then ((-N.upper k : ℤ) : WithTop ℤ) else ⊤) ⊓
    Finset.univ.inf fun z => N.negPart x z + Q z k

/-- The tables `T` and `Q` have the right rows for the finished time-points `S`, and all their
values are at most `b`. -/
structure Rounds (S : Finset (Fin n)) (T : Fin n → Fin n → WithTop ℤ)
    (Q : Fin n → Fin m → WithTop ℤ) (b : ℕ) : Prop where
  dist x (_ : x ∈ S) y : T x y = N.worstDist (List.finRange n) x y
  wait x (_ : x ∈ S) k : Q x k = N.waitDist (List.finRange n) x k
  bdT x y : Bd b (T x y)
  bdQ x k : Bd b (Q x k)

variable {N} {M b : ℕ} {S : Finset (Fin n)} {T : Fin n → Fin n → WithTop ℤ}
  {Q : Fin n → Fin m → WithTop ℤ}

theorem negPart_act_ne_top (hN : N.WellFormed) {x : Fin n} {k : Fin m} (h : N.wait x k ≠ ⊤) :
    N.negPart x (N.act k) ≠ ⊤ := by
  have hlt : N.projection N.lower x (N.act k) < 0 := by
    refine (ExtendedSTNU.projection_wait x k).trans_lt (max_lt (hN.wait_neg x k h) ?_)
    exact_mod_cast neg_neg_of_pos (hN.lower_pos k)
  rw [ExtendedSTNU.negPart, ite_eq_left hlt]
  exact (hlt.trans_le le_top).ne

theorem Rounds.next (hR : Rounds N S T Q b) (hD : N.IsDispatchable) (hN : N.WellFormed)
    (hM : NetBd N M) (hb : n * M ≤ b) {x : Fin n} (hx : ∀ z, z ∉ S → N.negPart x z = ⊤) :
    Rounds N (insert x S) (Function.update T x (nextT N T x)) (Function.update Q x (nextQ N Q x))
      (M + b) := by
  have hz : ∀ z, N.negPart x z ≠ ⊤ → z ∈ S := fun z h => by_contra fun hz => h (hx z hz)
  have hdT : nextT N T x = N.worstDist (List.finRange n) x := funext fun y => by
    rw [hD.worstDist_eq hN List.mem_finRange, nextT]
    congr 1
    · congr 1; refine Finset.inf_congr rfl fun z _ => ?_
      by_cases h : N.negPart x z = ⊤
      · rw [h, top_add, top_add]
      · rw [hR.dist z (hz z h)]
    · refine Finset.inf_congr rfl fun k _ => ?_
      by_cases h : N.wait x k = ⊤
      · rw [h, top_add, top_add]
      · rw [hR.dist _ (hz _ (negPart_act_ne_top hN h))]
  have hdQ : nextQ N Q x = N.waitDist (List.finRange n) x := funext fun k => by
    rw [hD.waitDist_eq hN List.mem_finRange, nextQ]
    congr 1; refine Finset.inf_congr rfl fun z _ => ?_
    by_cases h : N.negPart x z = ⊤
    · rw [h, top_add, top_add]
    · rw [hR.wait z (hz z h)]
  have hnn : ∀ x y, Bd (n * M) (N.nonnegDist (List.finRange n) x y) :=
    bd_nonnegDist fun _ _ => bd_nonnegPart hM
  constructor
  · intro y hy
    by_cases h : y = x
    · subst h; rw [Function.update_self, hdT]; exact fun _ => rfl
    · rw [Function.update_of_ne h]
      exact hR.dist y ((Finset.mem_insert.mp hy).resolve_left h)
  · intro y hy
    by_cases h : y = x
    · subst h; rw [Function.update_self, hdQ]; exact fun _ => rfl
    · rw [Function.update_of_ne h]
      exact hR.wait y ((Finset.mem_insert.mp hy).resolve_left h)
  · intro y v
    by_cases h : y = x
    · subst h; rw [Function.update_self]
      exact (((hnn _ _).mono (by omega)).inf (bd_finset_inf _ fun z _ =>
        (bd_negPart hM).add (hR.bdT z v))).inf (bd_finset_inf _ fun k _ =>
          ((hnn _ _).mono (by omega)).sup ((hM.wait _ k).add (hR.bdT _ v)))
    · rw [Function.update_of_ne h]; exact (hR.bdT y v).mono (by omega)
  · intro y k
    by_cases h : y = x
    · subst h; rw [Function.update_self]
      refine (((hM.wait _ k).inf ?_).mono (by omega)).inf (bd_finset_inf _ fun z _ =>
        (bd_negPart hM).add (hR.bdQ z k))
      split_ifs; exacts [bd_neg (hM.upper k), bd_top]
    · rw [Function.update_of_ne h]; exact (hR.bdQ y k).mono (by omega)
end Rounds

/-! ### Tests -/

section Tests
variable (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (T : Fin n → Fin n → WithTop ℤ)
  (Q : Fin n → Fin m → WithTop ℤ)

/-- The value that the test of the wait of `x` for `k` compares. -/
def waitTest (x : Fin n) (k : Fin m) (c : WithTop ℤ) : WithTop ℤ :=
  Finset.univ.inf fun z => (N.without (.inr (x, k))).negPart x z + (T z (N.act k) ⊓ (Q z k ⊔ c))

/-- Minus the duration of `k` that is closest to its wait at `x`. -/
def negTime (x : Fin n) (k : Fin m) : WithTop ℤ :=
  ((-N.lower k : ℤ) : WithTop ℤ) ⊓ (((-N.upper k : ℤ) : WithTop ℤ) ⊔ N.wait x k)

theorem quickRemove_inr (r : Fin n → Fin n) (o : Fin n → ℤ) (x : Fin n) (k : Fin m) :
    N.quickRemove r o T Q (.inr (x, k)) = true ↔ N.wait x k = ⊤ ∨ N.tgt k = x ∨
      waitTest N T Q x k (negTime N x k) ≤ N.wait x k ⊔ negTime N x k := by
  unfold ExtendedSTNU.quickRemove waitTest negTime
  cases h : N.wait x k with
  | top => simp [h]
  | coe q =>
    have : ((-N.lower k : ℤ) : WithTop ℤ) ⊓ (((-N.upper k : ℤ) : WithTop ℤ) ⊔ (q : WithTop ℤ)) =
        ((-max (N.lower k) (min (N.upper k) (-q)) : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_max, ← WithTop.coe_min, WithTop.coe_inj]; omega
    simp only [h, this, WithTop.coe_ne_top, false_or, WithTop.coe_max]
    exact decide_eq_true_iff
end Tests
end Cslib.Algorithms.WordRAM.EntryRemoval
