/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.DagLifting.Lifting
import CslibFrontier.Computability.Communication.Lifting.TriangleSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifting for conditional triangle refutations

A public comparison can be justified by a separate triangle DAG whose
steps and answers need only work where that comparison is true. Earlier
comparisons can be used by any number of later certificates.

## Main definitions

* `Program` imposes coverage and leaf answers on a specified domain.
* `Justified` specifies the three possible justifications of a public node.

## Main results

* `no_small_network` uses different error budgets at public and private nodes.
* `exists_cutoffs` bins Alice's scores into `2M + 1` thresholds that fit every large rectangle
  inside a comparison.

## References

The descent and individual error estimates are from the formalization
of [GargGoosKamathSokolov2020]. The conditional extension is original.
-/

namespace Cslib.Communication.Lifting.Conditional

open Finset Cslib.Logic.PL
noncomputable section

/-- The two scores defining a comparison. -/
public structure Scores (X Y : Type) where
  /-- Score on the address input. -/
  alice : X → ℤ
  /-- Score on the table input. -/
  bob : Y → ℤ

variable {X Y O : Type}

/-- Region where a comparison is true. -/
@[expose] public def Scores.test (g : Scores X Y) (x : X) (y : Y) := g.alice x < g.bob y

/-- A triangle DAG restricted to a domain. Both internal coverage and
root coverage, as well as leaf correctness, are only required on the
domain. In particular it need not be a rectangle. -/
public structure Program (G : X → Y → Prop) (R : X → Y → O → Prop) (s : ℕ) where
  /-- Comparisons in topological order. -/
  score : Fin s → Scores X Y
  /-- Entry to the certificate. -/
  root : Fin s
  /-- Only points in the domain must enter the root. -/
  top : ∀ x y, G x y → (score root).test x y
  /-- Leaf answers and binary coverage under the hypothesis. -/
  step : ∀ i, (∃ o, ∀ x y, G x y → (score i).test x y → R x y o) ∨
    ∃ a b : Fin i.val, ∀ x y, G x y → (score i).test x y →
      (score (Fin.castLE i.isLt.le a)).test x y ∨
      (score (Fin.castLE i.isLt.le b)).test x y

variable {X' Y' : Type} {G : X → Y → Prop} {R₀ : X → Y → O → Prop} {s : ℕ}

/-- A total triangle DAG whose answers are valid conditionally specializes
to the restricted domain without adding vertices. -/
public def Program.ofTotal (D : TriangleDag (fun x y o => G x y → R₀ x y o) s) :
    Program G R₀ s where
  score i := ⟨D.aliceWeight i, D.bobWeight i⟩
  root := D.root
  top x y _ := D.rootUniv x y
  step i := by
    rcases D.step i with ⟨o, leaf⟩ | ⟨a, b, step⟩
    · exact .inl ⟨o, fun x y g h => leaf x y h g⟩
    · exact .inr ⟨a, b, fun x y _ => step x y⟩

/-- Precompose the two players independently and restrict the domain further. -/
public def Program.restrict (D : Program G R₀ s) {G' : X' → Y' → Prop}
    {R' : X' → Y' → O → Prop} (A : X' → X) (B : Y' → Y)
    (dom : ∀ x y, G' x y → G (A x) (B y))
    (ok : ∀ x y, G' x y → ∀ o, R₀ (A x) (B y) o → R' x y o) : Program G' R' s where
  score i := ⟨(D.score i).alice ∘ A, (D.score i).bob ∘ B⟩
  root := D.root
  top x y g := D.top _ _ (dom _ _ g)
  step i := by
    rcases D.step i with ⟨o, leaf⟩ | ⟨a, b, step⟩
    · exact .inl ⟨o, fun x y g h => ok _ _ g _ (leaf _ _ (dom _ _ g) h)⟩
    · exact .inr ⟨a, b, fun x y g => step _ _ (dom x y g)⟩

/-- Soundness at every point of the domain. -/
public theorem Program.answer (D : Program G R₀ s) (x : X) (y : Y) (h : G x y) :
    ∃ o, R₀ x y o := by
  suffices ∀ i, (D.score i).test x y → ∃ o, R₀ x y o from this _ (D.top _ _ h)
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hit
    rcases D.step i with ⟨o, leaf⟩ | ⟨a, b, step⟩
    · exact ⟨o, leaf x y h hit⟩
    · exact (step x y h hit).elim (ih _ a.isLt) (ih _ b.isLt)

/-- A private certificate may report an original answer or any earlier
public node. Outside the comparison being justified there is no obligation. -/
@[expose] public def Task (R : X → Y → O → Prop) (N : ℕ → Scores X Y)
    (j : ℕ) (x : X) (y : Y) (o : O ⊕ ℕ) :=
  Sum.elim (R x y) (fun i => i < j ∧ (N i).test x y) o

/-- A public comparison is either a direct answer, covered by two earlier
comparisons, or justified by a private DAG with at most `limit` vertices. -/
@[expose] public def Justified (R : X → Y → O → Prop) (N : ℕ → Scores X Y)
    (limit j : ℕ) :=
  (∃ o, ∀ x y, (N j).test x y → R x y o) ∨
  (∃ u < j, ∃ v < j, ∀ x y, (N j).test x y → (N u).test x y ∨ (N v).test x y) ∨
  ∃ s ≤ limit, Nonempty (Program (N j).test (Task R N j) s)

/-! ## A finite family of rectangles inside a comparison -/

/-- **Cutoffs for a comparison.** Binning Alice's scores by the share of Bob inputs below them
gives `2M + 1` thresholds. Every rectangle with a nonempty Alice side, at least a `1/M` share of
Bob's inputs and inside the comparison has a threshold above all its Alice scores that keeps at
least half of its Bob side strictly above it. -/
public theorem exists_cutoffs [Finite X] [Fintype Y] [Nonempty Y] (g : Scores X Y) (M : ℕ)
    (pos : 0 < M) :
    ∃ θ : Fin (2 * M + 1) → ℤ, ∀ (P : Finset X) (Q : Finset Y), P.Nonempty →
      Fintype.card Y ≤ M * #Q → (∀ x ∈ P, ∀ y ∈ Q, g.test x y) →
      ∃ i, (∀ x ∈ P, g.alice x ≤ θ i) ∧ #Q ≤ 2 * #{y ∈ Q | θ i < g.bob y} := by
  classical
  let _ := Fintype.ofFinite X
  let L := Fintype.card Y
  have lp : 0 < L := Fintype.card_pos
  let F (a : ℤ) := univ.filter (fun y => g.bob y ≤ a)
  let bin (a : ℤ) := #(F a) * (2 * M) / L
  have choose (i : Fin (2 * M + 1)) :
      ∃ z : ℤ, ∀ a ∈ (univ.image g.alice), bin a = i.val → a ≤ z ∧ bin z = i.val := by
    let A := (univ.image g.alice).filter (fun a => bin a = i.val)
    by_cases h : A.Nonempty
    · exact ⟨A.max' h, fun _ ha hb =>
        ⟨le_max' _ _ (mem_filter.mpr ⟨ha, hb⟩), (mem_filter.mp (A.max'_mem h)).2⟩⟩
    · exact ⟨0, fun a ha hb => (h ⟨a, mem_filter.mpr ⟨ha, hb⟩⟩).elim⟩
  choose θ good using choose
  refine ⟨θ, ?_⟩
  intro P Q hp hQ cover
  obtain ⟨x, hx, max⟩ := exists_max_image P g.alice hp
  let a := g.alice x
  have limit : bin a ≤ 2 * M := by
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul_right _ (card_le_univ (F a))
  let i : Fin (2 * M + 1) := ⟨bin a, Nat.lt_succ_of_le limit⟩
  obtain ⟨le, same⟩ := good i a (mem_image_of_mem _ (mem_univ x)) rfl
  refine ⟨i, fun z hz => (max _ hz).trans le, ?_⟩
  let bad := Q.filter (fun y => g.bob y ≤ θ i)
  have lost : #bad * (2 * M) < L := by
    have sub : Disjoint (F a) bad := disjoint_left.mpr fun y hy hy' =>
      (not_lt_of_ge (mem_filter.mp hy).2) (cover _ hx _ (mem_filter.mp hy').1)
    have inc : F a ∪ bad ⊆ F (θ i) := union_subset
      (by
        intro y h
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.trans le⟩)
      (fun y h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩)
    have count := card_le_card inc
    rw [card_union_of_disjoint sub] at count
    have bound := Nat.mul_le_mul_right (2 * M) count
    rw [Nat.add_mul] at bound
    have upper := Nat.lt_mul_div_succ (#(F (θ i)) * (2 * M)) lp
    have lower := Nat.div_mul_le_self (#(F a) * (2 * M)) L
    change #(F (θ i)) * (2 * M) / L = #(F a) * (2 * M) / L at same
    rw [Nat.mul_add, same, Nat.mul_one, Nat.mul_comm L] at upper
    omega
  have hbad : 2 * #bad ≤ #Q := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [show M * (2 * #bad) = #bad * (2 * M) by ring]
    exact lost.le.trans hQ
  have cnt := card_filter_add_card_filter_not (s := Q) (fun y => g.bob y ≤ θ i)
  simp only [not_le] at cnt
  unfold bad at hbad
  omega

/-! ## Error accounting and restoration -/

private abbrev Addr (n m : ℕ) := Fin n → Fin m
private abbrev Tbl (n m : ℕ) := Fin n → Fin m → Bool
private abbrev Gate (n m : ℕ) := Scores (Addr n m) (Tbl n m)

variable {n m K q d r w : ℕ} {φ : CNF (Fin n)} {S : CNF.DuplicatorStrategy φ (w + 1)}
    {E F G : ErrorPair n m}

private def plus (E F : ErrorPair n m) : ErrorPair n m :=
  ⟨E.alice ∪ F.alice, E.bob ∪ F.bob⟩

private def small (A c : ℕ) (E : ErrorPair n m) :=
  E.alice.card * A ≤ c * m ^ n ∧ E.bob.card * A ≤ c * 2 ^ (m * n)

private def empty (n m : ℕ) : ErrorPair n m := ⟨∅, ∅⟩

private theorem zero_small (A : ℕ) : small A 0 (empty n m) := by simp [small, empty]

private theorem small.add {A c e : ℕ} (h : small A c E) (g : small A e F) :
    small A (c + e) (plus E F) := by
  constructor
  · exact (Nat.mul_le_mul_right A (card_union_le _ _)).trans (by
      rw [Nat.add_mul, Nat.add_mul]; exact Nat.add_le_add h.1 g.1)
  · exact (Nat.mul_le_mul_right A (card_union_le _ _)).trans (by
      rw [Nat.add_mul, Nat.add_mul]; exact Nat.add_le_add h.2 g.2)

private theorem small.family {ι : Type} [Fintype ι] {A c : ℕ} (f : ι → ErrorPair n m)
    (h : ∀ i, small A c (f i)) :
    small A (Fintype.card ι * c)
      (⟨univ.biUnion fun i => (f i).alice, univ.biUnion fun i => (f i).bob⟩ : ErrorPair n m) := by
  have bound {α : Type} [DecidableEq α] (g : ι → Finset α) (M : ℕ)
      (hg : ∀ i, #(g i) * A ≤ c * M) :
      #(univ.biUnion g) * A ≤ Fintype.card ι * c * M := by
    refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
    rw [sum_mul]
    simpa only [smul_eq_mul, card_univ, Nat.mul_assoc] using
      sum_le_card_nsmul univ (fun i => #(g i) * A) (c * M) (fun i _ => hg i)
  exact ⟨bound _ _ (fun i => (h i).1), bound _ _ (fun i => (h i).2)⟩

private def dead (K d : ℕ) (S : CNF.DuplicatorStrategy φ (w + 1)) (E : ErrorPair n m)
    (g : Gate n m) := ¬ Nonempty (Stage K d S E g.test)

private theorem dead.more {g : Gate n m} (h : dead K d S E g)
    (a : E.alice ⊆ F.alice) (b : E.bob ⊆ F.bob) : dead K d S F g :=
  fun ⟨v⟩ => h ⟨v.weaken a b v.hTri⟩

private def pay (d : ℕ) (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (E : ErrorPair n m) (g : Gate n m) : ErrorPair n m :=
  ⟨stepNodeXSet d hK hm g.alice E.alice, stepNodeYSet (K := K) d g.bob E.bob⟩

private theorem small_pay (d : ℕ) (hn : n ≤ 2 ^ K) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K)) (E : ErrorPair n m) (g : Gate n m) :
    small (2 ^ (10 * K * d)) 2 (pay d hK hm E g) := by
  refine ⟨stepNodeXSet_card_le d hK hm _ _, ?_⟩
  have le := stepNodeYSet_card_le d hn hK hm g.bob E.bob
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (show 10 * K * d ≤ 18 * K * d by rw [Nat.mul_assoc, Nat.mul_assoc]; omega))).trans
      (le.trans (by omega))

private theorem repair {g p : Gate n m} (hn : n ≤ 2 ^ K) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K)) (hd : d ≤ n) (room : d / 46 + r / 46 ≤ w + 1)
    (v : Stage K d S F p.test) (sx : (plus E (pay r hK hm E g)).alice ⊆ F.alice)
    (sy : (plus E (pay r hK hm E g)).bob ⊆ F.bob)
    {A B} (a : A ⊆ v.P) (b : B ⊆ v.Q) (ha : v.P.card ≤ 2 * A.card)
    (hb : v.Q.card ≤ 2 * B.card) (inc : ∀ x ∈ A, ∀ y ∈ B, g.test x y) :
    Nonempty (Stage K r S E g.test) := by
  subst m
  refine Stage.restore hn hK hd room v g.alice g.bob
    (subset_union_left.trans sx) (subset_union_left.trans sy)
    (subset_union_right.trans sx) (subset_union_right.trans sy)
    a b ?_ ?_ ?_ inc
  · have := v.hPne.card_pos
    exact card_pos.mp (by omega)
  · have sub := v.hPdense.of_subset (c := 2) (by positivity) (by norm_num) a (by exact_mod_cast ha)
    rwa [show ((3:ℝ) / 8 * 2 ^ (20 * K)) = (3 / 4 * 2 ^ (20 * K)) / 2 by ring]
  · rw [pow_succ, Nat.mul_assoc]
    exact v.hQcard.trans (Nat.mul_le_mul_left _ hb)
private theorem split {p u v : Gate n m} (hn : n ≤ 2 ^ K) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K)) (hd : d ≤ n) (room : d / 46 + d / 46 ≤ w + 1)
    (hu : dead K d S E u) (hv : dead K d S E v)
    (cov : ∀ s : Stage K d S (plus E (plus (pay d hK hm E u) (pay d hK hm E v))) p.test,
      ∀ x ∈ s.P, ∀ y ∈ s.Q, u.test x y ∨ v.test x y) :
    dead K d S (plus E (plus (pay d hK hm E u) (pay d hK hm E v))) p := by
  rintro ⟨s⟩
  obtain ⟨first, A, B, a, b, ha, hb, hit⟩ :=
    exists_subrectangle_of_triangle_union u.alice v.alice u.bob v.bob (cov s)
  cases first
  · exact hv (repair hn hK hm hd (by omega) s
      (union_subset_union Subset.rfl subset_union_right)
      (union_subset_union Subset.rfl subset_union_right) a b ha hb hit)
  · exact hu (repair hn hK hm hd (by omega) s
      (union_subset_union Subset.rfl subset_union_left)
      (union_subset_union Subset.rfl subset_union_left) a b ha hb hit)

private def Defeats (K d : ℕ) (S : CNF.DuplicatorStrategy φ (w + 1))
    (R : Addr n m → Tbl n m → O → Prop) :=
  ∀ o σ U, S.Mem σ U → #U ≤ d / 46 →
    ∀ box : DenseBox m Uᶜ (40 * K * d),
    16 * (Uᶜ.card : ℝ) * (2 * (40 * K * d : ℕ) + 1 + 1) ≤ box.rate →
    (∀ x ∈ box.X, ∀ y ∈ box.Y, ∀ i ∈ U, ind x y i = σ i) →
    ∃ x ∈ box.X, ∃ y ∈ box.Y, ¬ R x y o

variable {R : Addr n m → Tbl n m → O → Prop} {N : ℕ → Gate n m} {j : ℕ}

private theorem terminal (hn : n ≤ 2 ^ K) (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (hd : d ≤ n) (no : Defeats K d S R) (o : O) {p : Gate n m}
    (hit : ∀ v : Stage K d S E p.test, ∀ x ∈ v.P, ∀ y ∈ v.Q, R x y o) :
    dead K d S E p := by
  subst m
  rintro ⟨v⟩
  let T (x y) := x ∈ v.P ∧ y ∈ v.Q
  let v' : Stage K d S E T := { v with hTri := fun _ hx _ hy => ⟨hx, hy⟩ }
  exact Stage.leaf_false hn hK hd v' no (o := o) (fun x y h => hit v x h.1 y h.2)

/-- Kill nodes one at a time: if, after errors that kill the earlier nodes, a further pair of
cost four kills the next node, then errors of cost `4 l` kill the first `l` nodes. -/
private theorem grow {A : ℕ} {E : ErrorPair n m} (Q : ErrorPair n m → ℕ → Prop)
    (mono : ∀ F G u, F.alice ⊆ G.alice → F.bob ⊆ G.bob → Q F u → Q G u)
    (l : ℕ) (step : ∀ i < l, ∀ F : ErrorPair n m, (∀ u < i, Q (plus E F) u) →
      ∃ G : ErrorPair n m, small A 4 G ∧ Q (plus (plus E F) G) i) :
    ∃ F : ErrorPair n m, small A (4 * l) F ∧ ∀ u < l, Q (plus E F) u := by
  induction l with
  | zero => exact ⟨empty n m, zero_small A, by simp⟩
  | succ l ih =>
    obtain ⟨F, hF, ok⟩ := ih fun i hi => step i (by omega)
    obtain ⟨G, hG, new⟩ := step l (by omega) F ok
    refine ⟨plus F G, by simpa [Nat.mul_succ] using hF.add hG, fun u hu => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with old | rfl
    · exact mono _ _ _ (union_subset_union Subset.rfl subset_union_left)
        (union_subset_union Subset.rfl subset_union_left) (ok u old)
    · exact mono _ _ _ (by simp [plus, union_assoc]) (by simp [plus, union_assoc]) new

/-- Inside one cutoff rectangle, grow exclusions one node at a time.
The fixed complement is in E from the start and is never charged again. -/
private theorem inside (hn : n ≤ 2 ^ K) (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (hd : d ≤ n) (room : d / 46 + d / 46 ≤ w + 1) (no : Defeats K d S R)
    {g : Gate n m} (D : Program g.test (Task R N j) s)
    (prev : ∀ i < j, dead K d S E (N i))
    (guard : ∀ x ∉ E.alice, ∀ y ∉ E.bob, g.test x y) :
    ∃ F : ErrorPair n m, small (2 ^ (10 * K * d)) (4 * s) F ∧
      dead K d S (plus E F) (D.score D.root) := by
  classical
  refine (grow (A := 2 ^ (10 * K * d)) (E := E)
    (fun F u => ∀ h : u < s, dead K d S F (D.score ⟨u, h⟩))
    (fun _ _ _ a b h hu => (h hu).more a b) s fun l lt F ok => ?_).imp
    fun _ h => ⟨h.1, h.2 _ D.root.isLt D.root.isLt⟩
  let i : Fin s := ⟨l, lt⟩
  suffices ∃ G : ErrorPair n m, small (2 ^ (10 * K * d)) 4 G ∧
      dead K d S (plus (plus E F) G) (D.score i) from this.imp fun _ h => ⟨h.1, fun _ => h.2⟩
  rcases D.step i with ⟨o, leaf⟩ | ⟨u, v, cover⟩
  · refine ⟨empty _ _, by simp [small, empty], ?_⟩
    let E' := plus (plus E F) (empty n m)
    have ans (s' : Stage K d S E' (D.score i).test)
        (x) (hx : x ∈ s'.P) (y) (hy : y ∈ s'.Q) :=
      leaf x y (guard x
        (fun h => (mem_sdiff.mp (s'.hPsub hx)).2 (mem_union_left _ (mem_union_left _ h)))
        y (fun h => (mem_sdiff.mp (s'.hQsub hy)).2 (mem_union_left _ (mem_union_left _ h))))
        (s'.hTri _ hx _ hy)
    cases o with
    | inl o => exact terminal hn hK hm hd no o ans
    | inr a =>
      rintro ⟨st⟩
      obtain ⟨x, hx⟩ := st.hPne
      obtain ⟨y, hy⟩ := st.q_nonempty
      have use : a < j ∧ (N a).test x y := ans st x hx y hy
      exact prev a use.1 ⟨st.weaken (subset_union_left.trans subset_union_left)
        (subset_union_left.trans subset_union_left) fun x hx y hy => (ans st x hx y hy).2⟩
  · have h₁ := ok u u.isLt (u.isLt.trans lt)
    have h₂ := ok v v.isLt (v.isLt.trans lt)
    exact ⟨_, (small_pay _ hn hK hm _ _).add (small_pay _ hn hK hm _ _),
      split hn hK hm hd room h₁ h₂ (fun st x hx y hy => cover x y
        (guard x (fun h => (mem_sdiff.mp (st.hPsub hx)).2 (mem_union_left _ (mem_union_left _ h)))
          y (fun h => (mem_sdiff.mp (st.hQsub hy)).2 (mem_union_left _ (mem_union_left _ h))))
        (st.hTri _ hx _ hy))⟩
/-! ## Crossing a conditional proof boundary -/

private def restrictErrors (E : ErrorPair n m) (g : Gate n m) (z : ℤ) : ErrorPair n m :=
  ⟨E.alice ∪ (univ.filter fun x => z < g.alice x),
   E.bob ∪ (univ.filter fun y => g.bob y ≤ z)⟩

/-- An input outside the old errors and on the kept side of a cutoff avoids the new errors. -/
private theorem fresh {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] {A B : Finset α}
    {f : ι → Finset α} {x : α} (i : ι) (old : x ∈ univ \ (A ∪ univ.biUnion f)) (cut : x ∉ B) :
    x ∈ univ \ (A ∪ B ∪ f i) := by
  simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_biUnion, not_or, not_exists] at old ⊢
  exact ⟨⟨old.1, cut⟩, old.2 i⟩

/-- The state at the public comparison has budget q. Its entire Alice
side and half of its Bob side fit one cutoff. This loss fits the private
budget even when all other public comparisons have already been processed. -/
private theorem restart {g p : Gate n m}
    (hK : 1 ≤ K) (hq : 1 ≤ q)
    (θ : Fin (2 * 2 ^ (40 * K * q) + 1) → ℤ)
    (cut : ∀ (P : Finset (Addr n m)) (Q : Finset (Tbl n m)), P.Nonempty →
      Fintype.card (Tbl n m) ≤ 2 ^ (40 * K * q) * #Q → (∀ x ∈ P, ∀ y ∈ Q, g.test x y) →
      ∃ i, (∀ x ∈ P, g.alice x ≤ θ i) ∧ #Q ≤ 2 * #{y ∈ Q | θ i < g.bob y})
    (err : Fin (2 * 2 ^ (40 * K * q) + 1) → ErrorPair n m)
    (stop : ∀ i, dead K (6 * q) S (plus (restrictErrors E g (θ i)) (err i)) p)
    (top : ∀ x y, g.test x y → p.test x y) :
    dead K q S (plus E
      ⟨univ.biUnion (fun i => (err i).alice), univ.biUnion (fun i => (err i).bob)⟩) g := by
  classical
  rintro ⟨v⟩
  have large : Fintype.card (Tbl n m) ≤ 2 ^ (40 * K * q) * #v.Q := by
    simpa [Tbl, Fintype.card_fun, ← pow_mul] using
      (show 2 ^ (m * n) ≤ 2 ^ (40 * K * q) * #v.Q from v.hQcard)
  obtain ⟨i, left, right⟩ := cut v.P v.Q v.hPne large v.hTri
  apply stop i
  refine ⟨⟨v.I, v.hI.trans (by omega), v.α, v.ρ, v.hMem, v.P, v.hPne, ?_,
    v.hPfix, v.hPdense, v.Q.filter (fun y => θ i < g.bob y), ?_,
    fun y h => v.hQallow y (mem_filter.mp h).1, ?_,
    fun x hx y hy => top x y (v.hTri x hx y (mem_filter.mp hy).1)⟩⟩
  · exact fun x hx => fresh i (v.hPsub hx) fun c => (left x hx).not_gt (mem_filter.mp c).2
  · exact fun y hy => fresh i (v.hQsub (mem_filter.mp hy).1) fun c =>
      (mem_filter.mp hy).2.not_ge (mem_filter.mp c).2
  · have le : 40 * K * q + 1 ≤ 40 * K * (6 * q) := by nlinarith [Nat.mul_pos hK hq]
    refine v.hQcard.trans ((Nat.mul_le_mul_left _ right).trans ?_)
    rw [← Nat.mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le)

private theorem shrink_cost {A B c e : ℕ} (h : small A c F)
    (hc : c * B ≤ e * A) (pos : 0 < A) : small B e F := by
  have step (x M : ℕ) (le : x * A ≤ c * M) : x * B ≤ e * M := by
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      x * B * A = x * A * B := by ring
      _ ≤ c * M * B := Nat.mul_le_mul_right _ le
      _ = c * B * M := by ring
      _ ≤ e * A * M := Nat.mul_le_mul_right _ hc
      _ = e * M * A := by ring
  exact ⟨step _ _ h.1, step _ _ h.2⟩

private theorem account (hK : 1 ≤ K) (hq : 1 ≤ q) (hs : s ≤ 2 ^ (K * q)) :
    Fintype.card (Fin (2 * 2 ^ (40 * K * q) + 1)) * (4 * s) * 2 ^ (10 * K * q) ≤
      2 * 2 ^ (10 * K * (6 * q)) := by
  have h := Nat.mul_pos hK hq
  rw [Fintype.card_fin]
  have first : 2 * 2 ^ (40 * K * q) + 1 ≤ 2 ^ (40 * K * q + 2) := by
    rw [pow_add]
    have := Nat.two_pow_pos (40 * K * q)
    omega
  calc
    _ ≤ 2 ^ (40 * K * q + 2) * (2 ^ 2 * 2 ^ (K * q)) * 2 ^ (10 * K * q) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul first (Nat.mul_le_mul_left 4 hs))
    _ ≤ _ := by
      rw [← pow_add, ← pow_add, ← pow_add, Nat.mul_comm 2, ← pow_succ]
      apply Nat.pow_le_pow_right (by decide)
      rw [show 10 * K * (6 * q) = 60 * (K * q) by ring, Nat.mul_assoc, Nat.mul_assoc]
      omega

/-- Pay once for each possible cutoff at the inner rate, then pay the
ordinary outer error for the public comparison. These payments are
additive across publications even when a certificate cites many others. -/
private theorem guard_step (hn : n ≤ 2 ^ K) (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (hq : 1 ≤ q) (hd : 6 * q ≤ n) (room : 6 * q / 46 + 6 * q / 46 ≤ w + 1)
    (no : Defeats K (6 * q) S R) {g : Gate n m} (D : Program g.test (Task R N j) s)
    (hs : s ≤ 2 ^ (K * q)) (prev : ∀ i < j, dead K (6 * q) S E (N i)) :
    ∃ F : ErrorPair n m, small (2 ^ (10 * K * q)) 4 F ∧ dead K (6 * q) S (plus E F) g := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, by rw [hm]; positivity⟩⟩
  obtain ⟨θ, cover⟩ := exists_cutoffs g (2 ^ (40 * K * q)) (by positivity)
  have ex (i) := inside hn hK hm hd room no D (E := restrictErrors E g (θ i))
    (fun l h => (prev l h).more subset_union_left subset_union_left)
    (fun x hx y hy => (le_of_not_gt fun h =>
      hx (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))).trans_lt (lt_of_not_ge fun h =>
        hy (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))))
  choose f cost stop using ex
  have smallQ := restart hK hq θ cover f stop D.top
  let G : ErrorPair n m :=
    ⟨univ.biUnion fun i => (f i).alice, univ.biUnion fun i => (f i).bob⟩
  have smallG : small (2 ^ (10 * K * q)) 2 G :=
    shrink_cost (small.family f cost) (account hK hq hs) (by positivity)
  refine ⟨_, smallG.add (small_pay q hn hK hm (plus E G) g), ?_⟩
  rintro ⟨v⟩
  change dead K q S (plus E G) g at smallQ
  exact smallQ (repair hn hK hm hd (by omega) v
    (by simp [plus, union_assoc]) (by simp [plus, union_assoc])
    Subset.rfl Subset.rfl (by omega) (by omega) v.hTri)

private theorem accumulate (hn : n ≤ 2 ^ K) (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (hq : 1 ≤ q) (qd : q ≤ d) (hd : d ≤ n) (room : d / 46 + d / 46 ≤ w + 1)
    (no : Defeats K d S R) {L : ℕ} (limit : L ≤ 2 ^ (K * q)) (allowed : 0 < L → d = 6 * q)
    (ok : ∀ i < j, Justified R N L i) :
    ∃ E : ErrorPair n m, small (2 ^ (10 * K * q)) (4 * j) E ∧
      ∀ i < j, dead K d S E (N i) := by
  refine (grow (A := 2 ^ (10 * K * q)) (E := empty n m)
    (fun F u => dead K d S F (N u)) (fun _ _ _ a b h => h.more a b) j fun i lt F prev => ?_).elim
    fun _ h => ⟨_, by simpa using (zero_small _).add h.1, h.2⟩
  generalize plus (empty n m) F = E at prev ⊢
  rcases ok i lt with ⟨o, answer⟩ | ⟨u, hu, v, hv, cover⟩ | ⟨s, hs, ⟨D⟩⟩
  · exact ⟨empty _ _, by simp [small, empty],
      terminal hn hK hm hd no o (fun v x hx y hy => answer x y (v.hTri x hx y hy))⟩
  · have h (g : Gate n m) : small (2 ^ (10 * K * q)) 2 (pay d hK hm E g) :=
      shrink_cost (small_pay d hn hK hm E g)
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left _ qd))) (by positivity)
    exact ⟨_, (h _).add (h _), split hn hK hm hd room (prev u hu) (prev v hv)
      (fun state x hx y hy => cover x y (state.hTri _ hx _ hy))⟩
  · have eq := allowed (lt_of_lt_of_le (Nat.zero_le _ |>.trans_lt D.root.isLt) hs)
    subst d
    exact guard_step hn hK hm hq hd room no D (hs.trans limit) prev

/-- Two-level lifting. Each public comparison may use an independent
conditional refutation with arbitrary earlier comparisons as premises.
One public budget `q` suffices regardless of conditional reuse depth.
If private refutations are permitted the inner descent uses `d = 6q`.
The conclusion allows an empty public list and excludes a universal root. -/
public theorem no_small_network (S : CNF.DuplicatorStrategy φ (w + 1))
    (hn : n ≤ 2 ^ K) (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (hq : 1 ≤ q) (qd : q ≤ d) (hd : d ≤ n) (room : d / 46 + d / 46 ≤ w + 1)
    {R : (Fin n → Fin m) → (Fin n → Fin m → Bool) → O → Prop}
    (no : ∀ o σ U, S.Mem σ U → #U ≤ d / 46 →
      ∀ box : DenseBox m Uᶜ (40 * K * d),
      16 * (Uᶜ.card : ℝ) * (2 * (40 * K * d : ℕ) + 1 + 1) ≤ box.rate →
      (∀ x ∈ box.X, ∀ y ∈ box.Y, ∀ i ∈ U, ind x y i = σ i) →
      ∃ x ∈ box.X, ∃ y ∈ box.Y, ¬ R x y o)
    (N : ℕ → Scores (Fin n → Fin m) (Fin n → Fin m → Bool))
    {L : ℕ} (limit : L ≤ 2 ^ (K * q)) (allowed : 0 < L → d = 6 * q)
    (count : j ≤ 2 ^ (K * q)) (ok : ∀ i < j, Justified R N L i)
    (root : ∃ i < j, ∀ x y, (N i).test x y) : False := by
  classical
  obtain ⟨E, ⟨hX, hY⟩, fail⟩ := accumulate hn hK hm hq qd hd room (S := S) no limit allowed ok
  have pos := Nat.mul_pos hK hq
  have quarter {A M : ℕ} (h : A * 2 ^ (10 * K * q) ≤ 4 * j * M) : 4 * A ≤ M :=
    four_mul_le_of_cumError_bound 10 2 count (by rw [Nat.mul_assoc]; omega)
      (by rw [show j * (2 ^ 2 * M) = 4 * j * M by ring]; exact h)
  have ex := quarter hX
  have ey := quarter hY
  obtain ⟨i, hi, top⟩ := root
  exact fail i hi (Stage.initial S hK hm (by omega) ex ey top)

end
end Cslib.Communication.Lifting.Conditional
