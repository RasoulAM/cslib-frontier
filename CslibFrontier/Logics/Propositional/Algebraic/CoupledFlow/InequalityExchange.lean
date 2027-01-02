/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.SwitchedIndex
import CslibFrontier.Foundations.BooleanAnalysis.RangeThreshold
import CslibFrontier.Foundations.Data.Nat.SubPow
import CslibFrontier.Computability.Communication.Lifting.DagLifting.Lifting
import CslibFrontier.Computability.Communication.Lifting.DagLifting.CuttingPlanes
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Coordinate

/-!
# Mixed exchange with public inequalities

We prove a lower bound for adaptive proof trees sharing genuine integer
inequalities. The failure of a published inequality must have an exact
bounded-range polynomial representation on its path. This equivalence
is granted for free. Bounded Boolean combinations of these inequalities
and clauses can themselves be public messages. The local input rules are
semantic and the interpolation checks are formal PC proofs. No assumption
is made that checking the whole ambient system takes polynomial time.

The public objects are sets of violations. Both private languages may
refer to the same earlier inequality. The field representing the violation
predicate may change between publications.

## Main definitions

* `Shape` specifies the syntax and price of public messages.
* `Proof` allows both binary triangle certificates and checked interpolation.

## Main results

* `Certificate.of_semantic` includes binary semantic cutting planes.
* `of_range_mixed` preserves the old proof cost.
* `proof_iff_no_cover` proves soundness and completeness.
* `size_bound` transfers simultaneous survival to proof size.
* `coupled_flow_inequalities` yields exponential cost in the original
  column count divided by its logarithm for each fixed range budget.

## References

This is an original extension of the switched index argument. It uses
the DAG lifting method of [GargGoosKamathSokolov2020] and the instances
of [Artsemyeu2026CoupledFlow].
-/

namespace Cslib.Logic.PL.CoupledFlow.SwitchedIndex.Inequality

open Finset MvPolynomial Cslib.BitString Cslib.Communication.Lifting
noncomputable section

/-- Assignments falsifying a public assertion. -/
public abbrev Fault (I : Type) (b : ℕ) := Set (Bit I b → Bool)

variable {I J : Type} {b n d t s k W : ℕ} {H : I → Finset J} {P T : Term I b}
  {Q R : Fault I b} {Γ : Set (Fault I b)} {F : Set (Pattern I d)}
  {a : Pattern I d} {ρ : I → Mode} {K : Type} [Field K]

/-- A clause costs one. An integer inequality carries an exact polynomial
representation of its failure on the path, charged by expanded support.
A binary Boolean combination costs one plus its two descriptions. The
budget `k+1` is split between the operands. Only the combined assertion
needs a certificate. No threshold representation of the combination
is assumed. -/
public inductive Shape (P : Term I b) : ℕ → Fault I b → ℕ → Prop
  | clause {k : ℕ} (T : Term I b) : Shape P k {z | Holds T z} 1
  | cut {k : ℕ} (L : Ineq (Bit I b)) {K : Type} [Field K]
      (p : MvPolynomial (Literal (Bit I b)) K) (S : Finset K) (size : #S ≤ k)
      (exactly : ∀ z, Holds P z → (eval (Literal.toPolyAssignment K z) p ≠ 0 ↔ ¬ L.Holds z))
      (rangeBound : ∀ z, Holds P z → ¬ L.Holds z → eval (Literal.toPolyAssignment K z) p ∈ S) :
      Shape P k {z | ¬ L.Holds z} (#p.support)
  | combine {k j l m n : ℕ} {Q R : Fault I b} (op : Prop → Prop → Prop)
      (left : Shape P j Q m) (right : Shape P l R n) (budget : j + l + 1 ≤ k) :
      Shape P k {z | op (z ∈ Q) (z ∈ R)} (m + n + 1)

variable [Fintype I]

/-- A previously published violation, a row witness, or the impossible fault. -/
@[expose] public def Known (H : I → Finset J) (Γ : Set (Fault I b)) (R : Fault I b) :=
  R ∈ Γ ∨ R = ∅ ∨ ∃ T : Term I b, Available H ∅ T ∧ R = {z | Holds T z}

/-- Report one fixed fault on each leaf under the path and target violation. -/
@[expose] public def Challenge (H : I → Finset J) (Γ : Set (Fault I b)) (P : Term I b)
    (Q : Fault I b) (x : Address I b → Bool) (y : Data I b → Bool) (R : Fault I b) :=
  Holds P (Sum.elim x y) → Sum.elim x y ∈ Q → Known H Γ R ∧ Sum.elim x y ∈ R

/-- An algebraic input can use any single previous assertion. Only its zero
set is constrained on the designated domain. Interpolation side checks
use equations vanishing throughout that domain. -/
public inductive Certificate (k : ℕ) (H : I → Finset J) (Γ : Set (Fault I b))
    (P : Term I b) (Q : Fault I b) : ℕ → Prop
  | algebra {K : Type} [Field K] {G B ls : List (MvPolynomial (Literal (Bit I b)) K)}
      (input : ∀ f ∈ G, ∃ R, Known H Γ R ∧ ∀ z, Holds P z → z ∈ Q →
        eval (Literal.toPolyAssignment K z) f ≠ 0 → z ∈ R)
      (aux : ∀ f ∈ B, ∀ z, Holds P z → z ∈ Q → eval (Literal.toPolyAssignment K z) f = 0)
      (pr : PC.RangeProof G B k ls) (one : 1 ∈ ls) :
      Certificate k H Γ P Q (PC.size ls)
  | dag {s : ℕ} (D : TriangleDag (Challenge H Γ P Q) s) : Certificate k H Γ P Q s

open scoped Classical in
/-- Adaptive exchange. Both query children are charged. Every publication
pays for the path, its representation, and its own certificate. -/
public inductive Proof (k : ℕ) (H : I → Finset J) :
    Term I b → Set (Fault I b) → ℕ → Prop
  | stop {P : Term I b} {Γ : Set (Fault I b)} (h : Set.univ ∈ Γ) : Proof k H P Γ 0
  | query {P : Term I b} {Γ : Set (Fault I b)} {s t : ℕ} (i : Bit I b)
      (left : Proof k H (insert (i, false) P) Γ s)
      (right : Proof k H (insert (i, true) P) Γ t) : Proof k H P Γ (s + t + 1)
  | publish {P : Term I b} {Γ : Set (Fault I b)} {Q : Fault I b} {m r s : ℕ}
      (shape : Shape P k Q m) (cert : Certificate k H Γ P Q r)
      (tail : Proof k H P (insert Q Γ) s) : Proof k H P Γ (r + (m + 1) + s)

private def OnPath (P : Term I b) (w v : I → Block b) :=
  ∀ i ∈ scope P, v i = w i

private def LocalAt (ρ : I → Mode) (P : Term I b) (w : I → Block b)
    (Q : Fault I b) (U : Finset I) :=
  ∀ v u, OnPath P w v → OnPath P w u → (∀ i ∈ U, v i = u i) →
    (place ρ v ∈ Q ↔ place ρ u ∈ Q)

open scoped Classical in
private def Safe (F : Set (Pattern I d)) (U : Finset I) (w : I → Block b) :=
  ∀ c ∈ F, c.vars ⊆ U → ¬ matchesOn c (bit w)

open scoped Classical in
private def Valid (F : Set (Pattern I d)) (ρ : I → Mode) (W : ℕ)
    (P : Term I b) (Q : Fault I b) :=
  ∀ w, Holds P (place ρ w) → ∃ U, #U ≤ W ∧ LocalAt ρ P w Q U ∧
    ∀ v, OnPath P w v → Safe F (scope P ∪ U) v → place ρ v ∉ Q

omit [Fintype I] in
private theorem OnPath.hit {w v : I → Block b} (h : OnPath P w v)
    (hw : Holds P (place ρ w)) : Holds P (place ρ v) :=
  transfer hw fun i hi => (h i hi).symm

open scoped Classical in
omit [Fintype I] in
private theorem Valid.extend (valid : Valid F ρ W P Q) (l : Literal (Bit I b)) :
    Valid F ρ W (insert l P) Q := by
  intro w hw
  obtain ⟨U, hu, loc, ok⟩ := valid w (fun v hv => hw v (mem_insert_of_mem hv))
  have sub : scope P ⊆ scope (insert l P) := image_subset_image (subset_insert _ _)
  have old {v} (h : OnPath (insert l P) w v) : OnPath P w v := fun i hi => h i (sub hi)
  exact ⟨U, hu, fun v u hv h' => loc v u (old hv) (old h'), fun v hv safe =>
    ok v (old hv) (fun c hc h => safe c hc (h.trans (union_subset_union sub Subset.rfl)))⟩

omit [Fintype I] in
private theorem clause_local (w : I → Block b) (short : Short ρ t T) :
    ∃ U, #U ≤ t ∧ LocalAt ρ P w {z | Holds T z} U := by
  by_cases h : #(scope T) ≤ t
  · exact ⟨scope T, h, fun _ _ _ _ eq =>
      ⟨fun g => transfer g eq, fun g => transfer g (fun i hi => (eq i hi).symm)⟩⟩
  · exact ⟨∅, by simp, fun v u _ _ _ => ⟨fun g => (h (short v g)).elim,
      fun g => (h (short u g)).elim⟩⟩

open scoped Classical in
private theorem prior (st : Stable H F) (hc : Cubic H) (hr : 3 ≤ t) (hd : 4 * t ≤ d)
    (hp : Short ρ t P) (tw : t ≤ W) (valid : ∀ Q ∈ Γ, Valid F ρ W P Q)
    (known : Known H Γ R) : Valid F ρ W P R := by
  rcases known with old | rfl | ⟨T, ht, rfl⟩
  · exact valid _ old
  · exact fun _ _ => ⟨∅, by simp, fun _ _ _ _ _ => Iff.rfl, fun _ _ _ h => h⟩
  intro w hw
  have sm : #(scope T) ≤ 3 := ht.elim (fun h => h.elim) (fun h => h.1)
  have bad := (row_safe st hc hr (by omega) hp (Γ := ∅) (by simp) ht).2
  refine ⟨scope T, by omega, fun _ _ _ _ e =>
    ⟨fun g => transfer g e, fun g => transfer g (fun i hi => (e i hi).symm)⟩, ?_⟩
  intro v hv safe hit
  apply bad
  refine ⟨v, fun l h => (mem_union.mp h).elim (hv.hit hw l) (hit l), ?_⟩
  rw [scope, image_union]
  exact safe

omit [Fintype I] in
private theorem cut_local [Finite I] (L : Ineq (Bit I b))
    (p : MvPolynomial (Literal (Bit I b)) K) (S : Finset K)
    (exactly : ∀ z, Holds P z → (eval (Literal.toPolyAssignment K z) p ≠ 0 ↔ ¬ L.Holds z))
    (bound : ∀ z, Holds P z → ¬ L.Holds z → eval (Literal.toPolyAssignment K z) p ∈ S)
    (short : ∀ m ∈ p.support, Short ρ t m.support)
    (w : I → Block b) (hw : Holds P (place ρ w)) :
    ∃ U, #U ≤ (#S + 1) * t ∧ LocalAt ρ P w {z | ¬ L.Holds z} U := by
  classical
  let _ := Fintype.ofFinite I
  let fix (i) (v : Block b) := if i ∈ scope P then w i else v
  let z (v : I → Block b) := place ρ fun i => fix i (v i)
  have hz (v) : Holds P (z v) := transfer hw (fun i hi => by simp [fix, hi])
  let f (v) := eval (Literal.toPolyAssignment K (z v)) p
  have low (v : I → Bool → Block b) :
      (fun x => f (fun i => v i (x i))) ∈ lowDegree K I t :=
    low_on_pairs (fun i u => fix i (v i u)) short
  obtain ⟨weight, sum⟩ := additive L ρ
  have rep (v : I → Block b) : f v ≠ 0 ↔
      1 - L.bound ≤ ∑ i, weight i (fix i (v i)) := by
    rw [← sum (fun i => fix i (v i))]
    change f v ≠ 0 ↔ 1 - L.bound ≤ -L.lhs (z v)
    rw [show f v ≠ 0 ↔ _ from exactly _ (hz v), Ineq.Holds]
    omega
  obtain ⟨U, small, dep⟩ := threshold_blocks (fun i u => weight i (fix i u)) _ f low S
    (fun x h => bound _ (hz x) ((exactly _ (hz x)).mp h)) rep
  have iff' (v) (hv : OnPath P w v) : f v ≠ 0 ↔ ¬ L.Holds (place ρ v) := by
    have e : (fun i => fix i (v i)) = v := by
      funext i
      unfold fix
      split
      · exact (hv i ‹_›).symm
      · rfl
    unfold f z
    rw [e]
    exact exactly _ (hv.hit hw)
  exact ⟨U, small, fun v u hv hu h => (iff' v hv).symm.trans ((dep v u h).trans (iff' u hu))⟩

omit [Fintype I] in
private theorem shape_bound [Finite I] (shape : Shape P k Q s) (t : ℕ) :
    ∃ M : Finset (Term I b), #M ≤ s ∧ ∀ ρ : I → Mode, (∀ T ∈ M, Short ρ t T) →
      ∀ w, Holds P (place ρ w) → ∃ U, #U ≤ (k + 1) * t ∧ LocalAt ρ P w Q U := by
  classical
  induction shape with
  | clause T =>
    refine ⟨{T}, by simp, fun ρ short w _ => ?_⟩
    obtain ⟨U, hU, loc⟩ := clause_local (P := P) w (short T (mem_singleton_self _))
    exact ⟨U, hU.trans (Nat.le_mul_of_pos_left _ (by omega)), loc⟩
  | cut L p S size exactly bound =>
    refine ⟨footprint [p], (footprint_bound [p]).trans (by simp), fun ρ short w hw => ?_⟩
    obtain ⟨U, small, dep⟩ := cut_local L p S exactly bound
      (fun m hm => short _ (in_footprint List.mem_cons_self hm)) w hw
    exact ⟨U, small.trans (Nat.mul_le_mul_right _ (by omega)), dep⟩
  | @combine k j l m n Q R op _ _ budget ih₁ ih₂ =>
    obtain ⟨A, hA, left⟩ := ih₁
    obtain ⟨B, hB, right⟩ := ih₂
    refine ⟨A ∪ B, (card_union_le _ _).trans (by omega), fun ρ short w hw => ?_⟩
    obtain ⟨U, hU, u⟩ := left ρ (fun _ h => short _ (mem_union_left _ h)) w hw
    obtain ⟨V, hV, v⟩ := right ρ (fun _ h => short _ (mem_union_right _ h)) w hw
    refine ⟨U ∪ V, (card_union_le _ _).trans ((Nat.add_le_add hU hV).trans ?_), ?_⟩
    · rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    · intro x y hx hy e
      have lft := u x y hx hy (fun i hi => e _ (mem_union_left _ hi))
      have rgt := v x y hx hy (fun i hi => e _ (mem_union_right _ hi))
      exact iff_of_eq (congrArg₂ op (propext lft) (propext rgt))

private def Frozen (a : Pattern I d) (w : I → Block b) (P : Term I b) (Q : Fault I b)
    (ρ : I → Mode) :=
  a.bits = bit w ∧ scope P ⊆ a.vars ∧
  ∀ v, Holds P (place ρ (patch a w v)) ∧ place ρ (patch a w v) ∈ Q

open scoped Classical in
omit [Fintype I] in
private theorem freeze (small : #(scope P) ≤ t) (room : t + W ≤ d)
    (loc : ∀ w, Holds P (place ρ w) → ∃ U, #U ≤ W ∧ LocalAt ρ P w Q U)
    (bad : ¬ Valid F ρ W P Q) :
    ∃ (a : Pattern I d) (w : I → Block b), a ∉ F ∧ #a.vars ≤ t + W ∧ Frozen a w P Q ρ := by
  unfold Valid at bad
  push Not at bad
  obtain ⟨w, hw, h⟩ := bad
  obtain ⟨U, hu, local'⟩ := loc w hw
  obtain ⟨v, hv, good, fail⟩ := h U hu local'
  let A := scope P ∪ U
  have le : #A ≤ t + W := (card_union_le _ _).trans (Nat.add_le_add small hu)
  let a : Pattern I d := ⟨A, le.trans room, bit v⟩
  have hfix (u) (i) (hi : i ∈ A) : patch a v u i = v i := by
    simp [patch, show i ∈ a.vars from hi]
  refine ⟨a, v, fun e => good a e Subset.rfl (fun _ _ => rfl), le, rfl, subset_union_left, ?_⟩
  intro u
  have same : OnPath P w (patch a v u) := fun i hi =>
    (hfix u i (mem_union_left _ hi)).trans (hv i hi)
  exact ⟨same.hit hw, (local' _ _ same hv (fun i hi => hfix u i (mem_union_right _ hi))).mpr fail⟩
variable {w : I → Block b}

open scoped Classical in
omit [Fintype I] in
private theorem Frozen.avoids (fr : Frozen a w P Q ρ) (good : Valid F ρ W P R) :
    ∃ U, #U ≤ W ∧
      (∀ u v, (∀ i ∈ U, u i = v i) →
        (place ρ (patch a w u) ∈ R ↔ place ρ (patch a w v) ∈ R)) ∧
      ∀ x, (∀ c ∈ F, c.vars ⊆ a.vars ∪ U → ¬ matchesOn c x) → matchesOn a x →
        ∀ v, bit v = x → place ρ (patch a w v) ∉ R := by
  obtain ⟨eq, sub, h⟩ := fr
  obtain ⟨U, hu, loc, ok⟩ := good (patch a w w) (h w).1
  have same (u) : OnPath P (patch a w w) (patch a w u) :=
    fun i hi => by simp [patch, sub hi]
  refine ⟨U, hu, fun u v e => loc _ _ (same u) (same v)
    (fun i hi => by simp [patch, e _ hi]), ?_⟩
  rintro x hx pins v rfl
  apply ok _ (same v)
  have he : bit (patch a w v) = bit v := by
    funext i
    by_cases hi : i ∈ a.vars
    · exact (show bit (patch a w v) i = bit w i by simp [bit, patch, hi]).trans
        ((congrFun eq i).symm.trans (pins i hi).symm)
    · simp [bit, patch, hi]
  unfold Safe
  rw [he]
  exact fun c hc scope' => hx c hc (scope'.trans (union_subset_union sub Subset.rfl))

open scoped Classical in
private theorem mask (fr : Frozen a w P Q ρ) (good : Valid F ρ W P R)
    (sz : #a.vars + W ≤ d) (room : W + t ≤ d)
    {f : (I → Bool) → K} (low : f ∈ lowDegree K I t)
    (rel : ∀ x, f x ≠ 0 → copy a ρ w x ∈ R) :
    ∃ g : MvPolynomial I K, Input H F a g ∧ g.totalDegree ≤ d ∧
      ∀ A, evalCubeHom I K g ∈ A → f ∈ PC.cubeDerivable A d := by
  obtain ⟨U, hu, loc, ok⟩ := fr.avoids good
  let m (x : I → Bool) : K := if copy a ρ w x ∈ R then 1 else 0
  have dep (x y : I → Bool) (e : ∀ i ∈ U, x i = y i) : m x = m y :=
    if_congr (loc (plain b x) (plain b y) (fun i hi => by simp [plain, e _ hi])) rfl rfl
  have lm := mem_lowDegree_of_dependsOn dep hu
  have lm' := lm
  rw [lowDegree_eq_map_restrictTotalDegree] at lm'
  obtain ⟨g, hg, he⟩ := lm'
  have eq : evalCubeHom I K g = m := he
  have ev (x : I → Bool) : eval (fieldBit K ∘ x) g = m x := by
    rw [← eq, evalCubeHom_apply]
    rfl
  refine ⟨g, ?_, ((mem_restrictTotalDegree _ _ _).mp hg).trans (by omega), ?_⟩
  · refine ⟨a.vars ∪ U, (card_union_le _ _).trans (by omega), fun x y e => ?_, fun x h => ?_⟩
    · rw [ev, ev]
      exact dep _ _ (fun i hi => e i (mem_union_right _ hi))
    · rw [ev]
      exact ite_eq_right (ok x h.2.2 h.1 (plain b x) rfl)
  · intro A mem
    rw [eq] at mem
    have le := PC.mul_mem_cubeDerivable (PC.mem_cubeDerivable_of_mem mem
      (lowDegree_mono (by omega : W ≤ d) lm)) lm low room
    have h : f * m = f := by
      ext x
      by_cases hx : f x = 0
      · simp [hx]
      · simp [m, rel x hx]
    rwa [h] at le

private theorem refute_algebra (st : Stable H F) (hr : 3 ≤ t)
    (room : W + t ≤ d) (budget : (k + 1) * t ≤ d) (sz : #a.vars + W ≤ d)
    (fr : Frozen a w P Q ρ) (good : ∀ R, Known H Γ R → Valid F ρ W P R)
    {G B ls : List (MvPolynomial (Literal (Bit I b)) K)}
    (input : ∀ f ∈ G, ∃ R, Known H Γ R ∧ ∀ z, Holds P z → z ∈ Q →
        eval (Literal.toPolyAssignment K z) f ≠ 0 → z ∈ R)
    (aux : ∀ f ∈ B, ∀ z, Holds P z → z ∈ Q → eval (Literal.toPolyAssignment K z) f = 0)
    (pr : PC.RangeProof G B k ls) (one : 1 ∈ ls)
    (short : ∀ T ∈ footprint ls, Short ρ t T) (tw : t ≤ W) : a ∈ F := by
  classical
  have all (x) := fr.2.2 (plain b x)
  have low (f) (hf : f ∈ ls) := low_line (t := t) (ρ := ρ) (f := f) a w fun m hm =>
    short _ (in_footprint hf hm)
  refine projected_of_local st (by omega) budget pr one (copy a ρ w)
    (fun f hf x => aux _ hf _ (all x).1 (all x).2) low ?_ ?_
  · exact symb_low fun x y l h => local_bit _ _ _ _ (by simp [patch, plain, h])
  · intro f hf hl
    obtain ⟨R, known, rel⟩ := input f hf
    exact mask fr (good R known) sz room (low f hl) (fun x => rel _ (all x).1 (all x).2)
open scoped Classical in
private theorem refute_dag (e : Fin n ≃ I) (st : Stable H F) (hr : 3 ≤ t)
    (hn : t ≤ n) (hb : b = 1000 * Nat.clog 2 n)
    (ha : a ∉ F) (sz : #a.vars + (t + W) ≤ d)
    (fr : Frozen a w P Q ρ) (good : ∀ R, Known H Γ R → Valid F ρ W P R)
    (D : TriangleDag (Challenge H Γ P Q) s) :
    2 ^ (Nat.clog 2 n * t) < s := by
  obtain ⟨S, safe⟩ := safe_strategy st ha e (k := t - 1 + 1) (by omega)
    (φ := []) (by simp [Protected])
  obtain ⟨A, B, patch_eq⟩ := patch_players e a ρ w
  let Rel (x : Fin n → Fin (2 ^ b)) (y : Fin n → Fin (2 ^ b) → Bool) :=
    Challenge H Γ P Q (A x) (B y)
  have cut : TriangleDag Rel s := D.comap A B id fun _ _ _ h => h
  let pair (x : Fin n → Fin (2 ^ b)) (y : Fin n → Fin (2 ^ b) → Bool)
      (i : I) : Block b := (x (e.symm i), y (e.symm i))
  have valid (x y R) (h : Rel x y R) :
      Known H Γ R ∧ place ρ (patch a w (pair x y)) ∈ R := by
    have same : Sum.elim (A x) (B y) = place ρ (patch a w (pair x y)) := patch_eq x y
    unfold Rel Challenge at h
    rw [same] at h
    exact h (fr.2.2 _).1 (fr.2.2 _).2
  have avoid : ∀ R, (∃ x y, Rel x y R) → ∀ σ U, S.Mem σ U → #U ≤ t →
      ∃ z, (∀ i ∈ U, z i = σ i) ∧ ∀ x y, ind x y = z → ¬ Rel x y R := by
    rintro R ⟨x, y, h⟩ σ U mem size
    obtain ⟨V, hv, _, ok⟩ := fr.avoids (good R (valid _ _ _ h).1)
    obtain ⟨c, hc, ext, pins⟩ := safe _ _ mem
    let J := a.vars ∪ U.image e
    have hj : #J ≤ #a.vars + t :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans size) _)
    have sub : J ⊆ c.vars := union_subset ext.1
      (image_subset_iff.mpr (fun _ hi => (pins _ hi).1))
    have hsafe := restrict_safe hc J (by omega) sub st
    obtain ⟨z, hz⟩ := realizePattern st hsafe (a.vars ∪ V) ((card_union_le _ _).trans (by omega))
    refine ⟨z ∘ e, fun i hi => (hz.1 _ (mem_union_right _ (mem_image_of_mem e hi))).trans
      (pins _ hi).2.symm, ?_⟩
    intro x' y' eq rel
    have same : bit (pair x' y') = z := by
      funext i
      simpa [bit, pair, ind] using congrFun eq (e.symm i)
    exact ok _ hz.2.2 (fun i hi => (hz.1 i (mem_union_left _ hi)).trans (ext.2 i hi))
      _ same (valid _ _ _ rel).2
  subst b
  exact two_pow_lt_triangleDag_of_avoidance S (by omega) (by omega) hn (by omega) avoid cut
private theorem cert_bound (st : Stable H F) (hr : 3 ≤ t)
    (room : 2 * t + 2 * W ≤ d) (budget : (k + 1) * t ≤ d) (tw : t ≤ W)
    (hn : t ≤ Fintype.card I) (hb : b = 1000 * Nat.clog 2 (Fintype.card I))
    (cert : Certificate k H Γ P Q s) (cost : s < 2 ^ t) :
    ∃ M : Finset (Term I b), #M ≤ s ∧ ∀ ρ : I → Mode, (∀ T ∈ M, Short ρ t T) →
      (∀ R, Known H Γ R → Valid F ρ W P R) → ∀ a : Pattern I d, a ∉ F →
      #a.vars ≤ t + W → ∀ w, ¬ Frozen a w P Q ρ := by
  cases cert with
  | @algebra K _ G B ls input aux pr one =>
    exact ⟨footprint ls, footprint_bound ls, fun ρ short good a ha sz w fr =>
      ha (refute_algebra st hr (by omega) budget (by omega) fr good input aux pr one short tw)⟩
  | dag D =>
    refine ⟨∅, by simp, fun ρ _ good a ha sz w fr => ?_⟩
    have large := refute_dag (Fintype.equivFin I).symm st hr hn hb ha (by omega) fr good D
    have pos : 1 ≤ Nat.clog 2 (Fintype.card I) := Nat.clog_pos (by decide) (by omega)
    exact large.not_ge (cost.le.trans (Nat.pow_le_pow_right (by decide) (by
      simpa using Nat.mul_le_mul_right t pos)))

private theorem tree (st : Stable H F) (hc : Cubic H) (hr : 3 ≤ t)
    (room : 2 * t + 2 * ((k + 1) * t) ≤ d)
    (hn : t ≤ Fintype.card I) (hb : b = 1000 * Nat.clog 2 (Fintype.card I))
    (pr : Proof k H P Γ s) (cost : s < 2 ^ t) :
    ∃ M : Finset (Term I b), #M ≤ s ∧ ∀ ρ : I → Mode, (∀ T ∈ M, Short ρ t T) →
      (∀ R ∈ Γ, Valid F ρ ((k + 1) * t) P R) → #(scope P) ≤ t + 1 → ¬ Live F ρ P := by
  classical
  have tw : t ≤ (k + 1) * t := Nat.le_mul_of_pos_left _ (by omega)
  induction pr with
  | @stop P Γ h =>
    refine ⟨∅, by simp, ?_⟩
    rintro ρ _ valid sp ⟨w, hw, safe⟩
    obtain ⟨U, hu, _, ok⟩ := valid Set.univ h w hw
    let a : Pattern I d := ⟨scope P, by omega, bit w⟩
    have ha : a ∉ F := fun e => safe a e Subset.rfl (fun _ _ => rfl)
    obtain ⟨x, hx⟩ := realizePattern st ha (scope P ∪ U) ((card_union_le _ _).trans (by omega))
    let u := patch a w (plain b x)
    exact ok u (fun i hi => by simp [u, patch, a, hi]) (by
      unfold Safe
      rw [show bit u = x from patch_bit (a := a) rfl hx.1]
      exact hx.2.2) (Set.mem_univ _)
  | @query P Γ s u i _ _ il ir =>
    obtain ⟨L, hl, left⟩ := il (by omega)
    obtain ⟨R, hr', right⟩ := ir (by omega)
    refine ⟨insert P (L ∪ R), (card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add hl hr')) _),
      fun ρ sm v _ live => ?_⟩
    obtain ⟨z, hit⟩ := branch st (by omega) (by omega) (sm _ (mem_insert_self _ _)) live i
    have bound (z : Bool) : #(scope (insert (i, z) P)) ≤ t + 1 := by
      have le : #(scope P) ≤ t := live.elim (fun w h => sm _ (mem_insert_self _ _) w h.1)
      rw [scope, image_insert]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right le _)
    cases z
    · exact left ρ (fun T h => sm _ (mem_insert_of_mem (mem_union_left _ h)))
        (fun _ h => (v _ h).extend _) (bound _) hit
    · exact right ρ (fun T h => sm _ (mem_insert_of_mem (mem_union_right _ h)))
        (fun _ h => (v _ h).extend _) (bound _) hit
  | @publish P Γ Q m r s shape cert _ ih =>
    obtain ⟨A, hA, loc⟩ := shape_bound shape t
    obtain ⟨L, hl, first⟩ := cert_bound st hr room (by omega) tw hn hb cert (by omega)
    obtain ⟨R, hr', next⟩ := ih (by omega)
    refine ⟨insert P (A ∪ (L ∪ R)), ?_, fun ρ sm valid szP live => ?_⟩
    · have h₁ := card_insert_le P (A ∪ (L ∪ R))
      have h₂ := card_union_le A (L ∪ R)
      have h₃ := card_union_le L R
      omega
    · have hp := sm P (mem_insert_self _ _)
      have small (T) (h : T ∈ L ∪ R) := sm T (mem_insert_of_mem (mem_union_right _ h))
      refine next ρ (fun _ h => small _ (mem_union_right _ h))
        (Set.forall_mem_insert.mpr ⟨?_, valid⟩) szP live
      by_contra bad
      have sp : #(scope P) ≤ t := live.elim (fun w hw => hp w hw.1)
      obtain ⟨a, w, ha, sz, fr⟩ := freeze sp (by omega)
        (loc ρ (fun _ h => sm _ (mem_insert_of_mem (mem_union_left _ h)))) bad
      exact first ρ (fun _ h => small _ (mem_union_left _ h))
        (fun _ => prior st hc hr (by omega) hp tw valid) a ha sz w fr
/-- A semantic binary cutting-planes refutation translates without
increasing the node count. Each initial line must report a fixed available
fault when false on the path and target violation domain. -/
public theorem Certificate.of_semantic {init : Set (Set (Bit I b → Bool))}
    {D : Fin s → Set (Bit I b → Bool)} {L : Fin s → Ineq (Bit I b)}
    (ref : IsSemanticRefutation init D) (lines : ∀ j, D j = {z | (L j).Holds z})
    (tag : ∀ A ∈ init, ∃ R, ∀ z, z ∉ A → Holds P z → z ∈ Q → Known H Γ R ∧ z ∈ R) :
    Certificate k H Γ P Q s := by
  apply Certificate.dag
  refine (exists_triangleDag_of_tagged_inequalities ref lines ?_).some
  intro A h
  obtain ⟨R, hr⟩ := tag _ h
  exact ⟨R, fun _ _ hn => hr _ hn⟩

private theorem certificate_fault (cert : Certificate k H Γ P Q s) {z : Bit I b → Bool}
    (hp : Holds P z) (hq : z ∈ Q) : ∃ R, Known H Γ R ∧ z ∈ R := by
  classical
  cases cert with
  | @algebra K _ G B ls input aux pr one =>
    by_contra fail
    have zero (f) (hf : f ∈ G) : eval (Literal.toPolyAssignment K z) f = 0 := by
      obtain ⟨R, hr, h⟩ := input f hf
      exact not_ne_iff.mp fun ne => fail ⟨R, hr, h z hp hq ne⟩
    simpa using pr.eval_eq_zero zero (fun f hf => aux _ hf z hp hq) 1 one
  | dag D =>
    obtain ⟨R, h⟩ := D.answer (z ∘ Sum.inl) (z ∘ Sum.inr)
    unfold Challenge at h
    rw [show Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z by ext i; cases i <;> rfl] at h
    exact ⟨R, h hp hq⟩

private theorem sound (pr : Proof k H P Γ s) {z : Bit I b → Bool}
    (cov : Cover H (read z)) (hp : Holds P z) (ok : ∀ R ∈ Γ, z ∉ R) : False := by
  classical
  induction pr with
  | stop h => exact ok _ h (Set.mem_univ _)
  | @query P Γ s t i _ _ il ir =>
    have step : Holds (insert (i, z i) P) z := by
      intro l hl
      rcases mem_insert.mp hl with rfl | h
      · rfl
      · exact hp l h
    cases e : z i
    · exact il (e ▸ step) ok
    · exact ir (e ▸ step) ok
  | publish _ cert _ ih =>
    refine ih hp (Set.forall_mem_insert.mpr ⟨fun hit => ?_, ok⟩)
    obtain ⟨R, old | rfl | ⟨T, ht, rfl⟩, h⟩ := certificate_fault cert hp hit
    · exact ok R old h
    · exact h
    · rcases ht with old | ⟨_, j, hj, bad⟩
      · exact old.elim
      · exact bad z h (cov j hj)

variable {Δ : Set (Term I b)}

private def faults (Δ : Set (Term I b)) : Set (Fault I b) :=
  (fun T => {z | Holds T z}) '' Δ

private theorem known_clause (ht : Available H Δ T) : Known H (faults Δ) {z | Holds T z} := by
  rcases ht with h | h
  · exact .inl ⟨T, h, rfl⟩
  · exact .inr (.inr ⟨T, .inr h, rfl⟩)

private theorem convert_ticket (ticket : RangeTicket k H Δ P T s) :
    Certificate k H (faults Δ) P {z | Holds T z} s := by
  classical
  cases ticket with
  | pcr input pr one =>
    refine .algebra ?_ (fun _ hf z hp ht => pin_zero hp ht _ hf) pr one
    intro f hf
    rcases input f hf with hz | ⟨U, hu, c, he⟩
    · exact ⟨∅, .inr (.inl rfl), fun z hp ht ne => (ne (hz z hp ht)).elim⟩
    · refine ⟨_, known_clause hu, fun z hp ht ne => ?_⟩
      change Holds U z
      by_contra no
      exact ne ((he z hp ht).trans (ite_eq_right no))
  | dag D =>
    refine .dag ⟨D.aliceWeight, D.bobWeight, D.root, D.rootUniv, fun j => ?_⟩
    rcases D.step j with ⟨U, h⟩ | step
    · refine .inl ⟨{z | Holds U z}, fun x y lt hp ht => ?_⟩
      obtain ⟨hu, hit⟩ := h x y lt hp ht
      exact ⟨known_clause hu, hit⟩
    · exact .inr step

private theorem convert_tree (pr : RangeMixed k H P Δ s) : Proof k H P (faults Δ) s := by
  induction pr with
  | stop h => exact .stop ⟨∅, h, by ext; simp [Holds]⟩
  | query i _ _ il ir => exact .query i il ir
  | publish ticket _ ih =>
    refine .publish (.clause _) (convert_ticket ticket) ?_
    simpa only [faults, Set.image_insert_eq] using ih

/-- All former clause-exchange proofs retain their cost. -/
public theorem of_range_mixed (pr : RangeMixed k H P ∅ s) : Proof k H P ∅ s := by
  simpa [faults] using convert_tree pr

/-- Unbounded exchange is sound and complete at every address length. -/
public theorem proof_iff_no_cover (hc : Cubic H) (k b : ℕ) :
    (∃ s, Proof (b := b) k H ∅ ∅ s) ↔ ¬ ∃ x, Cover H x := by
  constructor
  · rintro ⟨_, pr⟩ ⟨x, hx⟩
    apply sound pr (z := place (fun _ => (false, false)) (plain b x)) _ (by simp [Holds]) (by simp)
    rw [lookup]
    exact hx
  · intro hn
    obtain ⟨s, pr⟩ := (mixed_iff_no_cover hc b).mpr hn
    exact ⟨s, of_range_mixed (pr.toRange k)⟩
/-- Surviving width `2(k + 2)t` suffices for `(4/3)^t` cost. No lower bound
on the proof size is assumed for either of the two private languages. -/
public theorem size_bound (h : Survives H d) (hc : Cubic H) (hr : 3 ≤ t)
    (room : 2 * t + 2 * ((k + 1) * t) ≤ d)
    (pr : Proof (b := 1000 * Nat.clog 2 (Fintype.card I)) k H ∅ ∅ s) : 4 ^ t ≤ s * 3 ^ t := by
  classical
  obtain ⟨F, st, he⟩ := saturated h
  have hn : t ≤ Fintype.card I := by
    by_contra! lt
    obtain ⟨x, hx⟩ := realizePattern st he univ (by rw [card_univ]; omega)
    exact (proof_iff_no_cover hc _ _).mp ⟨s, pr⟩ ⟨x, fun j hj => hx.2.1 j hj (subset_univ _)⟩
  by_contra! small
  have cost : s < 2 ^ t := Cslib.ForMathlib.Nat.lt_pow_of_mul_pow_lt small (by decide)
  obtain ⟨M, hM, fail⟩ := tree st hc hr room hn rfl pr cost
  obtain ⟨ρ, sm⟩ := switches ∅ (false, false) (by simp [scope]) M
    ((Nat.mul_le_mul_right _ hM).trans_lt small)
  exact fail _ sm (by simp) (by simp [scope]) (live_empty st he ρ)

/-- Fixed-range inequality exchange needs exponential size in the base
column count divided by its logarithm. These lifts already admit ordinary
mixed proofs. The two-round CG upper bound applies to the base alone. -/
public theorem coupled_flow_inequalities (k r : ℕ) (hr : 0 < r) :
    ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J),
      r ≤ Fintype.card I ∧
      Fintype.card I ≤ (r * (k + 1)) * (10 ^ 10 * (Nat.log 2 (Fintype.card I) + 2)) ∧
      Cubic H ∧ (¬ ∃ x, Cover H x) ∧ roundCG (roundCG (relaxation H)) = ∅ ∧
      (∃ s, Mixed (b := 1000 * Nat.clog 2 (Fintype.card I)) H ∅ ∅ s) ∧
      ∀ s, Proof (b := 1000 * Nat.clog 2 (Fintype.card I)) k H ∅ ∅ s → 2 ^ r ≤ s := by
  obtain ⟨I, J, fi, H, hn, size, cub, nc, cg, ex, d, surv, room⟩ :=
    coupled_flow_lift_family k r hr
  refine ⟨I, J, fi, H, hn, size, cub, nc, cg, ex, fun s pr => ?_⟩
  have lower := size_bound surv cub (by omega) room pr
  have le : 2 ^ r * 3 ^ (3 * r) ≤ 4 ^ (3 * r) := by
    rw [pow_mul, ← mul_pow, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  exact Nat.le_of_mul_le_mul_right (le.trans lower) (by positivity)

end
end Cslib.Logic.PL.CoupledFlow.SwitchedIndex.Inequality
