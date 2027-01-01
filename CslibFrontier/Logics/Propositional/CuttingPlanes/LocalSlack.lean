/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CuttingPlanes
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Cutting planes over two local helper families

We track actual lines by their slack on the product of two local function
graphs. Copy constraints need not hold on this product. If an inequality
is valid on the product it can be obtained by adding two local hypotheses.
The rounding lemma derives Boolean implications from bounds on this product.
Neither input type needs to be finite: the slack of one fixed line is bounded
by its coefficients. Threshold tests on compared integers give arbitrary
lookups on small natural numbers, as sums of threshold differences.
-/

namespace Cslib.Logic.PL.CuttingPlanes.Local
open Finset
noncomputable section

variable {A B V : Type} {Γ Δ : Set (Ineq V)} {σ : A → B → V → Bool}
    {s t : ℕ} {u v : A → B → ℤ}

/-- The hypothesis interface for the proof simulation. -/
public structure Complete (Γ : Set (Ineq V)) (σ : A → B → V → Bool) : Prop where
  /-- All valid affine inequalities on the product have short proofs. -/
  valid : ∀ L : Ineq V, (∀ a b, L.Holds (σ a b)) → DerivableInSize Γ L 3
  /-- Each private predicate on the first input has a wire. -/
  left : ∀ f : A → Bool, ∃ i, ∀ a b, σ a b i = f a
  /-- Each private predicate on the second input has a wire. -/
  right : ∀ f : B → Bool, ∃ i, ∀ a b, σ a b i = f b

/-- A line of a CP proof whose slack on the independent assignments is f. -/
@[expose] public def Fact (Γ : Set (Ineq V)) (σ : A → B → V → Bool)
    (s : ℕ) (f : A → B → ℤ) :=
  ∃ L, DerivableInSize Γ L s ∧ ∀ a b, L.slack (σ a b) = f a b

public theorem Complete.mono (h : Complete Γ σ) (sub : Γ ⊆ Δ) : Complete Δ σ := by
  refine ⟨fun L ok => ?_, h.left, h.right⟩
  obtain ⟨ls, pr, mem, cost⟩ := h.valid L ok
  exact ⟨ls, pr.mono sub, mem, cost⟩

public theorem Fact.mono (h : Fact Γ σ s u) (le : s ≤ t) : Fact Γ σ t u := by
  obtain ⟨L, pr, eq⟩ := h
  exact ⟨L, pr.mono le, eq⟩

public theorem Fact.weaken (h : Fact Γ σ s u) (sub : Γ ⊆ Δ) : Fact Δ σ s u := by
  obtain ⟨L, ⟨ls, pr, mem, cost⟩, eq⟩ := h
  exact ⟨L, ⟨ls, pr.mono sub, mem, cost⟩, eq⟩

public theorem Fact.congr (h : Fact Γ σ s u) (eq : ∀ a b, u a b = v a b) : Fact Γ σ s v :=
  (show u = v from funext fun a => funext (eq a)) ▸ h

public theorem Fact.add (h : Fact Γ σ s u) (g : Fact Γ σ t v) :
    Fact Γ σ (s + t + 1) (fun a b => u a b + v a b) := by
  obtain ⟨L, p, a⟩ := h
  obtain ⟨M, q, b⟩ := g
  exact ⟨_, p.add q, fun x y => by rw [Ineq.slack_add, a, b]⟩

public theorem Fact.zero (h : Complete Γ σ) : Fact Γ σ 3 (fun _ _ => 0) :=
  ⟨0, h.valid _ (by simp [Ineq.Holds]), by simp [Ineq.slack]⟩

public theorem Fact.scale (h : Fact Γ σ s u) (ok : Complete Γ σ) (d : ℕ) :
    Fact Γ σ (s + 3) (fun x y => (d : ℤ) * u x y) := by
  by_cases hd : d = 0
  · subst d
    simpa using (Fact.zero ok).mono (by omega : 3 ≤ s + 3)
  obtain ⟨L, pr, eq⟩ := h
  refine ⟨_, (pr.smul d (by omega)).mono (by omega), fun x y => ?_⟩
  dsimp only
  rw [← eq x y]
  simp only [Ineq.slack, Ineq.lhs_nsmul, Ineq.bound_nsmul, nsmul_eq_mul, mul_sub]

public theorem Fact.sum {ι : Type} (ok : Complete Γ σ) (S : Finset ι) (f : ι → A → B → ℤ)
    (h : ∀ i ∈ S, Fact Γ σ s (f i)) :
    Fact Γ σ (3 + #S * (s + 1)) (fun a b => ∑ i ∈ S, f i a b) := by
  choose L pr val using fun i : S => h i i.property
  have proof := (ok.valid 0 (by simp [Ineq.Holds])).add_sum S.attach fun i _ => pr i
  rw [card_attach] at proof
  refine ⟨_, proof, fun a b => ?_⟩
  simp only [zero_add, Ineq.slack_sum, val]
  exact sum_attach S fun i => f i a b

public theorem Fact.refute (h : Fact Γ σ s u) (ok : Complete Γ σ)
    (bad : ∀ a b, u a b < 0) : RefutableInSize Γ (s + 4) := by
  obtain ⟨L, pr, eq⟩ := h
  have neg := ok.valid (Ineq.contra - L) (fun a b => by
    have e := Ineq.lhs_add (σ a b) (Ineq.contra - L) L
    rw [sub_add_cancel, Ineq.lhs_contra] at e
    rw [Ineq.Holds, Ineq.bound_sub, Ineq.bound_contra]
    have := eq a b
    have := bad a b
    unfold Ineq.slack at *
    omega)
  simpa [RefutableInSize, add_comm L] using pr.add neg

/-- Pay once for a line before using it arbitrarily many times. -/
public theorem Fact.save (h : Fact Γ σ s u)
    (next : ∀ Δ, Γ ⊆ Δ → Fact Δ σ 1 u → Fact Δ σ t v) : Fact Γ σ (s + t) v := by
  obtain ⟨L, ⟨ls, pr, mem, len⟩, eq⟩ := h
  obtain ⟨F, proof, val⟩ := next (insert L Γ) (Set.subset_insert _ _)
    ⟨L, .hyp (Set.mem_insert_self _ _), eq⟩
  obtain ⟨tail, ht, hm, cost⟩ := proof.extend pr (by
    rintro _ (rfl | old)
    · exact .inr mem
    · exact .inl old)
  exact ⟨F, ⟨_, ht, hm, by
    rw [List.length_append]
    omega⟩, val⟩

/-- A line which is negative whenever a Boolean difference is negative
yields that difference by adding a valid inequality and rounding once. -/
public theorem Fact.force (h : Fact Γ σ s u)
    (ok : Complete Γ σ) (G : Ineq V) (eq : ∀ a b, G.slack (σ a b) = v a b)
    (lo : ∀ a b, -1 ≤ v a b) (bad : ∀ a b, v a b < 0 → u a b < 0) :
    Fact Γ σ (s + 5) v := by
  obtain ⟨L, pr, val⟩ := h
  -- The slack of `L` is below this bound on every Boolean assignment.
  let d := 1 + (L.coeff.sum fun _ z => z.natAbs) + L.bound.natAbs
  have hd : 0 < d := by
    unfold d
    omega
  let T := d • G - (d - 1) • Ineq.contra
  have valid (a b) : (T - L).Holds (σ a b) := by
    have bound : u a b < (d : ℤ) := by
      have le : L.lhs (σ a b) ≤ L.coeff.sum fun _ z => |z| := by
        rw [Ineq.lhs_eq_finsuppSum]
        exact sum_le_sum fun i _ => by cases e : σ a b i <;> simp [e, le_abs_self]
      have := neg_le_abs L.bound
      rw [← val a b, Ineq.slack]
      unfold d
      push_cast
      omega
    have step : u a b ≤ (d : ℤ) * v a b + (d - 1 : ℕ) := by
      by_cases neg : v a b < 0
      · have := lo a b
        rw [show v a b = -1 by omega, mul_neg_one]
        have := bad a b neg
        omega
      have := mul_nonneg (Int.natCast_nonneg d) (le_of_not_gt neg)
      omega
    have E := Ineq.lhs_add (σ a b) (T - L) L
    rw [sub_add_cancel] at E
    have H := Ineq.lhs_add (σ a b) T ((d - 1) • Ineq.contra)
    rw [show T + _ = _ from sub_add_cancel _ _, Ineq.lhs_nsmul, Ineq.lhs_nsmul,
      Ineq.lhs_contra, mul_zero] at H
    rw [Ineq.Holds, Ineq.bound_sub, show T.bound = _ from Ineq.bound_sub _ _,
      Ineq.bound_nsmul, Ineq.bound_nsmul, Ineq.bound_contra, nsmul_eq_mul, nsmul_eq_mul]
    rw [← val a b, ← eq a b] at step
    simp only [Ineq.slack, mul_sub] at step
    linarith
  have get := pr.add (ok.valid (T - L) valid)
  rw [add_comm, sub_add_cancel] at get
  have mul : T.coeff = (d : ℤ) • G.coeff := by
    ext i
    simp [T, smul_apply]
  have e : T.div d = G := by
    apply Ineq.div_eq_of mul
    · simp [T, mul_sub]
      omega
    · simp [T]
  exact ⟨_, by simpa [e] using get.div d hd (fun v => by
    rw [mul, smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _), eq⟩

/-- A comparison of two local integers certified in both directions. -/
@[expose] public def Equal (Γ : Set (Ineq V)) (σ : A → B → V → Bool)
    (s : ℕ) (f : A → ℤ) (g : B → ℤ) :=
  Fact Γ σ s (fun a b => f a - g b) ∧ Fact Γ σ s (fun a b => g b - f a)

variable {f : A → ℤ} {g : B → ℤ} {j : A → ℤ} {k : B → ℤ}

public theorem Equal.mono (h : Equal Γ σ s f g) (le : s ≤ t) : Equal Γ σ t f g :=
  ⟨h.1.mono le, h.2.mono le⟩

public theorem Equal.weaken (h : Equal Γ σ s f g) (sub : Γ ⊆ Δ) : Equal Δ σ s f g :=
  ⟨h.1.weaken sub, h.2.weaken sub⟩

public theorem Equal.add (h : Equal Γ σ s f g) (h' : Equal Γ σ t j k) :
    Equal Γ σ (s + t + 1) (fun x => f x + j x) (fun y => g y + k y) :=
  ⟨(h.1.add h'.1).congr (by intros; dsimp; omega),
   (h.2.add h'.2).congr (by intros; dsimp; omega)⟩

public theorem Equal.sub (h : Equal Γ σ s f g) (h' : Equal Γ σ t j k) :
    Equal Γ σ (s + t + 1) (fun x => f x - j x) (fun y => g y - k y) :=
  ⟨(h.1.add h'.2).congr (by intros; dsimp; omega),
   (h.2.add h'.1).congr (by intros; dsimp; omega)⟩

public theorem Equal.scale (h : Equal Γ σ s f g) (ok : Complete Γ σ) (d : ℕ) :
    Equal Γ σ (s + 3) (fun x => d * f x) (fun y => d * g y) :=
  ⟨(h.1.scale ok d).congr (by simp [mul_sub]), (h.2.scale ok d).congr (by simp [mul_sub])⟩

public theorem Equal.sum {ι : Type} (ok : Complete Γ σ) (S : Finset ι)
    (f : ι → A → ℤ) (g : ι → B → ℤ) (h : ∀ i ∈ S, Equal Γ σ s (f i) (g i)) :
    Equal Γ σ (3 + #S * (s + 1)) (fun x => ∑ i ∈ S, f i x) (fun y => ∑ i ∈ S, g i y) := by
  constructor
  · exact (Fact.sum ok S _ (fun i hi => (h i hi).1)).congr (by simp [sum_sub_distrib])
  · exact (Fact.sum ok S _ (fun i hi => (h i hi).2)).congr (by simp [sum_sub_distrib])

/-- Pay once for both directions of a comparison before using it arbitrarily many
times in the derivation of another comparison. -/
public theorem Equal.save (h : Equal Γ σ s f g)
    (next : ∀ Δ, Γ ⊆ Δ → Equal Δ σ 1 f g → Equal Δ σ t j k) : Equal Γ σ (s + (s + t)) j k := by
  have keep {w : A → B → ℤ} (out : ∀ Δ, Γ ⊆ Δ → Equal Δ σ 1 f g → Fact Δ σ t w) :
      Fact Γ σ (s + (s + t)) w :=
    h.1.save fun Δ sub a => (h.2.weaken sub).save fun Θ inc b =>
      out Θ (sub.trans inc) ⟨a.weaken inc, b⟩
  exact ⟨keep fun Δ sub e => (next Δ sub e).1, keep fun Δ sub e => (next Δ sub e).2⟩

/-- Comparison with a threshold on the two sides. -/
public theorem Equal.test (h : Equal Γ σ s f g) (ok : Complete Γ σ) (d : ℤ)
    (p : A → Bool) (q : B → Bool)
    (hp : ∀ x, p x = true ↔ d ≤ f x) (hq : ∀ y, q y = true ↔ d ≤ g y) :
    Equal Γ σ (s + 5) (fun x => (p x).toInt) (fun y => (q y).toInt) := by
  obtain ⟨i, hi⟩ := ok.left p
  obtain ⟨l, hl⟩ := ok.right q
  constructor
  · refine h.1.force ok (Ineq.nonneg i + Ineq.leOne l + Ineq.contra)
      (fun x y => by simp [Ineq.slack, hi, hl, sub_eq_add_neg]) ?_ ?_
    · intro x y
      dsimp only
      cases p x <;> cases q y <;> decide
    · intro x y
      have h₁ := hp x
      have h₂ := hq y
      dsimp only
      cases e : p x <;> cases e' : q y <;> simp [e, e'] at h₁ h₂ ⊢
      omega
  · refine h.2.force ok (Ineq.nonneg l + Ineq.leOne i + Ineq.contra)
      (fun x y => by simp [Ineq.slack, hi, hl, sub_eq_add_neg]) ?_ ?_
    · intro x y
      dsimp only
      cases p x <;> cases q y <;> decide
    · intro x y
      have h₁ := hp x
      have h₂ := hq y
      dsimp only
      cases e : p x <;> cases e' : q y <;> simp [e, e'] at h₁ h₂ ⊢
      omega

private theorem map_sum (f : ℕ → ℕ) {d a : ℕ} (h : a < d) :
    (∑ i ∈ range d, (f i : ℤ) * ((decide (i ≤ a)).toInt -
      (decide (i + 1 ≤ a)).toInt)) = f a := by
  rw [sum_eq_single a]
  · simp
  · intro j _ ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · simp [lt.le, show j + 1 ≤ a from lt]
    · simp [gt.not_ge, show ¬ j + 1 ≤ a by omega]
  · exact fun miss => (miss (mem_range.mpr h)).elim

/-- An arbitrary lookup on a small integer in the two local computations. -/
public theorem Equal.lookup {x : A → ℕ} {y : B → ℕ}
    (h : Equal Γ σ s (fun a => (x a : ℤ)) (fun b => (y b : ℤ)))
    (ok : Complete Γ σ) (f : ℕ → ℕ) {d : ℕ} (hx : ∀ a, x a < d) (hy : ∀ b, y b < d) :
    Equal Γ σ (3 + d * (2 * s + 15)) (fun a => (f (x a) : ℤ)) (fun b => (f (y b) : ℤ)) := by
  have cmp (i : ℕ) := h.test ok i (fun a => decide (i ≤ x a)) (fun b => decide (i ≤ y b))
    (by simp) (by simp)
  have both := Equal.sum ok (range d) _ _
    (fun i _ => ((cmp i).sub (cmp (i + 1))).scale ok (f i))
  simp only [card_range, map_sum f (hx _), map_sum f (hy _)] at both
  exact both.mono (by nlinarith)

end
end Cslib.Logic.PL.CuttingPlanes.Local
