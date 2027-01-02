/-
Copyright (c) 2027 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.ResLP.Tseitin
import CslibFrontier.Logics.Propositional.ResLP.IndexSearch
import Mathlib.Tactic.Ring

/-!
# Quadratic symbol size for integer-line DAG Res(LP*)

This is an original lower bound in the integer-line model of [Hirsch and Sluch][HirschSluch2026],
§2.3. We count one per written line and one per variable with a nonzero coefficient in each
written atom. Variable indices, coefficients, constants and premise references can only add
to the printed size. The family has a linear number of literal occurrences at bounded width.

The search for a true atom or a defective vertex avoids charging repeated paths through the
same proof line. A small support permits a cheap search unless a hard search remains after
fixing it. We realize Index on sixteen addresses by a restriction of sixteen parallel ANDs.
Sam McGuire's real-protocol lifting result in `SpacedRealDegree` supplies the constant overhead.

## Main results

* `Cslib.Logic.PL.ResLP.Tseitin.exists_quadratic_symbol_lower_bound` gives a family of
  directly substituted Tseitin CNFs with a quadratic support and unary size lower bound.
  The result does not give a superpolynomial bound or a quadratic bound on line count.

## References

* [E. A. Hirsch and D. Sluch, *Eliminating rounding and tropical resolution*][HirschSluch2026]
-/

open Finset Cslib.Multigraph

noncomputable section

namespace Cslib.Logic.PL.ResLP.Tseitin

open Index

variable {V E A : Type} [Fintype E] [DecidableEq E] [DecidableEq A]
  (Q : A → Ineq ((E × Fin 16) × Bool))

private def value (i : A) (x : E → Fin 16) (y : E → Fin 16 → Bool) :=
  (scores Q).val i (raw x y)

omit [DecidableEq A] [DecidableEq E] in
private theorem separate (a : A) :
    ∃ l : (E → Fin 16) → ℝ, ∃ r : (E → Fin 16 → Bool) → ℝ,
      ∀ x y, value Q a x y = l x + r y := by
  let P := scores Q
  refine ⟨fun x => ∑ i, P.coeff a (i, false) * (decide (x i.1 = i.2) : Bool).toNat,
    fun y => P.const a + ∑ i, P.coeff a (i, true) * (y i.1 i.2).toNat, fun x y => ?_⟩
  unfold value Scores.val
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, raw, sum_add_distrib, P]
  ring

private def touched (L : Finset A) : Finset E :=
  L.biUnion fun a => ((Q a).coeff.support.image fun i => i.1.1)

omit [DecidableEq A] [Fintype E] in
private theorem touched_le (L : Finset A) :
    (touched Q L).card ≤ ∑ a ∈ L, (Q a).coeff.support.card :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

omit [DecidableEq A] in
private theorem depends (L : Finset A) (x : E → Fin 16) (y : E → Fin 16 → Bool)
    (a : E → Fin 16) (b : E → Fin 16 → Bool)
    (agree : ∀ e ∈ touched Q L, a e = x e ∧ b e = y e) :
    ∀ i ∈ L, value Q i a b = value Q i x y := by
  intro i hi
  unfold value Scores.val
  congr 1
  refine sum_congr rfl ?_
  rintro ⟨⟨e, j⟩, s⟩ _
  by_cases h : ((e, j), s) ∈ (Q i).coeff.support
  · obtain ⟨l, r⟩ := agree e (mem_biUnion.mpr ⟨i, hi, mem_image.mpr ⟨_, h, rfl⟩⟩)
    cases s <;> simp [raw, l, r]
  · simp [scores, Finsupp.notMem_support_iff.mp h]

omit [Fintype E] [DecidableEq A] in
private theorem many_wires {n k : ℕ} (D : ℕ → Finset A)
    (many : k ≤ #((range n).filter fun i => k < (touched Q (D i)).card)) :
    k ^ 2 ≤ symbols Q D n := by
  let B := (range n).filter fun i => k < (touched Q (D i)).card
  calc
    k ^ 2 = k * k := sq k
    _ ≤ B.card * k := Nat.mul_le_mul_right _ many
    _ = ∑ _i ∈ B, k := by simp
    _ ≤ ∑ i ∈ B, ∑ a ∈ D i, (Q a).coeff.support.card := by
      exact sum_le_sum fun i hi => (mem_filter.mp hi).2.le.trans (touched_le Q (D i))
    _ ≤ symbols Q D n := by
      apply le_trans _ (Nat.le_add_left _ _)
      exact sum_le_sum_of_subset (filter_subset _ _)

variable [Fintype V] [DecidableEq V] {G : E → Sym2 V}

private theorem lower {n k : ℕ} (size : 10 ^ 18 * k ≤ Fintype.card V) (hk : 0 < k)
    (exp : Expands G) (deg : ∀ v, (incidence G v).card ≤ 120)
    (r : V) (D : ℕ → Finset A) (proof : Refutation (formula (copies G) r) Q D n) :
    k ^ 2 ≤ symbols Q D n := by
  by_cases long : k ^ 2 ≤ n
  · exact long.trans (Nat.le_add_right ..)
  let B := (range n).filter fun i => k < (touched Q (D i)).card
  by_cases many : k ≤ B.card
  · exact many_wires Q D many
  have bound : n ≤ 2 ^ (2 * k) := by
    rw [Nat.mul_comm, pow_mul]
    exact (le_of_not_ge long).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2)
  let χ := fun v => decide (v = r)
  obtain ⟨valid, i, hi, empty⟩ := translate Q proof
  have depth : 24000000 * k + 2 * k + 2 * B.card + 1 ≤ 25000000 * k := by omega
  have h := Search.route (bad G χ) (value Q) (separate Q) (d := 24000000 * k)
    _ _ raw valid (fun _ _ _ => rfl) (by
      intro L ax
      obtain ⟨sz, v, ok⟩ := ax
      refine ⟨sz, v, ?_⟩
      intro x y he
      apply ok
      rw [lookup]
      exact not_not.mp he) (by omega) bound B (by
      intro j hj out tree
      apply gap G χ (value Q) size exp deg (touched Q (D j)) _ (D j)
        (depends Q (D j)) depth tree
      exact le_of_not_gt fun h => out (mem_filter.mpr ⟨mem_range.mpr hj, h⟩)) i hi
  rw [empty] at h
  obtain ⟨p, hp, ok⟩ := h
  exact (empty_hard G χ (value Q) size hk exp ⟨p, hp.trans depth, ok⟩).elim
omit [DecidableEq E] in
private theorem preserve_cut (G : E → Sym2 V) (S : Finset V) :
    (edgeCut G S).card ≤ (edgeCut (copies G) S).card := by
  apply card_le_card_of_injOn (fun e => (e, (0 : Fin 16)))
  · intro e he
    obtain ⟨v, hv, w, hw, h⟩ := mem_edgeCut.mp he
    exact mem_edgeCut.mpr ⟨v, hv, w, hw, h⟩
  · exact fun _ _ _ _ h => (Prod.mk.inj h).1

omit [Fintype V] [DecidableEq E] in
private theorem degree (deg : ∀ v, (incidence G v).card ≤ 120) (v : V) :
    (incidence (copies G) v).card ≤ 1920 := by
  rw [incidence_copies, card_product, card_univ, Fintype.card_fin]
  have := deg v
  omega

private theorem scale {q k s : ℕ} (hq : 10 ^ 18 ≤ q) (hk : k = q / 10 ^ 18)
    (cost : k ^ 2 ≤ s) : q ^ 2 ≤ (2 * 10 ^ 18) ^ 2 * s := by
  have b : q ≤ 2 * 10 ^ 18 * k := by
    norm_num at hq hk ⊢
    omega
  calc
    q ^ 2 ≤ (2 * 10 ^ 18 * k) ^ 2 := Nat.pow_le_pow_left b 2
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ cost

/-- For every sufficiently large order there is a connected bounded-degree expander.
After direct AND substitution, every integer-line DAG Res(LP*) refutation for every
single charge has quadratic cost in line separators and printed variable occurrences,
hence also in unary symbols by `symbols_le_unary`. -/
public theorem exists_quadratic_symbol_lower_bound (q : ℕ) (hq : 10 ^ 18 ≤ q) :
    ∃ (F : Type) (_ : Fintype F) (_ : DecidableEq F) (G : F → Sym2 (Fin q)),
      Fintype.card F ≤ 1920 * q ∧ (∀ v, (incidence G v).card ≤ 1920) ∧
      (toSimpleGraph G).Connected ∧ Expands G ∧
      ∀ r : Fin q, ¬ (formula G r).Satisfiable ∧
        (formula G r).length ≤ q * 2 ^ 1920 * 2 ^ 1920 ∧
        (∀ c ∈ formula G r, c.length ≤ 3840) ∧
        ∀ (A : Type) [DecidableEq A] (Q : A → Ineq (F × Bool))
          (D : ℕ → Finset A) (n : ℕ), Refutation (formula G r) Q D n →
          q ^ 2 ≤ (2 * 10 ^ 18) ^ 2 * symbols Q D n := by
  classical
  have : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr (by norm_num at hq; omega)
  let R := RotationMap.expander (Fin q)
  let G := R.edgeEnds
  have deg : ∀ v, (incidence G v).card ≤ 120 := by
    intro v
    simpa using R.card_incidence_edgeEnds_le v
  obtain ⟨conn, exp, _⟩ := expander_data (V := Fin q)
  refine ⟨R.edges × Fin 16, inferInstance, inferInstance, copies G, ?_, degree deg, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    have h := R.card_edges_le
    simp only [Fintype.card_fin] at h
    omega
  · refine (connected_toSimpleGraph_iff _).mpr ⟨inferInstance, ?_⟩
    intro S ne proper
    apply card_pos.mp
    exact (card_pos.mpr (((connected_toSimpleGraph_iff _).mp conn).2 S ne proper)).trans_le
      (preserve_cut G S)
  · intro S small
    exact (exp S small).trans (Nat.mul_le_mul_left _ (preserve_cut G S))
  intro r
  have sz := formula_size r (degree deg)
  rw [Fintype.card_fin] at sz
  refine ⟨unsat _ _, sz.1, sz.2, ?_⟩
  intro A _ Q D n pr
  apply scale hq (k := q / 10 ^ 18) rfl
  exact lower Q (by rw [Fintype.card_fin]; exact Nat.mul_div_le q (10 ^ 18))
    (Nat.div_pos hq (by decide)) exp deg r D pr

-- At this order the explicit bound already forces two unary symbols per vertex.
example :
    ∃ (F : Type) (_ : Fintype F) (_ : DecidableEq F)
      (G : F → Sym2 (Fin (8 * 10 ^ 36))),
      ∀ (I : Type) [DecidableEq I] (table : I → Ineq (F × Bool))
        (lines : ℕ → Finset I) (n : ℕ), Refutation (formula G 0) table lines n →
        2 * (8 * 10 ^ 36) ≤ unary table lines n := by
  obtain ⟨F, ft, de, g, _, _, _, _, hard⟩ :=
    exists_quadratic_symbol_lower_bound (8 * 10 ^ 36) (by norm_num)
  refine ⟨F, ft, de, g, fun I _ table lines n pr => ?_⟩
  obtain ⟨_, _, _, h⟩ := hard 0
  have bound := h I table lines n pr
  apply le_trans _ (symbols_le_unary table lines n)
  norm_num at bound ⊢
  omega

end Cslib.Logic.PL.ResLP.Tseitin
