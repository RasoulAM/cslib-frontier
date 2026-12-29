/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CuttingPlanes.SetMessage
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A one-way clique-coloring proof using only the subset rank

This upper construction is original to this library. It does not use the
lifting theorem of [DeRezendeVinyals2025, Theorem 11].

For each clique witness the sender selects a k-set of vertices whose
*edges* are all forced: for each such edge e, a clique clause fails on the
graph missing only e. A valid witness yields such a set from its clique.
For an impossible witness every single-edge deletion is rejected, so a
default k-set works. The receiver decodes the lexicographic rank. We
transfer the forced edges to the receiver using the equality of the
communicated digits and refute against the coloring clauses.

The size measure counts cutting-planes lines. As in the lower bound,
all valid side-local inequalities are permitted. The two private
function families and semantic validation are uncharged.
-/

namespace Cslib.Logic.PL.CuttingPlanes.Local
open BitString BitString.Graph Circuits Circuits.Clique Finset
noncomputable section

variable {n k c g : ℕ}

private def missing (e : Fin (edgeCount n)) : BitString (edgeCount n) :=
  fun i => decide (i ≠ e)

private theorem choose_set (hk : k ≤ n) (q : Pick n k) :
    ∃ S : KSet n k, ∀ e, ofFinset S.val e = true →
      (CNF.clique n k).eval (Sum.elim (missing e) q) ≠ true := by
  classical
  let E := fun e => !(CNF.clique n k).eval (Sum.elim (missing e) q)
  have pick : clique n k E = true := by
    by_cases sat : ∃ x, (CNF.clique n k).eval (Sum.elim x q) = true
    · obtain ⟨x, hx⟩ := sat
      obtain ⟨mem, dist, _⟩ := (CNF.eval_clique_eq_true_iff _).mp hx
      refine (CNF.exists_eval_clique_iff E).mp ⟨q, (CNF.eval_clique_eq_true_iff _).mpr
        ⟨mem, dist, fun u v lt i j ne hu hv => ?_⟩⟩
      change E _ = true
      simp only [E, Bool.not_eq_true', Bool.eq_false_iff]
      intro h
      have forced := ((CNF.eval_clique_eq_true_iff _).mp h).2.2 u v lt i j ne hu hv
      simp [missing] at forced
    · obtain ⟨U, _, _, card⟩ := exists_subsuperset_card_eq
        (empty_subset (univ : Finset (Fin n))) (Nat.zero_le k) (by simpa using hk)
      apply le_antisymm (Bool.le_true _)
      rw [← clique_ofFinset card]
      exact clique_le_clique (fun i => by
        have h : E i = true := by
          simp only [E, Bool.not_eq_true', Bool.eq_false_iff]
          exact fun bad => sat ⟨_, bad⟩
        rw [h]
        exact Bool.le_true _)
  obtain ⟨S, hS⟩ := clique_eq_true_iff.mp pick
  refine ⟨⟨S, hS.card_eq⟩, fun e he => ?_⟩
  have yes := contains_iff_isClique.mpr hS.isClique ((edgeEquiv n).symm e) (of_decide_eq_true he)
  simpa [E] using yes

section Force
variable {A B V : Type} {Γ : Set (Ineq V)} {σ : A → B → V → Bool}
    {s : ℕ} {u : A → B → ℤ}

private theorem demand (ok : Complete Γ σ) (haveU : Fact Γ σ s u)
    (p : A → Bool) (q : B → Bool) (fail : ∀ a b, p a = true → q b = false → u a b < 0) :
    Fact Γ σ (s + 5) (fun a b => (q b).toInt - (p a).toInt) := by
  obtain ⟨i, hi⟩ := ok.left p
  obtain ⟨j, hj⟩ := ok.right q
  refine haveU.force ok (Ineq.nonneg j + Ineq.leOne i + Ineq.contra)
    (fun x y => by simp [Ineq.slack, hi, hj, sub_eq_add_neg]) ?_ ?_
  · intro a b
    cases p a <;> cases q b <;> decide
  · intro a b bad
    exact fail a b (by cases hp : p a <;> cases hq : q b <;> simp [hp, hq] at bad ⊢)
      (by cases hp : p a <;> cases hq : q b <;> simp [hp, hq] at bad ⊢)

private theorem reject (ok : Complete Γ σ) (haveU : Fact Γ σ s u)
    (q : B → Bool) (fail : ∀ a b, q b = true → u a b < 0) :
    Fact Γ σ (s + 5) (fun _ b => -(q b).toInt) := by
  obtain ⟨i, hi⟩ := ok.right q
  refine haveU.force ok (Ineq.leOne i + Ineq.contra)
    (fun x y => by simp [Ineq.slack, hi]) ?_ ?_
  · intro a b
    cases q b <;> decide
  · intro a b bad
    exact fail a b (by cases hq : q b <;> simp [hq] at bad ⊢)

private theorem consequence {G : Ineq V} (mem : G ∈ Γ) :
    Fact Γ σ 1 (fun x y => G.slack (σ x y)) := ⟨_, .hyp mem, fun _ _ => rfl⟩

end Force

variable (send : Pick n k → BitString g)

private def needs (e : Fin (edgeCount n)) (C : Clause (Fin (edgeCount n) ⊕ Fin k × Fin n))
    (q : Pick n k) : Bool := !C.eval (Sum.elim (missing e) q)

private theorem clique_line (c : ℕ) (e : Fin (edgeCount n)) (C)
    (mem : C ∈ CNF.clique n k) :
    Fact (system c send) sample 6
      (fun q y => (y.edges e).toInt - (needs e C q).toInt) := by
  let L : Ineq (Vars n k c g) :=
    (C.toIneq.relabel (Sum.map id Sum.inl)).relabel (Sum.map id Sum.inl)
  have input : L ∈ system c send :=
    .inl (.inl ⟨_, .inl ⟨_, CNF.toIneq_mem_toIneqs mem, rfl⟩, rfl⟩)
  apply demand (complete c send) (consequence input) (needs e C) (fun y => y.edges e)
  intro q y bad miss
  apply sub_neg.mpr
  apply lt_of_not_ge
  change ¬ L.Holds (sample q y)
  simp only [L, Ineq.holds_relabel, sample, Sum.elim_comp_map, Sum.elim_comp_inl,
    Function.comp_id, Clause.holds_toIneq_iff]
  intro valid
  have wrong : C.eval (Sum.elim (missing e) q) = true := by
    obtain ⟨⟨i | i, b⟩, hi, val⟩ := (Clause.eval_eq_true_iff _ _).mp valid
    · obtain rfl := CNF.eq_true_of_mem_clique mem hi
      have ne : i ≠ e := by
        intro eq
        simp [eq, miss] at val
      exact (Clause.eval_eq_true_iff _ _).mpr ⟨_, hi, by simp [missing, ne]⟩
    · exact (Clause.eval_eq_true_iff _ _).mpr ⟨_, hi, val⟩
  simp [needs, wrong] at bad

private def badColor (C : Clause (Fin (edgeCount n) ⊕ Fin n × Fin c)) (y : Side n c g) :=
  !C.eval (Sum.elim y.edges y.colors)

private theorem color_line (C) (mem : C ∈ CNF.coloring n c) :
    Fact (system c send) sample 6 (fun _ y => -(badColor C y).toInt) := by
  let L : Ineq (Vars n k c g) :=
    (C.toIneq.relabel (Sum.map id Sum.inl)).relabel (Sum.map id Sum.inr)
  have input : L ∈ system c send :=
    .inl (.inr ⟨_, .inl ⟨_, CNF.toIneq_mem_toIneqs mem, rfl⟩, rfl⟩)
  apply reject (complete c send) (consequence input) (badColor C)
  intro q y bad
  apply sub_neg.mpr
  apply lt_of_not_ge
  change ¬ L.Holds (sample q y)
  simp only [L, Ineq.holds_relabel, sample, Sum.elim_comp_map, Sum.elim_comp_inl,
    Sum.elim_comp_inr, Function.comp_id, Clause.holds_toIneq_iff]
  simpa [badColor] using bad

private theorem penalty {U : Type} (T : Finset U) (v : U → Bool) :
    (∑ i ∈ T, -(v i).toInt) ≤ 0 := by
  refine sum_nonpos fun i _ => ?_
  cases v i <;> decide

private theorem clear {U : Type} (T : Finset U) (v : U → Bool)
    (ok : 0 ≤ ∑ i ∈ T, -(v i).toInt) (i) (hi : i ∈ T) : v i = false := by
  by_contra! h
  have neg := sum_neg' (s := T) (f := fun i => -(v i).toInt)
    (fun j _ => by cases v j <;> decide) ⟨i, hi, by simp [h]⟩
  exact neg.not_ge ok

private theorem require_edge (c : ℕ) (e : Fin (edgeCount n)) (p : Pick n k → Bool)
    (necessary : ∀ q, p q = true → (CNF.clique n k).eval (Sum.elim (missing e) q) ≠ true) :
    Fact (system c send) sample (3 + #(CNF.clique n k).toFinset * 7 + 5)
      (fun q y => (y.edges e).toInt - (p q).toInt) := by
  have ok := complete c send
  have total := Fact.sum ok (CNF.clique n k).toFinset _
    (fun C h => clique_line send c e C (List.mem_toFinset.mp h))
  apply demand ok total p (fun y => y.edges e)
  intro q y yes no
  simp only [no, Bool.toInt_false, zero_sub]
  apply lt_of_not_ge
  intro hit
  apply necessary q yes
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro C hC
  have h := clear _ (fun C => needs e C q) hit C (List.mem_toFinset.mpr hC)
  simpa [needs] using h

/-- An edge of the decoded set missing from the graph. -/
private def absent (hk : k ≤ n) (e : Fin (edgeCount n))
    (y : Side n c (digits n k)) : Bool :=
  ofFinset (decode hk y.word).val e && !y.edges e

/-- Line count for a single transferred edge demand. -/
private def edgeCost (n k : ℕ) :=
  3 + #(CNF.clique n k).toFinset * 7 + 5 + (2 * bitCost n k + 6) + 1 + 5

private theorem edge_line (hk : k ≤ n) (c : ℕ) (D : Pick n k → KSet n k)
    (ok : ∀ q e, ofFinset (D q).val e = true →
      (CNF.clique n k).eval (Sum.elim (missing e) q) ≠ true) (e : Fin (edgeCount n)) :
    Fact (system c (encode ∘ D)) sample (edgeCost n k)
      (fun _ y => -(absent hk e y).toInt) := by
  have left := require_edge (encode ∘ D) c e (fun q => ofFinset (D q).val e)
    (fun q => ok q e)
  have both := left.add (set_edge_equal D hk c e).1
  apply reject (complete _ _) both (absent hk e)
  intro q y hit
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp hit
  have miss : y.edges e = false := by simpa using b
  simp only [a, miss, Bool.toInt_true, Bool.toInt_false]
  omega

/-- Jointly charging all coloring and missing-edge penalties gives a
contradiction, since a k-clique cannot be c-colored when c is smaller. -/
private theorem impossible (hk : k ≤ n) (hc : c < k) (y : Side n c (digits n k)) :
    (∑ e, -(absent hk e y).toInt) +
      (∑ C ∈ (CNF.coloring n c).toFinset, -(badColor C y).toInt) < 0 := by
  by_contra! h
  have le := penalty univ (fun e => absent hk e y)
  have le' := penalty (CNF.coloring n c).toFinset (fun C => badColor C y)
  have good : (graph y.edges).Colorable c := by
    refine (CNF.exists_eval_coloring_iff _).mp ⟨y.colors, (CNF.eval_eq_true_iff _ _).mpr ?_⟩
    intro C hC
    have := clear _ (fun C => badColor C y) (by linarith : 0 ≤
      ∑ C ∈ (CNF.coloring n c).toFinset, -(badColor C y).toInt) C (List.mem_toFinset.mpr hC)
    simpa [badColor] using this
  have sub (e) : ofFinset (decode hk y.word).val e ≤ y.edges e := by
    have he := clear univ (fun e => absent hk e y) (by linarith) e (mem_univ _)
    unfold absent at he
    cases i : ofFinset (decode hk y.word).val e <;> cases j : y.edges e <;> simp [i, j] at *
  have fail := clique_le_clique (k := k) sub
  rw [clique_ofFinset (decode hk y.word).property, (separates_clique hc).2 _ good] at fail
  exact absurd fail (by decide : ¬ true ≤ false)

/-- A polynomial line count in the two clause counts, the number of
edges, the number of vertices and the binary rank length. -/
private def setProofCost (n k c : ℕ) :=
  3 + edgeCount n * (edgeCost n k + 1) + (3 + #(CNF.coloring n c).toFinset * 7) + 1 + 4

private theorem count_clique (n k : ℕ) :
    #(CNF.clique n k).toFinset ≤ k + (k * (k * n) + k * (k * (n * n))) := by
  let f : Fin k ⊕ (Fin k × Fin k × Fin n) ⊕ (Fin k × Fin k × Fin n × Fin n) →
      Clause (Fin (edgeCount n) ⊕ Fin k × Fin n)
    | .inl u => CNF.cliqueMemberClause n u
    | .inr (.inl (u, v, i)) => CNF.cliqueDistinctClause u v i
    | .inr (.inr (u, v, i, j)) => if h : i ≠ j then CNF.cliqueEdgeClause u v h else []
  suffices #(CNF.clique n k).toFinset ≤ #(univ : Finset (Fin k ⊕
      (Fin k × Fin k × Fin n) ⊕ (Fin k × Fin k × Fin n × Fin n))) by simpa using this
  refine card_le_card_of_surjOn f ?_
  intro C hC
  rcases CNF.mem_clique.mp (List.mem_toFinset.mp hC) with ⟨u, rfl⟩ |
    ⟨u, v, _, i, rfl⟩ | ⟨u, v, _, i, j, h, rfl⟩
  · exact ⟨.inl u, mem_univ _, rfl⟩
  · exact ⟨.inr (.inl (u, v, i)), mem_univ _, rfl⟩
  · exact ⟨.inr (.inr (u, v, i, j)), mem_univ _, by simp [f, h]⟩

private theorem count_colors (n c : ℕ) :
    #(CNF.coloring n c).toFinset ≤ n + (n * (c * c) + c * (n * n)) := by
  let f : Fin n ⊕ (Fin n × Fin c × Fin c) ⊕ (Fin c × Fin n × Fin n) →
      Clause (Fin (edgeCount n) ⊕ Fin n × Fin c)
    | .inl i => CNF.colorVertexClause c i
    | .inr (.inl (i, a, b)) => CNF.colorUniqueClause i a b
    | .inr (.inr (a, i, j)) => if h : i ≠ j then CNF.colorEdgeClause a h else []
  suffices #(CNF.coloring n c).toFinset ≤ #(univ : Finset (Fin n ⊕
      (Fin n × Fin c × Fin c) ⊕ (Fin c × Fin n × Fin n))) by simpa using this
  refine card_le_card_of_surjOn f ?_
  intro C hC
  rcases CNF.mem_coloring.mp (List.mem_toFinset.mp hC) with ⟨i, rfl⟩ |
    ⟨i, a, b, _, rfl⟩ | ⟨a, i, j, h, rfl⟩
  · exact ⟨.inl i, mem_univ _, rfl⟩
  · exact ⟨.inr (.inl (i, a, b)), mem_univ _, rfl⟩
  · exact ⟨.inr (.inr (a, i, j)), mem_univ _, by simp [f, h.ne]⟩

/-- Uniform degree-six bound on the number of cutting-planes lines. -/
private theorem setProofCost_le (hk : k ≤ n) (hc : c ≤ n) :
    setProofCost n k c ≤ 2048 * (n + 1) ^ 6 := by
  have a : #(CNF.clique n k).toFinset ≤ n + (n * (n * n) + n * (n * (n * n))) :=
    (count_clique n k).trans (by gcongr)
  have b : #(CNF.coloring n c).toFinset ≤ n + (n * (n * n) + n * (n * n)) :=
    (count_colors n c).trans (by gcongr)
  have e : edgeCount n ≤ n ^ 2 := (edgeCount_eq_choose n).trans_le (Nat.choose_le_pow _ _)
  have d : digits n k ≤ n := Nat.clog_le_of_le_pow (Nat.choose_le_two_pow _ _)
  unfold setProofCost edgeCost bitCost readCost
  calc
    _ ≤ 3 + n ^ 2 * (3 + (n + (n * (n * n) + n * (n * (n * n)))) * 7 + 5 +
        (2 * (6 + 2 * (2 * (3 + n * 5) + 9) + 512 * (n + 1) ^ 2) + 6) + 1 + 5 + 1) +
        (3 + (n + (n * (n * n) + n * (n * n))) * 7) + 1 + 4 := by gcongr
    _ ≤ _ := by
      ring_nf
      omega

/-- At the binary length of the rank of one k-subset, one-way links
suffice for a short syntactic CP refutation in the local helper model.
This bounds the line count, without a charge for the private functions.
Only the link bits are communicated. -/
public theorem clique_set_upper (hk : k ≤ n) (hc : c < k) :
    ∃ D : Pick n k → KSet n k,
      RefutableInSize (system c (encode ∘ D)) (2048 * (n + 1) ^ 6) := by
  choose D ok using choose_set hk
  let msg := encode ∘ D
  have full := complete c msg
  have edges := Fact.sum full univ _ (fun e _ => edge_line hk c D ok e)
  have colors := Fact.sum full (CNF.coloring n c).toFinset _
    (fun C h => color_line msg C (List.mem_toFinset.mp h))
  refine ⟨D, RefutableInSize.mono ?_ (setProofCost_le hk (hc.le.trans hk))⟩
  rw [card_univ, Fintype.card_fin] at edges
  exact (edges.add colors).refute full (fun _ y => impossible hk hc y)

-- The rank of a seven-subset of sixteen vertices uses 14 bits. Seven
-- separate vertex labels of four bits each would use 28 bits.
private example : ∃ send : Pick 16 7 → BitString 14,
    RefutableInSize (system 6 send) (2048 * 17 ^ 6) := by
  rw [show 14 = digits 16 7 by unfold digits; decide]
  obtain ⟨D, proof⟩ := clique_set_upper (by decide : 7 ≤ 16) (by decide : 6 < 7)
  exact ⟨encode ∘ D, proof⟩

end
end Cslib.Logic.PL.CuttingPlanes.Local
