/-
Copyright (c) 2027 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.ResLP
public import CslibFrontier.Logics.Propositional.ResLP.Routing
import CslibFrontier.Foundations.Data.List.Counting
import Mathlib.Tactic.IntervalCases

/-!
# Superlinear Res(LP) symbol size on directly substituted Tseitin CNFs

For arbitrarily large graph orders `N`, a connected expander has a linear-size CNF
after direct AND substitution. Every DAG Res(LP) refutation has size at least
`Ω(N ^ (3/2) / log³ N)`. This original result uses only the lines and their nonzero
variable occurrences. The bound also applies to unary size by `ResLP.symbols_le_unary`.
It gives neither a superpolynomial bound nor this many inference steps.

The proof translates the syntax of [Hirsch and Sluch][HirschSluch2026], §2.3,
into local tests. It uses a correlated extension of the restriction method of
[Kane and Williams][KaneWilliams2016], §3. Thresholds on an expander with layered
routing must pay for a surviving nonlocal test. The internal relaxation allows
arbitrary real scores. The last step removes unused labels before charging the
supports to the written proof.

## Main results

* `Cslib.Logic.PL.ResLP.Tseitin.exists_symbol_lower_bound`: connected expanders,
  direct two-bit substitution and a simultaneous support-size lower bound.

## References

* [E. A. Hirsch and D. Sluch, *Eliminating rounding and tropical resolution*][HirschSluch2026]
* [D. Kane and R. Williams, threshold circuit lower bounds][KaneWilliams2016]
-/

open Finset
noncomputable section

open Cslib.Multigraph Cslib.Circuits.Boolean.WeightedThreshold

namespace Cslib.Logic.PL.ResLP.Tseitin

variable {V F : Type}

/-- Distribute a positive product into two clauses. A negated product
contributes two negative literals to the same clause. -/
@[expose] public def expandClause : Clause F → CNF (F × Bool)
  | [] => [[]]
  | (e, true)::xs =>
      (expandClause xs).map (fun c => ((e, false), true)::c) ++
      (expandClause xs).map (fun c => ((e, true), true)::c)
  | (e, false)::xs =>
      (expandClause xs).map (fun c => ((e, false), false)::((e, true), false)::c)

/-- Direct substitution evaluates the original clause on the AND values. -/
public theorem eval_expand (x : Bits F) (c : Clause F) :
    CNF.eval x (expandClause c) = Clause.eval (andBits x) c := by
  induction c with
  | nil => rfl
  | cons l xs ih =>
    have aux (e : F × Bool) (b : Bool) (L : CNF (F × Bool)) :
        CNF.eval x (L.map fun c => (e, b)::c) = ((x e == b) || CNF.eval x L) := by
      cases h : x e <;> cases b <;>
        simp [CNF.eval, List.all_map, Clause.eval_cons, h, Function.comp_def]
    obtain ⟨e, b⟩ := l
    cases b
    · have a := aux (e, false) false ((expandClause xs).map fun c => ((e, true), false)::c)
      rw [List.map_map, aux, ih] at a
      simp only [Function.comp_def] at a
      rw [expandClause, a, Clause.eval_cons, Literal.eval_mk]
      simp only [andBits]
      cases x (e, false) <;> cases x (e, true) <;> rfl
    · rw [expandClause, CNF.eval_append, aux, aux, ih, Clause.eval_cons, Literal.eval_mk]
      simp only [andBits]
      cases x (e, false) <;> cases x (e, true) <;> cases Clause.eval (andBits x) xs <;> rfl

lemma expand_card (c : Clause F) : (expandClause c).length ≤ 2 ^ c.length := by
  induction c with
  | nil => simp [expandClause]
  | cons l xs ih =>
    obtain ⟨e, b⟩ := l
    cases b <;>
      simp only [expandClause, List.length_cons, List.length_append, List.length_map, pow_succ] <;>
      omega

lemma expand_width {c : Clause F} {d : Clause (F × Bool)}
    (hd : d ∈ expandClause c) : d.length ≤ 2 * c.length := by
  induction c generalizing d with
  | nil => simp [expandClause] at hd; simp [hd]
  | cons l xs ih =>
    obtain ⟨e, b⟩ := l
    cases b
    · obtain ⟨r, h, rfl⟩ := List.mem_map.mp hd
      simp only [List.length_cons]; have := ih h; omega
    · rw [expandClause, List.mem_append] at hd
      rcases hd with h|h
      · obtain ⟨r, e, rfl⟩ := List.mem_map.mp h
        have := ih e; simp only [List.length_cons]; omega
      · obtain ⟨r, e, rfl⟩ := List.mem_map.mp h
        have := ih e; simp only [List.length_cons]; omega

variable [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]

/-- Tseitin with one charged vertex and a direct substitution of two fresh bits
per edge. Parallel edges keep distinct pairs. A loop has no incidence. -/
@[expose] public def formula (G : F → Sym2 V) (r : V) : CNF (F × Bool) :=
  (CNF.tseitinFormula G (fun v => decide (v = r))).flatMap expandClause

/-- The two-bit substitution preserves the single-charge contradiction. -/
public theorem unsat (G : F → Sym2 V) (r : V) : ¬ (formula G r).Satisfiable := by
  rintro ⟨x, h⟩
  have one : parityOn univ (fun v => decide (v = r)) = true := by
    simp [parityOn, filter_eq']
  apply CNF.not_satisfiable_tseitinFormula (ends := G) one
  exact ⟨andBits x, (CNF.eval_eq_true_iff ..).mpr fun c hc => by
    rw [← eval_expand]; exact (CNF.eval_flatMap_eq_true_iff ..).mp h c hc⟩

/-- At fixed degree, expansion preserves bounded width and linear clause count. -/
public theorem formula_size {G : F → Sym2 V} (r : V) {d : ℕ}
    (deg : ∀ v, (incidence G v).card ≤ d) :
    (formula G r).length ≤ Fintype.card V * 2 ^ d * 2 ^ d ∧
    ∀ c ∈ formula G r, c.length ≤ 2 * d := by
  constructor
  · exact (List.length_flatMap_le (k := 2 ^ d) fun c hc =>
      (expand_card c).trans (Nat.pow_le_pow_right (by decide)
        (CNF.length_le_of_mem_tseitinFormula deg hc))).trans
        (Nat.mul_le_mul_right _ (CNF.length_tseitinFormula_le deg))
  · intro c hc
    obtain ⟨a, ma, e⟩ := List.mem_flatMap.mp hc
    exact (expand_width e).trans
      (Nat.mul_le_mul_left _ (CNF.length_le_of_mem_tseitinFormula deg ma))

theorem input_holds {G : F → Sym2 V} {r : V} {c : Clause (F × Bool)}
    (hc : c ∈ formula G r) :
    ∃ v, ∀ x, parityOn (incidence G v) (andBits x) = decide (v = r) → c.toIneq.Holds x := by
  obtain ⟨a, ma, e⟩ := List.mem_flatMap.mp hc
  obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.mp ma
  refine ⟨v, fun x h => (Clause.holds_toIneq_iff ..).mpr ?_⟩
  have he : CNF.eval x (expandClause a) = true := by
    rw [eval_expand]
    exact (CNF.eval_eq_true_iff ..).mp ((CNF.eval_parityOnEq_eq_true_iff ..).mpr h) a hv
  exact (CNF.eval_eq_true_iff ..).mp he c e

end Cslib.Logic.PL.ResLP.Tseitin

namespace Cslib.Logic.PL.ResLP.Tseitin

variable {V F A : Type} [DecidableEq F] [DecidableEq A]

variable [Fintype F] (Q : A → Ineq (F × Bool))

/-- Real affine scores of the integer atoms, with the bound moved to the left. -/
@[expose] public def scores : Scores F A where
  coeff a i := (Q a).coeff i
  const a := -((Q a).bound : ℝ)

omit [DecidableEq F] [DecidableEq A] in
theorem eval_scores (a : A) (z : Bits F) :
    (scores Q).val a z = ((Q a).lhs z : ℝ) - (Q a).bound := by
  rw [Scores.val, Ineq.lhs_eq_sum, sub_eq_neg_add]
  simp only [scores, Int.cast_sum, Int.cast_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  cases z i <;> simp

omit [DecidableEq F] [DecidableEq A] in
theorem holds (a : A) (z : Bits F) :
    0 ≤ (scores Q).val a z ↔ (Q a).Holds z := by
  rw [eval_scores, sub_nonneg, Ineq.Holds]
  exact_mod_cast Iff.rfl

omit [DecidableEq F] [DecidableEq A] in
theorem combination (b : A) (s : Finset ℕ) (a : ℕ → A) (w : ℕ → ℕ)
    (den : ℕ) (pos : 0 < den) (eq : den • Q b = ∑ j ∈ s, w j • Q (a j)) (x : Bits F) :
    (scores Q).val b x = ∑ j ∈ s, ((w j : ℝ)/den) * (scores Q).val (a j) x := by
  have he := congrArg (fun I : Ineq (F × Bool) => I.lhs x) eq
  have hb := congrArg Ineq.bound eq
  simp only [Ineq.lhs_nsmul, Ineq.lhs_sum] at he
  simp only [Ineq.bound_nsmul, Ineq.bound_sum] at hb
  have e : (den : ℝ) * ((Q b).lhs x : ℝ) = ∑ j ∈ s, (w j : ℝ) * ((Q (a j)).lhs x : ℝ) :=
    by exact_mod_cast he
  have f : (den : ℝ) * ((Q b).bound : ℝ) = ∑ j ∈ s, (w j : ℝ) * ((Q (a j)).bound : ℝ) :=
    by exact_mod_cast hb
  have hd : (den : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hd
  rw [eval_scores, mul_sub, e, f,← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun j _ => by rw [eval_scores]; field_simp

variable [Fintype V] [DecidableEq V] {G : F → Sym2 V} {r : V}
theorem initial {L : Finset A} (h : Axiom (formula G r) Q L) :
    input G r (scores Q).val L := by
  cases h with
  | clause a c hc eq =>
    obtain ⟨v, hv⟩ := input_holds hc
    exact ⟨by simp, v, fun x he => ⟨a, mem_singleton_self _, (holds ..).mpr (eq.symm ▸ hv x he)⟩⟩
  | lower a i eq =>
    refine ⟨by simp, r, fun x _ => ⟨a, mem_singleton_self _, ?_⟩⟩
    rw [holds, eq]; exact Ineq.holds_nonneg ..
  | upper a i eq =>
    refine ⟨by simp, r, fun x _ => ⟨a, mem_singleton_self _, ?_⟩⟩
    rw [holds, eq]; exact Ineq.holds_leOne ..
  | split a b i lo hi =>
    refine ⟨by simpa using card_insert_le a ({b} : Finset A), r, ?_⟩
    intro x _
    cases h : x i
    · refine ⟨b, by simp, ?_⟩
      rw [holds, hi, Ineq.Holds, Ineq.lhs_mk_single, h]
      change (0 : ℤ) ≤ -1 * false.toInt
      decide
    · exact ⟨a, by simp, by simp [holds, lo, Ineq.Holds, h]⟩

/-- Interpret every step of a syntactic refutation in the affine relaxation. -/
public theorem translate {D : ℕ → Finset A} {n : ℕ}
    (proof : Refutation (formula G r) Q D n) : Refutes G r (scores Q) D n := by
  refine ⟨?_, proof.endLine⟩
  intro i hi
  cases proof.steps i hi with
  | ax ax => exact .inl (initial Q ax)
  | weak j lt sub => exact .inr (.inl ⟨j, lt,.inl sub⟩)
  | drop j lt a c pos past =>
    refine .inr (.inl ⟨j, lt,.inr ⟨a, past.le, ?_⟩⟩)
    intro x
    change (scores Q).val a x < 0
    rw [← not_le, holds, Ineq.Holds, Ineq.lhs_eq_sum]
    simpa [c] using pos
  | add ctx b s u a w den pos past eq result =>
    refine .inr (.inr ⟨b, by rw [result]; simp, s, u, a, (fun j => (w j : ℝ)/den), ?_,
      combination Q b s a w den pos eq⟩)
    intro j hj
    refine ⟨(past j hj).1, by positivity, ?_⟩
    rw [(past j hj).2, result]
    exact insert_subset_insert _ (subset_insert ..)

end Cslib.Logic.PL.ResLP.Tseitin

namespace Cslib.Logic.PL.ResLP.Tseitin

variable {V F A : Type} [DecidableEq F] [DecidableEq A]
  {Q : A → Ineq (F × Bool)} {φ : CNF (F × Bool)} {D : ℕ → Finset A} {n : ℕ}

/-- The labels written in the first `n` lines. -/
def used (D : ℕ → Finset A) (n : ℕ) : Finset A := (range n).biUnion D

/-- The lines of a proof over the labels it writes. -/
def shrink (D : ℕ → Finset A) (n i : ℕ) : Finset (used D n) :=
  (D i).subtype (· ∈ used D n)

lemma sub_used {i : ℕ} (hi : i < n) : D i ⊆ used D n :=
  subset_biUnion_of_mem D (mem_range.2 hi)

lemma mem_shrink {i : ℕ} {a : used D n} : a ∈ shrink D n i ↔ (a : A) ∈ D i := mem_subtype

lemma subtype_insert {U L : Finset A} {a : A} (ha : a ∈ U) :
    (insert a L).subtype (· ∈ U) = insert ⟨a, ha⟩ (L.subtype (· ∈ U)) := by
  ext x; simp [Subtype.ext_iff]

lemma subtype_single {U : Finset A} {a : A} (ha : a ∈ U) :
    ({a} : Finset A).subtype (· ∈ U) = {⟨a, ha⟩} := by
  ext x; simp [Subtype.ext_iff]

/-- A refutation stays one over the finitely many labels it writes. -/
theorem restrict (pr : Refutation φ Q D n) :
    Refutation φ (fun a : used D n => Q a) (shrink D n) n := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have sub := sub_used (D := D) hi
    cases pr.steps i hi with
    | ax ax =>
      refine .ax ?_
      unfold shrink
      generalize D i = L at ax sub ⊢
      cases ax with
      | clause a c m eq =>
        rw [subtype_single (sub (mem_singleton_self a))]; exact .clause _ c m eq
      | lower a v eq => rw [subtype_single (sub (mem_singleton_self a))]; exact .lower _ v eq
      | upper a v eq => rw [subtype_single (sub (mem_singleton_self a))]; exact .upper _ v eq
      | split a b v lo up =>
        rw [subtype_insert (sub (mem_insert_self ..)), subtype_single (sub (by simp))]
        exact .split _ _ v lo up
    | weak j lt s => exact .weak j lt fun x hx => mem_shrink.2 (s (mem_shrink.1 hx))
    | drop j lt a c pos past =>
      have ha := sub_used (lt.trans hi) (past ▸ mem_insert_self a (D i))
      refine .drop j lt ⟨a, ha⟩ c pos ?_
      unfold shrink
      rw [past, subtype_insert ha]
    | add ctx b s u a w den pos past eq result =>
      have hb : b ∈ used D n := sub (result ▸ mem_insert_self b ctx)
      have ha (j) (hj : j ∈ s) : a j ∈ used D n :=
        sub_used ((past j hj).1.trans hi) ((past j hj).2 ▸ mem_insert_self _ _)
      let a' (j : ℕ) : used D n := if h : a j ∈ used D n then ⟨a j, h⟩ else ⟨b, hb⟩
      have e (j) (hj : j ∈ s) : a' j = ⟨a j, ha j hj⟩ := by simp [a', ha j hj]
      refine .add (ctx.subtype (· ∈ used D n)) ⟨b, hb⟩ s u a' w den pos
        (fun j hj => ⟨(past j hj).1, ?_⟩) ?_ ?_
      · unfold shrink
        rw [(past j hj).2, e j hj, subtype_insert]
      · rw [eq]
        exact sum_congr rfl fun j hj => by rw [e j hj]
      · unfold shrink
        rw [result, subtype_insert]
  · obtain ⟨i, hi, e⟩ := pr.endLine
    exact ⟨i, hi, by ext x; simp [shrink, e]⟩

omit [DecidableEq F] in
/-- Restricting the labels keeps every written line. -/
lemma symbols_restrict :
    symbols (fun a : used D n => Q a) (shrink D n) n = symbols Q D n := by
  unfold symbols
  congr 1
  exact sum_congr rfl fun i hi => sum_subtype_of_mem (fun a => (Q a).coeff.support.card)
    fun _ h => sub_used (mem_range.1 hi) h

omit [DecidableEq F] [DecidableEq A] in
lemma wires_written [Fintype F] [Fintype A] (Q : A → Ineq (F × Bool)) (D : ℕ → Finset A)
    (n : ℕ) (cover : ∀ a, ∃ i < n, a ∈ D i) : n + (scores Q).wires ≤ symbols Q D n := by
  classical
  let m := fun a => (Q a).coeff.support.card
  have eq (i : ℕ) : ∑ a ∈ D i, m a = ∑ a, if a ∈ D i then m a else 0 := by
    rw [←sum_filter, filter_mem_eq_inter, univ_inter]
  unfold symbols
  change _ ≤ n + ∑ i ∈ range n, ∑ a ∈ D i, m a
  simp_rw [eq]
  rw [sum_comm]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro a _
  have sup : ltfSupport ((scores Q).coeff a) = (Q a).coeff.support := by
    ext x; simp [scores]
  rw [sup]
  obtain ⟨i, hi, ma⟩ := cover a
  have p := single_le_sum (s := range n)
    (f := fun i => if a ∈ D i then m a else 0)
    (fun i _ => Nat.zero_le _) (mem_range.mpr hi)
  simpa only [ite_eq_left ma] using p

variable [Fintype F] [Fintype V] [DecidableEq V]

theorem hard_size {r : ℕ} {G : F → Sym2 V} (hard : Hard G r) {v : V}
    (pr : Refutation (formula G v) Q D n) : 2 ^ (3 * r) ≤ 8 * symbols Q D n := by
  rw [← symbols_restrict]
  refine (hard v _ (shrink D n) n (translate _ (restrict pr))).trans
    (Nat.mul_le_mul_left 8 (wires_written _ _ n fun a => ?_))
  obtain ⟨i, hi, m⟩ := mem_biUnion.1 a.property
  exact ⟨i, mem_range.1 hi, mem_shrink.2 m⟩

end Cslib.Logic.PL.ResLP.Tseitin

namespace Cslib.Logic.PL.ResLP.Tseitin

private lemma compare_size {N r s : ℕ} (lo : 2 ^ (2 * r) ≤ N)
    (hi : N ≤ factor * r ^ 2 * 2 ^ (2 * r)) (pay : 2 ^ (3 * r) ≤ 8 * s) :
    N ^ 3 ≤ (64 * factor ^ 3) * (Nat.log 2 N) ^ 6 * s ^ 2 := by
  have lg : r ≤ Nat.log 2 N :=
    (show r ≤ 2 * r by omega).trans (Nat.le_log_of_pow_le (by decide) lo)
  calc N ^ 3 ≤ (factor * r ^ 2 * 2 ^ (2 * r)) ^ 3 := Nat.pow_le_pow_left hi _
    _ = factor ^ 3 * (r ^ 6 * (2 ^ (3 * r)) ^ 2) := by
      rw [mul_pow, mul_pow,←pow_mul,←pow_mul,←pow_mul]
      ring
    _ ≤ factor ^ 3 * ((Nat.log 2 N) ^ 6 * (8 * s) ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left lg 6) (Nat.pow_le_pow_left pay 2))
    _ = _ := by ring

/-- Bounded-degree expanding graphs of unbounded order with linear clause
count and a simultaneous support-size bound for all directly substituted
single-charge Tseitin refutations on those graphs. -/
public theorem exists_symbol_lower_bound :
    ∃ C : ℕ, 0 < C ∧ ∀ N₀ : ℕ,
      ∃ (V F : Type) (_ : Fintype V) (_ : DecidableEq V)
        (_ : Fintype F) (_ : DecidableEq F) (G : F → Sym2 V),
      let N := Fintype.card V
      N₀ < N ∧ Fintype.card F ≤ 122 * N ∧
      (∀ v, (incidence G v).card ≤ 600) ∧ (toSimpleGraph G).Connected ∧ Expands G ∧
      ∀ r : V, ¬ (formula G r).Satisfiable ∧
        (formula G r).length ≤ N * 2 ^ 600 * 2 ^ 600 ∧
        (∀ c ∈ formula G r, c.length ≤ 1200) ∧
        ∀ (A : Type) [DecidableEq A] (Q : A → Ineq (F × Bool))
          (D : ℕ → Finset A) (n : ℕ), Refutation (formula G r) Q D n →
          N ^ 3 ≤ C * (Nat.log 2 N) ^ 6 * (symbols Q D n) ^ 2 := by
  refine ⟨64 * factor ^ 3 + 1, Nat.succ_pos _, ?_⟩
  intro N₀
  obtain ⟨V, F, fv, dv, fe, G, lo, hi, num, deg, conn, exp, hard⟩ := family (N₀ + 1) (by omega)
  let : Fintype V := fv
  let : Fintype F := fe
  let : DecidableEq V := dv
  let : DecidableEq F := Classical.typeDecidableEq F
  refine ⟨V, F, fv, dv, fe, Classical.typeDecidableEq F, G,
    (Nat.lt_two_pow_self (n := N₀)).trans_le ((Nat.pow_le_pow_right (by decide)
      (show N₀ ≤ 2 * (N₀ + 1) by omega)).trans lo), num, deg, conn, exp, ?_⟩
  intro r
  have sz := formula_size r deg
  refine ⟨unsat G r, sz.1, sz.2, ?_⟩
  intro A _ Q D n pr
  exact (compare_size lo hi (hard_size hard pr)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))

end Cslib.Logic.PL.ResLP.Tseitin

namespace Cslib.Logic.PL.ResLP.Tseitin.Sample

def sample : CNF (Unit × Bool) :=
  expandClause [((), true)] ++ expandClause [((), false)]

def table (a : Fin 4) : Ineq (Unit × Bool) :=
  match a.val with
  | 0 => Clause.toIneq [(((), false), true)]
  | 1 => Clause.toIneq [(((), true), true)]
  | 2 => Clause.toIneq [(((), false), false), (((), true), false)]
  | _ => Ineq.contra

def line (i : ℕ) : Finset (Fin 4) := if i < 4 then {⟨i%4, Nat.mod_lt _ (by decide)⟩} else ∅

example : Refutation sample table line 5 := by
  refine ⟨?_, 4, by decide, rfl⟩
  intro i hi
  interval_cases i
  · exact .ax (.clause 0 [(((), false), true)] (by decide) rfl)
  · exact .ax (.clause 1 [(((), true), true)] (by decide) rfl)
  · exact .ax (.clause 2 [(((), false), false), (((), true), false)] (by decide) rfl)
  · refine .add ∅ 3 (range 3) id (fun j => ⟨j%4, Nat.mod_lt _ (by decide)⟩)
      (fun _ => 1) 1 (by decide) ?_ ?_ rfl
    · intro j hj
      rw [mem_range] at hj
      exact ⟨hj, by simp [line, show j < 4 by omega]⟩
    · rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
      apply Ineq.ext
      · ext ⟨_, b⟩
        cases b <;> norm_num [table, Clause.toIneq, Finsupp.single_apply]
      · norm_num [table, Clause.toIneq]
  · exact .drop 3 (by decide) 3 rfl (by change (0 : ℤ) < 1; decide) rfl

end Cslib.Logic.PL.ResLP.Tseitin.Sample
