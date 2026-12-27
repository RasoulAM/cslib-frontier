/-
Copyright (c) 2026 Evelyn Mitchell, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evelyn Mitchell, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Fin.AddFlip
public import CslibFrontier.Foundations.Data.List.Product
public import CslibFrontier.Languages.SQL.QueryEquiv
-- `Cslib.ForMathlib.List.dedup_filter`
import CslibFrontier.Foundations.Data.List.Dedup
-- `Fin.append_comp_castAdd` and `Fin.append_comp_natAdd`
import Cslib.Computability.Circuit.Composition

/-!
# Proved SQL query transformations

The rewrite laws of the select–project–join–union fragment, each at the strongest equivalence level
that holds (`Cslib.SQL.Query.Equiv`) and with the side conditions that strict evaluation needs.
Evaluation fails as soon as a predicate or projection fails on any row of its input, so a law that
changes the rows on which an expression is evaluated holds only when that evaluation cannot fail.
Its side condition is then the decidable safety check (`Expr.IsSafePredicate`, `Expr.IsSafe`) of
that expression, in the typing context of its input, which must be well-typed (`q.typeOf = some Γ`).
Laws that evaluate every expression on the same rows on both sides need no condition. The tests
show for each condition a concrete instance on which the law fails without it.

* Selections: merge into a conjunction (`Query.select_select`, the outer predicate safe), commute
  (`Query.select_comm`, both safe), move through a projection, as when a `WHERE` over a derived
  table moves into it with the projection substituted (`Query.select_project`, the projection safe),
  and push into either input of a join (`Query.select_join_left`, `Query.select_join_right`, the
  predicate and the join predicate safe); a `WHERE` over a cross join is an inner join
  (`Query.select_join_true`), and `WHERE TRUE` is the identity (`Query.select_true`).
* Projections: fusion by substitution (`Query.project_project`, the inner projection safe) and
  `SELECT *` (`Query.project_col`).
* `UNION ALL`: `WHERE` and `SELECT` lists distribute over it (`Query.select_unionAll`,
  `Query.project_unionAll`), it is associative (`Query.unionAll_assoc`), and it is commutative as a
  bag only (`Query.unionAll_comm`).
* Joins are commutative as bags, exchanging the blocks of columns of the predicate and the result
  through `finAddFlip` (`Query.join_comm`).
* `DISTINCT` is idempotent, absorbs a `UNION ALL` of a query with itself, and commutes with `WHERE`
  (`Query.distinct_distinct`, `Query.distinct_unionAll_self`, `Query.select_distinct`).

All laws are ordered equivalences except the two commutativity laws, which hold for bags only.

It adapts and redesigns the query laws of `sql_equiv` (revision `38030a6b`) by Evelyn Mitchell.
There, a `WHERE` predicate that failed on a row dropped that row, so filter laws needed no
conditions, and pushdown passed column names through derived tables; here a failure fails the
query, each law states the safety condition it needs, and moving a predicate across a derived
table or into a join is explicit substitution or renaming.

## Main results

* `Cslib.SQL.Query.select_select`, `Cslib.SQL.Query.select_comm`: selection merge and
  commutation.
* `Cslib.SQL.Query.select_project`: selection through a projection.
* `Cslib.SQL.Query.select_join_left`, `Cslib.SQL.Query.select_join_right`,
  `Cslib.SQL.Query.select_join_true`: predicate pushdown into joins.
* `Cslib.SQL.Query.select_true`: `WHERE TRUE` keeps every row.
* `Cslib.SQL.Query.project_project`, `Cslib.SQL.Query.project_col`: projection fusion and
  `SELECT *`.
* `Cslib.SQL.Query.select_unionAll`, `Cslib.SQL.Query.project_unionAll`,
  `Cslib.SQL.Query.unionAll_assoc`, `Cslib.SQL.Query.unionAll_comm`: `UNION ALL` laws.
* `Cslib.SQL.Query.join_comm`: join commutativity as bags.
* `Cslib.SQL.Query.distinct_distinct`, `Cslib.SQL.Query.distinct_unionAll_self`,
  `Cslib.SQL.Query.select_distinct`: `DISTINCT` laws.
* `Cslib.SQL.Query.eval_select_of_isSafePredicate`, `Cslib.SQL.Query.eval_join_of_isSafePredicate`:
  a safe `WHERE` or join predicate is a filter.
* `Cslib.SQL.Expr.IsSafePredicate.filterRows_eq_ok`, `Cslib.SQL.Expr.toOption_filterRows_map`,
  `Cslib.SQL.Expr.toOption_evalTruth_and`: what the laws need about `WHERE` on lists of rows.
-/

public section

namespace Cslib.SQL

variable {n m k l : ℕ}

namespace Expr

/-- A safe predicate never makes `WHERE` fail on conforming rows: it keeps the rows on which the
predicate is `TRUE`. -/
theorem IsSafePredicate.filterRows_eq_ok {Γ : Fin n → SqlType} {p : Expr n}
    (hp : p.IsSafePredicate Γ) {rs : List (Row n)} (hrs : ∀ r ∈ rs, r.Conforms Γ) :
    p.filterRows rs = .ok (rs.filter fun r => (p.evalTruth r).toOption = some .true) := by
  rw [← Except.toOption_eq_some_iff, toOption_filterRows, ite_eq_left fun r hr => by
    obtain ⟨t, ht⟩ := hp.exists_evalTruth_eq_ok (hrs r hr)
    simp [ht]]

/-- `TRUE` keeps every row. -/
@[simp] theorem filterRows_true (rs : List (Row n)) :
    (lit (.bool true)).filterRows rs = .ok rs := by
  rw [← Except.toOption_eq_some_iff, toOption_filterRows]
  simp [evalTruth, Datum.toTruth]

/-- `WHERE` on rows computed by `f` is `WHERE` on their sources with a predicate that reads
through `f`, followed by `f`. -/
theorem toOption_filterRows_map {p : Expr k} {p' : Expr n} {f : Row n → Row k}
    {rs : List (Row n)} (h : ∀ r ∈ rs, p.evalTruth (f r) = p'.evalTruth r) :
    (p.filterRows (rs.map f)).toOption = (p'.filterRows rs).toOption.map (List.map f) := by
  simp only [toOption_filterRows, List.forall_mem_map, List.filter_map]
  rw [if_congr (forall₂_congr fun r hr => by rw [h r hr]) rfl rfl]
  split_ifs
  exacts [congrArg (some ∘ List.map f) (List.filter_congr fun r hr => by simp [h r hr]), rfl]

/-- `c AND p` as a predicate: both sides are evaluated, and the truth value is their Kleene
conjunction. -/
theorem toOption_evalTruth_and (c p : Expr n) (r : Row n) :
    ((binary .and c p).evalTruth r).toOption =
      (c.evalTruth r).toOption.bind fun s => (p.evalTruth r).toOption.map (s ⊓ ·) := by
  simp only [evalTruth, eval_binary, evalBinOp]
  rcases c.eval r with _ | (_ | (_ | _ | (_ | _))) <;>
    rcases p.eval r with _ | (_ | (_ | _ | (_ | _))) <;> rfl

/-- `WHERE` on two lists one after the other is `WHERE` on their concatenation. -/
theorem toOption_filterRows_append (p : Expr n) (rs ss : List (Row n)) :
    (p.filterRows (rs ++ ss)).toOption =
      (p.filterRows rs).toOption.bind fun a => (p.filterRows ss).toOption.map (a ++ ·) := by
  simp only [toOption_filterRows, List.forall_mem_append, List.filter_append]
  by_cases h₁ : ∀ r ∈ rs, (p.evalTruth r).toOption.isSome <;>
    by_cases h₂ : ∀ r ∈ ss, (p.evalTruth r).toOption.isSome <;> simp +contextual [h₁, h₂]

/-- A `SELECT` list depends on the row only through the results of its expressions. -/
theorem evalRow_congr {es : Fin k → Expr n} {es' : Fin k → Expr m} {r : Row n} {r' : Row m}
    (h : ∀ i, (es i).eval r = (es' i).eval r') : evalRow es r = evalRow es' r' := by
  simp only [evalRow, h]

/-- A `SELECT` list of column references reindexes the row. -/
theorem evalRow_col_comp (ρ : Fin k → Fin n) (r : Row n) :
    evalRow (fun i => col (ρ i)) r = .ok (r ∘ ρ) :=
  evalRow_eq_ok_iff.mpr fun _ => rfl

end Expr

namespace Query

variable {S : DbSchema}

open Expr (col lit binary)
open Cslib.ForMathlib.Fin (append_comp_finAddFlip)

/-! ### Selections -/

/-- Selection merge: two successive `WHERE` clauses are one `WHERE` with their conjunction, when
the outer predicate is safe. The conjunction evaluates `p` on rows that the inner `WHERE` drops,
so an unsafe `p` could make only the right side fail. -/
theorem select_select {q : Query S n} {Γ : Fin n → SqlType} (hq : q.typeOf = some Γ)
    {p : Expr n} (hp : p.IsSafePredicate Γ) (c : Expr n) :
    Equiv .ordered (select p (select c q)) (select (binary .and c p) q) :=
  equiv_ordered_iff.mpr fun D hD => by
    simp only [eval_select]
    rcases h : q.eval D with _ | rs
    · rfl
    have hrs := conforms_of_eval_eq_ok hD hq h
    choose t ht using fun r (hr : r ∈ rs) => hp.exists_evalTruth_eq_ok (hrs r hr)
    have hcond : (∀ r ∈ rs, ((binary .and c p).evalTruth r).toOption.isSome) ↔
        ∀ r ∈ rs, (c.evalTruth r).toOption.isSome :=
      forall₂_congr fun r hr => by
        rcases hc : (c.evalTruth r).toOption <;> simp [Expr.toOption_evalTruth_and, hc, ht r hr]
    simp only [Except.ok_bind, Except.toOption_bind, Expr.toOption_filterRows c rs,
      Expr.toOption_filterRows (binary .and c p) rs, if_congr hcond rfl rfl]
    split_ifs with hC
    · rw [Option.bind_some, hp.filterRows_eq_ok fun r hr => hrs r (List.mem_filter.mp hr).1,
        Except.toOption_ok, List.filter_filter]
      refine congrArg some (List.filter_congr fun r hr => ?_)
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hC r hr)
      simp [Expr.toOption_evalTruth_and, hs, ht r hr, Truth.inf_eq_true_iff, Bool.and_comm]
    · rfl

/-- Selection commutation: two safe `WHERE` clauses may be applied in either order. -/
theorem select_comm {q : Query S n} {Γ : Fin n → SqlType} (hq : q.typeOf = some Γ)
    {p c : Expr n} (hp : p.IsSafePredicate Γ) (hc : c.IsSafePredicate Γ) :
    Equiv .ordered (select p (select c q)) (select c (select p q)) :=
  calc Equiv .ordered (select p (select c q)) (select (binary .and c p) q) :=
        select_select hq hp c
    Equiv .ordered _ (select (binary .and p c) q) :=
        Equiv.select_expr hq (Expr.Equiv.binary_comm (fun a b => by rw [evalBinOp_and_comm]) c p)
    Equiv .ordered _ (select c (select p q)) := (select_select hq hc p).symm

/-- Selection through a projection, or a `WHERE` over a derived table: filtering the rows of
`SELECT es FROM q` by `p` is filtering the rows of `q` by `p` with the projection substituted,
then projecting, when the projection is safe. The right side evaluates `es` only on the rows it
keeps, so an unsafe projection could make only the left side fail. -/
theorem select_project {q : Query S n} {Γ : Fin n → SqlType} (hq : q.typeOf = some Γ)
    {es : Fin k → Expr n} (hes : ∀ i, (es i).IsSafe Γ) (p : Expr k) :
    Equiv .ordered (select p (project es q)) (project es (select (p.subst es) q)) :=
  equiv_ordered_iff.mpr fun D hD => by
    simp only [eval_select, eval_project]
    rcases h : q.eval D with _ | rs
    · rfl
    choose! d hd using fun r (hr : r ∈ rs) =>
      Expr.exists_evalRow_eq_ok_iff.mpr fun i => (hes i).exists_eval_eq_ok
        (conforms_of_eval_eq_ok hD hq h r hr)
    simp only [Except.ok_bind, Except.toOption_bind, Except.mapM_eq_ok_map hd]
    rw [Expr.toOption_filterRows_map (p' := p.subst es) fun r hr => by
      simp only [Expr.evalTruth, Expr.eval_subst (Expr.evalRow_eq_ok_iff.mp (hd r hr))]]
    rcases hf : (p.subst es).filterRows rs with _ | rs'
    exacts [rfl, by simp [Except.mapM_eq_ok_map fun r hr =>
      hd r (Expr.mem_of_filterRows_eq_ok hf hr)]]

/-- A safe `WHERE` over a well-typed query is a filter of its rows. -/
theorem eval_select_of_isSafePredicate {q : Query S n} {Γ : Fin n → SqlType}
    (hq : q.typeOf = some Γ) {p : Expr n} (hp : p.IsSafePredicate Γ) {D : Database S}
    (hD : D.Conforms) :
    (select p q).eval D =
      (List.filter fun r => (p.evalTruth r).toOption = some .true) <$> q.eval D := by
  rw [eval_select]
  rcases h : q.eval D with e | rs
  · rfl
  · exact hp.filterRows_eq_ok (conforms_of_eval_eq_ok hD hq h)

/-- A join with a safe predicate over well-typed inputs filters the pairs of input rows, as
`Query.eval_join_eq_ok_of_forall` says, whenever both inputs succeed. -/
theorem eval_join_of_isSafePredicate {q₁ : Query S n} {q₂ : Query S m} {Γ : Fin n → SqlType}
    {Δ : Fin m → SqlType} (h₁ : q₁.typeOf = some Γ) (h₂ : q₂.typeOf = some Δ)
    {θ : Expr (n + m)} (hθ : θ.IsSafePredicate (Fin.append Γ Δ)) {D : Database S}
    (hD : D.Conforms) :
    (join θ q₁ q₂).eval D = (do
      let rs ← q₁.eval D
      let ss ← q₂.eval D
      return ((rs ×ˢ ss).filter fun (r, s) =>
          (θ.evalTruth (Fin.append r s)).toOption = some .true)
        |>.map fun (r, s) => Fin.append r s) := by
  rcases hrs : q₁.eval D with _ | rs <;> rcases hss : q₂.eval D with _ | ss <;>
    try solve | simp [eval_join, hrs, hss]
  exact eval_join_eq_ok_of_forall hrs hss fun r hr s hs => hθ.exists_evalTruth_eq_ok
    (Row.conforms_append_iff.mpr ⟨conforms_of_eval_eq_ok hD h₁ hrs r hr,
      conforms_of_eval_eq_ok hD h₂ hss s hs⟩)

/-- Filtering joined pairs by `Θ` and then by a predicate `P'` of the joined rows is filtering by
`Θ` the pairs that `P'` keeps. -/
private theorem filter_map_filter (Θ : Row n × Row m → Bool) (P' : Row (n + m) → Bool)
    (L : List (Row n × Row m)) :
    ((L.filter Θ).map fun (r, s) => Fin.append r s).filter P' =
      ((L.filter fun (r, s) => P' (Fin.append r s)).filter Θ).map fun (r, s) => Fin.append r s := by
  simp only [List.filter_map, List.filter_filter]
  exact congrArg (List.map _) (List.filter_congr fun _ _ => Bool.and_comm _ _)

/-- Predicate pushdown into the left input of a join: a safe predicate on the left columns may be
applied before the join, when the join predicate is safe too. Without safety the sides evaluate
the predicates on different rows: with an empty right input, the left side evaluates nothing
while the right side evaluates `p` on every left row. -/
theorem select_join_left {q₁ : Query S n} {q₂ : Query S m} {Γ : Fin n → SqlType}
    {Δ : Fin m → SqlType} (h₁ : q₁.typeOf = some Γ) (h₂ : q₂.typeOf = some Δ) {p : Expr n}
    (hp : p.IsSafePredicate Γ) {θ : Expr (n + m)} (hθ : θ.IsSafePredicate (Fin.append Γ Δ)) :
    Equiv .ordered (select (p.rename (Fin.castAdd m)) (join θ q₁ q₂))
      (join θ (select p q₁) q₂) :=
  Equiv.of_eval_eq fun D hD => by
    rw [eval_select_of_isSafePredicate (typeOf_join_eq_some.mpr ⟨Γ, Δ, h₁, h₂, hθ.1, rfl⟩)
        (Expr.IsSafePredicate.rename _ (by rwa [Fin.append_comp_castAdd])) hD,
      eval_join_of_isSafePredicate h₁ h₂ hθ hD,
      eval_join_of_isSafePredicate (typeOf_select_eq_some.mpr ⟨h₁, hp.1⟩) h₂ hθ hD,
      eval_select_of_isSafePredicate h₁ hp hD]
    simp only [map_bind, map_pure, bind_map_left, filter_map_filter,
      ← Cslib.ForMathlib.List.filter_product_left]
    exact bind_congr fun _ => bind_congr fun _ => congrArg (fun L => pure ((List.filter _ L).map _))
      (List.filter_congr fun ⟨_, _⟩ _ => decide_eq_decide.mpr <| by
        simp only [Expr.evalTruth, Expr.eval_rename_castAdd])

/-- Predicate pushdown into the right input of a join, under the same conditions as
`Query.select_join_left`. -/
theorem select_join_right {q₁ : Query S n} {q₂ : Query S m} {Γ : Fin n → SqlType}
    {Δ : Fin m → SqlType} (h₁ : q₁.typeOf = some Γ) (h₂ : q₂.typeOf = some Δ) {p : Expr m}
    (hp : p.IsSafePredicate Δ) {θ : Expr (n + m)} (hθ : θ.IsSafePredicate (Fin.append Γ Δ)) :
    Equiv .ordered (select (p.rename (Fin.natAdd n)) (join θ q₁ q₂))
      (join θ q₁ (select p q₂)) :=
  Equiv.of_eval_eq fun D hD => by
    rw [eval_select_of_isSafePredicate (typeOf_join_eq_some.mpr ⟨Γ, Δ, h₁, h₂, hθ.1, rfl⟩)
        (Expr.IsSafePredicate.rename _ (by rwa [Fin.append_comp_natAdd])) hD,
      eval_join_of_isSafePredicate h₁ h₂ hθ hD,
      eval_join_of_isSafePredicate h₁ (typeOf_select_eq_some.mpr ⟨h₂, hp.1⟩) hθ hD,
      eval_select_of_isSafePredicate h₂ hp hD]
    simp only [map_bind, map_pure, bind_map_left, filter_map_filter,
      ← Cslib.ForMathlib.List.filter_product_right]
    exact bind_congr fun _ => bind_congr fun _ => congrArg (fun L => pure ((List.filter _ L).map _))
      (List.filter_congr fun ⟨_, _⟩ _ => decide_eq_decide.mpr <| by
        simp only [Expr.evalTruth, Expr.eval_rename_natAdd])

/-- A `WHERE` over a cross join is an inner join `ON` the same predicate. Both evaluate the
predicate on every pair, so no condition is needed. -/
theorem select_join_true (θ : Expr (n + m)) (q₁ : Query S n) (q₂ : Query S m) :
    Equiv .ordered (select θ (join (lit (.bool true)) q₁ q₂)) (join θ q₁ q₂) :=
  Equiv.of_eval_eq fun D _ => by
    simp only [eval_select, eval_join, Expr.filterRows_true, bind_assoc, Except.ok_bind]

/-- `WHERE TRUE` keeps every row. -/
theorem select_true (q : Query S n) : Equiv .ordered (select (lit (.bool true)) q) q :=
  Equiv.of_eval_eq fun D _ => by
    simp only [eval_select, Expr.filterRows_true, Except.bind_ok]

/-! ### Projections -/

/-- Projection fusion: projecting twice is projecting once with the inner projection substituted,
when the inner projection is safe. The fused projection evaluates only the inner expressions that
the outer one uses, so an unsafe inner projection could make only the left side fail. -/
theorem project_project {q : Query S n} {Γ : Fin n → SqlType} (hq : q.typeOf = some Γ)
    {g : Fin k → Expr n} (hg : ∀ i, (g i).IsSafe Γ) (f : Fin l → Expr k) :
    Equiv .ordered (project f (project g q)) (project (fun j => (f j).subst g) q) :=
  equiv_ordered_iff.mpr fun D hD => by
    simp only [eval_project]
    rcases h : q.eval D with _ | rs
    · rfl
    choose! d hd using fun r (hr : r ∈ rs) =>
      Expr.exists_evalRow_eq_ok_iff.mpr fun i => (hg i).exists_eval_eq_ok
        (conforms_of_eval_eq_ok hD hq h r hr)
    simp only [Except.ok_bind, Except.mapM_eq_ok_map hd, List.mapM_map]
    exact Except.toOption_mapM_congr fun r hr => congrArg Except.toOption
      (Expr.evalRow_congr fun _ => (Expr.eval_subst (Expr.evalRow_eq_ok_iff.mp (hd r hr)) _).symm)

/-- `SELECT *`: projecting on every column in order is the identity. -/
theorem project_col (q : Query S n) : Equiv .ordered (project Expr.col q) q :=
  Equiv.of_eval_eq fun D _ => by
    rcases h : q.eval D with _ | rs
    exacts [by simp [eval_project, h],
      by simpa [eval_project, h] using Except.mapM_eq_ok_map (g := id) fun r _ =>
        Expr.evalRow_col_comp id r]

/-! ### `UNION ALL` -/

/-- `WHERE` distributes over `UNION ALL`. -/
theorem select_unionAll (p : Expr n) (q₁ q₂ : Query S n) :
    Equiv .ordered (select p (unionAll q₁ q₂)) (unionAll (select p q₁) (select p q₂)) := by
  refine equiv_ordered_iff.mpr fun D _ => ?_
  simp only [eval_select, eval_unionAll, bind_assoc, pure_bind, Except.toOption_bind,
    Expr.toOption_filterRows_append, Except.toOption_pure]
  -- The right side filters `q₁` before evaluating `q₂`; observed in `Option`, binds commute.
  exact congrArg (Option.bind _) (funext fun _ => by
    simpa only [Option.map_eq_bind, Function.comp_def] using Option.bind_comm _ _)

/-- A `SELECT` list distributes over `UNION ALL`. -/
theorem project_unionAll (es : Fin k → Expr n) (q₁ q₂ : Query S n) :
    Equiv .ordered (project es (unionAll q₁ q₂)) (unionAll (project es q₁) (project es q₂)) := by
  refine equiv_ordered_iff.mpr fun D _ => ?_
  simp only [eval_project, eval_unionAll, bind_assoc, pure_bind, List.mapM_append,
    Except.toOption_bind]
  -- The right side evaluates `q₂` after projecting `q₁`; observed in `Option`, binds commute.
  exact congrArg (Option.bind _) (funext fun _ => Option.bind_comm _ _)

/-- `UNION ALL` is associative. -/
theorem unionAll_assoc (q₁ q₂ q₃ : Query S n) :
    Equiv .ordered (unionAll (unionAll q₁ q₂) q₃) (unionAll q₁ (unionAll q₂ q₃)) :=
  Equiv.of_eval_eq fun D _ => by
    simp only [eval_unionAll, bind_assoc, pure_bind, List.append_assoc]

/-- `UNION ALL` is commutative as a bag. It is not as a list: the left input comes first. -/
theorem unionAll_comm (q₁ q₂ : Query S n) : Equiv .bag (unionAll q₁ q₂) (unionAll q₂ q₁) :=
  fun D _ => by
    simp only [eval_unionAll]
    rcases q₁.eval D with e | rs <;> rcases q₂.eval D with e' | ss
    exacts [.none, .none, .none, .some List.perm_append_comm]

/-! ### Joins -/

/-- Join commutativity: exchanging the inputs of a join, and the two blocks of columns of its
predicate and its result, gives the same bag of rows. The pairs are enumerated in another order,
so it is not an equality of lists. -/
theorem join_comm (θ : Expr (n + m)) (q₁ : Query S n) (q₂ : Query S m) :
    Equiv .bag (join θ q₁ q₂)
      (project (fun i => col (finAddFlip i)) (join (θ.rename finAddFlip) q₂ q₁)) := fun D _ => by
  simp only [eval_join, eval_project]
  rcases q₁.eval D with _ | rs <;> rcases q₂.eval D with _ | ss <;> try exact .none
  simp only [Except.ok_bind, Except.toOption_bind,
    Except.mapM_eq_ok_map fun t _ => Expr.evalRow_col_comp finAddFlip t, Except.toOption_ok]
  rw [show Option.bind _ (fun a => some (List.map (· ∘ finAddFlip) a)) =
      Option.map (List.map (· ∘ finAddFlip)) _ from Option.map_eq_bind.symm,
    ← Expr.toOption_filterRows_map (p := θ) fun t _ => by
      simp only [Expr.evalTruth, Expr.eval_rename]]
  refine EquivLevel.Rel.filterRows (ℓ := .bag) ?_ fun _ _ => rfl
  refine ((Cslib.ForMathlib.List.perm_map_swap_product ss rs).map _).symm.trans (List.Perm.of_eq ?_)
  simpa only [Row.product, List.map_map] using
    List.map_congr_left fun ⟨s, r⟩ _ => (append_comp_finAddFlip r s).symm

/-! ### `DISTINCT` -/

/-- `DISTINCT` is idempotent. -/
theorem distinct_distinct (q : Query S n) : Equiv .ordered (distinct (distinct q)) (distinct q) :=
  Equiv.of_eval_eq fun D _ => by
    simp only [eval_distinct, bind_assoc, pure_bind, List.dedup_idem]

/-- `DISTINCT` ignores the duplicates that `UNION ALL` of a query with itself creates. -/
theorem distinct_unionAll_self (q : Query S n) :
    Equiv .ordered (distinct (unionAll q q)) (distinct q) :=
  Equiv.of_eval_eq fun D _ => by
    rcases h : q.eval D with _ | rs <;>
      simp [eval_distinct, eval_unionAll, h, List.Subset.dedup_append_right (List.Subset.refl _)]

/-- `WHERE` commutes with `DISTINCT`. The left side evaluates `p` on one copy of each row and the
right side on every copy, but the copies are equal rows, so `p` has the same result, or fails, on
all of them, and no condition is needed. Both sides keep the last copy of each kept row. -/
theorem select_distinct (p : Expr n) (q : Query S n) :
    Equiv .ordered (select p (distinct q)) (distinct (select p q)) :=
  equiv_ordered_iff.mpr fun D _ => by
    rcases h : q.eval D with _ | rs <;>
      simp only [eval_select, eval_distinct, h, Except.error_bind, Except.ok_bind, pure_bind,
        Except.toOption_bind, Except.toOption_pure, Expr.toOption_filterRows, List.mem_dedup]
    split_ifs <;> simp [Cslib.ForMathlib.List.dedup_filter]

end Query

end Cslib.SQL
