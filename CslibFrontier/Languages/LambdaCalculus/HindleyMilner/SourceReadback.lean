/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.SourceTyping
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.PrincipalContext

/-!
# Recovering all source types from a shared run

For any typing, give the final job its prescribed result and the types of the
enclosing parameters. Choose one joint interpretation of all
source ports consistent with those types. At a let, use the principal scheme under
those parameters to choose an interpretation for the definition's job.
Independent uses in the caller keep their own specializations.

## Main results

* `Graph.records_of_valued` projects every joint valuation respecting the input and result.
* `Graph.readback_iff` characterizes the annotations of any correct set of views.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open LocallyNameless.Untyped

namespace Graph

universe u v

variable {Base : Type u} [DecidableEq Base] {X : Type v}
  {p q : Plan} {n job next i len : ℕ} {e : Expr} {env : List Binding}
  {Γ : List (Scheme Base X)} {Δ : List (Mono Base X)} {τ : ℕ → Mono Base X}
  {a : Mono Base X} {tr : Views} (correct : Views.Correct.{u, v} tr p n Base)

include correct in
private theorem region_view {r : Region}
    (get : (p.jobs n)[job]? = some (.abstract Δ.length r))
    (typed : Region.Types (types Base p) Δ r a) :
    ∃ τ, tr.Valued job (r.nodeCount + Δ.length) τ ∧
      τ 0 = Region.curry Δ a ∧ τ (2 * Δ.length) = a ∧
      Region.Annotated (types Base p) τ Δ Δ.length r := by
  obtain ⟨ρ, valid, res⟩ := correct.realize get (Region.abstract_iff.mpr typed)
  have ann := correct.annotated get valid
  obtain ⟨ok, eq⟩ := ann.unabstract res
  rw [Region.nodeCount_abstract] at valid
  exact ⟨ρ, valid, res, eq, ok⟩

include correct in
private theorem definition_view (ord : p.Ordered n 0) (ctx : Context p env Δ Γ)
    (eq : compile env Δ.length next e = some q) (part : Includes p next q.defs)
    (entry : p.defs[next + q.defs.length]? = some (.abstract Δ.length q.root))
    (checked : ∃ z, Region.Types (types Base p) Δ
      (.call (next + q.defs.length) Δ.length 0) z) :
    ∃ (s : Scheme Base X) (ρ : ℕ → Mono Base (X ⊕ ℕ)), s.Principal Γ e ∧
      tr.Describes (next + q.defs.length) Δ.length Δ s ∧
      tr.Valued (next + q.defs.length) (q.root.nodeCount + Δ.length) ρ ∧
      ρ 0 = Region.curry (Δ.map (Ty.subst free)) s.body ∧ ρ (2 * Δ.length) = s.body ∧
      Region.Annotated (types Base p) ρ (Δ.map (Ty.subst free)) Δ.length q.root := by
  obtain ⟨z, hz⟩ := checked
  rw [Region.call_iff _ (Nat.zero_add _).symm, List.drop_zero] at hz
  obtain ⟨g, found, adm⟩ := (correct.signatures X entry _).mpr hz
  have typed := (ctx.signature_iff ord eq part entry correct z).mp ⟨g, found, adm⟩
  obtain ⟨s, best⟩ := typed.principal_subst
  let ps := Δ.map (Ty.subst free)
  have eq' : compile env ps.length next e = some q := by simpa [ps]
  have entry' : p.defs[next + q.defs.length]? = some (.abstract ps.length q.root) := by
    simpa [ps]
  have defn := (best.scheme_iff _).mp (.refl _)
  have lifted : Context p env ps (Γ.map (Scheme.subst free)) := ctx.subst free
  have ok := (compile_types_iff lifted.current eq' (part.solved ord)).mpr defn
  have get : (p.jobs n)[next + q.defs.length]? = some (.abstract ps.length q.root) :=
    (List.getElem?_append_left (List.getElem?_eq_some_iff.mp entry').choose).trans entry'
  obtain ⟨ρ, valid, res, value, ann⟩ := region_view correct get ok
  simp only [ps, List.length_map] at valid value ann
  refine ⟨s, ρ, best, ⟨⟨Δ.length, g⟩, ?_, ?_⟩, valid, res, value, ann⟩
  · exact Option.map_eq_some_iff.mpr ⟨g, found, rfl⟩
  · intro t
    have h := lifted.signature_iff ord eq' part entry' correct t.body
    simpa only [LocalScheme.Admits, true_and, found, Option.some.injEq, exists_eq_left'] using!
      h.trans (best.scheme_iff t).symm

private theorem root_lt {r : Region} (fits : i + r.nodeCount ≤ len) : i < len := by
  cases r <;> simp only [Term.nodeCount] at fits <;> omega

include correct in
theorem compile_records {loc : Index e} (ord : p.Ordered n 0) (ctx : Context p env Δ Γ)
    (eq : compile env Δ.length next e = some q) (part : Includes p next q.defs)
    (ann : Region.Annotated (types Base p) τ Δ i q.root)
    (fits : i + q.root.nodeCount ≤ len)
    (atLoc : (locate env Δ.length next i e).map Segment.loc = some loc) :
    Records tr Γ Δ job len τ loc := by
  induction e generalizing X env Δ Γ i next q job len with
  | var j =>
    have typed := (compile_types_iff ctx.current eq (part.solved ord)).mp ann.types
    obtain ⟨x, get, rfl⟩ := Option.map_eq_some_iff.mp eq
    simp only [locate, get, Option.map_some, Option.some.injEq] at atLoc
    exact atLoc ▸ .var (root_lt fits) typed
  | lam b ih =>
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨u, hu, row⟩ := locate_spec hr (i + 1)
    simp only [locate, hu, Option.map_some, Option.some.injEq] at atLoc
    subst loc
    refine .lam (root_lt fits) (by rw [row]; exact ann.1) ?_
    apply ih (ctx.param _) hr part ann.2
    · simp only [Term.nodeCount] at fits
      omega
    · simpa using congrArg (Option.map Segment.loc) hu
  | app f x fn arg =>
    simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at eq
    obtain ⟨l, hl, r, hr, rfl⟩ := eq
    obtain ⟨left, right⟩ := Plan.each_append.mp part
    obtain ⟨u, hu, ru⟩ := locate_spec hl (i + 1)
    obtain ⟨v, hv, rv⟩ := locate_spec hr (i + 1 + l.root.nodeCount)
    simp only [locate, hu, hv, Option.map_some, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.some.injEq] at atLoc
    subst loc
    refine .app (root_lt fits) (by rw [ru, rv]; exact ann.1) ?_ ?_
    · apply fn ctx hl left ann.2.1
      · simp only [Term.nodeCount] at fits
        omega
      · simpa using congrArg (Option.map Segment.loc) hu
    · apply arg ctx hr right ann.2.2
      · simp only [Term.nodeCount] at fits
        omega
      · simpa using congrArg (Option.map Segment.loc) hv
  | letE d b defn body =>
    simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at eq
    obtain ⟨l, hl, r, hr, rfl⟩ := eq
    obtain ⟨first, tail⟩ := Plan.each_append.mp part
    obtain ⟨entry, last⟩ := Plan.each_cons.mp tail
    obtain ⟨u, hu, ru⟩ := locate_spec hl Δ.length
    obtain ⟨v, hv, rv⟩ := locate_spec hr (i + 5)
    simp only [locate, hu, hv, Option.map_some, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.some.injEq] at atLoc
    subst loc
    obtain ⟨s, ρ, best, desc, val, res, value, ok⟩ :=
      definition_view correct ord ctx hl first entry (Region.check_iff.mp ann.types).2
    obtain ⟨typed, result⟩ := ann.check_body
    refine .letE (root_lt fits) best desc val res (ru.symm ▸ value) (rv.symm ▸ result) ?_ ?_
    · apply defn (ctx.subst free) (q := l) (next := next) _ first ok
      · omega
      · simpa using congrArg (Option.map Segment.loc) hu
      · simpa
    · apply body (ctx.bind ord hl first entry best) hr last typed
      · simp only [Region.check, Term.nodeCount] at fits
        omega
      · simpa using congrArg (Option.map Segment.loc) hv

/-- Joint interpretation of all source positions with prescribed input and output. -/
@[expose] def Readback (p : Plan) (tr : Views) (loc : Index e) (Δ : List (Mono Base X))
    (a : Mono Base X) : Prop :=
  ∃ τ, tr.Valued p.defs.length (p.root.nodeCount + Δ.length) τ ∧
    τ 0 = Region.curry Δ a ∧ τ (2 * loc.row) = a ∧
    Records tr (Δ.map Scheme.mono) Δ p.defs.length (p.root.nodeCount + Δ.length) τ loc

/-- Every valuation of the root job with the prescribed stack and result
extends to a source derivation with principal schemes at all nested lets. -/
theorem records_of_valued (correct : Views.Correct.{u, v} tr p Δ.length Base)
    {loc : Index e} (eq : plan Δ.length e = some p)
    (idx : index Δ.length e = some loc)
    (valid : tr.Valued p.defs.length (p.root.nodeCount + Δ.length) τ)
    (root : τ 0 = Region.curry Δ a) :
    τ (2 * loc.row) = a ∧ Records tr
      (Δ.map Scheme.mono) Δ p.defs.length (p.root.nodeCount + Δ.length) τ loc := by
  have ord := plan_ordered eq
  have all : Includes p 0 p.defs := fun i _ hi => by simpa only [Nat.zero_add] using hi
  have get : (p.jobs Δ.length)[p.defs.length]? = some (.abstract Δ.length p.root) := by
    simp [Plan.jobs]
  rw [← Region.nodeCount_abstract] at valid
  obtain ⟨ann, value⟩ := (correct.annotated get valid).unabstract root
  obtain ⟨u, hu, row⟩ := locate_spec eq Δ.length
  have same : u = loc := Option.some.inj ((congrArg (Option.map Segment.loc) hu).symm.trans idx)
  subst loc
  exact ⟨row.symm ▸ value,
    compile_records correct ord (Context.stack p Δ) eq all ann (by omega) idx⟩

theorem readback_iff (correct : Views.Correct.{u, v} tr p Δ.length Base)
    {loc : Index e} (eq : plan Δ.length e = some p)
    (idx : index Δ.length e = some loc) :
    Readback p tr loc Δ a ↔ Typing (Δ.map Scheme.mono) e a := by
  constructor
  · rintro ⟨_, _, _, res, ok⟩
    exact res ▸ ok.typing
  · intro h
    have ord := plan_ordered eq
    have all : Includes p 0 p.defs := fun i _ hi => by simpa only [Nat.zero_add] using hi
    have typed := (plan_types_iff eq (all.solved ord)).mpr h
    have get : (p.jobs Δ.length)[p.defs.length]? = some (.abstract Δ.length p.root) := by
      simp [Plan.jobs]
    obtain ⟨τ, valid, root, _⟩ := region_view correct get typed
    exact ⟨τ, valid, root, records_of_valued correct eq idx valid root⟩

end Graph

end Cslib.LambdaCalculus.HindleyMilner
