/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.CompileTyping
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Principal
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Views

/-!
# Interpreting a saved signature under captured types

The type of a definition as a closed function includes the types of its
captured parameters. A local scheme is the family of results of that function
at *fixed* parameter types. The correspondence persists when the enclosing
types are further specialized or weakened by fresh variables.

## Main results

* `Graph.Context.signature_iff` interprets a saved graph under the enclosing stack.
* `Graph.Context.bind` extends the correspondence with the principal let scheme.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

namespace Graph

universe u v

variable {Base : Type u} [DecidableEq Base] {X Y : Type v} {p q : Plan}
  {env : List Binding} {Δ : List (Mono Base X)} {Γ : List (Scheme Base X)}
  {d : HindleyMilner.Expr} {next n : ℕ} {s : Scheme Base X}

/-- Declaration numbering of an inner compilation agrees with the outer plan. -/
@[expose] def Includes (p : Plan) (next : ℕ) (rs : List Region) :=
  Plan.Each (fun i r => p.defs[i]? = some r) next rs

theorem Includes.solved (h : Includes p next q.defs) (ord : p.Ordered n 0) :
    Plan.Each (Region.Solved (types Base p) X) next q.defs := by
  intro i r get
  simpa only [Nat.zero_add] using!
    Plan.execute_solved (Region.solve (Base := Base)) ord.1 (Region.solve_iff X)
      _ _ (h i r get)

/-- An environment in which every referenced declaration represents the
same scheme after all common substitutions of the free variables. -/
@[expose] def Context (p : Plan) (env : List Binding) (Δ : List (Mono Base X))
    (Γ : List (Scheme Base X)) : Prop :=
  ∀ {Z : Type v} (σ : X → Mono Base Z),
    Represents (types Base p) (Δ.map (Ty.subst σ)) env (Γ.map (Scheme.subst σ))

namespace Context

theorem stack (p : Plan) (Δ : List (Mono Base X)) :
    Context p ((List.range Δ.length).reverse.map Binding.param) Δ (Δ.map Scheme.mono) := by
  intro Z σ
  simpa only [List.length_map, List.map_map, Function.comp_def, Scheme.subst_mono] using!
    Represents.stack (types Base p) (Δ.map (Ty.subst σ))

theorem current (ctx : Context p env Δ Γ) : Represents (types Base p) Δ env Γ := by
  have same : Δ.map (Ty.subst unknown) = Δ :=
    (List.map_congr_left (fun a _ => Ty.subst_id a)).trans (List.map_id _)
  simpa only [Scheme.map_subst_id, same] using! ctx unknown

theorem subst (ctx : Context p env Δ Γ) (σ : X → Mono Base Y) :
    Context p env (Δ.map (Ty.subst σ)) (Γ.map (Scheme.subst σ)) := by
  intro Z ρ
  simpa only [List.map_map, Function.comp_def, Ty.subst_subst, Scheme.subst_subst] using!
    ctx (fun x => (σ x).subst ρ)

theorem param (ctx : Context p env Δ Γ) (a : Mono Base X) :
    Context p (.param Δ.length :: env) (a :: Δ) (Scheme.mono a :: Γ) := by
  intro Z σ
  simpa only [List.map_cons, Scheme.subst_mono, List.length_map] using!
    (ctx σ).param (a.subst σ)

variable (ctx : Context p env Δ Γ) (ord : p.Ordered n 0)
  (eq : compile env Δ.length next d = some q) (part : Includes p next q.defs)
  (entry : p.defs[next + q.defs.length]? = some (.abstract Δ.length q.root))
  (best : s.Principal Γ d)

include ctx ord eq part entry in
theorem signature_iff {tr : Views} (correct : Views.Correct.{u, v} tr p n Base) (a : Mono Base X) :
    (∃ g, tr.saved (next + q.defs.length) = some g ∧
      g.Admits (Region.curry Δ a)) ↔ Typing Γ d a := by
  have solved : Region.Solved (types Base p) X (next + q.defs.length)
      (.abstract Δ.length q.root) := by
    simpa only [Nat.zero_add] using!
      Plan.execute_solved Region.solve ord.1 (Region.solve_iff X) _ _ entry
  exact (correct.signatures X entry _).trans
    ((solved _).trans (Region.abstract_iff.trans
      (compile_types_iff ctx.current eq (part.solved ord))))

include ctx ord eq part entry best in
theorem bind :
    Context p (.decl (next + q.defs.length) Δ.length :: env) Δ (s :: Γ) := by
  intro Z σ
  rw [List.map_cons]
  have solved : Region.Solved (types Base p) Z (next + q.defs.length)
      (.abstract (Δ.map (Ty.subst σ)).length q.root) := by
    simpa only [Nat.zero_add, List.length_map] using!
      Plan.execute_solved Region.solve ord.1 (Region.solve_iff Z) _ _ entry
  have defn : compile env (Δ.map (Ty.subst σ)).length next d = some q := by simpa
  have hs : (s.subst σ).Principal (Γ.map (Scheme.subst σ)) d := best.subst σ
  have ext := (ctx σ).decl solved (fun t =>
    (compile_types_iff (ctx σ) defn (part.solved ord)).trans
      (hs.instance_iff t).symm)
  simpa only [List.length_map] using! ext

end Context

end Graph

end Cslib.LambdaCalculus.HindleyMilner
