/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.SourceMap
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Principal

/-!
# What a source-indexed graph answer means

One interpretation per job supplies the result of every occurrence in that job
and every lambda binder. At a let we pass from that interpretation to one at
the principal scheme of the definition. Its parameters are fresh. The enclosing
stack is fixed and lifted into the extended variable type. A saved signature
therefore describes a family of schemes indexed by the captured types.

## Main results

* `Graph.Records.typing` forgets the graph data to recover an HM derivation.
* `Graph.Records.readable` covers every entry of the source map.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

namespace Graph

universe u v

variable {Base : Type u} {X : Type v} {tr : Views} {job len i : ℕ}
  {τ : ℕ → Mono Base X} {Γ : List (Scheme Base X)} {Δ : List (Mono Base X)}

theorem Views.Valued.read (h : tr.Valued job len τ) (lt : i < 2 * len) :
    ∃ g, (Address.mk job i).read tr = some g ∧ g.Admits (τ i) := by
  obtain ⟨ans, done, valid⟩ := h
  simpa only [Address.read, done, Option.bind_eq_bind, Option.bind_some] using! valid.lookup lt

/-- The saved graph of a let, with the number of captured parameters
needed to interpret it at the point of definition. -/
structure LocalScheme where
  /-- Length of the monomorphic stack at this let. -/
  arity : ℕ
  /-- Principal signature including the captured parameter types. -/
  graph : Signature

/-- Read the saved answer of a declaration using the fields of `Index.letE`. -/
@[expose] def Views.scheme (tr : Views) (name arity : ℕ) : Option LocalScheme :=
  (tr.saved name).map (LocalScheme.mk arity)

/-- Fix all captured types before comparing schemes. Only the right summand
in the proposed body represents fresh parameters. -/
@[expose] def LocalScheme.Admits (g : LocalScheme) (Δ : List (Mono Base X))
    (s : Scheme Base X) : Prop :=
  g.arity = Δ.length ∧ g.graph.Admits (Region.curry (Δ.map (Ty.subst free)) s.body)

/-- The local answer represents exactly the schemes below `s`. -/
@[expose] def Views.Describes (tr : Views) (name arity : ℕ) (Δ : List (Mono Base X))
    (s : Scheme Base X) : Prop :=
  ∃ g, tr.scheme name arity = some g ∧ ∀ t, g.Admits Δ t ↔ s.MoreGeneral t

/-- A source derivation using positions in the computed index. The same
valuation is threaded through both sides of each application and through
every let body. Each definition has a new job and its own principal type. -/
inductive Records (tr : Views) {Base : Type u} :
    {X : Type v} → List (Scheme Base X) → List (Mono Base X) → ℕ → ℕ →
      (ℕ → Mono Base X) → {e : Expr} → Index e → Prop
  /-- An instance of the variable's scheme at this occurrence. -/
  | var {X : Type v} {Γ : List (Scheme Base X)} {Δ job len i j} {τ : ℕ → Mono Base X} :
      i < len → Typing Γ (.var j) (τ (2 * i)) → Records tr Γ Δ job len τ (.var (i := j) i)
  /-- The second port of a lambda row is the type used by every reference to the binder. -/
  | lam {X : Type v} {Γ : List (Scheme Base X)} {Δ job len i b} {τ : ℕ → Mono Base X}
      {u : Index b} :
      i < len → τ (2 * i) = .arrow (τ (2 * i + 1)) (τ (2 * u.row)) →
      Records tr (.mono (τ (2 * i + 1)) :: Γ) (τ (2 * i + 1) :: Δ) job len τ u →
      Records tr Γ Δ job len τ (.lam i u)
  /-- The two subderivations agree on the argument type. -/
  | app {X : Type v} {Γ : List (Scheme Base X)} {Δ job len i f x} {τ : ℕ → Mono Base X}
      {l : Index f} {r : Index x} :
      i < len → τ (2 * l.row) = .arrow (τ (2 * r.row)) (τ (2 * i)) →
      Records tr Γ Δ job len τ l → Records tr Γ Δ job len τ r →
      Records tr Γ Δ job len τ (.app i l r)
  /-- A separate job provides the scheme before any of its uses are specialized. -/
  | letE {X : Type v} {Γ : List (Scheme Base X)} {Δ job len i name arity size d b}
      {τ : ℕ → Mono Base X} {ρ : ℕ → Mono Base (X ⊕ ℕ)} {s : Scheme Base X}
      {l : Index d} {r : Index b} :
      i < len → s.Principal Γ d → tr.Describes name arity Δ s →
      tr.Valued name size ρ → ρ 0 = Region.curry (Δ.map (Ty.subst free)) s.body →
      ρ (2 * l.row) = s.body → τ (2 * r.row) = τ (2 * i) →
      Records tr (Γ.map (Scheme.subst free)) (Δ.map (Ty.subst free)) name size ρ l →
      Records tr (s :: Γ) Δ job len τ r →
      Records tr Γ Δ job len τ (.letE i name arity l r)

namespace Records

variable {e : Expr} {loc : Index e}

theorem typing (h : Records tr Γ Δ job len τ loc) : Typing Γ e (τ (2 * loc.row)) := by
  induction h with
  | var _ ok => exact ok
  | lam _ eq _ body => rw [Index.row, eq]; exact .lam body
  | app _ eq _ _ fn arg => exact .app (eq ▸ fn) arg
  | letE _ _ _ _ _ value result _ _ defn body => exact .letE (value ▸ defn) (result ▸ body)

theorem row_lt (h : Records tr Γ Δ job len τ loc) : loc.row < len := by
  cases h <;> assumption

theorem read (h : Records tr Γ Δ job len τ loc) (v : tr.Valued job len τ) :
    ∃ g, (Address.mk job (2 * loc.row)).read tr = some g ∧ g.Admits (τ (2 * loc.row)) := by
  apply v.read
  have := h.row_lt
  omega

theorem readable (h : Records tr Γ Δ job len τ loc) (v : tr.Valued job len τ) :
    ∀ a ∈ loc.addresses job, (a.read tr).isSome := by
  have port {X : Type v} {job len i : ℕ} {τ : ℕ → Mono Base X}
      (w : tr.Valued job len τ) (lt : i < 2 * len) :
      ((Address.mk job i).read tr).isSome :=
    Option.isSome_iff_exists.mpr (w.read lt |>.imp fun _ h => h.1)
  induction h with
  | var lt => simpa only [Index.addresses, List.forall_mem_singleton] using! port v (by omega)
  | lam lt _ _ body =>
    rw [Index.addresses, List.forall_mem_cons, List.forall_mem_cons]
    exact ⟨port v (by omega), port v (by omega), body v⟩
  | app lt _ _ _ fn arg =>
    rw [Index.addresses, List.forall_mem_cons, List.forall_mem_append]
    exact ⟨port v (by omega), fn v, arg v⟩
  | letE lt _ _ val _ _ _ sub _ defn body =>
    rw [Index.addresses, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_append]
    have := sub.row_lt
    exact ⟨port v (by omega), port val (by omega), defn val, body v⟩

end Records

end Graph

end Cslib.LambdaCalculus.HindleyMilner
