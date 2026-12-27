/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Views

/-!
# A source map for shared inference

The root job comes last. Moving to a let definition starts a new
job, past one lambda for each capture. Its body stays in the caller. Results
and lambda binders have separate ports. The index retains the shape of the
original source with one relative position per constructor and one job
number per definition. It is computed without reading any types.

## Main results

* `Graph.index` computes the map for a source with a monomorphic stack.
* `Graph.locate_spec` relates each offset and job count to compilation.
* `Graph.Address.read` looks up a port, sharing its job's descriptor table.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

namespace Graph

/-- A job and a port relative to its syntax rows. -/
structure Address where
  /-- The last job denotes the root. -/
  job : ℕ
  /-- Two consecutive port numbers per row. -/
  port : ℕ
  deriving DecidableEq

/-- A view into the shared graph of the enclosing job. -/
@[expose] def Address.read (loc : Address) (tr : Views) : Option Signature := do
  let ans ← tr.job loc.job
  ans.view loc.port

/-- Position of every occurrence, relative to the enclosing job. -/
inductive Index : Expr → Type
  /-- Result of the lookup, after any applications to captured parameters. -/
  | var {i} (row : ℕ) : Index (.var i)
  /-- The binder is at the second port of the lambda row. -/
  | lam {b} (row : ℕ) (body : Index b) : Index (.lam b)
  /-- Both children belong to this job. -/
  | app {f x} (row : ℕ) (fn : Index f) (arg : Index x) : Index (.app f x)
  /-- A definition changes jobs. Its body keeps the enclosing job. -/
  | letE {d b} (row name arity : ℕ) (value : Index d) (body : Index b) :
      Index (.letE d b)

/-- Source location of one expression, including a lambda or a let. -/
@[expose] def Index.row {e : Expr} : Index e → ℕ
  | .var i | .lam i _ | .app i _ _ | .letE i _ _ _ _ => i

/-- In preorder, list the result of each expression, immediately followed
by its binder if present. At a let the binder denotes the principal
signature of the definition abstracted over its enclosing stack. -/
@[expose] def Index.addresses {e : Expr} (job : ℕ) : Index e → List Address
  | .var i => [⟨job, 2 * i⟩]
  | .lam i b => ⟨job, 2 * i⟩ :: ⟨job, 2 * i + 1⟩ :: b.addresses job
  | .app i f x => ⟨job, 2 * i⟩ :: (f.addresses job ++ x.addresses job)
  | .letE i name _ d b => ⟨job, 2 * i⟩ :: ⟨name, 0⟩ :: (d.addresses name ++ b.addresses job)

/-- Construct the same preorder in a single pass without repeatedly
copying the addresses of left subtrees or nested declarations. -/
def Index.prepend {e : Expr} (job : ℕ) : Index e → List Address → List Address
  | .var i, tail => ⟨job, 2 * i⟩ :: tail
  | .lam i b, tail => ⟨job, 2 * i⟩ :: ⟨job, 2 * i + 1⟩ :: b.prepend job tail
  | .app i f x, tail => ⟨job, 2 * i⟩ :: f.prepend job (x.prepend job tail)
  | .letE i name _ d b, tail => ⟨job, 2 * i⟩ :: ⟨name, 0⟩ :: d.prepend name (b.prepend job tail)

theorem Index.prepend_eq {e : Expr} (job : ℕ) (u : Index e) (tail : List Address) :
    u.prepend job tail = u.addresses job ++ tail := by
  induction u generalizing job tail <;> simp [prepend, addresses, *]

/-- Linear traversal for the compiled source index. -/
def Index.toList {e : Expr} (job : ℕ) (u : Index e) := u.prepend job []

@[csimp] theorem Index.addresses_eq_toList : @Index.addresses = @Index.toList := by
  funext e job u
  simp [toList, prepend_eq]

theorem Index.length_addresses {e : Expr} (job : ℕ) (u : Index e) :
    e.nodes ≤ (u.addresses job).length ∧ (u.addresses job).length ≤ 2 * e.nodes := by
  induction u generalizing job with
  | var => simp [addresses, Expr.nodes]
  | lam _ _ ih =>
    have := ih job
    simp only [addresses, Expr.nodes, List.length_cons]
    omega
  | app _ _ _ fn arg =>
    have := fn job
    have := arg job
    simp only [addresses, Expr.nodes, List.length_cons, List.length_append]
    omega
  | letE _ name _ _ _ defn body =>
    have := defn name
    have := body job
    simp only [addresses, Expr.nodes, List.length_cons, List.length_append]
    omega

/-- Map, width in current job, and number of declarations. -/
structure Segment (e : Expr) where
  /-- The positions of the source nodes. -/
  loc : Index e
  /-- The number of source and auxiliary rows in the current region. -/
  width : ℕ
  /-- The number of jobs before the enclosing one. -/
  count : ℕ

/-- Compute the source map in a single traversal. The width at a use
includes applications to the captured binders. -/
@[expose] def locate (env : List Binding) (depth next i : ℕ) :
    (e : Expr) → Option (Segment e)
  | .var j => env[j]?.map fun x =>
    let size := match x with
      | .param _ => 1
      | .decl _ arity => 2 * arity + 1
    ⟨.var i, size, 0⟩
  | .lam b => (locate (.param depth :: env) (depth + 1) next (i + 1) b).map fun s =>
      ⟨.lam i s.loc, s.width + 1, s.count⟩
  | .app f x => do
    let l ← locate env depth next (i + 1) f
    let r ← locate env depth (next + l.count) (i + 1 + l.width) x
    return ⟨.app i l.loc r.loc, l.width + r.width + 1, l.count + r.count⟩
  | .letE d b => do
    let l ← locate env depth next depth d
    let name := next + l.count
    let r ← locate (.decl name depth :: env) depth (name + 1) (i + 5) b
    return ⟨.letE i name depth l.loc r.loc, r.width + 2 * depth + 6, l.count + (r.count + 1)⟩

/-- Source map for a term with `n` enclosing monomorphic assumptions. -/
@[expose] def index (n : ℕ) (e : Expr) : Option (Index e) :=
  (locate ((List.range n).reverse.map Binding.param) n 0 n e).map Segment.loc

variable {env : List Binding} {next depth : ℕ} {e : Expr} {p : Plan}

theorem locate_spec (eq : compile env depth next e = some p) (i : ℕ) :
    ∃ loc : Index e, locate env depth next i e = some ⟨loc, p.root.nodeCount, p.defs.length⟩ ∧
      loc.row = i := by
  induction e generalizing env depth next p i with
  | var j =>
    obtain ⟨x, get, rfl⟩ := Option.map_eq_some_iff.mp eq
    refine ⟨.var i, ?_, rfl⟩
    cases x <;> simp [locate, get, Binding.read, LocallyNameless.Untyped.Term.nodeCount,
      Region.nodeCount_call]
  | lam b ih =>
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨l, h, _⟩ := ih hp (i + 1)
    exact ⟨.lam i l, by simp [locate, h, LocallyNameless.Untyped.Term.nodeCount], rfl⟩
  | app f x fn arg =>
    simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at eq
    obtain ⟨p, hp, q, hq, rfl⟩ := eq
    obtain ⟨l, hl, _⟩ := fn hp (i + 1)
    obtain ⟨r, hr, _⟩ := arg hq (i + 1 + p.root.nodeCount)
    exact ⟨.app i l r, by simp [locate, hl, hr, LocallyNameless.Untyped.Term.nodeCount], rfl⟩
  | letE d b value body =>
    simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at eq
    obtain ⟨p, hp, q, hq, rfl⟩ := eq
    obtain ⟨l, hl, _⟩ := value hp depth
    obtain ⟨r, hr, _⟩ := body hq (i + 5)
    refine ⟨.letE i (next + p.defs.length) depth l r, ?_, rfl⟩
    simp [locate, hl, hr, Region.check, LocallyNameless.Untyped.Term.nodeCount,
      Region.nodeCount_call]
    omega

theorem index_exists {n : ℕ} (eq : plan n e = some p) : ∃ loc, index n e = some loc := by
  obtain ⟨loc, found, _⟩ := locate_spec eq n
  exact ⟨loc, by rw [index, found]; rfl⟩

end Graph

end Cslib.LambdaCalculus.HindleyMilner
