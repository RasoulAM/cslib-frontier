/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete attack-script replay, symbolic soundness, and support-based game separations

Library infrastructure (no cited result) for proving exact concrete attack outcomes,
impossibility bounds, and query-budget certificates without repeating per-script `List`
inductions or `PMF` point-mass expansions:

1. **Support-based zero-success and advantage-one rules:** `Game.succProbability_eq_zero_of_support`
   (the `false` dual of `Game.succProbability_eq_one_of_support` in
   `CslibFrontier.Crypto.Game.Eval`) and `Game.advantage_eq_one_of_support` (exact distinguishing
   advantage `1` whenever two Boolean games are supported on distinct constant outcomes).
2. **Computable straight-line script execution (`AttackExec`):** compiles a `List Cmd` into a
   `ProbOracleComp spec Env` via `List.foldlM`, keeping the executor free of `PMF` and independent
   of any single cost metric. `AttackExec.compileFrom_isCostBounded` handles arbitrary
   `cost : ℕ ⊕ Q → ℕ` (covering total calls including private samples, external-only query counts,
   per-oracle budgets, and `OracleComp.QueriesSatisfy`) with per-command weights summed via
   left-associated `AttackExec.totalCost`.
3. **Split symbolic replay (`SymMachine` and `SymbolicSound`):** `SymMachine` is a pure,
   computable partial transition machine with no `PMF` dependency, while `SymbolicSound` is a
   separate `Prop`-valued one-step simulation contract with an explicit relation `rel` against
   `ProbOracleComp.runWith`. Keeping `PMF` out of `SymMachine` keeps symbolic evaluation
   computable and prevents `PMF`-typed handlers from entering code generation.

## Main definitions

* `Cslib.Crypto.Game.AttackExec`: computable, `PMF`-free command executor over `ProbOracleComp`.
* `Cslib.Crypto.Game.AttackExec.ofQuery`: single-query executor discarding each oracle reply.
* `Cslib.Crypto.Game.AttackExec.totalCost`: left-associated per-command script cost sum.
* `Cslib.Crypto.Game.AttackExec.compileFrom`, `Cslib.Crypto.Game.AttackExec.compile`: sequential
  script execution from a given or initial register file (defined via `List.foldlM`).
* `Cslib.Crypto.Game.SymMachine`: pure, computable partial symbolic transition machine.
* `Cslib.Crypto.Game.SymMachine.ofTotal`: total transition function viewed as a `SymMachine`.
* `Cslib.Crypto.Game.SymMachine.evalFrom`, `Cslib.Crypto.Game.SymMachine.eval`: pure symbolic
  script replay from a given or initial symbolic state (defined via `List.foldlM`).
* `Cslib.Crypto.Game.SymbolicSound`: `Prop`-valued one-step simulation contract relating a
  `SymMachine` to an `AttackExec` under `ProbOracleComp.runWith`.

## Main results

* `Cslib.Crypto.Game.succProbability_eq_zero_of_support`: a game whose supported outcomes are all
  `false` has success probability `0`.
* `Cslib.Crypto.Game.advantage_eq_one_of_support`: two games supported on distinct Boolean
  outcomes have distinguishing advantage `1`.
* `Cslib.Crypto.Game.AttackExec.totalCost_const`: constant per-command cost `k` sums to
  `cmds.length * k`.
* `Cslib.Crypto.Game.AttackExec.compileFrom_append`: compiling a concatenated script sequences
  the two compiled scripts.
* `Cslib.Crypto.Game.AttackExec.compileFrom_isCostBounded`,
  `Cslib.Crypto.Game.AttackExec.ofQuery_compileFrom_isCostBounded`: weighted `IsCostBounded`
  certificates for compiled command scripts and single-query scripts.
* `Cslib.Crypto.Game.SymMachine.evalFrom_ofTotal`: replaying a total symbolic machine agrees with
  `List.foldl`.
* `Cslib.Crypto.Game.SymbolicSound.ofQuery`: proves `SymbolicSound` for `AttackExec.ofQuery`
  directly from the one-step support of `step (toQuery c) s`.
* `Cslib.Crypto.Game.SymbolicSound.evalFrom_sound`: successful symbolic replay preserves `rel`
  across every supported outcome of `ProbOracleComp.runWith`.
* `Cslib.Crypto.Game.SymbolicSound.runWith_compileFrom_eq_pure`: when `rel` pins the concrete
  `(env, s)` pair to a function of the symbolic state, successful replay collapses `runWith` to a
  point mass.
-/

public section

namespace Cslib.Crypto.Game

open scoped ENNReal

/-! ### Support-based zero-success and advantage-one witnesses -/

/-- If every supported outcome of `g` is `false`, then `g` succeeds with probability `0`. -/
theorem succProbability_eq_zero_of_support {g : Game}
    (h : ∀ b ∈ g.support, b = false) : g.succProbability = 0 := by
  rw [succProbability_eq_iff_apply_true_eq, ENNReal.coe_zero, PMF.apply_eq_zero_iff]
  exact fun ht => Bool.false_ne_true (h true ht).symm

/-- Two Boolean games whose supported outcomes are distinct constants `b₁ ≠ b₂` have exact
distinguishing advantage `1`. -/
theorem advantage_eq_one_of_support {g₁ g₂ : Game} {b₁ b₂ : Bool} (hne : b₁ ≠ b₂)
    (h₁ : ∀ b ∈ g₁.support, b = b₁) (h₂ : ∀ b ∈ g₂.support, b = b₂) :
    advantage g₁ g₂ = 1 := by
  have heq : ∀ {g : Game} {c : Bool}, (∀ b ∈ g.support, b = c) → g = PMF.pure c := by
    rintro g (_ | _) h
    · exact succProbability_eq_zero_iff.mp (succProbability_eq_zero_of_support h)
    · exact succProbability_eq_one_iff.mp (succProbability_eq_one_of_support h)
  rw [heq h₁, heq h₂, advantage_pure_of_ne hne]

/-! ### Computable straight-line command-script execution -/

/-- Computable, `PMF`-free execution interface for a command language `Cmd` targeting oracle
interface `spec`, threading a local register file `Env`. Cost weights are kept out of the record
so one executor can be checked against multiple `OracleComp.IsCostBounded` budgets (total calls,
external-only queries, per-oracle counts, or `OracleComp.QueriesSatisfy`). -/
structure AttackExec (Cmd : Type*) {Q : Type*} (spec : Q → Type) (Env : Type) where
  /-- Initial local register file. -/
  initEnv : Env
  /-- Execute one command against `spec`, updating the local register file. -/
  execCmd : Cmd → Env → ProbOracleComp spec Env

namespace AttackExec

universe u w

variable {Cmd : Type w} {Q : Type u} {spec : Q → Type} {Env : Type}

/-- Single-query executor issuing `toQuery c` for each command `c` and discarding the reply. -/
@[expose] def ofQuery (toQuery : Cmd → Q) : AttackExec Cmd spec Unit where
  initEnv := ()
  execCmd c _ := ProbOracleComp.query (toQuery c) >>= fun _ => pure ()

/-- Total cost of a command script under per-command weight `ccost`. Left-associates
`totalCost ccost cs + ccost c` (matching `List.length`) so definitional equality against a `ℕ`
literal reduces linearly via `Nat.add` offsets rather than backtracking exponentially as
`ccost c + totalCost ccost cs` does. -/
@[expose] def totalCost (ccost : Cmd → ℕ) : List Cmd → ℕ
  | [] => 0
  | c :: cs => totalCost ccost cs + ccost c

/-- The empty script has total cost `0`. -/
@[simp, scoped grind =]
theorem totalCost_nil (ccost : Cmd → ℕ) : totalCost ccost [] = 0 := rfl

/-- Prepending `c` adds `ccost c` on the right of `totalCost ccost cs`. -/
@[simp, scoped grind =]
theorem totalCost_cons (ccost : Cmd → ℕ) (c : Cmd) (cs : List Cmd) :
    totalCost ccost (c :: cs) = totalCost ccost cs + ccost c := rfl

/-- A script whose commands all have constant weight `k` has total cost `cmds.length * k`. -/
@[simp]
theorem totalCost_const (k : ℕ) (cmds : List Cmd) :
    totalCost (fun _ => k) cmds = cmds.length * k := by
  induction cmds with
  | nil => simp
  | cons _ cs ih => simp [ih, Nat.add_mul]

/-- Execute a command script sequentially from register file `env`, returning the final register
file. Defined as `List.foldlM` so existing monadic folds match definitionally. -/
@[expose] def compileFrom (E : AttackExec Cmd spec Env) (cmds : List Cmd) (env : Env) :
    ProbOracleComp spec Env :=
  cmds.foldlM (fun acc c => E.execCmd c acc) env

/-- Execute a command script starting from `E.initEnv`. -/
abbrev compile (E : AttackExec Cmd spec Env) (cmds : List Cmd) : ProbOracleComp spec Env :=
  E.compileFrom cmds E.initEnv

/-- Executing the empty script returns the current register file unchanged. -/
@[simp, scoped grind =]
theorem compileFrom_nil (E : AttackExec Cmd spec Env) (env : Env) :
    E.compileFrom [] env = pure env := rfl

/-- Executing `c :: cs` runs `c` and then executes `cs` from the updated register file. -/
@[simp, scoped grind =]
theorem compileFrom_cons (E : AttackExec Cmd spec Env) (c : Cmd) (cs : List Cmd) (env : Env) :
    E.compileFrom (c :: cs) env = E.execCmd c env >>= E.compileFrom cs := rfl

/-- Executing a concatenated script sequences the two compiled scripts. -/
theorem compileFrom_append (E : AttackExec Cmd spec Env) (cs₁ cs₂ : List Cmd) (env : Env) :
    E.compileFrom (cs₁ ++ cs₂) env = E.compileFrom cs₁ env >>= E.compileFrom cs₂ :=
  List.foldlM_append

/-- Weighted cost bound for `compileFrom` under any cost function on `ℕ ⊕ Q` (covering both private
samples and external oracle queries) and any per-command weight `ccost`. -/
theorem compileFrom_isCostBounded (E : AttackExec Cmd spec Env)
    {cost : ℕ ⊕ Q → ℕ} (ccost : Cmd → ℕ) (cmds : List Cmd)
    (hcmd : ∀ c ∈ cmds, ∀ env, OracleComp.IsCostBounded cost (E.execCmd c env) (ccost c))
    (env : Env) :
    OracleComp.IsCostBounded cost (E.compileFrom cmds env) (totalCost ccost cmds) := by
  induction cmds generalizing env with
  | nil => exact .pure env 0
  | cons c cs ih =>
    rw [compileFrom_cons, totalCost_cons, Nat.add_comm]
    exact (hcmd c List.mem_cons_self env).bind fun env' =>
      ih (fun c' hc' => hcmd c' (List.mem_cons_of_mem c hc')) env'

/-- Weighted cost bound for a single-query script built with `AttackExec.ofQuery`. -/
theorem ofQuery_compileFrom_isCostBounded (toQuery : Cmd → Q) (cost : ℕ ⊕ Q → ℕ)
    (cmds : List Cmd) :
    OracleComp.IsCostBounded cost
      ((ofQuery (spec := spec) toQuery).compileFrom cmds ())
      (totalCost (fun c => cost (.inr (toQuery c))) cmds) :=
  (ofQuery toQuery).compileFrom_isCostBounded _ cmds
    (fun c _ _ =>
      (OracleComp.IsCostBounded.query (spec := probOracleSpec spec)
        (Sum.inr (toQuery c))).bind_pure) ()

end AttackExec

/-! ### Computable symbolic machine and `Prop`-valued soundness contract -/

/-- Pure, computable partial symbolic transition machine for a command language `Cmd` and abstract
state type `Sym`, kept completely free of `PMF`. -/
structure SymMachine (Cmd : Type*) (Sym : Type*) where
  /-- Initial symbolic state. -/
  init : Sym
  /-- Partial symbolic transition; `none` means the command's guard is not guaranteed to hold. -/
  step : Cmd → Sym → Option Sym

namespace SymMachine

universe w v

variable {Cmd : Type w} {Sym : Type v}

/-- View a total state-transition function (in `List.foldl` argument order) as a `SymMachine`. -/
@[expose] def ofTotal (init : Sym) (step : Sym → Cmd → Sym) : SymMachine Cmd Sym where
  init := init
  step c s := some (step s c)

/-- Pure symbolic execution of `cmds` starting from `sym`, aborting with `none` if any step fails
its guard. -/
@[expose] def evalFrom (M : SymMachine Cmd Sym) (cmds : List Cmd) (sym : Sym) : Option Sym :=
  cmds.foldlM (fun s c => M.step c s) sym

/-- Pure symbolic execution of `cmds` starting from `M.init`. -/
abbrev eval (M : SymMachine Cmd Sym) (cmds : List Cmd) : Option Sym :=
  M.evalFrom cmds M.init

/-- Replaying the empty script returns `some sym`. -/
@[simp, scoped grind =]
theorem evalFrom_nil (M : SymMachine Cmd Sym) (sym : Sym) :
    M.evalFrom [] sym = some sym := rfl

/-- Replaying `c :: cs` steps `c` from `sym` and continues on `cs`. -/
@[simp, scoped grind =]
theorem evalFrom_cons (M : SymMachine Cmd Sym) (c : Cmd) (cs : List Cmd) (sym : Sym) :
    M.evalFrom (c :: cs) sym = (M.step c sym).bind (M.evalFrom cs) := rfl

/-- Replaying a total symbolic machine always succeeds and equals `some (cmds.foldl step sym)`. -/
@[simp, scoped grind =]
theorem evalFrom_ofTotal (init : Sym) (step : Sym → Cmd → Sym) (cmds : List Cmd) (sym : Sym) :
    (ofTotal init step).evalFrom cmds sym = some (cmds.foldl step sym) := by
  induction cmds generalizing sym with
  | nil => rfl
  | cons c cs ih => exact ih (step sym c)

end SymMachine

/-- `Prop`-valued one-step simulation contract tying a computable `SymMachine` to an `AttackExec`
executed against a stateful probabilistic oracle `step`. Separated from `SymMachine` (with `rel`
explicit) so `PMF`-typed handlers never enter `SymMachine` code generation. -/
@[expose] def SymbolicSound {Q : Type*} {spec : Q → Type} {σ : Type*} {Env : Type}
    {Cmd Sym : Type*} (M : SymMachine Cmd Sym) (exec : AttackExec Cmd spec Env)
    (step : (q : Q) → σ → PMF (spec q × σ)) (rel : Sym → Env → σ → Prop) : Prop :=
  ∀ c sym sym' env s,
    M.step c sym = some sym' →
    rel sym env s →
    ∀ env' s', (env', s') ∈ (ProbOracleComp.runWith step (exec.execCmd c env) s).support →
      rel sym' env' s'

namespace SymbolicSound

universe u s w v

variable {Q : Type u} {spec : Q → Type} {σ : Type s} {Env : Type} {Cmd : Type w} {Sym : Type v}
  {M : SymMachine Cmd Sym} {exec : AttackExec Cmd spec Env}
  {step : (q : Q) → σ → PMF (spec q × σ)} {rel : Sym → Env → σ → Prop}

/-- Establish `SymbolicSound` for a single-query `AttackExec.ofQuery` executor directly from the
one-step support of `step (toQuery c) s`, without unfolding `runWith` over the trailing `pure`. -/
theorem ofQuery {toQuery : Cmd → Q} {rel : Sym → Unit → σ → Prop}
    (hstep : ∀ c sym sym' s, M.step c sym = some sym' → rel sym () s →
      ∀ r s', (r, s') ∈ (step (toQuery c) s).support → rel sym' () s') :
    SymbolicSound M (AttackExec.ofQuery toQuery) step rel := by
  intro c sym sym' _ s hst hrel _ s' hrun
  supp_cases hrun [AttackExec.ofQuery, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure] with ⟨⟨r, _⟩, hr, rfl⟩
  exact hstep c sym sym' s hst hrel r _ hr

/-- If `M.evalFrom cmds sym = some sym'` and `rel sym env s` holds initially, then every supported
outcome of `ProbOracleComp.runWith step (exec.compileFrom cmds env) s` satisfies `rel sym'`. -/
theorem evalFrom_sound (hM : SymbolicSound M exec step rel) :
    ∀ (cmds : List Cmd) {sym sym' : Sym} {env env' : Env} {s s' : σ},
      M.evalFrom cmds sym = some sym' →
      rel sym env s →
      (env', s') ∈ (ProbOracleComp.runWith step (exec.compileFrom cmds env) s).support →
      rel sym' env' s'
  | [], _, _, _, _, _, _, heval, hrel, hrun => by
    simp only [SymMachine.evalFrom_nil, Option.some.injEq] at heval
    simp only [AttackExec.compileFrom_nil, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact heval ▸ hrel
  | c :: cs, sym, sym', env, env', s, s', heval, hrel, hrun => by
    rw [SymMachine.evalFrom_cons, Option.bind_eq_some_iff] at heval
    obtain ⟨sym₁, hst, hrest⟩ := heval
    simp only [AttackExec.compileFrom_cons, ProbOracleComp.runWith_bind,
      PMF.mem_support_bind_iff] at hrun
    obtain ⟨⟨env₁, s₁⟩, h₁, h₂⟩ := hrun
    exact hM.evalFrom_sound cs hrest (hM c sym sym₁ env s hst hrel env₁ s₁ h₁) h₂

/-- When the simulation relation pins the concrete `(env, s)` pair to `proj sym`, a successful
symbolic replay collapses `ProbOracleComp.runWith` to the point mass `PMF.pure (proj sym')`. -/
theorem runWith_compileFrom_eq_pure {proj : Sym → Env × σ}
    (hM : SymbolicSound M exec step (fun sym env s => (env, s) = proj sym))
    {cmds : List Cmd} {sym sym' : Sym} {env : Env} {s : σ}
    (heval : M.evalFrom cmds sym = some sym') (hinit : (env, s) = proj sym) :
    ProbOracleComp.runWith step (exec.compileFrom cmds env) s = PMF.pure (proj sym') := by
  rw [← PMF.map_id (ProbOracleComp.runWith step (exec.compileFrom cmds env) s)]
  exact Probability.PMF.map_eq_pure_iff.mpr fun ⟨env', s'⟩ hrun =>
    hM.evalFrom_sound cmds heval hinit hrun

end SymbolicSound

end Cslib.Crypto.Game

end

/-! ### Inline boundary and non-vacuity witnesses -/

section Witnesses

open Cslib Cslib.Crypto Cslib.Crypto.Game

-- Left-associated `totalCost` reduces against a `ℕ` literal on a 20-command script in `O(n)`
-- and handles non-constant per-command weights.
private example :
    AttackExec.totalCost (fun _ : Unit => 1)
      [(), (), (), (), (), (), (), (), (), (), (), (), (), (), (), (), (), (), (), ()] = 20 := rfl

private example :
    AttackExec.totalCost (fun b : Bool => if b then 2 else 1) [true, false, true] = 5 := by
  decide +kernel

-- Guarded `SymMachine` replay is computable, succeeds on valid traces, and aborts on failed guards.
private def guardedIncMachine : SymMachine Bool ℕ where
  init := 0
  step c n := if c then some (n + 1) else none

private example :
    guardedIncMachine.eval [true, true] = some 2 ∧
      guardedIncMachine.eval [true, false, true] = none := by
  decide +kernel

-- Scoped `grind` rules simplify `totalCost`, `compileFrom`, and `evalFrom` (including `ofTotal`).
private example (f : Bool → ℕ) (E : AttackExec Bool (fun _ : Bool => Unit) ℕ)
    (M : SymMachine Bool ℕ) (s : ℕ) :
    AttackExec.totalCost f [true, false] = f false + f true ∧
      E.compileFrom [] s = pure s ∧
      E.compileFrom [true] s = E.execCmd true s >>= E.compileFrom [] ∧
      M.evalFrom [] s = some s ∧
      M.evalFrom [true] s = (M.step true s).bind (M.evalFrom []) ∧
      (SymMachine.ofTotal 0 (fun n _ => n + 1)).evalFrom [true, false] s = some (s + 2) := by
  open scoped AttackExec SymMachine in
  grind

-- Negative witness: `SymbolicSound` rejects a symbolic step that mispredicts the oracle's state.
private example :
    ¬ SymbolicSound guardedIncMachine
        (AttackExec.ofQuery (spec := fun _ : Bool => Unit) id)
        (fun _ s => PMF.pure ((), s))
        (fun sym _ s => s = sym) := by
  intro h
  have h1 : (0 : ℕ) = 1 :=
    h true 0 1 () 0 rfl rfl () 0 (by simp [AttackExec.ofQuery])
  exact Nat.zero_ne_one h1

-- Boundary witness: `b₁ ≠ b₂` is necessary in `Game.advantage_eq_one_of_support`.
private example : Game.advantage (PMF.pure true) (PMF.pure true) ≠ 1 := by
  simp

end Witnesses
