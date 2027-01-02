/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
-- upstream: local-only (project validation tooling)
import Lean

/-!
# Security premises about constructed objects, for `scripts/check_security_premises.py`

Run as `lake env lean --run scripts/SecurityPremises.lean <lib-dir> < modules.txt`, with one module
name per line on standard input. It reads the built `.olean` files (all three parts of a split
module) without importing them, so it sees elaborated statements: notation, `do` blocks, dot
notation and coercions are already resolved.

The scanned theorems are the public theorems of the listed modules, other than instances and
those Lean generates, that lie under `CslibFrontier.Crypto` or in the namespace `Cslib.Crypto`.

**Claims.** A hypothesis's *claim atoms* are what remains after its own `∀`s and premises, split
at `∧`, `∃` and `∀ᶠ`. An atom is a *security claim* of one of these kinds:

* `negligible`: `Negligible …`;
* `advantage`: an inequality `a ≤ b`, `a < b`, `a ≥ b` or `a > b` one of whose sides mentions an
  advantage, that is a constant whose last name component is `advantage` or `succProbability` or
  ends in `Advantage`;
* `member`: a membership `x ∈ S`, the shape of an adversary class `𝒟`, unless `S` is a support,
  range, mapped list or interval (`ignoredContainers`), or a bound predicate applied to arguments,
  the shape of an abstract admissibility class `Admissible x`;
* `efficiency`: a predicate whose last name component starts with `IsPPT` or `IsOraclePPT`;
* `indistinguishable`: a predicate whose last name component contains `Indistinguishable`.

Its *subjects* are the explicit arguments of the predicate (all arguments when the predicate is not
a constant of the listed modules; for `efficiency`, excluding encoding arguments whose type is
`Function.Embedding` or an encoding structure), both sides of the inequality, the element of the
membership, or the arguments of the bound predicate.
An atom of no kind headed by a Prop-valued definition of the listed modules is unfolded, at most
three times; there, only the constructed constants of the definition's arguments count (`unfolded`
kinds). So a notion applied to a constructed object, such as `Secure (reduction A)`, is seen, while
a named assumption such as `F.DDH setup` is not flagged, nor is a notion whose own definition builds
a fixed object of the framework (the dummy adversary of UC emulation).

**Constructed constants.** A constant `c` occurring in a subject, applied to `k` arguments, is
*constructed* when it is a definition (or opaque constant) of the scope above that is not a
structure projection, an instance or generated, whose last name component does not contain `game`
or `experiment` (any case) nor name an advantage, and whose type after `k` arguments, with type
synonyms of the listed modules unfolded, is

* a value whose type is not a distribution or game (`PMF`, `Game`), a number, `Bool`, a sort, `Set`,
  an embedding or an encoding structure: so a program, a scheme or adversary structure, or a key;
* or a function whose final result is none of a number, `Bool`, `Prop`, an embedding or an encoding
  structure (a predicate, test, numeric function or family of encodings), and which is not an
  ensemble or game family, a function of security parameters `ℕ → … → PMF _` or `→ Game`;
* or a distribution, game, ensemble or game family as above, when one of its `k` arguments is
  explicit and its domain is an *object type*: a type other than a sort, a type variable, a
  function type, a number, `Bool`, `Set`, `PMF` or `Game`, such as an adversary or scheme
  structure. So `simulatorView A`, with `simulatorView : Adversary → ℕ → PMF Bool`, is
  constructed.

Reductions, distinguishers (including `PMF`-valued and `Experiment`-valued ones), simulators,
extractors, key generators, schemes and adapters are constructed; games, experiments, advantages,
ideal laws, predicates and encodings are not. Bound variables (the input adversary, generic
components supplied by the caller) are never constants, so they never count.

**Known gaps.** Review covers these; the fixture in `scripts/test_check_security_premises.py`
pins each one.

* A distribution applied only to numbers or functions counts as infrastructure: a key law at
  fixed parameters (`keyLawOf 3`), or one applied to an adversary given as a function rather than
  a structure.
* A bound that mentions no advantage-named constant, such as `forgeExperiment (reduction A) 0 ≤ ε`,
  is not a security claim.
* A premise whose own definition builds the constructed object in its body, rather than taking it
  as an argument, is not seen.
* A caller-supplied object whose existence is what the theorem should prove (the extractor of a
  proof of knowledge) is a bound variable, so it never counts.
* A realization (below) stated other than as an equation, such as an inequality, a predicate of
  the library or a bundled certified program, or whose constructed side applies the constructed
  constant to no other variable of the theorem, is not seen.

Conversely, a named assumption instantiated at an object of the library, such as `DDH G` for a
group family `G` that the library defines, is flagged through its unfolding. Such a premise is
allowed by the rule and belongs in the baseline with its justification.

A *flagged premise* is a hypothesis with a security claim whose subjects mention a constructed
constant. The conclusion is flagged (as the binder `⊢`) when, under an `∃` reached through `∀` and
`∧`, an advantage inequality applies a constructed constant to an `∃`-bound variable, as in
`∃ m₀ m₁, Adv(A) ≤ Adv(B A m₀ m₁)`: the bound holds only for parameters chosen after the
adversary, so it is not a uniform reduction.

**Realizations.** A premise is also flagged, with the kind `realization`, when the theorem takes
the reduction from the caller as a variable `x` and assumes that `x` realizes the constructed
object. Another premise *certifies* `x`: it has an efficiency or membership claim whose subject is
`x` or a function that applies it (`hD : IsOraclePPT encBool D`, `IsPPTOn … (fun p => test p.1
p.2)`, `D ∈ 𝒟`). The flagged premise is an equation, under its own `∀`s, `∧`, `∃` and `∀ᶠ`, one
side of which mentions `x`; the other side does not, and applies a constructed constant to
another variable of the theorem, such as the adversary, whether or not another premise certifies
that variable too. For example, the Carter–Wegman theorems that #5347 deleted took `hreal : eval
(prfRealGame family D n) = (prfFnDist family n).bind (nonceFnDistinguisher (seed n) (hash n)
(forger n))` beside `hD`, which is flagged with the constant `nonceFnDistinguisher`. An equation
between variables only, such as a word program computing a caller's typed simulator, is not.

It prints one JSON line per theorem with a flagged premise or conclusion,
`{"n": theorem, "m": module, "l": line, "h": [{"b": binder, "k": [kinds], "c": [constructed
constants]}]}`, and finally `{"theorems": scanned, "modules": read, "missing": [modules without
build outputs]}`.

**Reductions.** With `--reductions` (`lake env lean --run scripts/SecurityPremises.lean
<lib-dir> --reductions`), for `scripts/check_reduction_witnesses.py`, it reports the explicit
reductions and their efficiency witnesses instead. Input lines `<dir>\t<module>` are context
modules as for `--assumptions`.

An *advantage bound* is a claim atom `a ≤ b`, `a < b`, a reversal of these, or `a = b` read as
`a ≤ b`, in the conclusion of a public scanned theorem, where either the bounded side `a` mentions
a bounded advantage (directly via `advantage` / `succProbability` / `*Advantage`, as a
numeric-valued `adv` / `*Adv`, or by unfolding at most two steps to a strict advantage excluding
`succProbability` or to a numeric-valued `adv` / `*Adv`), or the bounding side `b` mentions a
bounded advantage and `a` evaluates a security game or experiment (directly or via a numeric
wrapper unfolding in at most two steps, excluding completeness/correctness games). This excludes
impossibility lower bounds such as `acceptProb S ≤ 1 + advantage (toProtocol S) ...` while keeping
reductions stated with `Pr[...Game ...]` / `ProbComp.eval (...Experiment ...) true`, numeric
search-game wrappers, or custom advantage aliases covered.
A *reduction* is a constructed constant (above) of a scanned module that occurs on the bounding
side `b` of an advantage bound and not on the bounded side `a`, whose type finally yields a
*program* (a `ProbComp`, `OracleComp` or other `PFunctor.FreeM` computation, a `PMF`, or a
structure with such a field, nested at most two deep), and which is there applied to an argument
that mentions a *program variable* of the theorem that `a` mentions too: a variable whose type is
a computation with coins or oracles, a function into a computation other than an ensemble
`ℕ → … → PMF _`, or a structure of programs. So `B` is a reduction in
`Adv(scheme, A) ≤ Adv(problem, B A)`; `scheme`, `problem`, a key law and an attack applied to no
adversary are not.

An *efficiency witness* of a constant is a scanned theorem, private ones included, whose
conclusion has a claim atom headed by an efficiency certificate that mentions the constant: a
predicate whose last name component starts with `IsPPT`, `IsOraclePPT`, `IsTidyOraclePPT`,
`ComputableIn`, `ComputableTidilyIn`, `IsPolyTime`, `IsEfficient` or `Efficient`. A query bound
is not a certificate. A reduction is *certified* `direct`ly by its witnesses; as an `abbrev`
when it is reducible and every reduction-shaped constant of its body (a constructed constant of
a scanned module that finally yields a program) is certified; or through a `wrapper`, a
definition with a witness whose body mentions it, such as the word-level program that runs it.

It prints `{"n": reduction, "m": module, "l": line, "t": [theorems stating a bound with it],
"tm": [their modules], "k": "direct" | "abbrev" | "wrapper" | "", "w": [the witnesses,
abbreviated constants or wrappers]}` for each reduction, certified or not, and the same summary
line.

Known gaps of this mode, which review covers: a reduction written inline in the bound rather than
as a definition; a bound that mentions no advantage-named constant; a simulator or extractor on
the bounded side (`Adv(protocol, sim) ≤ …`) or outside any advantage bound; an attack, whose
bounded side mentions no program variable; a reduction that appears only in premises or proofs
(the premise scan above covers premises); and a `PMF`-valued distinguisher applied to all its
arguments when none of them is a structure, which the constructed-constant rule reads as a law
(first gap above). A witness is recognized by the constants its conclusion mentions, so a
certificate about a larger program that merely contains the reduction counts. Conversely a
scheme or protocol built from a component on the bounding side only, such as
`Adv(A) = Adv(toScheme S, B A)`, is reported as a reduction: the baseline exempts it.

**Reductions run by a certified program.** An input line
`via\t<reduction>\t<its module>\t<program>\t<certificate>\t<equality>\t<its module>\t<headline>`
asks this mode to verify a `via_certified_program` baseline entry (`checkVia`), which records a
reduction `R` that a certified program `X` runs. The program `X`, its certificate `Y` and the
headline `H` must be public declarations, named as written. `R` and the equality `E` may also be
private: a private one is looked up, by its name without the private prefix, only in the module the
request gives for it, and it comes before a public declaration of the same name, so neither a
private nor a public declaration of the same name in another module is taken for it. The checks are:
all five declarations exist; `X` is a definition that finally yields a program; `Y` is a theorem
whose conclusion has a claim atom headed by an efficiency certificate (as for witnesses above) that
mentions `X`; `E` is a theorem whose conclusion, after its `∀`s and premises, is an equation `a = b`
between values that are not propositions, one side of which mentions `X` and the other `R` (so a
bound `≤`/`<`, an `↔` or a simulation predicate is rejected); and `H` is a theorem other than `Y`
and `E` whose conclusion has a claim atom of the kind `negligible` or `advantage` (`classify`),
directly or inside Prop-valued definitions unfolded at most five times, and whose statement mentions
`X` or `Y` or, failing that, whose proof does: the constants of its value and, at most three deep,
of the auxiliary declarations that Lean generates under its name. It prints `{"v": reduction, "p":
[problems], "at": "statement" | "proof" | "", "vm": [modules of the declarations found], "em":
module of `E` or "", "missing": [names not found]}` for each request, before the summary line.
`scripts/check_reduction_witnesses.py` compares `em` with the file the entry records for `E`.
Mentioning a constant is a syntactic test: the checks do not judge which arguments `E` equates,
under which hypotheses it holds, or what `Y` assumes. The conditions under which `E` holds are for
the reviewer to read, and the entry's `why` states them by hand.

**Entries scoped to one instance.** When `E` holds only at the instance of a generic `R` that `H`
uses, the request ends with `instance` and the entry's pinned consumers, each as `tag:name`
(`checkVia`). The pass then also computes the *referrers* of `R` (`referrersOf`): the public
declarations other than `R` whose statement or proof mentions `R` directly, through the
declarations that Lean generates under a name (a mention by `foo.proof_1` is one by `foo`, and a
mention of `R.eq_1` is one of `R`), or through private declarations, which are followed to the
declarations that mention them. A mention through another public declaration does not count, since
that declaration is a referrer itself. Only `R`'s module and the modules that import it, directly
or through other modules, can mention `R`, and only they are read. The checks are:

* the pinned consumers are exactly the referrers outside `R`'s module, so a new one fails;
* a consumer tagged `reduction` is a definition, and one tagged `headline` or `concrete` is a
  theorem;
* a `headline` consumer is on `H`'s *proof path*: `H` itself, or a constant of the scanned modules
  that `H`'s statement and proof use, directly or through other such constants (`proofPath`); `H`
  is not tagged `concrete`;
* every referring theorem other than `H`, in `R`'s module or outside it, is *concrete*
  (`notConcrete`): no premise, instance arguments included, has a claim atom headed by a named
  assumption (`assumptionHeads`, as for `--assumptions`), and neither a premise nor the conclusion
  makes a negligibility claim, directly or inside Prop-valued definitions unfolded at most five
  times (`securityConclusion`, as for `H`); an alias heading the whole statement is unfolded to
  collect its premises. Another theorem that rests on an assumption would be a second headline,
  which `E` was not checked against.

The verdict adds `"refs"`, the referrers outside `R`'s module; `"defs"`, the definitions among all
referrers that have no efficiency witness of their own, with their modules; and `"cdefs"`, the ones
that have. Unlike a reduction, such a definition is not certified by being mentioned in a certified
definition's body (`certificate?`'s `wrapper` kind): a generic wrapper of `R` run inside one
certified program at one instance would otherwise need no entry. `vm` includes the referrers'
modules. `scripts/check_reduction_witnesses.py` requires each definition in `defs` to have a
baseline entry of its own, a `gap` or `exempt` entry, which it keeps even when no theorem states a
bound with the definition; a definition with a witness of its own needs none. So the baseline
accounts for every definition that uses `R`. That does not establish that every headline downstream
of such a definition has its own certificate or via entry: a referrer is found by name, and a public
declaration stops the search, so a theorem that reaches `R` only through another public declaration
(a theorem that consumes `H`, or one about a definition that wraps `R`) is not a referrer.
Concreteness is recognized as above, so a premise that assumes a bound without `Negligible` or a
named assumption, such as `Adv ≤ ε`, or reaches one only after more than five unfoldings, is not
seen. Whether a `headline` consumer uses `R` at the instance that `E` covers is for the reviewer.

**Named assumptions.** With `--assumptions` (`lake env lean --run scripts/SecurityPremises.lean
<lib-dir> --assumptions`), for `scripts/check_hardness_assumptions.py`, it reports the named
assumptions instead. A *named assumption* is a Prop-valued definition or `structure` whose
definition mentions negligibility, an advantage or indistinguishability (a constant whose last
name component is `Negligible`, names an advantage as above, or contains `Indistinguishable`),
directly or through other Prop-valued declarations, at most five deep. No declaration is excluded
by its name: generic notions such as `Game.Indistinguishable` are reported too, and the inventory
decides which of them are vocabulary. An input line `<dir>\t<module>` reads a *context* module,
such as one of CSLib's, from another build directory: its declarations are followed and reported,
but its theorems are not scanned. It prints
`{"a": assumption, "m": module, "l": line, "doc": docstring}` for each named assumption (with
`"mdoc"` carrying the module docstring for context modules whose `.olean` provides one),
`{"t": theorem, "m": module, "l": line, "doc": docstring, "u": [assumptions]}` for each scanned
theorem whose premises' claim atoms are headed by named assumptions, and the same summary line.

**Bundled single-pass mode.** With `--bundle <premises> <assumptions> <reductions>` (or 4-arg
`--bundle <premises> <assumptions> <reductions> <semantic>`), every requested scan runs in one
process without deserializing the library's `.olean` files more than once. Any output path may be
`"-"` to skip that scan. When `<premises>` is requested, the scanned (`CslibFrontier`) modules are
loaded first and premises are written from that exact environment before context
(`<dir>\t<module>`) modules are merged in for `--assumptions`, `--reductions`, and `--semantic`,
using the same inputs as the standalone checks. All listed library modules are read in full,
including proof-only imports and the private parts of split modules.

**Changed-module scope directives.** In default, `--reductions`, and `--bundle` modes, standard
input may also include `scope_mode\t1` (enabling scoped mode even when no modules are in scope; any
other `scope_mode` line is rejected) and zero or more `scope\t<module>` lines. When scoped mode is
enabled, the full module environment is still loaded, premise scanning restricts to the scoped
modules, reduction scanning restricts to modules reachable for those modules and active `via`
requests (emitting `"skipped": true` marker rows for untouched `via` requests whose declarations
all exist), `--assumptions` and `--semantic` remain whole-library, and scoped summary rows add
`"scoped": true` and `"scope_modules": [...]`.

**Elaborated semantic faithfulness notices.** With `--semantic` (`security_premises <lib-dir>
--semantic`) or as the fourth output of `--bundle`, for `scripts/check_elaborated_semantics.py`, it
evaluates seven advisory elaborated-type semantic faithfulness checks:

* `frozen-domain-ppt`: `IsPPTOn`, `IsOraclePPTOn`, or `IsTidyOraclePPT*` applied to a frozen/finite
  input domain or encoding (`Unit`, `PUnit`, `Empty`, `PEmpty`, `Bool`, constant `Fin k`/`BitVec k`/
  `BitString k`, `encUnit`/`encSubsingleton`/`encBool`/`encFin`/`encBitVec`, compound `Prod`/`Sum`/
  `Option`/`Subtype`/`ULift`/`PLift`, type synonyms unfolded up to 8 steps, non-recursive finite
  enumeration/structure/inductive domains up to depth 4, and encoding aliases whose bodies are
  retained in `Env`). Opaque/axiom types whose finiteness comes only from a `[Fintype]`/`[Finite]`
  instance, function domains, and non-Crypto encoding definitions whose bodies are dropped are not
  detected.
* `fixed-digest-asymptotic-crhf`: `CollisionResistantForOn`/`CollisionResistantFor` or
  `*CollisionResistant*`/`*KeyCommitting*` families with a frozen `Param : Type _` or a constant
  non-variable-length `Digest : _ -> Type _`.
* `post-adversary-exists`: public Crypto theorems quantifying an adversary in leading `∀` binders
  followed by a top-level `∃` in the positive conclusion (excluding duplicates already reported by
  `existentialFindings`). Uses type-name and program-variable/binder-name heuristics, so adversaries
  under generic or excluded names (`*State`, `*View`, `*Query`, etc.) are not flagged.
* `unguarded-junk-op-in-prop`: totalized Mathlib junk operators without an antecedent guard.
* `toy-nonvacuity-witness`: named non-vacuity/inhabitation theorems with uninhabited domains or
  trivial 0-length witnesses.
* `unread-structure-field`: non-`Prop`, non-class `structure` fields in `CslibFrontier` never read
  across loaded modules (the default library scan excludes `CslibFrontierTests` and
  `CslibFrontierResults`).
* `ideal-headline-standin`: public Crypto theorems ending in `_ideal` stating a `negligible` or
  `indistinguishable` conclusion (up to 5 unfoldings) without a non-`_ideal` companion in the same
  module (heuristic based on the `_ideal` naming convention and helper-name exclusions).

Intra-module checks (Rules 4, 5, and Rule 6 read collection, plus compact Rule 1 candidate
extraction) run inside `ingestModuleParts` before freeing each module's `CompactedRegion`s; Rules 1,
2, 3, 6, and 7 are resolved in `writeSemantic` once the full environment is loaded. It prints one
JSON line per finding `{"r": rule, "n": decl, "m": module, "l": line, "d": detail}` followed by the
same summary line `{"theorems": scanned, "modules": read, "missing": [...]}`.
-/
open Lean

namespace CslibFrontierScripts.SecurityPremises

/-- The last component of a name, or `""`. -/
def last (n : Name) : String :=
  match n with
  | .str _ s => s
  | _ => ""

/-- Whether `s` is `pre` followed by digits, such as `eq_1`. -/
def numbered (pre s : String) : Bool :=
  s.startsWith pre && s.length > pre.length && (s.drop pre.length).all Char.isDigit

/-- Whether a name, without its private prefix, is one Lean generates. -/
def isGenerated (n : Name) : Bool :=
  let n := privateToUserName n
  let s := last n
  n.isInternalDetail || n.hasMacroScopes || numbered "match_" s || numbered "proof_" s ||
    numbered "eq_" s ||
    ["eq_def", "eq_unfold", "injEq", "inj", "induct", "induct_unfolding", "mutual_induct",
      "fun_cases", "fun_cases_unfolding", "congr_simp", "sizeOf_spec"].contains s

/-- Whether `s` is a Lean matcher name component (`match_<n>` or nested `match_<n>_<k>`). -/
def isMatcherSegment (s : String) : Bool :=
  s.startsWith "match_" && s.length > "match_".length &&
    ((s.drop "match_".length).toString.splitOn "_").all fun part =>
      !part.isEmpty && part.all Char.isDigit

/-- Whether a constant of a module is in scope: under `CslibFrontier.Crypto`, or named in the
namespace `Cslib.Crypto`. -/
def inScope (module : Name) (n : Name) : Bool :=
  (`CslibFrontier.Crypto).isPrefixOf module || (`Cslib.Crypto).isPrefixOf (privateToUserName n)

/-- Whether a last name component names an efficiency predicate. -/
def efficiencyName (s : String) : Bool :=
  s.startsWith "IsPPT" || s.startsWith "IsOraclePPT"

/-- Whether a last name component names an advantage. -/
def advantageName (s : String) : Bool :=
  s == "advantage" || s == "succProbability" || s.endsWith "Advantage"

/-- Type heads of infrastructure values: distributions and games, numbers, truth values, sets,
encodings and sorts. -/
def infrastructure : NameSet :=
  [`PMF, `Cslib.Crypto.Game, `Real, `NNReal, `ENNReal, `Nat, `Int, `Rat, `Bool, `Prop, `Set,
    `Function.Embedding].foldl (·.insert ·) {}

/-- Result types of infrastructure functions: predicates, tests and numeric functions. -/
def infrastructureCodomain : NameSet :=
  [`Real, `NNReal, `ENNReal, `Nat, `Int, `Rat, `Bool, `Prop, `Function.Embedding].foldl
    (·.insert ·) {}

/-- Result types of ensembles and game families when indexed by the security parameter alone. -/
def ensembleCodomain : NameSet :=
  [`PMF, `Cslib.Crypto.Game].foldl (·.insert ·) {}

/-- Containers of a membership that are not adversary classes. -/
def ignoredContainers : NameSet :=
  [`PMF.support, `Set.range, `Finset.range, `List.range, `List.map, `Finset.univ, `Set.univ,
    `Finset.Icc, `Finset.Ico, `Set.Icc, `Set.Ico, `Set.Iio, `Set.Ioi].foldl (·.insert ·) {}

/-- A binder's name, or `#i` for the `i`-th binder when its name is inaccessible, as for a premise
written with an arrow. -/
def binderLabel (n : Name) (i : Nat) : String :=
  if n.hasMacroScopes || n.isAnonymous then s!"#{i}" else n.toString

/-- The domains of the leading `∀`s of `e`. -/
partial def forallDomains : Expr → Array Expr
  | .forallE _ t b _ => #[t] ++ forallDomains b
  | .mdata _ b => forallDomains b
  | _ => #[]

/-- The leading `∀`s of `e` stripped (with loose bound variables left in place). -/
partial def stripForall : Expr → Expr
  | .forallE _ _ b _ => stripForall b
  | .mdata _ b => stripForall b
  | e => e

/-- `e` with its first `k` leading `∀`s stripped. -/
def dropForall : Nat → Expr → Expr
  | k + 1, .forallE _ _ b _ => dropForall k b
  | k, .mdata _ b => dropForall k b
  | _, e => e

/-- One module requested on standard input, with its original input position, build directory,
module name and scan flag (`false` for `<dir>\t<module>` context modules). -/
structure ModuleSpec where
  index : Nat
  dir : System.FilePath
  mod : String
  scan : Bool

/-- Detached per-module scan payload kept after unmapping the module's `.olean` regions. -/
structure ScannedMod where
  name : Name
  imports : Array Name
  inScopeTheorems : Array TheoremVal
  scopeConsts : Array Name := #[]

/-- Optional changed-module scope filter supplied via `scope_mode\t1` / `scope\t<module>` lines on
standard input for pull-request bundle scans (`premises` and `reductions` only; `assumptions` and
`semantic` remain whole-library). -/
structure ScopeFilter where
  modules : NameSet := {}
  moduleNames : Array Name := #[]
  rawNames : Array String := #[]

/-- The environment: every constant of the listed modules, with its module, and their
docstrings. All values stored in `Env` are detached onto the Lean heap so `.olean`
`CompactedRegion` mappings can be released module-by-module during loading. -/
structure Env where
  consts : Std.HashMap Name ConstantInfo := {}
  moduleOf : Std.HashMap Name Name := {}
  skip : Std.HashSet Name := {}
  docs : Std.HashMap Name String := {}
  moduleDocs : Std.HashMap Name String := {}
  lines : Std.HashMap Name Nat := {}
  reducible : Std.HashSet Name := {}
  matchers : Std.HashMap Name Nat := {}
  specsByMod : Std.HashMap Name ModuleSpec := {}

/-- Whether `c` is a compiler-generated match congruence theorem
(`Lean.Meta.Match.realizeMatchCongrEqn`, named `<matcher>.congr_eq_<idx>`). Unlike pure-name
`isGenerated`, this checks loaded `.olean` metadata so ordinary source declarations named
`congr_eq_<n>` (even under a `.match_<n>` namespace) still enter every audit:
* `c` is a theorem (`.thmInfo`) with no source declaration range in `Lean.declRangeExt`;
* its user name is `<p>.congr_eq_<idx>` (`idx ≥ 1`) with a matcher-shaped `<p>`;
* its stripped conclusion is `HEq (<p> …) _`;
* when `<p>` is loaded in `env.consts`, `<p>` is registered in `Lean.Meta.Match.Extension` with
  `idx ≤ numAlts`. -/
def isGeneratedMatchCongrEq (env : Env) (c : Name) : Bool := Id.run do
  let some (.thmInfo v) := env.consts[c]? | return false
  if env.lines.contains c then return false
  let u := privateToUserName c
  let s := last u
  unless numbered "congr_eq_" s do return false
  let some idx := (s.drop "congr_eq_".length).toString.toNat? | return false
  if idx == 0 then return false
  let p := c.getPrefix
  if p.isAnonymous then return false
  unless isMatcherSegment (last (privateToUserName p)) do return false
  match env.matchers[p]? with
  | some numAlts => if idx > numAlts then return false
  | none => if env.consts.contains p then return false
  let concl := (stripForall v.type).consumeMData
  return concl.isAppOfArity ``HEq 4 &&
    concl.appFn!.appFn!.appArg!.consumeMData.getAppFn.isConstOf p

/-- Whether `c` is compiler-generated, either by Lean's pure-name rules (`isGenerated`) or as a
materialized match congruence theorem (`isGeneratedMatchCongrEq`). -/
def isGeneratedInEnv (env : Env) (c : Name) : Bool :=
  isGenerated c || isGeneratedMatchCongrEq env c

/-- `type` with type synonyms of the environment at its head unfolded (`fuel` times at most). -/
partial def unfoldSynonyms (env : Env) (fuel : Nat) (type : Expr) : Expr :=
  match fuel, type.consumeMData.getAppFn with
  | fuel + 1, .const c _ =>
    if infrastructure.contains c then type else
    match env.consts[c]? with
    | some (.defnInfo v) =>
      match stripForall v.type with
      | .sort _ =>
        unfoldSynonyms env fuel (v.value.beta type.consumeMData.getAppArgs).headBeta
      | _ => type
    | _ => type
  | _, _ => type

/-- The final result of a type, with type synonyms of the environment unfolded at each step. -/
partial def finalResult (env : Env) (fuel : Nat) (type : Expr) : Expr :=
  match fuel, (unfoldSynonyms env 8 type).consumeMData with
  | fuel + 1, t@(.forallE ..) => finalResult env fuel (stripForall t)
  | _, t => t

/-- Whether `type` is an encoding (`Function.Embedding`) or a non-recursive single-constructor
structure whose non-parameter fields are all non-`Prop` types (`Type _`) or encodings (nested at
most `fuel` deep), with at least one encoding field (such as `PartyEncoding` and
`ProtocolFamily.Encoding`). -/
partial def isEncodingType (env : Env) (fuel : Nat) (type : Expr) : Bool :=
  match (finalResult env 8 type).consumeMData.getAppFn with
  | .const c _ =>
    if c == `Function.Embedding then true
    else if fuel == 0 then false
    else
      match env.consts[c]? with
      | some (.inductInfo v) =>
        match v.ctors, v.isRec with
        | [k], false =>
          match env.consts[k]? with
          | some info =>
            let fields := forallDomains (dropForall v.numParams info.type)
            let hasEnc := fields.any (isEncodingType env (fuel - 1))
            hasEnc && fields.all fun d =>
              match (finalResult env 8 d).consumeMData with
              | .sort (.succ _) => true
              | _ => isEncodingType env (fuel - 1) d
          | none => false
        | _, _ => false
      | _ => false
  | _ => false

/-- The head of a type after unfolding type synonyms: a constant, or `Prop` for a sort. -/
def typeHead (env : Env) (type : Expr) : Option Name :=
  match (unfoldSynonyms env 8 type).consumeMData.getAppFn with
  | .sort _ => some `Prop
  | .const c _ => some c
  | _ => none

/-- Whether a binder domain is an object type, such as an adversary or a scheme: not a sort, a
type variable, a function, a number, truth value, set, distribution or game. -/
def objectDomain (env : Env) (domain : Expr) : Bool :=
  match (unfoldSynonyms env 8 domain).consumeMData with
  | .sort _ | .forallE .. => false
  | d =>
    match typeHead env d with
    | some h => !infrastructure.contains h
    | none => false

/-- Whether one of the first `k` binders of `type` is explicit with an object domain. -/
def objectArgument (env : Env) (type : Expr) : Nat → Bool
  | k + 1 =>
    match type.consumeMData with
    | .forallE _ d b bi => bi.isExplicit && objectDomain env d || objectArgument env b k
    | _ => false
  | 0 => false

/-- Whether the constant `c`, applied to `k` arguments, is a constructed object (see the module
docstring): a value of an algorithmic type (a program, a structure such as a scheme or adversary),
a function other than a predicate, test or numeric function, or a distribution, ensemble or game
applied to an object. -/
def constructedAt (env : Env) (c : Name) (k : Nat) : Bool := Id.run do
  let some info := env.consts[c]? | return false
  let some m := env.moduleOf[c]? | return false
  unless inScope m c do return false
  if env.skip.contains c || isGeneratedInEnv env c then return false
  match info with
  | .defnInfo _ | .opaqueInfo _ => pure ()
  | _ => return false
  let s := (last c).toLower
  if s.contains "game" || s.contains "experiment" || advantageName (last c) then return false
  let rest := unfoldSynonyms env 8 (dropForall k info.type)
  if isEncodingType env 3 rest then return false
  -- A distribution, ensemble or game applied to an object, such as `simulatorView A`.
  let derived := objectArgument env info.type k
  match rest.consumeMData with
  | .forallE .. =>
    match typeHead env (stripForall rest) with
    | some h =>
      if ensembleCodomain.contains h &&
          (forallDomains rest).all (·.consumeMData.isConstOf `Nat) then derived
      else !infrastructureCodomain.contains h
    | none => true
  | .sort _ => false
  | r =>
    match typeHead env r with
    | some h => !infrastructure.contains h || ensembleCodomain.contains h && derived
    | none => true

/-- The constructed constants of `e`, each judged at the number of arguments it is applied to. -/
partial def constructedIn (env : Env) (e : Expr) : StateM NameSet Unit := do
  match e with
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    match f with
    | .const c _ => if constructedAt env c args.size then modify (·.insert c)
    | _ => constructedIn env f
    args.forM (constructedIn env)
  | .const c _ => if constructedAt env c 0 then modify (·.insert c)
  | .lam _ t b _ | .forallE _ t b _ => constructedIn env t; constructedIn env b
  | .letE _ t v b _ => constructedIn env t; constructedIn env v; constructedIn env b
  | .mdata _ b | .proj _ _ b => constructedIn env b
  | _ => pure ()

/-- The constructed constants of the expressions `es`. -/
def constructedOf (env : Env) (es : Array Expr) : NameSet :=
  ((es.forM (constructedIn env)).run {}).2

/-- Whether `e` mentions an advantage. -/
def mentionsAdvantage (e : Expr) : Bool :=
  e.getUsedConstants.any fun c => advantageName (last c)

/-- The claim atoms of a hypothesis type: through its own `∀`s and premises, `∧`, `∃`, `∀ᶠ` and
metadata. -/
partial def atoms (e : Expr) : Array Expr :=
  match e with
  | .forallE _ _ b _ => atoms b
  | .mdata _ b => atoms b
  | .lam _ _ b _ => atoms b
  | e =>
    if e.isAppOfArity ``And 2 then atoms e.appFn!.appArg! ++ atoms e.appArg!
    else if e.isAppOfArity ``Exists 2 then atoms e.appArg!
    else if e.isAppOfArity `Filter.Eventually 3 then atoms e.appFn!.appArg!
    else #[e]

/-- The explicit arguments of an application of `f`, when the environment has `f`; otherwise all
of them. -/
def explicitArgs (env : Env) (f : Name) (args : Array Expr) : Array Expr := Id.run do
  let some info := env.consts[f]? | return args
  let mut type := info.type
  let mut out := #[]
  for a in args do
    match type.consumeMData with
    | .forallE _ _ b bi =>
      if bi.isExplicit then out := out.push a
      type := b
    | _ => out := out.push a
  return out

/-- The explicit non-encoding arguments of an efficiency predicate `f`, dropping encoding
parameters (`Function.Embedding` and encoding structures such as `ProtocolFamily.Encoding`) so
that a scheme or group family appearing inside an encoding's type index does not flag a caller's
variable as constructed. -/
def efficiencySubjects (env : Env) (f : Name) (args : Array Expr) : Array Expr := Id.run do
  let some info := env.consts[f]? | return args
  let mut type := info.type
  let mut out := #[]
  for a in args do
    match type.consumeMData with
    | .forallE _ d b bi =>
      if bi.isExplicit && !isEncodingType env 3 d then out := out.push a
      type := b
    | _ => out := out.push a
  return out

/-- The kind and subjects of a security atom, or `none`. -/
def classify (env : Env) (e : Expr) : Option (String × Array Expr) :=
  match e.getAppFn with
  | .const f _ =>
    let s := last f
    let all := e.getAppArgs
    let args := explicitArgs env f all
    if s == "Negligible" then some ("negligible", args)
    else if (f == ``LE.le || f == ``LT.lt || f == ``GE.ge || f == ``GT.gt) && all.size == 4 then
      if mentionsAdvantage all[2]! || mentionsAdvantage all[3]! then
        some ("advantage", #[all[2]!, all[3]!])
      else none
    else if f == ``Membership.mem && all.size == 5 then
      match all[3]!.getAppFn with
      | .const g _ => if ignoredContainers.contains g then none else some ("member", #[all[4]!])
      | _ => some ("member", #[all[4]!])
    else if efficiencyName s then some ("efficiency", efficiencySubjects env f all)
    else if s.contains "Indistinguishable" then some ("indistinguishable", args)
    else none
  -- A bound predicate, such as an abstract admissibility class `Admissible B`.
  | .bvar _ | .fvar _ => if e.getAppNumArgs > 0 then some ("member", e.getAppArgs) else none
  | _ => none

/-- Unfold a Prop-valued definition of the environment heading `e`, once. -/
def unfoldProp? (env : Env) (e : Expr) : Option Expr := do
  let .const c _ := e.getAppFn | none
  let .defnInfo v ← env.consts[c]? | none
  let .sort .zero := stripForall v.type | none
  some (v.value.beta e.getAppArgs).headBeta

/-- The security atoms of a hypothesis type that mention a constructed object, as
`(kind, constructed constants)`. Within an unfolded definition, only the constructed constants of
its arguments (`allowed`) count: the objects that a notion's own definition builds, such as the
dummy adversary of UC emulation, are part of the notion. -/
partial def findings (env : Env) (fuel : Nat) (allowed : Option NameSet) (e : Expr) :
    Array (String × Array Name) :=
  (atoms e).foldl (init := #[]) fun acc a =>
    match classify env a with
    | some (k, subjects) =>
      let cs := (constructedOf env subjects).toArray.filter fun c =>
        allowed.all (·.contains c)
      if cs.isEmpty then acc else acc.push (k, cs)
    | none =>
      match fuel, unfoldProp? env a with
      | fuel + 1, some u =>
        let args := constructedOf env a.getAppArgs
        let allowed := some (allowed.elim args fun s => args.filter s.contains)
        if args.isEmpty then acc else
        acc ++ (findings env fuel allowed u).map fun (k, cs) => ("unfolded " ++ k, cs)
      | _, _ => acc

/-- The constructed constants of `e` applied to an argument that mentions one of `vars`. -/
partial def constructedWith (env : Env) (vars : Array FVarId) (e : Expr) :
    StateM NameSet Unit := do
  match e with
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    match f with
    | .const c _ =>
      if constructedAt env c args.size &&
          args.any (·.hasAnyFVar (vars.contains ·)) then
        modify (·.insert c)
    | _ => constructedWith env vars f
    args.forM (constructedWith env vars)
  | .lam _ t b _ | .forallE _ t b _ => constructedWith env vars t; constructedWith env vars b
  | .letE _ t v b _ =>
    constructedWith env vars t; constructedWith env vars v; constructedWith env vars b
  | .mdata _ b | .proj _ _ b => constructedWith env vars b
  | _ => pure ()

/-- Advantage bounds in a conclusion that hold only for some existentially chosen parameters of
a constructed reduction, such as `∃ m₀ m₁, … ≤ Adv(B A m₀ m₁)`: the constructed constants applied
to an `∃`-bound variable in an advantage inequality under the `∃`. The textbook reduction chooses
such parameters itself (by sampling), so the bound does not give a uniform reduction. -/
partial def existentialFindings (env : Env) (vars : Array FVarId) (fresh : Nat) (e : Expr) :
    Array Name :=
  match e with
  | .forallE _ _ b _ | .mdata _ b => existentialFindings env vars fresh b
  | e =>
    if e.isAppOfArity ``And 2 then
      existentialFindings env vars fresh e.appFn!.appArg! ++
        existentialFindings env vars fresh e.appArg!
    else if e.isAppOfArity ``Exists 2 then
      match e.appArg!.consumeMData with
      | .lam _ _ body _ =>
        let x : FVarId := ⟨.num `_exists fresh⟩
        existentialFindings env (vars.push x) (fresh + 1) (body.instantiate1 (.fvar x))
      | _ => #[]
    else if vars.isEmpty then #[]
    else
      match classify env e with
      | some ("advantage", subjects) =>
        (((subjects.forM (constructedWith env vars)).run {}).2).toArray
      | _ => #[]

/-- Whether `e`, under its `fun`s, is the variable `x` or an application of it. -/
partial def headedBy (x : FVarId) (e : Expr) : Bool :=
  match e.consumeMData with
  | .lam _ _ b _ => headedBy x b
  | e => e.getAppFn.consumeMData.isFVarOf x

/-- The variables among `vars` to which the hypothesis type `premise` gives an efficiency or
class-membership claim, whose subject is the variable or a function that applies it, as in
`hD : IsOraclePPT encBool D`, `IsPPTOn … (fun p => test p.1 p.2)` or `D ∈ 𝒟`. -/
def certifiedBy (env : Env) (vars : Array FVarId) (premise : Expr) : Array FVarId :=
  (atoms premise).foldl (init := #[]) fun acc a =>
    match classify env a with
    | some ("efficiency", subjects) | some ("member", subjects) =>
      acc ++ vars.filter fun x => subjects.any (headedBy x)
    | _ => acc

/-- Realization premises: an equation one side of which mentions a variable `x` of `certified`
and the other side does not, but applies a constructed constant to another of the theorem's
variables `vars`. With `x`'s efficiency premise, it assumes that the constructed object has an
efficient realization, as in `hreal : eval (prfRealGame family D n) = … (nonceFnDistinguisher
(seed n) (hash n) (forger n))` beside `hD : IsOraclePPT encBool D`. Only `x` is excluded on the
other side, and it does not occur there: the other variable may be certified too, as the input
adversary is in `D.run n = (reduction A).run n` beside `hA : A.IsPPT` and `hD : D.IsPPT`.
Returns the constructed constants of the other side. -/
def realizations (env : Env) (certified vars : Array FVarId) (premise : Expr) : Array Name :=
  (atoms premise).foldl (init := #[]) fun acc a =>
    if a.isAppOfArity ``Eq 3 then
      let side (s t : Expr) : Array Name :=
        if certified.any fun x => s.containsFVar x && !t.containsFVar x then
          ((constructedWith env vars t).run {}).2.toArray
        else #[]
      acc ++ side a.appFn!.appArg! a.appArg! ++ side a.appArg! a.appFn!.appArg!
    else acc

/-! ### Named assumptions, for `scripts/check_hardness_assumptions.py` -/

/-- The constants that a proposition-valued declaration's definition mentions: the body of a
definition whose type ends in `Prop`, or the fields of an inductive proposition such as a
`structure … : Prop`. `none` for any other constant. -/
def propositionConstants? (env : Env) (c : Name) : Option (Array Name) :=
  match env.consts[c]? with
  | some (.defnInfo v) =>
    match stripForall v.type with
    | .sort .zero => some v.value.getUsedConstants
    | _ => none
  | some (.inductInfo v) =>
    match stripForall v.type with
    | .sort .zero => some <| v.ctors.foldl (init := #[]) fun acc k =>
        acc ++ ((env.consts[k]?).map (·.type.getUsedConstants)).getD #[]
    | _ => none
  | _ => none

/-- Whether a last name component names a security atom: negligibility, an advantage or
indistinguishability. This decides only what a definition must reach to be security-shaped. -/
def securityAtomName (s : String) : Bool :=
  s == "Negligible" || advantageName s || s.contains "Indistinguishable"

/-- Whether `c` is a proposition-valued declaration that states a security claim: its definition
mentions a security atom, directly or through proposition-valued declarations of the environment
at most `fuel` deep. -/
partial def securityShaped (env : Env) (fuel : Nat) (c : Name) : Bool :=
  match propositionConstants? env c with
  | some cs => cs.any fun d =>
      securityAtomName (last d) || fuel > 0 && d != c && securityShaped env (fuel - 1) d
  | none => false

/-- Whether `c` is a *named assumption*: a security-shaped proposition-valued declaration that
Lean does not generate. Its name excludes nothing: a declaration named like a security atom, such
as `Game.Indistinguishable` or a library-specific `KeysIndistinguishable`, is reported when its
definition is security-shaped, and the assumptions inventory records which ones are generic
vocabulary. -/
def namedAssumption (env : Env) (c : Name) : Bool :=
  !isGeneratedInEnv env c && !env.skip.contains c && securityShaped env 5 c

/-- The named assumptions that head the claim atoms of a hypothesis type. -/
def assumptionHeads (env : Env) (ty : Expr) : Array Name :=
  (atoms ty).foldl (init := #[]) fun acc a =>
    match a.getAppFn with
    | .const c _ => if namedAssumption env c && !acc.contains c then acc.push c else acc
    | _ => acc

unsafe def docEntries (entries : Array (Name × Array EnvExtensionEntry)) :
    Array (Name × String) := Id.run do
  let mut out := #[]
  for (ext, es) in entries do
    if ext == `Lean.docStringExt then
      for e in es do
        out := out.push (unsafeCast e : Name × String)
  return out

unsafe def moduleDocEntries (entries : Array (Name × Array EnvExtensionEntry)) :
    Array String := Id.run do
  let mut out := #[]
  for (ext, es) in entries do
    if privateToUserName ext == `Lean.moduleDocExt then
      for e in es do
        out := out.push (unsafeCast e : ModuleDoc).doc
  return out

/-- The instances and structure projections of a module. -/
unsafe def skipped (entries : Array (Name × Array EnvExtensionEntry)) : NameSet := Id.run do
  let mut out : NameSet := {}
  for (ext, es) in entries do
    if ext == `Lean.projectionFnInfoExt then
      for e in es do
        out := out.insert (unsafeCast e : Name × ProjectionFunctionInfo).1
    if ext == `Lean.Meta.instanceExtension then
      for e in es do
        let entry := match (unsafeCast e : ScopedEnvExtension.Entry Meta.InstanceEntry) with
          | .global a => a
          | .scoped _ a => a
        if let some n := entry.globalName? then out := out.insert n
  return out

/-- The `@[reducible]` definitions of a module, `abbrev`s among them. -/
unsafe def reducibles (entries : Array (Name × Array EnvExtensionEntry)) : Array Name := Id.run do
  let mut out := #[]
  for (ext, es) in entries do
    if ext == `reducibilityCore then
      for e in es do
        let (n, status) := (unsafeCast e : Name × ReducibilityStatus)
        if status matches .reducible then out := out.push n
  return out

/-- The matchers registered by Lean's match compiler in a module, with their alternative count. -/
unsafe def matcherEntries (entries : Array (Name × Array EnvExtensionEntry)) :
    Array (Name × Nat) := Id.run do
  let mut out := #[]
  for (ext, es) in entries do
    if ext == `Lean.Meta.Match.Extension.extension then
      for e in es do
        let entry := (unsafeCast e : Meta.Match.Extension.Entry)
        out := out.push (entry.name, entry.info.numAlts)
  return out

/-- Parse standard input into ordered module specifications, `via\t…` requests, and an optional
changed-module scope filter (`scope_mode\t1` and/or `scope\t<module>`). -/
def readInput (libDir : System.FilePath) :
    IO (Array ModuleSpec × Array (Array String) × Option ScopeFilter) := do
  let stdin ← IO.getStdin
  let mut specs : Array ModuleSpec := #[]
  let mut requests : Array (Array String) := #[]
  let mut scopeEnabled := false
  let mut scopeMods : NameSet := {}
  let mut scopeModNames : Array Name := #[]
  let mut scopeRaw : Array String := #[]
  let mut index := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let raw := line.trimAscii.toString
    if raw.isEmpty then continue
    match raw.splitOn "\t" with
    | "via" :: fields =>
      requests := requests.push fields.toArray
      continue
    | ["scope_mode", "1"] =>
      scopeEnabled := true
      continue
    | "scope_mode" :: _ =>
      throw <| IO.userError s!"invalid `scope_mode` directive `{raw}` (expected `scope_mode\\t1`)"
    | ["scope", mod] =>
      scopeEnabled := true
      if !mod.isEmpty then
        let mn := mod.toName
        unless scopeMods.contains mn do
          scopeMods := scopeMods.insert mn
          scopeModNames := scopeModNames.push mn
          scopeRaw := scopeRaw.push mod
      continue
    | [dir, mod] =>
      specs := specs.push { index, dir := (dir : System.FilePath), mod, scan := false }
      index := index + 1
    | _ =>
      specs := specs.push { index, dir := libDir, mod := raw, scan := true }
      index := index + 1
  let scope? := if scopeEnabled then
    some { modules := scopeMods, moduleNames := scopeModNames, rawNames := scopeRaw }
  else
    none
  return (specs, requests, scope?)

/-- Copy `s` into a fresh heap-allocated `String` so it never aliases a `CompactedRegion`. -/
@[noinline] private def detachString (s : String) : String :=
  if s.isEmpty then ""
  else String.fromUTF8! s.toUTF8

/-- Reallocate multi-limb `mpz` `Nat` values onto the Lean heap so they never alias a region. -/
@[noinline] private def detachBigNat (n : Nat) : Nat :=
  Nat.sub (Nat.add n 1) 1

@[inline] private def detachNat (n : Nat) : Nat :=
  if n < (1 <<< 62) then n else detachBigNat n

/-- Cross-module detached `Name` interning pool paired with per-module pointer memo tables
that preserve DAG sharing within each `.olean` part and are cleared before `CompactedRegion.free`. -/
private structure Detacher where
  namePool : Std.HashMap Name Name := {}
  nameMemo : Std.HashMap USize Name := {}
  levelMemo : Std.HashMap USize Level := {}
  exprMemo : Std.HashMap USize Expr := {}

private unsafe def internNameAux (n : Name) : StateM Detacher Name := do
  match n with
  | .anonymous => return .anonymous
  | _ =>
    let addr := ptrAddrUnsafe n
    let st ← get
    if let some d := st.nameMemo[addr]? then
      return d
    if let some d := st.namePool[n]? then
      modify fun s => { s with nameMemo := s.nameMemo.insert addr d }
      return d
    let d ← match n with
      | .anonymous => pure .anonymous
      | .str p str =>
        let dp ← internNameAux p
        pure (Name.mkStr dp (detachString str))
      | .num p k =>
        let dp ← internNameAux p
        pure (Name.mkNum dp (detachNat k))
    modify fun s =>
      { s with namePool := s.namePool.insert d d, nameMemo := s.nameMemo.insert addr d }
    return d

private unsafe def detachLevelAux (u : Level) : StateM Detacher Level := do
  match u with
  | .zero => return .zero
  | _ =>
    let addr := ptrAddrUnsafe u
    if let some d := (← get).levelMemo[addr]? then return d
    let d ← match u with
      | .zero => pure .zero
      | .succ v => Level.succ <$> detachLevelAux v
      | .max a b => Level.max <$> detachLevelAux a <*> detachLevelAux b
      | .imax a b => Level.imax <$> detachLevelAux a <*> detachLevelAux b
      | .param n => Level.param <$> internNameAux n
      | .mvar id => (fun n => Level.mvar ⟨n⟩) <$> internNameAux id.name
    modify fun s => { s with levelMemo := s.levelMemo.insert addr d }
    return d

private unsafe def detachExprAux (e : Expr) : StateM Detacher Expr := do
  let addr := ptrAddrUnsafe e
  if let some d := (← get).exprMemo[addr]? then return d
  let d ← match e with
    | .bvar idx => pure (.bvar (detachNat idx))
    | .fvar id => (fun n => .fvar ⟨n⟩) <$> internNameAux id.name
    | .mvar id => (fun n => .mvar ⟨n⟩) <$> internNameAux id.name
    | .sort u => .sort <$> detachLevelAux u
    | .const c us => .const <$> internNameAux c <*> us.mapM detachLevelAux
    | .app f a => .app <$> detachExprAux f <*> detachExprAux a
    | .lam n t b bi => .lam <$> internNameAux n <*> detachExprAux t <*> detachExprAux b <*> pure bi
    | .forallE n t b bi =>
      .forallE <$> internNameAux n <*> detachExprAux t <*> detachExprAux b <*> pure bi
    | .letE n t v b nd =>
      .letE <$> internNameAux n <*> detachExprAux t <*> detachExprAux v <*> detachExprAux b <*>
        pure nd
    | .lit (.natVal v) => pure (.lit (.natVal (detachNat v)))
    | .lit (.strVal s) => pure (.lit (.strVal (detachString s)))
    | .lit (.byteArrayVal ba) =>
      let dba := if ba.isEmpty then ByteArray.empty else ba.copySlice 0 ByteArray.empty 0 ba.size
      pure (.lit (.byteArrayVal dba))
    | .mdata _ b => .mdata {} <$> detachExprAux b
    | .proj tn idx s => .proj <$> internNameAux tn <*> pure (detachNat idx) <*> detachExprAux s
  modify fun s => { s with exprMemo := s.exprMemo.insert addr d }
  return d

/-- Collect declaration names explicitly mentioned in `via` requests so their theorem statements
are detached during initial module loading even when declared outside `inScope`. -/
private def collectRequestNames (requests : Array (Array String)) : Std.HashSet Name := Id.run do
  let mut out : Std.HashSet Name := {}
  for fields in requests do
    for idx in [0, 2, 3, 4, 6] do
      if let some s := fields[idx]? then
        if !s.isEmpty then
          out := out.insert s.toName
    if fields.size ≥ 8 && fields[7]? == some "instance" then
      for raw in fields.extract 8 do
        match raw.splitOn ":" with
        | _ :: rest =>
          let cname := ":".intercalate rest
          if !cname.isEmpty then out := out.insert cname.toName
        | [] => pure ()
  return out

/-- Open and validate the `.olean` (and split `.server`/`.private`) parts for `spec`. -/
private unsafe def readModulePartsFor (spec : ModuleSpec) :
    IO (Option (Array (ModuleData × CompactedRegion))) := do
  let base := (spec.dir / System.FilePath.mk (spec.mod.replace "." "/")).addExtension "olean"
  unless ← base.pathExists do
    return none
  let split ← (base.addExtension "private").pathExists
  let server ← (base.addExtension "server").pathExists
  unless split == server do
    throw <| IO.userError s!"incomplete split module outputs for {base}"
  let paths := if split then #[base, base.addExtension "server", base.addExtension "private"]
    else #[base]
  let parts ← readModuleDataParts paths
  let some (exportedData, _) := parts[0]? |
    throw <| IO.userError s!"cannot read {base}"
  unless exportedData.isModule == split do
    throw <| IO.userError s!"incomplete split module outputs for {base}"
  unless (parts[if split then 2 else 0]?).isSome do
    throw <| IO.userError s!"cannot read {base}"
  return some parts

private def isSortValuedDecl (env : Env) (n : Name) : Bool :=
  match env.consts[n]? with
  | some (.defnInfo v) => (stripForall v.type).isSort
  | some (.inductInfo v) => (stripForall v.type).isSort
  | _ => false

private unsafe def detachConstAux (m dn : Name) (scan : Bool)
    (requestNames : @& Std.HashSet Name) (c : ConstantInfo) :
    StateM Detacher (ConstantInfo × Option TheoremVal) := do
  match c with
  | .defnInfo v =>
    let u := privateToUserName dn
    let isSort := (stripForall v.type).isSort
    let keepVal := inScope m dn || isSort
    let keepType := keepVal || requestNames.contains dn || requestNames.contains u
    let dtype ← if keepType then detachExprAux v.type else pure (.bvar 0)
    let dval ← if keepVal then detachExprAux v.value else pure (.bvar 0)
    return (.defnInfo {
      name := dn, levelParams := [], type := dtype, value := dval,
      hints := .opaque, safety := v.safety, all := []
    }, none)
  | .thmInfo v =>
    let scope := inScope m dn
    let u := privateToUserName dn
    let keepType := scope || numbered "congr_eq_" (last u) ||
      requestNames.contains dn || requestNames.contains u
    let dtype ← if keepType then detachExprAux v.type else pure (.bvar 0)
    let tv : TheoremVal := {
      name := dn, levelParams := [], type := dtype, value := .bvar 0, all := []
    }
    return (.thmInfo tv, if scan && scope then some tv else none)
  | .opaqueInfo v =>
    let u := privateToUserName dn
    let keepType := inScope m dn || requestNames.contains dn || requestNames.contains u
    let dtype ← if keepType then detachExprAux v.type else pure (.bvar 0)
    return (.opaqueInfo {
      name := dn, levelParams := [], type := dtype, value := .bvar 0,
      isUnsafe := v.isUnsafe, all := []
    }, none)
  | .axiomInfo v =>
    let u := privateToUserName dn
    let keepType := inScope m dn || requestNames.contains dn || requestNames.contains u
    let dtype ← if keepType then detachExprAux v.type else pure (.bvar 0)
    return (.axiomInfo {
      name := dn, levelParams := [], type := dtype, isUnsafe := v.isUnsafe
    }, none)
  | .inductInfo v =>
    let dtype ← detachExprAux v.type
    let dctors ← v.ctors.mapM internNameAux
    return (.inductInfo {
      name := dn, levelParams := [], type := dtype,
      numParams := detachNat v.numParams, numIndices := 0, all := [], ctors := dctors,
      numNested := 0, isRec := v.isRec, isUnsafe := v.isUnsafe,
      isImpredicative := v.isImpredicative, isK := v.isK,
      hasProjections := v.hasProjections, hasEta := v.hasEta, hasLargeElim := v.hasLargeElim
    }, none)
  | .ctorInfo v =>
    let dtype ← detachExprAux v.type
    return (.ctorInfo {
      name := dn, levelParams := [], type := dtype, induct := .anonymous,
      cidx := 0, numParams := 0, numFields := 0, isUnsafe := v.isUnsafe
    }, none)
  | .recInfo v =>
    return (.recInfo {
      name := dn, levelParams := [], type := .bvar 0, all := [],
      numParams := 0, numIndices := 0, numMotives := 0, numMinors := 0,
      rules := [], k := v.k, isUnsafe := v.isUnsafe
    }, none)
  | .quotInfo v =>
    return (.quotInfo {
      name := dn, levelParams := [], type := .bvar 0, kind := v.kind
    }, none)

/-! ### Elaborated-type semantic faithfulness checks (`--semantic`) -/

/-- One advisory elaborated-type semantic faithfulness finding. -/
structure SemanticHit where
  rule : String
  decl : Name
  module : Name
  line : Nat
  detail : String

/-- Compact detached descriptor for one non-`Prop`, non-class structure field checked by
`unread-structure-field`. -/
structure StructFieldDecl where
  structName : Name
  fieldName : Name
  projName : Name
  fieldIdx : Nat
  numParams : Nat
  module : Name
  line : Nat

/-- Compact detached `IsPPTOn` / `IsOraclePPTOn` / `IsTidyOraclePPT*` call sites for one
declaration, collected during `ingestSemanticModule` and resolved in `writeSemantic` once the full
environment is loaded. -/
structure PptDeclCandidates where
  decl : Name
  module : Name
  line : Nat
  calls : Array (String × Expr × Expr)

/-- Cross-module semantic scan accumulator carried across `loadSpecs` only when
`needSemantic := true`. Stores strictly compact heap-detached records. -/
structure SemanticState where
  hits : Array SemanticHit := #[]
  scanned : Nat := 0
  pptCandidates : Array PptDeclCandidates := #[]
  structFields : Array StructFieldDecl := #[]
  readProjH1 : Std.HashSet UInt64 := {}
  readProjH2 : Std.HashSet UInt64 := {}
  readProjIdx : Std.HashSet (UInt64 × UInt64 × Nat) := {}
  recMinArgs : Std.HashMap (UInt64 × UInt64 × Bool) Nat := {}
  recArgUsed : Std.HashMap (UInt64 × UInt64 × Bool × Nat) (UInt64 × Nat) := {}

private def mix64 (a b : UInt64) : UInt64 :=
  let c1 : UInt64 := 0x9e3779b97f4a7c15
  let c2 : UInt64 := 0xbf58476d1ce4e5b9
  let x : UInt64 := a ^^^ (b + c1 + (a <<< 6) + (a >>> 2))
  (x * c2) ^^^ (x >>> 31)

/-- Secondary independent 64-bit hash over a `Name`, zero heap allocation on mapped regions. -/
private def nameHashAlt : Name → UInt64
  | .anonymous => 0x517cc1b727220a95
  | .str p s => mix64 (nameHashAlt p) (hash s ^^^ 0x94d049bb133111eb)
  | .num p k => mix64 (nameHashAlt p) (k.toUInt64 ^^^ 0xd6e8feb86659fd93)

private def rootComponent : Name → String
  | .str .anonymous s => s
  | .str p _ => rootComponent p
  | .num p _ => rootComponent p
  | .anonymous => ""

private def isExternalPkgRoot (s : String) : Bool :=
  s == "Init" || s == "Std" || s == "Lean" || s == "Batteries" ||
    s == "Qq" || s == "Aesop" || s == "Plausible" || s == "Mathlib"

/-- Core Lean/Std/Mathlib inductive/structure names that can never be `CslibFrontier` structures.
Checked by exact `Name` equality so user structures inside e.g. `namespace Nat` remain tracked. -/
private def coreInductives : Std.HashSet Name :=
  [``Eq, ``HEq, ``And, ``Or, ``Exists, ``Iff, ``Not, ``True, ``False,
   ``Prod, ``PProd, ``Sum, ``PSum, ``Sigma, ``PSigma, ``Subtype,
   ``Fin, ``Nat, ``Int, ``Bool, ``List, ``Array, ``Option, ``BitVec,
   ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize, ``Char, ``String, ``ByteArray,
   ``Unit, ``PUnit, ``Empty, ``PEmpty, ``ULift, ``PLift, ``Acc, ``Decidable,
   ``Except, ``Ordering, ``Quot, ``Quotient,
   `PMF, `Finset, `Multiset, `Real, `NNReal, `ENNReal, `EReal, `Rat, `Complex,
   `ZMod, `Equiv, `Function.Embedding, `Matrix, `Polynomial, `MvPolynomial,
   `Set, `Filter, `LinearMap, `RingHom, `MonoidHom, `AddMonoidHom, `Submodule,
   `Ideal, `WithTop, `WithBot, `WithZero, `Fintype, `Finite, `Nonempty, `Inhabited,
   `Subsingleton, `BEq, `Ord, `LE, `LT, `HAdd, `HSub, `HMul, `HDiv, `HPow, `OfNat,
   `Zero, `One, `Add, `Mul, `Neg, `Inv, `Pow, `Dvd, `Membership, `HasSubset,
   `EmptyCollection, `Singleton, `Insert, `GetElem, `FunLike, `DFunLike].foldl
    (·.insert ·) {}

private def isIgnoredStructTarget (tn : Name) : Bool :=
  tn.isAnonymous || isExternalPkgRoot (rootComponent tn) || coreInductives.contains tn

/-- Evaluate a closed constant natural-number expression (bounded exponent) if possible. -/
private partial def constNat? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal k) => some k
  | .const ``Nat.zero _ => some 0
  | .app (.const ``Nat.succ _) a => (constNat? a).map (· + 1)
  | e@(.app ..) =>
    let f := e.getAppFn.consumeMData
    let args := e.getAppArgs
    match f with
    | .const ``OfNat.ofNat _ =>
      if args.size >= 2 then constNat? args[1]! else none
    | .const ``Nat.add _ =>
      if args.size == 2 then (· + ·) <$> constNat? args[0]! <*> constNat? args[1]! else none
    | .const ``Nat.mul _ =>
      if args.size == 2 then (· * ·) <$> constNat? args[0]! <*> constNat? args[1]! else none
    | .const ``Nat.pow _ =>
      if args.size == 2 then do
        let b ← constNat? args[0]!
        let p ← constNat? args[1]!
        if p <= 64 then some (b ^ p) else none
      else none
    | .const ``HAdd.hAdd _ =>
      if args.size == 6 then (· + ·) <$> constNat? args[4]! <*> constNat? args[5]! else none
    | .const ``HMul.hMul _ =>
      if args.size == 6 then (· * ·) <$> constNat? args[4]! <*> constNat? args[5]! else none
    | .const ``HPow.hPow _ =>
      if args.size == 6 then do
        let b ← constNat? args[4]!
        let p ← constNat? args[5]!
        if p <= 64 then some (b ^ p) else none
      else none
    | _ => none
  | _ => none

private def isZeroExpr (e : Expr) : Bool :=
  match constNat? e with
  | some 0 => true
  | _ =>
    match e.consumeMData.getAppFn.consumeMData with
    | .const ``Zero.zero _ => true
    | .const ``Nat.cast _ =>
      let args := e.consumeMData.getAppArgs
      args.size >= 3 && constNat? args[2]! == some 0
    | .const ``Int.ofNat _ =>
      let args := e.consumeMData.getAppArgs
      args.size >= 1 && constNat? args[0]! == some 0
    | _ => false

/-- Fast syntactic pre-filter (before `Env` is complete): whether `e` is definitely not a frozen
domain type in any environment. -/
private partial def isObviouslyNonFrozenDomain (e : Expr) : Bool :=
  let e := e.consumeMData
  match e with
  | .bvar _ | .fvar _ | .sort _ | .forallE .. => true
  | _ =>
    let f := e.getAppFn.consumeMData
    let args := e.getAppArgs
    match f with
    | .const c _ =>
      if c == ``Nat || c == ``Int || c == ``List || c == ``Array || c == ``ByteArray ||
          c == ``String || c == `PMF || c == `Real || c == `NNReal || c == `ENNReal ||
          c == `Rat || c == `Set || c == `Finset then
        true
      else if (c == ``Prod || c == ``PProd || c == ``Sum || c == ``PSum) && args.size >= 2 then
        isObviouslyNonFrozenDomain args[0]! || isObviouslyNonFrozenDomain args[1]!
      else if (c == ``Option || c == ``Subtype || c == ``ULift || c == ``PLift) && args.size >= 1 then
        isObviouslyNonFrozenDomain args[0]!
      else false
    | _ => false

/-- Fast syntactic pre-filter: whether `e` is definitely not a frozen encoding in any environment. -/
private partial def isObviouslyNonFrozenEnc (e : Expr) : Bool :=
  let e := e.consumeMData
  match e with
  | .bvar _ | .fvar _ => true
  | _ =>
    let f := e.getAppFn.consumeMData
    let args := e.getAppArgs
    match f with
    | .const c _ =>
      let sc := last c
      if sc == "encUnary" || sc == "encBits" || sc == "encNat" || sc == "encInt" ||
          sc == "encString" || sc == "encList" || sc == "encArray" || sc == "encByteArray" ||
          c == `Function.Embedding.mk then
        true
      else if (sc == "encProd" || sc == "encSum") && args.size >= 2 then
        isObviouslyNonFrozenEnc args[args.size - 2]! || isObviouslyNonFrozenEnc args[args.size - 1]!
      else if sc == "encOption" && args.size >= 1 then
        isObviouslyNonFrozenEnc args[args.size - 1]!
      else false
    | _ => false

/-- Detach a Rule 1 domain expression onto the heap, dropping `Subtype` proof predicates that
`frozenDomainReason` never inspects. -/
private unsafe def detachDomainAux (e : Expr) : StateM Detacher Expr := do
  let cur := e.consumeMData
  match cur with
  | .app .. =>
    let f := cur.getAppFn.consumeMData
    let args := cur.getAppArgs
    if f.isConstOf ``Subtype && args.size >= 1 then
      let df ← detachExprAux f
      let a ← detachDomainAux args[0]!
      return mkApp df a
    detachExprAux cur
  | _ => detachExprAux cur

/-- Detach a Rule 1 encoding expression onto the heap, dropping inline `Function.Embedding.mk`
injectivity proofs while preserving encoding combinator heads and named aliases. -/
private unsafe def detachEncAux (e : Expr) : StateM Detacher Expr := do
  let cur := e.consumeMData
  if cur.getAppFn.consumeMData.isConstOf `Function.Embedding.mk then
    return .bvar 0
  match cur with
  | .app .. =>
    let f := cur.getAppFn.consumeMData
    let args := cur.getAppArgs
    if let .const c _ := f then
      let sc := last c
      if (sc == "encProd" || sc == "encSum") && args.size >= 2 then
        let df ← detachExprAux f
        let a ← detachEncAux args[args.size - 2]!
        let b ← detachEncAux args[args.size - 1]!
        return mkApp2 df a b
      else if sc == "encOption" && args.size >= 1 then
        let df ← detachExprAux f
        let a ← detachEncAux args[args.size - 1]!
        return mkApp df a
    detachExprAux cur
  | _ => detachExprAux cur

private def isKnownPropHead (c : Name) : Bool :=
  c == ``Eq || c == ``HEq || c == ``And || c == ``Or || c == ``Not || c == ``Iff ||
    c == ``Exists || c == ``True || c == ``False || c == ``Ne ||
    c == ``LE.le || c == ``LT.lt || c == ``GE.ge || c == ``GT.gt ||
    c == ``Membership.mem || c == `HasSubset.Subset || c == ``Dvd.dvd ||
    c == ``Nonempty || c == `Finite || c == ``Subsingleton || c == `IsEmpty

private partial def isPropFieldType (env : Env) (fuel : Nat) (e : Expr) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    match e.consumeMData with
    | .forallE _ _ b _ => isPropFieldType env fuel b
    | .letE _ _ _ b _ => isPropFieldType env fuel b
    | .sort _ => false
    | cur =>
      match cur.getAppFn.consumeMData with
      | .const c _ =>
        if isKnownPropHead c then true
        else
          match env.consts[c]? with
          | some info =>
            let res := (stripForall info.type).consumeMData
            if res == .sort .zero then true
            else if res.isSort then
              match info with
              | .defnInfo v =>
                if v.value.isBVar then false
                else isPropFieldType env fuel (v.value.beta cur.getAppArgs).headBeta
              | _ => false
            else false
          | none => false
      | _ => false

/-- Instantiate the first `numParams` leading `∀` binders of `ctorType` with `args[0..numParams-1]`. -/
private def instantiateCtorParams? (numParams : Nat) (args : Array Expr) (ctorType : Expr) :
    Option Expr := Id.run do
  if args.size < numParams then return none
  let mut t := ctorType
  for i in [:numParams] do
    match t.consumeMData with
    | .forallE _ _ b _ => t := b.instantiate1 args[i]!
    | _ => return none
  return some t

/-- Rule 1 helper: whether a domain type `e` is frozen/finite (not an infinite family),
unfolding `Sort`-valued type synonyms up to `synFuel` steps and recognizing non-recursive finite
enumeration, structure, and inductive domains up to `structFuel` levels deep. -/
private partial def frozenDomainReason (env : Env) (synFuel : Nat) (structFuel : Nat)
    (e : Expr) : Option String :=
  let e := e.consumeMData
  let f := e.getAppFn.consumeMData
  let args := e.getAppArgs
  match f with
  | .const c _ =>
    if c == ``Unit || c == ``PUnit then some "domain `Unit`"
    else if c == ``Empty || c == ``PEmpty then some "domain `Empty`"
    else if c == ``Bool then some "domain `Bool`"
    else if (c == ``Fin || c == ``BitVec || last c == "BitString") && args.size >= 1 then
      match constNat? args[0]! with
      | some k => some s!"constant-width domain `{last c} {k}`"
      | none => none
    else if (c == ``Prod || c == ``PProd || c == ``Sum || c == ``PSum) && args.size >= 2 then
      match frozenDomainReason env synFuel structFuel args[0]!,
            frozenDomainReason env synFuel structFuel args[1]! with
      | some r1, some r2 => some s!"compound frozen domain ({r1}, {r2})"
      | _, _ => none
    else if c == ``Option && args.size >= 1 then
      (frozenDomainReason env synFuel structFuel args[0]!).map fun r => s!"frozen Option ({r})"
    else if (c == ``Subtype || c == ``ULift || c == ``PLift) && args.size >= 1 then
      (frozenDomainReason env synFuel structFuel args[0]!).map fun r => s!"frozen {last c} ({r})"
    else
      match env.consts[c]? with
      | some (.defnInfo v) =>
        if synFuel > 0 && !infrastructure.contains c && (stripForall v.type).isSort &&
            !v.value.isBVar then
          frozenDomainReason env (synFuel - 1) structFuel (v.value.beta args).headBeta
        else none
      | some (.inductInfo iv) =>
        if structFuel == 0 || iv.isRec || (stripForall iv.type).consumeMData == .sort .zero then
          none
        else if iv.ctors.isEmpty then
          some s!"empty inductive domain `{last c}`"
        else Id.run do
          let mut hasDataField := false
          for ctorName in iv.ctors do
            let some (.ctorInfo cv) := env.consts[ctorName]? | return none
            let some instTy := instantiateCtorParams? iv.numParams args cv.type | return none
            for fieldTy in forallDomains instTy do
              if isPropFieldType env 6 fieldTy then
                continue
              hasDataField := true
              if (frozenDomainReason env 8 (structFuel - 1) fieldTy).isNone then
                return none
          if !hasDataField then
            return some s!"finite enum domain `{last c}`"
          else if iv.ctors.length == 1 then
            return some s!"finite structure domain `{last c}`"
          else
            return some s!"finite inductive domain `{last c}`"
      | _ => none
  | _ => none

/-- Rule 1 helper: whether an input encoding expression `e` encodes a frozen/finite domain,
unfolding named encoding definitions whose bodies are retained in `env` up to `synFuel` steps. -/
private partial def frozenEncodingReason (env : Env) (synFuel : Nat) (e : Expr) : Option String :=
  let e := e.consumeMData
  let f := e.getAppFn.consumeMData
  let args := e.getAppArgs
  match f with
  | .const c _ =>
    let sc := last c
    if sc == "encUnit" || sc == "encSubsingleton" || sc == "encBool" ||
        sc == "encFin2" || sc == "encFinite" || sc == "encFinEnum" then
      some s!"encoding `{sc}`"
    else if sc == "encFin" || sc == "encBitVec" || sc == "encBitString" || sc == "encFinNat" then
      if args.size >= 1 then
        match constNat? args[0]! with
        | some k => some s!"encoding `{sc} {k}`"
        | none => some s!"fixed-width encoding `{sc}`"
      else some s!"encoding `{sc}`"
    else if (sc == "encProd" || sc == "encSum") && args.size >= 2 then
      let a := args[args.size - 2]!
      let b := args[args.size - 1]!
      match frozenEncodingReason env synFuel a, frozenEncodingReason env synFuel b with
      | some r1, some r2 => some s!"compound frozen encoding ({r1}, {r2})"
      | _, _ => none
    else if sc == "encOption" && args.size >= 1 then
      (frozenEncodingReason env synFuel args[args.size - 1]!).map fun r => s!"frozen encOption ({r})"
    else if c == `Function.Embedding.trans && args.size >= 5 then
      frozenEncodingReason env synFuel args[4]!
    else if synFuel > 0 then
      match env.consts[c]? with
      | some (.defnInfo v) =>
        if !v.value.isBVar && (env.reducible.contains c || isEncodingType env 3 v.type) then
          frozenEncodingReason env (synFuel - 1) (v.value.beta args).headBeta
        else none
      | _ => none
    else none
  | _ => none

private def isPptHeadName (c : Name) : Bool :=
  let sc := last c
  sc == "IsPPTOn" || sc == "IsOraclePPTOn" || sc.startsWith "IsTidyOraclePPT"

private def isJunkOpHeadName (c : Name) : Bool :=
  c == `InfSet.sInf || c == `iInf || c == `SupSet.sSup || c == `iSup ||
    c == `MeasureTheory.integral || c == `ENNReal.toReal || c == `ENNReal.ofReal ||
    c == `Real.log || c == `Real.logb || c == `deriv || c == `derivWithin ||
    c == ``Int.toNat || c == `tsum

private def isElimConstName (n : Name) : Bool :=
  let ls := last n
  ls == "casesOn" || ls == "recOn" || ls == "rec"

/-- Fast native C++ `Expr.foldConsts` scan returning `(hasPpt, hasJunk)` in one pass so 96%+ of
statements skip Lean-side DAG walks entirely. -/
private def scanStmtTriggers (e : Expr) : Bool × Bool :=
  e.foldConsts (false, false) fun c (hp, hj) =>
    (hp || isPptHeadName c, hj || isJunkOpHeadName c)

/-- Extract candidate `(headName, domainExpr, encExpr)` calls from `e` before `reg.free`, dropping
applications that are syntactically guaranteed non-frozen in every environment. -/
private unsafe def collectPptCalls (e : Expr) : Array (String × Expr × Expr) := Id.run do
  let mut visited : Std.HashSet USize := {}
  let mut stack : Array Expr := #[e]
  let mut out : Array (String × Expr × Expr) := #[]
  while let some cur := stack.back? do
    stack := stack.pop
    let addr := ptrAddrUnsafe cur
    if visited.contains addr then continue
    visited := visited.insert addr
    match cur with
    | .app .. =>
      let f := cur.getAppFn.consumeMData
      if let .const c _ := f then
        let sc := last c
        if sc == "IsPPTOn" || sc == "IsOraclePPTOn" || sc.startsWith "IsTidyOraclePPT" then
          let args := cur.getAppArgs
          if sc == "IsPPTOn" && args.size >= 3 then
            let dom := args[0]!
            let enc := args[2]!
            unless isObviouslyNonFrozenDomain dom && isObviouslyNonFrozenEnc enc do
              out := out.push (sc, dom, enc)
          else if (sc == "IsOraclePPTOn" || sc.startsWith "IsTidyOraclePPT") && args.size >= 5 then
            -- `args[0]` is `Operation`; `args[1]` is input domain `α`; `args[4]` is input encoding.
            let dom := args[1]!
            let enc := args[4]!
            unless isObviouslyNonFrozenDomain dom && isObviouslyNonFrozenEnc enc do
              out := out.push (sc, dom, enc)
      let mut sp := cur
      while sp.isApp do
        stack := stack.push sp.appArg!
        sp := sp.appFn!
      stack := stack.push sp
    | .lam _ t b _ | .forallE _ t b _ =>
      stack := stack.push t
      stack := stack.push b
    | .letE _ t v b _ =>
      stack := stack.push t
      stack := stack.push v
      stack := stack.push b
    | .mdata _ b | .proj _ _ b =>
      stack := stack.push b
    | _ => pure ()
  return out

/-! #### Rule 4 (`unguarded-junk-op-in-prop`) -/

private def gInfSup : UInt32 := 1
private def gIntegral : UInt32 := 2
private def gToReal : UInt32 := 4
private def gOfReal : UInt32 := 8
private def gLog : UInt32 := 16
private def gDeriv : UInt32 := 32
private def gIntToNat : UInt32 := 64
private def gTsum : UInt32 := 128

private partial def isObviouslyNonnegReal (e : Expr) : Bool :=
  let e := e.consumeMData
  let f := e.getAppFn.consumeMData
  let args := e.getAppArgs
  match f with
  | .const c _ =>
    let sc := last c
    if c == `abs || c == `Norm.norm || c == `Dist.dist || c == `Real.exp || c == `Real.sqrt ||
        c == `NNReal.toReal || c == `ENNReal.toReal || c == `Real.pi || c == `Nat.cast ||
        c == `MeasureTheory.Measure.real || c == `OfNat.ofNat || c == `Zero.zero ||
        c == `One.one || c == `Subtype.val || sc == "toReal" || sc == "advantage" ||
        sc == "succProbability" || sc == "tvDist" || sc == "sq" then
      if c == `Subtype.val then
        args.size >= 1 && args[0]!.consumeMData.isConstOf `NNReal
      else true
    else if (c == ``HAdd.hAdd || c == ``HMul.hMul || c == ``HDiv.hDiv) && args.size == 6 then
      isObviouslyNonnegReal args[4]! && isObviouslyNonnegReal args[5]!
    else if c == `Inv.inv && args.size >= 3 then
      isObviouslyNonnegReal args[args.size - 1]!
    else if c == ``HPow.hPow && args.size == 6 then
      (match constNat? args[5]! with
       | some k => k % 2 == 0
       | none => false) || isObviouslyNonnegReal args[4]!
    else if c == `Real.rpow && args.size == 2 then
      isObviouslyNonnegReal args[0]!
    else if c == ``Max.max && args.size >= 4 then
      isObviouslyNonnegReal args[args.size - 2]! || isObviouslyNonnegReal args[args.size - 1]!
    else if (c == ``ite || c == ``dite) && args.size == 5 then
      let b1 := match args[3]!.consumeMData with
        | .lam _ _ b _ => b
        | b => b
      let b2 := match args[4]!.consumeMData with
        | .lam _ _ b _ => b
        | b => b
      isObviouslyNonnegReal b1 && isObviouslyNonnegReal b2
    else if sc == "sum" && args.size >= 1 then
      match args[args.size - 1]!.consumeMData with
      | .lam _ _ b _ => isObviouslyNonnegReal b
      | _ => false
    else false
  | _ => false

private partial def isPositiveConstReal (e : Expr) : Bool :=
  let e := e.consumeMData
  let f := e.getAppFn.consumeMData
  let args := e.getAppArgs
  match f with
  | .const c _ =>
    if c == `Real.exp || c == `Real.pi || c == `One.one then true
    else if c == ``OfNat.ofNat && args.size >= 2 then
      match constNat? args[1]! with
      | some k => k >= 1
      | none => false
    else if c == ``Nat.cast && args.size >= 3 then
      match constNat? args[2]! with
      | some k => k >= 1
      | none =>
        let inner := args[2]!.consumeMData
        let inf := inner.getAppFn.consumeMData
        inf.isConstOf ``Nat.succ ||
          (inf.isConstOf ``HAdd.hAdd && inner.getAppNumArgs == 6 &&
            ((constNat? inner.getAppArgs[4]!).any (· >= 1) ||
             (constNat? inner.getAppArgs[5]!).any (· >= 1)))
    else if c == `Real.sqrt && args.size >= 1 then
      isPositiveConstReal args[0]!
    else if c == `Inv.inv && args.size >= 3 then
      isPositiveConstReal args[args.size - 1]!
    else if c == ``HPow.hPow && args.size == 6 then
      isPositiveConstReal args[4]!
    else if c == `Real.rpow && args.size == 2 then
      isPositiveConstReal args[0]!
    else if (c == ``HMul.hMul || c == ``HDiv.hDiv) && args.size == 6 then
      isPositiveConstReal args[4]! && isPositiveConstReal args[5]!
    else if c == ``HAdd.hAdd && args.size == 6 then
      (isPositiveConstReal args[4]! && isObviouslyNonnegReal args[5]!) ||
      (isObviouslyNonnegReal args[4]! && isPositiveConstReal args[5]!)
    else false
  | _ => false

private partial def isObviouslyNonnegInt (e : Expr) : Bool :=
  let e := e.consumeMData
  let f := e.getAppFn.consumeMData
  let args := e.getAppArgs
  match f with
  | .const c _ =>
    if c == ``Int.ofNat || c == ``Nat.cast || c == ``OfNat.ofNat || c == ``Zero.zero ||
        c == ``One.one || c == ``Int.natAbs || c == `abs then true
    else if (c == ``HAdd.hAdd || c == ``HMul.hMul) && args.size == 6 then
      isObviouslyNonnegInt args[4]! && isObviouslyNonnegInt args[5]!
    else if c == ``HPow.hPow && args.size == 6 then
      (match constNat? args[5]! with
       | some k => k % 2 == 0
       | none => false) || isObviouslyNonnegInt args[4]!
    else false
  | _ => false

private def isProbabilityCarrier (e : Expr) : Bool :=
  match e.consumeMData.getAppFn.consumeMData with
  | .const c _ =>
    c == `PMF || c == `Cslib.Crypto.Game || c == `Cslib.Crypto.Experiment ||
      c == `MeasureTheory.ProbabilityMeasure || last c == "Game" || last c == "Experiment"
  | _ => false

private def isProbabilityMeasureExpr (e : Expr) : Bool :=
  match e.consumeMData.getAppFn.consumeMData with
  | .const c _ =>
    c == `PMF.toOuterMeasure || c == `PMF.toMeasure ||
      c == `MeasureTheory.ProbabilityMeasure.toMeasure ||
      c == `MeasureTheory.Measure.dirac || c == `Cslib.ProbComp.eval ||
      c == `Cslib.ProbOracleComp.runWith || last c == "toOuterMeasure" ||
      last c == "toMeasure"
  | _ => false

private partial def isObviouslyFiniteENNReal (e : Expr) : Bool :=
  let e := e.consumeMData
  let f := e.getAppFn.consumeMData
  let args := e.getAppArgs
  match f with
  | .const c _ =>
    let sc := last c
    if c == `ENNReal.ofReal || c == `ENNReal.ofNNReal || c == `WithTop.some ||
        c == ``Nat.cast || c == ``OfNat.ofNat || c == ``Zero.zero || c == ``One.one ||
        sc == "toENNReal" || sc == "succProbability" || sc == "advantage" ||
        c == `PMF.toOuterMeasure || c == `PMF.toMeasure then
      true
    else if c == `DFunLike.coe && args.size >= 5 then
      isProbabilityCarrier args[0]! || isProbabilityMeasureExpr args[4]!
    else if c == `DFunLike.coe && args.size >= 1 then
      isProbabilityCarrier args[0]!
    else if (c == ``HAdd.hAdd || c == ``HMul.hMul) && args.size == 6 then
      isObviouslyFiniteENNReal args[4]! && isObviouslyFiniteENNReal args[5]!
    else if c == ``HSub.hSub && args.size == 6 then
      isObviouslyFiniteENNReal args[4]!
    else if c == ``HPow.hPow && args.size == 6 then
      isObviouslyFiniteENNReal args[4]!
    else if (c == ``ite || c == ``dite) && args.size == 5 then
      let b1 := match args[3]!.consumeMData with
        | .lam _ _ b _ => b
        | b => b
      let b2 := match args[4]!.consumeMData with
        | .lam _ _ b _ => b
        | b => b
      isObviouslyFiniteENNReal b1 && isObviouslyFiniteENNReal b2
    else if sc == "sum" && args.size >= 1 then
      match args[args.size - 1]!.consumeMData with
      | .lam _ _ b _ => isObviouslyFiniteENNReal b
      | _ => false
    else false
  | _ => false

private def isJunkOrderCarrier (e : Expr) : Option String :=
  match e.consumeMData.getAppFn.consumeMData with
  | .const c _ =>
    if c == `Real || c == `Int || c == `Rat || c == `EReal then some (last c)
    else none
  | _ => none

private def isFiniteIndexType (e : Expr) : Bool :=
  match e.consumeMData.getAppFn.consumeMData with
  | .const c _ =>
    c == ``Fin || c == ``Bool || c == ``Unit || c == ``PUnit ||
      c == ``Empty || c == ``PEmpty || c == ``BitVec || c == `ZMod
  | _ => false

/-- Zero-allocation check whether `e` contains `.const target _`. -/
private partial def exprMentionsConst (e : Expr) (target : Name) : Bool :=
  match e with
  | .const c _ => c == target
  | .app f a => exprMentionsConst f target || exprMentionsConst a target
  | .lam _ t b _ | .forallE _ t b _ => exprMentionsConst t target || exprMentionsConst b target
  | .letE _ t v b _ =>
    exprMentionsConst t target || exprMentionsConst v target || exprMentionsConst b target
  | .mdata _ b | .proj _ _ b => exprMentionsConst b target
  | _ => false

/-- Collect guard bitmask strictly from antecedent `∀` hypotheses (never the conclusion). -/
private unsafe def collectAntecedentGuards (antecedents : Array Expr) : UInt32 := Id.run do
  let mut mask : UInt32 := 0
  let mut visited : Std.HashSet USize := {}
  let mut stack : Array Expr := antecedents
  while let some cur := stack.back? do
    stack := stack.pop
    let addr := ptrAddrUnsafe cur
    if visited.contains addr then continue
    visited := visited.insert addr
    match cur with
    | .const c _ =>
      let sc := last c
      if c == `BddBelow || c == `BddAbove || c == `Set.Nonempty || c == `Finset.Nonempty ||
          c == ``Nonempty || c == `IsCompact || c == `IsClosed || c == `Finite ||
          c == `Set.Finite || c == `Fintype || c == `Bornology.IsBounded ||
          c == `IsGLB || c == `IsLUB || c == `IsLeast || c == `IsGreatest ||
          c == `HasLeast || c == `HasGreatest then
        mask := mask ||| gInfSup
      if c == `MeasureTheory.Integrable || c == `MeasureTheory.IntegrableOn ||
          c == `MeasureTheory.MemLp || c == `MeasureTheory.HasFiniteIntegral ||
          c == `MeasureTheory.AEStronglyMeasurable || c == `MeasureTheory.IsProbabilityMeasure ||
          c == `MeasureTheory.IsFiniteMeasure || c == `Finite || c == `Fintype ||
          c == `CompactSpace || c == `Continuous || c == `ContinuousOn ||
          c == `BoundedContinuousFunction || sc == "Integrable" || sc == "IntegrableOn" then
        mask := mask ||| gIntegral
      if c == `Top.top || c == `MeasureTheory.IsProbabilityMeasure ||
          c == `MeasureTheory.IsFiniteMeasure then
        mask := mask ||| gToReal
      if c == `Set.Ici || c == `Set.Ioi || c == `Set.Icc || c == `Set.Ioo ||
          c == `unitInterval || sc == "Pos" || sc == "Nonneg" then
        mask := mask ||| gOfReal
      if c == `NeZero || c == `Nontrivial || c == ``Nonempty || c == `Set.Nonempty ||
          c == `Finset.Nonempty || sc == "Pos" then
        mask := mask ||| gLog
      if c == `DifferentiableAt || c == `DifferentiableWithinAt || c == `DifferentiableOn ||
          c == `Differentiable || c == `HasDerivAt || c == `HasDerivWithinAt ||
          c == `HasFDerivAt || c == `ContDiff || c == `ContDiffAt || c == `ContDiffOn ||
          c == `AnalyticAt || c == `AnalyticOn || c == `AnalyticWithinAt then
        mask := mask ||| gDeriv
      if c == `Summable || c == `HasSum || c == `Multipliable ||
          c == `MeasureTheory.Integrable || c == `Fintype || c == `Finite ||
          c == `Set.Finite then
        mask := mask ||| gTsum
    | .app .. =>
      let f := cur.getAppFn.consumeMData
      if let .const c _ := f then
        -- Comparisons in antecedents: carefully avoid self-guarding!
        if c == ``LE.le || c == ``LT.lt || c == ``GE.ge || c == ``GT.gt then
          let args := cur.getAppArgs
          if args.size == 4 then
            let ty := args[0]!.consumeMData
            let lhs := args[2]!
            let rhs := args[3]!
            let isLt := c == ``LT.lt || c == ``GT.gt
            let (lo, hi) := if c == ``LE.le || c == ``LT.lt then (lhs, rhs) else (rhs, lhs)
            if ty.isConstOf `Real then
              if isZeroExpr lo && !exprMentionsConst hi `ENNReal.ofReal then
                mask := mask ||| gOfReal
              if (isZeroExpr lo && isLt || (constNat? lo).any (· >= 1) ||
                  isPositiveConstReal lo) &&
                  !exprMentionsConst hi `Real.log && !exprMentionsConst hi `Real.logb then
                mask := mask ||| gLog
            else if ty.isConstOf `Int then
              if !exprMentionsConst cur ``Int.toNat then
                mask := mask ||| gIntToNat
              if (isZeroExpr lo && isLt || (constNat? lo).any (· >= 1)) &&
                  !exprMentionsConst hi `Real.log && !exprMentionsConst hi `Real.logb then
                mask := mask ||| gLog
            else if ty.isConstOf `Nat then
              if isLt || (constNat? lo).any (· >= 1) then
                mask := mask ||| gLog
            else if ty.isConstOf `ENNReal then
              if (isObviouslyFiniteENNReal hi || hi.consumeMData.getAppFn.isConstOf `Top.top) &&
                  !exprMentionsConst cur `ENNReal.toReal then
                mask := mask ||| gToReal
        else if c == ``Ne then
          let args := cur.getAppArgs
          if args.size == 3 then
            let ty := args[0]!.consumeMData
            let lhs := args[1]!
            let rhs := args[2]!
            if (ty.isConstOf `Real || ty.isConstOf `Nat || ty.isConstOf `Int) &&
                (isZeroExpr lhs || isZeroExpr rhs) then
              mask := mask ||| gLog
            else if ty.isConstOf `ENNReal &&
                (lhs.consumeMData.getAppFn.isConstOf `Top.top ||
                 rhs.consumeMData.getAppFn.isConstOf `Top.top) then
              mask := mask ||| gToReal
      let mut sp := cur
      while sp.isApp do
        stack := stack.push sp.appArg!
        sp := sp.appFn!
      stack := stack.push sp
    | .lam _ t b _ | .forallE _ t b _ =>
      stack := stack.push t
      stack := stack.push b
    | .letE _ t v b _ =>
      stack := stack.push t
      stack := stack.push v
      stack := stack.push b
    | .mdata _ b | .proj _ _ b =>
      stack := stack.push b
    | _ => pure ()
  return mask

/-- Rule 4 (`unguarded-junk-op-in-prop`): scan a statement (antecedents + body) before `reg.free`.
Guards are collected strictly from `antecedents` (never `body`). -/
private unsafe def findUnguardedJunkOps (isPropDef : Bool) (stmt : Expr) :
    Array String := Id.run do
  let mut antecedents : Array Expr := #[]
  let mut cur := stmt
  if isPropDef then
    repeat
      match cur with
      | .mdata _ b => cur := b
      | .lam _ ty b _ =>
        antecedents := antecedents.push ty
        cur := b
      | _ => break
  repeat
    match cur with
    | .mdata _ b => cur := b
    | .forallE _ ty b _ =>
      antecedents := antecedents.push ty
      cur := b
    | _ => break
  let guards := collectAntecedentGuards antecedents
  let mut found : Array String := #[]
  let addOp (found : Array String) (label : String) : Array String :=
    if found.contains label then found else found.push label
  let mut visited : Std.HashSet USize := {}
  let mut stack : Array Expr := antecedents.push cur
  while let some e := stack.back? do
    stack := stack.pop
    let addr := ptrAddrUnsafe e
    if visited.contains addr then continue
    visited := visited.insert addr
    match e with
    | .app .. =>
      let f := e.getAppFn.consumeMData
      if let .const c _ := f then
        if c == `InfSet.sInf || c == `iInf || c == `SupSet.sSup || c == `iSup then
          if (guards &&& gInfSup) == 0 then
            let args := e.getAppArgs
            if args.size >= 1 then
              if let some carrier := isJunkOrderCarrier args[0]! then
                found := addOp found s!"{last c} on {carrier}"
        else if c == `MeasureTheory.integral then
          if (guards &&& gIntegral) == 0 then
            let args := e.getAppArgs
            let safeMeasure := match args[5]? with
              | some mu => isProbabilityMeasureExpr mu
              | none => false
            let finiteDom := match args[0]? with
              | some dom => isFiniteIndexType dom
              | none => false
            if !safeMeasure && !finiteDom then
              found := addOp found "MeasureTheory.integral"
        else if c == `ENNReal.toReal then
          if (guards &&& gToReal) == 0 then
            let args := e.getAppArgs
            if args.size >= 1 && !isObviouslyFiniteENNReal args[0]! then
              found := addOp found "ENNReal.toReal"
        else if c == `ENNReal.ofReal then
          if (guards &&& gOfReal) == 0 then
            let args := e.getAppArgs
            if args.size >= 1 && !isObviouslyNonnegReal args[0]! then
              found := addOp found "ENNReal.ofReal"
        else if c == `Real.log then
          if (guards &&& gLog) == 0 then
            let args := e.getAppArgs
            if args.size >= 1 && !isPositiveConstReal args[0]! then
              found := addOp found "Real.log"
        else if c == `Real.logb then
          if (guards &&& gLog) == 0 then
            let args := e.getAppArgs
            if args.size >= 2 && !isPositiveConstReal args[1]! then
              found := addOp found "Real.logb"
        else if c == `deriv || c == `derivWithin then
          if (guards &&& gDeriv) == 0 then
            let args := e.getAppArgs
            let isPoly := args.any fun a =>
              exprMentionsConst a `Polynomial.eval || exprMentionsConst a `Polynomial.aeval
            if !isPoly then
              found := addOp found (last c)
        else if c == ``Int.toNat then
          if (guards &&& gIntToNat) == 0 then
            let args := e.getAppArgs
            if args.size >= 1 && !isObviouslyNonnegInt args[0]! then
              found := addOp found "Int.toNat"
        else if c == `tsum then
          if (guards &&& gTsum) == 0 then
            let args := e.getAppArgs
            if args.size >= 2 then
              let codHead := args[0]!.consumeMData.getAppFn.consumeMData
              let safeCod := codHead.isConstOf `ENNReal || codHead.isConstOf `ENat
              if !safeCod && !isFiniteIndexType args[1]! then
                found := addOp found "tsum"
      let mut sp := e
      while sp.isApp do
        stack := stack.push sp.appArg!
        sp := sp.appFn!
      stack := stack.push sp
    | .lam _ t b _ | .forallE _ t b _ =>
      stack := stack.push t
      stack := stack.push b
    | .letE _ t v b _ =>
      stack := stack.push t
      stack := stack.push v
      stack := stack.push b
    | .mdata _ b | .proj _ _ b =>
      stack := stack.push b
    | _ => pure ()
  return found

/-! #### Rule 5 (`toy-nonvacuity-witness`) -/

private def isNonvacuityName (n : Name) : Bool :=
  let s := (last (privateToUserName n)).toLower
  !s.contains "not_nonempty" &&
    (s.contains "nonvacu" || s.contains "inhabited" || s.contains "nonempty" ||
      s.contains "exists_valid" || s.contains "smoke_witness")

private def isEmptyMentioningName (n : Name) : Bool :=
  let s := (last (privateToUserName n)).toLower
  s.contains "_empty" || s.contains "isempty" || s.endsWith "empty" || s.contains "fin_zero"

/-- Check whether `v.type` uses an uninhabited domain (`Empty`, `PEmpty`, `Fin 0`) outside
`Operation := Empty` of oracle PPT / Turing machines and `IsEmpty`/eliminator lemmas. -/
private unsafe def findUninhabitedDomainInType (e : Expr) : Option String := Id.run do
  let mut visited : Std.HashSet USize := {}
  let mut stack : Array Expr := #[e]
  while let some cur := stack.back? do
    stack := stack.pop
    let addr := ptrAddrUnsafe cur
    if visited.contains addr then continue
    visited := visited.insert addr
    match cur with
    | .const ``Empty _ => return some "uninhabited domain `Empty` in statement"
    | .const ``PEmpty _ => return some "uninhabited domain `PEmpty` in statement"
    | .app .. =>
      let f := cur.getAppFn.consumeMData
      let args := cur.getAppArgs
      if let .const c _ := f then
        if c == ``Fin && args.size >= 1 && constNat? args[0]! == some 0 then
          return some "uninhabited domain `Fin 0` in statement"
        let sc := last c
        if c == `IsEmpty || c == ``Empty.elim || c == ``PEmpty.elim || c == `Fin.elim0 then
          continue
        -- Skip `Operation := Empty` slot (arg 0) in oracle PPT / PTM predicates.
        let skipArg0 := sc == "IsOraclePPTOn" || sc.startsWith "IsTidyOraclePPT" ||
          sc == "FunctionOracleComp" || sc == "ComputesTidilyInTimeOn" ||
          sc == "MultiTapePTM"
        stack := stack.push f
        for i in [:args.size] do
          if skipArg0 && i == 0 then continue
          stack := stack.push args[i]!
      else
        stack := stack.push f
        for a in args do
          stack := stack.push a
    | .lam _ t b _ | .forallE _ t b _ =>
      stack := stack.push t
      stack := stack.push b
    | .letE _ t v b _ =>
      stack := stack.push t
      stack := stack.push v
      stack := stack.push b
    | .mdata _ b | .proj _ _ b =>
      stack := stack.push b
    | _ => pure ()
  return none

private def isTrivialWitnessConst (c : Name) : Bool :=
  c == ``Unit.unit || c == ``PUnit.unit || c == ``List.nil || c == `Vector.nil ||
    c == ``Array.empty || c == `Array.mkEmpty || c == `EmptyCollection.emptyCollection ||
    c == `Finset.empty || c == ``Empty || c == ``PEmpty || c == ``Nat.zero ||
    c == ``Zero.zero || c == `BitVec.zero || c == ``Option.none || c == ``Bool.false

private def isWrapperWitnessConst (c : Name) : Bool :=
  let sc := last c
  isTrivialWitnessConst c ||
    c == ``Exists.intro || c == ``Nonempty.intro || c == ``Inhabited.mk ||
    c == ``Subtype.mk || c == ``Prod.mk || c == ``PProd.mk || c == ``Sigma.mk ||
    c == ``PSigma.mk || c == ``And.intro || c == ``True.intro || c == ``Eq.refl ||
    c == ``Pure.pure || c == `PMF.pure || c == `ProbComp.pure || c == ``id ||
    c == ``Function.const || c == ``OfNat.ofNat || c == ``Unit || c == ``PUnit ||
    c == ``Fin || c == ``List || c == `Vector || c == ``Array || c == ``Nat ||
    c == ``Bool || c == ``Option || c == ``Prod || c == ``Sigma || c == ``Subtype ||
    sc == "mk" || sc == "pure" || sc == "refl" || sc == "ofNat" || sc == "empty" ||
    sc == "nil" || sc == "zero"

/-- Inspect a witness expression: returns `(hasTrivial, hasNonTrivial)`. `depth` is the number of
local lambda binders inside the witness itself (so `.bvar idx` with `idx >= depth` refers to a
theorem-level parameter, which counts as non-trivial). -/
private partial def classifyWitnessExpr (depth : Nat) (e : Expr) : Bool × Bool :=
  match e.consumeMData with
  | .bvar idx => (false, idx >= depth)
  | .fvar _ => (false, true)
  | .lit (.natVal 0) => (true, false)
  | .lit (.natVal _) => (false, true)
  | .lit (.strVal s) => if s.isEmpty then (true, false) else (false, true)
  | .lit (.byteArrayVal ba) => if ba.isEmpty then (true, false) else (false, true)
  | .sort _ => (false, false)
  | .const c _ =>
    if isTrivialWitnessConst c then (true, false)
    else if isWrapperWitnessConst c then (false, false)
    else (false, true)
  | .lam _ _ b _ => classifyWitnessExpr (depth + 1) b
  | .forallE _ _ _ _ => (false, false)
  | .letE _ _ v b _ =>
    let (t1, nt1) := classifyWitnessExpr depth v
    let (t2, nt2) := classifyWitnessExpr (depth + 1) b
    (t1 || t2, nt1 || nt2)
  | .proj _ _ s => classifyWitnessExpr depth s
  | e@(.app ..) =>
    let f := e.getAppFn.consumeMData
    let args := e.getAppArgs
    match f with
    | .const ``OfNat.ofNat _ =>
      if args.size >= 2 then
        match constNat? args[1]! with
        | some 0 => (true, false)
        | some _ => (false, true)
        | none => classifyWitnessExpr depth args[1]!
      else (false, false)
    | .const ``Fin _ =>
      if args.size >= 1 && constNat? args[0]! == some 0 then (true, false)
      else (false, false)
    | .const ``List.cons _ | .const ``Nat.succ _ | .const ``Option.some _ | .const ``Bool.true _ =>
      (false, true)
    | .const c _ =>
      if c == `BitVec.ofNat && args.size >= 2 then
        match constNat? args[1]! with
        | some 0 => (true, false)
        | some _ => (false, true)
        | none => (false, true)
      else
        let initTriv := isTrivialWitnessConst c
        let initNonTriv := !isWrapperWitnessConst c
        -- Only inspect value arguments (skip type-level `Sort` arguments when possible).
        args.foldl (init := (initTriv, initNonTriv)) fun (triv, nonTriv) a =>
          if nonTriv then (triv, true)
          else
            match a.consumeMData with
            | .sort _ => (triv, nonTriv)
            | _ =>
              let (at_, ant) := classifyWitnessExpr depth a
              (triv || at_, nonTriv || ant)
    | _ =>
      let (ft, fnt) := classifyWitnessExpr depth f
      if fnt then (ft, true)
      else
        args.foldl (init := (ft, fnt)) fun (triv, nonTriv) a =>
          if nonTriv then (triv, true)
          else
            let (at_, ant) := classifyWitnessExpr depth a
            (triv || at_, nonTriv || ant)
  | _ => (false, false)

/-- Extract top-level `Exists.intro` / `Nonempty.intro` / `Inhabited.mk` witness terms from a
theorem's elaborated proof term (before `reg.free`). -/
private partial def collectProofWitnesses (e : Expr) : Array Expr :=
  match e.consumeMData with
  | .lam _ _ b _ => collectProofWitnesses b
  | .letE _ _ _ b _ => collectProofWitnesses b
  | e@(.app ..) =>
    let f := e.getAppFn.consumeMData
    let args := e.getAppArgs
    match f with
    | .const ``Exists.intro _ =>
      if args.size >= 4 then #[args[2]!] ++ collectProofWitnesses args[3]!
      else if args.size >= 3 then #[args[2]!]
      else #[]
    | .const ``Nonempty.intro _ =>
      if args.size >= 2 then #[args[1]!] else #[]
    | .const ``Inhabited.mk _ =>
      if args.size >= 2 then #[args[1]!] else #[]
    | .const ``And.intro _ =>
      if args.size >= 4 then
        collectProofWitnesses args[2]! ++ collectProofWitnesses args[3]!
      else #[]
    | _ => #[]
  | _ => #[]

private partial def concludesExistential (e : Expr) : Bool :=
  match e.consumeMData with
  | .forallE _ _ b _ => concludesExistential b
  | e =>
    if e.isAppOfArity ``And 2 then
      concludesExistential e.appFn!.appArg! || concludesExistential e.appArg!
    else
      let f := e.getAppFn.consumeMData
      f.isConstOf ``Exists || f.isConstOf ``Nonempty || f.isConstOf ``Inhabited

private unsafe def checkToyNonvacuity (v : TheoremVal) : Option String :=
  if !isNonvacuityName v.name then none
  else
    let domainHit :=
      if isEmptyMentioningName v.name then none
      else findUninhabitedDomainInType v.type
    match domainHit with
    | some r => some r
    | none =>
      if !concludesExistential v.type then none
      else
        let ws := collectProofWitnesses v.value
        if ws.isEmpty then none
        else
          let results := ws.map (classifyWitnessExpr 0)
          if results.any (·.1) && results.all (!·.2) then
            some "proof witnesses existential/Nonempty solely with trivial/0-length constants"
          else none

/-! #### Rule 6 (`unread-structure-field`) -/

/-- Compute `(usedMask, lamDepth)` for a `casesOn`/`recOn`/`rec` minor-premise expression:
bit `j` (for `j < min lamDepth 64`) is 1 iff the `j`-th leading lambda binder is referenced inside
its remaining body (`hasLooseBVar 0`). Any field `j >= lamDepth` is eta-consumed (read). -/
private def minorUsedMask (e : Expr) : UInt64 × Nat := Id.run do
  let mut cur := e.consumeMData
  let mut mask : UInt64 := 0
  let mut depth : Nat := 0
  while depth < 64 do
    match cur with
    | .mdata _ b => cur := b
    | .lam _ _ b _ =>
      if b.hasLooseBVar 0 then
        mask := mask ||| ((1 : UInt64) <<< depth.toUInt64)
      depth := depth + 1
      cur := b
    | _ => break
  return (mask, depth)

/-- Zero-boxing, zero-node-allocation open-addressing pointer set for `CompactedRegion` DAG walks.
`empty` is a sentinel value that is never inserted (`Expr.bvar 0` for non-leaf exprs,
`Name.anonymous` for non-anonymous names). `slots.size` is always a power of two (`>= 64`). -/
private unsafe structure FlatPtrSet (α : Type) where
  empty : α
  slots : Array α
  size : Nat

private unsafe def FlatPtrSet.mkEmpty {α : Type} (empty : α) (cap : Nat := 1024) :
    FlatPtrSet α :=
  { empty, slots := Array.replicate cap empty, size := 0 }

@[inline] private unsafe def arrUGet {α : Type} (a : @& Array α) (i : USize) : α :=
  a.uget i lcProof

@[inline] private unsafe def arrUSet {α : Type} (a : Array α) (i : USize) (v : α) : Array α :=
  a.uset i v lcProof

/-- Tail-recursive open-addressing probe: returns `mask + 1` if `xAddr` is already present,
otherwise returns the index of the first empty slot (`<= mask`). Compiles to a tight C loop. -/
private unsafe def FlatPtrSet.probe {α : Type} (slots : @& Array α)
    (mask emptyAddr xAddr idx : USize) : USize :=
  let cAddr := ptrAddrUnsafe (arrUGet slots idx)
  if cAddr == xAddr then mask + 1
  else if cAddr == emptyAddr then idx
  else FlatPtrSet.probe slots mask emptyAddr xAddr ((idx + 1) &&& mask)

private unsafe def FlatPtrSet.probeEmpty {α : Type} (slots : @& Array α)
    (mask emptyAddr idx : USize) : USize :=
  if ptrAddrUnsafe (arrUGet slots idx) == emptyAddr then idx
  else FlatPtrSet.probeEmpty slots mask emptyAddr ((idx + 1) &&& mask)

private unsafe def FlatPtrSet.grow {α : Type} (s : FlatPtrSet α) : FlatPtrSet α :=
  let { empty, slots := oldSlots, size } := s
  let newCap := oldSlots.size * 2
  let mask : USize := newCap.toUSize - 1
  let emptyAddr := ptrAddrUnsafe empty
  let rec loop (i : USize) (n : USize) (newSlots : Array α) : Array α :=
    if i == n then newSlots
    else
      let cur := arrUGet oldSlots i
      let cAddr := ptrAddrUnsafe cur
      let newSlots :=
        if cAddr != emptyAddr then
          let startIdx : USize := (hash64 cAddr.toUInt64).toUSize &&& mask
          let idx := FlatPtrSet.probeEmpty newSlots mask emptyAddr startIdx
          arrUSet newSlots idx cur
        else newSlots
      loop (i + 1) n newSlots
  { empty, slots := loop 0 oldSlots.size.toUSize (Array.replicate newCap empty), size }

@[inline] private unsafe def FlatPtrSet.containsThenInsert {α : Type}
    (s : FlatPtrSet α) (x : α) : Bool × FlatPtrSet α :=
  let s := if s.size * 2 >= s.slots.size then s.grow else s
  let { empty, slots, size } := s
  let cap := slots.size.toUSize
  let mask : USize := cap - 1
  let xAddr := ptrAddrUnsafe x
  let emptyAddr := ptrAddrUnsafe empty
  let startIdx : USize := (hash64 xAddr.toUInt64).toUSize &&& mask
  let res := FlatPtrSet.probe slots mask emptyAddr xAddr startIdx
  if res == cap then
    (true, { empty, slots, size })
  else
    (false, { empty, slots := arrUSet slots res x, size := size + 1 })

private unsafe structure ReadWalkState where
  visited : FlatPtrSet Expr
  seenConsts : FlatPtrSet Name
  stack : Array Expr
  readProjH1 : Std.HashSet UInt64
  readProjH2 : Std.HashSet UInt64
  readProjIdx : Std.HashSet (UInt64 × UInt64 × Nat)
  recMinArgs : Std.HashMap (UInt64 × UInt64 × Bool) Nat
  recArgUsed : Std.HashMap (UInt64 × UInt64 × Bool × Nat) (UInt64 × Nat)

@[inline] private def pushIfNonLeaf (stack : Array Expr) (e : Expr) : Array Expr :=
  match e with
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => stack
  | _ => stack.push e

private unsafe def walkAppSpine (sp : Expr) (visited : FlatPtrSet Expr)
    (stack : Array Expr) : FlatPtrSet Expr × Array Expr :=
  match sp with
  | .app f a =>
    let stack := pushIfNonLeaf stack a
    match f with
    | .app .. =>
      let (sv, visited) := visited.containsThenInsert f
      if sv then (visited, stack)
      else walkAppSpine f visited stack
    | other => (visited, pushIfNonLeaf stack other)
  | other => (visited, pushIfNonLeaf stack other)

private unsafe def walkExprReadsLoop (selfStruct? : Option Name)
    (visited : FlatPtrSet Expr) (seenConsts : FlatPtrSet Name) (stack : Array Expr)
    (readProjH1 : Std.HashSet UInt64) (readProjH2 : Std.HashSet UInt64)
    (readProjIdx : Std.HashSet (UInt64 × UInt64 × Nat))
    (recMinArgs : Std.HashMap (UInt64 × UInt64 × Bool) Nat)
    (recArgUsed : Std.HashMap (UInt64 × UInt64 × Bool × Nat) (UInt64 × Nat)) :
    ReadWalkState :=
  if stack.isEmpty then
    { visited, seenConsts, stack, readProjH1, readProjH2, readProjIdx, recMinArgs, recArgUsed }
  else
    let cur0 := stack.back!
    let stack := stack.pop
    let cur := cur0.consumeMData
    match cur with
    | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ | .mdata _ _ =>
      walkExprReadsLoop selfStruct? visited seenConsts stack readProjH1 readProjH2 readProjIdx
        recMinArgs recArgUsed
    | .const n _ =>
      if n.isAnonymous then
        walkExprReadsLoop selfStruct? visited seenConsts stack readProjH1 readProjH2 readProjIdx
          recMinArgs recArgUsed
      else
        let (seen, seenConsts) := seenConsts.containsThenInsert n
        if seen then
          walkExprReadsLoop selfStruct? visited seenConsts stack readProjH1 readProjH2 readProjIdx
            recMinArgs recArgUsed
        else
          let p := n.getPrefix
          if isIgnoredStructTarget p || isPrivateName n || isGenerated n ||
              selfStruct? == some p then
            walkExprReadsLoop selfStruct? visited seenConsts stack readProjH1 readProjH2 readProjIdx
              recMinArgs recArgUsed
          else if isElimConstName n then
            let isRec := last n == "rec"
            let key := (hash p, nameHashAlt p, isRec)
            let recMinArgs := recMinArgs.insert key 0
            walkExprReadsLoop selfStruct? visited seenConsts stack readProjH1 readProjH2 readProjIdx
              recMinArgs recArgUsed
          else
            let h1 := hash n
            let h2 := nameHashAlt n
            let readProjH1 := if readProjH1.contains h1 then readProjH1 else readProjH1.insert h1
            let readProjH2 := if readProjH2.contains h2 then readProjH2 else readProjH2.insert h2
            walkExprReadsLoop selfStruct? visited seenConsts stack readProjH1 readProjH2 readProjIdx
              recMinArgs recArgUsed
    | .proj tn idx s =>
      let (v, visited) := visited.containsThenInsert cur
      if v then
        walkExprReadsLoop selfStruct? visited seenConsts stack readProjH1 readProjH2 readProjIdx
          recMinArgs recArgUsed
      else
        let readProjIdx :=
          if selfStruct? != some tn && !isIgnoredStructTarget tn then
            let key := (hash tn, nameHashAlt tn, detachNat idx)
            if readProjIdx.contains key then readProjIdx else readProjIdx.insert key
          else readProjIdx
        let stack := pushIfNonLeaf stack s
        walkExprReadsLoop selfStruct? visited seenConsts stack readProjH1 readProjH2 readProjIdx
          recMinArgs recArgUsed
    | .app .. =>
      let (v, visited) := visited.containsThenInsert cur
      if v then
        walkExprReadsLoop selfStruct? visited seenConsts stack readProjH1 readProjH2 readProjIdx
          recMinArgs recArgUsed
      else
        let f := cur.getAppFn.consumeMData
        let isElimHead := match f with
          | .const n _ => isElimConstName n && !isIgnoredStructTarget n.getPrefix
          | _ => false
        if isElimHead then
          let args := cur.getAppArgs
          let (recMinArgs, recArgUsed) :=
            match f with
            | .const n _ =>
              let p := n.getPrefix
              if !isPrivateName n && !isGenerated n && selfStruct? != some p then
                Id.run do
                  let isRec := last n == "rec"
                  let sh1 := hash p
                  let sh2 := nameHashAlt p
                  let mkey := (sh1, sh2, isRec)
                  let mut rm := recMinArgs
                  let mut ra := recArgUsed
                  let curMin := rm.getD mkey args.size
                  if args.size <= curMin then
                    rm := rm.insert mkey (detachNat args.size)
                  let startIdx := if isRec then 1 else 2
                  let endIdx := min args.size 24
                  for idx in [startIdx:endIdx] do
                    let (uMask, lDepth) := minorUsedMask args[idx]!
                    let akey := (sh1, sh2, isRec, idx)
                    match ra[akey]? with
                    | some (oldMask, oldDepth) =>
                      ra := ra.insert akey (oldMask ||| uMask, min oldDepth lDepth)
                    | none =>
                      ra := ra.insert akey (uMask, lDepth)
                  return (rm, ra)
              else (recMinArgs, recArgUsed)
            | _ => (recMinArgs, recArgUsed)
          let stack := args.foldl pushIfNonLeaf stack
          walkExprReadsLoop selfStruct? visited seenConsts stack readProjH1 readProjH2 readProjIdx
            recMinArgs recArgUsed
        else
          let (visited, stack) := walkAppSpine cur visited stack
          walkExprReadsLoop selfStruct? visited seenConsts stack readProjH1 readProjH2 readProjIdx
            recMinArgs recArgUsed
    | .lam _ t b _ | .forallE _ t b _ =>
      let (v, visited) := visited.containsThenInsert cur
      if v then
        walkExprReadsLoop selfStruct? visited seenConsts stack readProjH1 readProjH2 readProjIdx
          recMinArgs recArgUsed
      else
        let stack := pushIfNonLeaf (pushIfNonLeaf stack t) b
        walkExprReadsLoop selfStruct? visited seenConsts stack readProjH1 readProjH2 readProjIdx
          recMinArgs recArgUsed
    | .letE _ t v b _ =>
      let (seen, visited) := visited.containsThenInsert cur
      if seen then
        walkExprReadsLoop selfStruct? visited seenConsts stack readProjH1 readProjH2 readProjIdx
          recMinArgs recArgUsed
      else
        let stack := pushIfNonLeaf (pushIfNonLeaf (pushIfNonLeaf stack t) v) b
        walkExprReadsLoop selfStruct? visited seenConsts stack readProjH1 readProjH2 readProjIdx
          recMinArgs recArgUsed

private unsafe def walkExprReads (selfStruct? : Option Name) (c : ConstantInfo)
    (st : ReadWalkState) : ReadWalkState :=
  let { visited, seenConsts, stack, readProjH1, readProjH2, readProjIdx, recMinArgs, recArgUsed } :=
    st
  let stack := pushIfNonLeaf stack c.type
  let stack := match c.value? (allowOpaque := true) with
    | some val => pushIfNonLeaf stack val
    | none => stack
  walkExprReadsLoop selfStruct? visited seenConsts stack readProjH1 readProjH2 readProjIdx
    recMinArgs recArgUsed

/-- Collect structure fields, projections, and kernel field reads for one module before `reg.free`. -/
private unsafe def ingestSemanticModule (spec : ModuleSpec) (m : Name)
    (data : ModuleData) (parts : Array (ModuleData × CompactedRegion))
    (modSkip : @& Std.HashSet Name) (det : Detacher) (sem : SemanticState) :
    Detacher × SemanticState := Id.run do
  let { hits, scanned, pptCandidates, structFields, readProjH1, readProjH2, readProjIdx,
        recMinArgs, recArgUsed } := sem
  let mut det := det
  let mut hits := hits
  let mut scanned := scanned
  let mut pptCandidates := pptCandidates
  let mut structFields := structFields
  let mut readProjH1 := readProjH1
  let mut readProjH2 := readProjH2
  let mut readProjIdx := readProjIdx
  let mut recMinArgs := recMinArgs
  let mut recArgUsed := recArgUsed
  let inLib := (`CslibFrontier).isPrefixOf m
  let inTests := (`CslibFrontierTests).isPrefixOf m
  -- Lazy local line-number table (only populated if this module emits a hit or declares a structure).
  let mut modLinesBuilt : Bool := false
  let mut modLines : Std.HashMap Name Nat := {}
  -- Detect whether this module declares any structures before building structure/class tables.
  let mut hasStructEntries : Bool := false
  if spec.scan && inLib then
    for (part, _) in parts do
      for (ext, es) in part.entries do
        if !es.isEmpty && privateToUserName ext == `Lean.structureExt then
          hasStructEntries := true
          break
      if hasStructEntries then break
  let mut modStructs : Std.HashSet Name := {}
  let mut modProjToStruct : Std.HashMap Name Name := {}
  -- Register non-Prop, non-class structures declared in scanned `CslibFrontier` modules.
  -- Deduplicate across split `.olean`/`.server`/`.private` parts so each structure is recorded once.
  if hasStructEntries then
    let mut classSet : Std.HashSet Name := {}
    let mut projMap : Std.HashMap Name ProjectionFunctionInfo := {}
    let mut constMap : Std.HashMap Name ConstantInfo := {}
    for c in data.constants do
      constMap := constMap.insert c.name c
    for (part, _) in parts do
      for (ext, es) in part.entries do
        if ext == `Lean.classExtension then
          for e in es do
            classSet := classSet.insert (unsafeCast e : ClassEntry).name
        else if ext == `Lean.projectionFnInfoExt then
          for e in es do
            let (pn, pi) := (unsafeCast e : Name × ProjectionFunctionInfo)
            projMap := projMap.insert pn pi
        else if ext == `Lean.declRangeExt then
          for e in es do
            let (n, r) := (unsafeCast e : Name × DeclarationRanges)
            modLines := modLines.insert n r.selectionRange.pos.line
    modLinesBuilt := true
    let mut seenStructs : Std.HashSet Name := {}
    for (part, _) in parts do
      for (ext, es) in part.entries do
        if privateToUserName ext == `Lean.structureExt then
          for e in es do
            let si := (unsafeCast e : StructureInfo)
            let sn := si.structName
            if seenStructs.contains sn then continue
            seenStructs := seenStructs.insert sn
            modStructs := modStructs.insert sn
            for fi in si.fieldInfo do
              modProjToStruct := modProjToStruct.insert fi.projFn sn
            if isPrivateName sn || isGenerated sn || classSet.contains sn then continue
            let some (.inductInfo iv) := constMap[sn]? | continue
            if (stripForall iv.type).consumeMData == .sort .zero then continue
            let isClassStruct := si.fieldInfo.any fun fi =>
              (projMap[fi.projFn]?).any (·.fromClass)
            if isClassStruct then continue
            -- Compute dependent fields (fields referenced by later field types in `ctor.type`).
            let mut depFields : Std.HashSet Nat := {}
            if let some ctorName := iv.ctors.head? then
              if let some ctorInfo := constMap[ctorName]? then
                let mut ct := dropForall iv.numParams ctorInfo.type
                let mut fidx := 0
                repeat
                  match ct with
                  | .mdata _ b => ct := b
                  | .forallE _ _ b _ =>
                    if b.hasLooseBVar 0 then
                      depFields := depFields.insert fidx
                    fidx := fidx + 1
                    ct := b
                  | _ => break
            let (dsn, det1) := (internNameAux sn).run det
            det := det1
            let sLine := detachNat (modLines.getD sn 0)
            for fi in si.fieldInfo do
              if fi.subobject?.isSome then continue
              if fi.projFn.getPrefix != sn then continue
              if isPrivateName fi.projFn then continue
              let some pi := projMap[fi.projFn]? | continue
              if pi.fromClass then continue
              if depFields.contains pi.i then continue
              let (dfn, det2) := (internNameAux fi.fieldName).run det
              let (dpn, det3) := (internNameAux fi.projFn).run det2
              det := det3
              let fLine := detachNat (modLines.getD fi.projFn sLine)
              structFields := structFields.push {
                structName := dsn
                fieldName := dfn
                projName := dpn
                fieldIdx := detachNat pi.i
                numParams := detachNat pi.numParams
                module := m
                line := fLine
              }
  -- Helper: identify if a constant `cName` is a self-helper / derived helper of a structure `S`
  -- declared in this module so self-references do not count as external field reads.
  let selfStructOf (cName : Name) : Option Name := Id.run do
    if modStructs.isEmpty then return none
    if modStructs.contains cName then return some cName
    if let some s := modProjToStruct[cName]? then return some s
    let u := privateToUserName cName
    let p := u.getPrefix
    let s := last u
    if modStructs.contains p then
      if s == "mk" || s == "rec" || s == "recOn" || s == "casesOn" || s == "ctorIdx" ||
          s == "noConfusion" || s == "noConfusionType" || s == "below" || s == "ibelow" ||
          s == "brecOn" || s == "binductionOn" || s == "ext" || s == "ext_iff" ||
          s == "beq" || s == "repr" || s == "hash" || s.startsWith "_sizeOf_" then
        return some p
    if modStructs.contains p.getPrefix && last p == "mk" then
      return some p.getPrefix
    -- Auto-derived instances (`deriving DecidableEq, BEq, Repr, Hashable, Ord, Inhabited`) and
    -- their auxiliary helpers (`decEq`, `reprPrec`, `match_*`, `_proof_*`, `eq_*`).
    let mut cur := u
    while !cur.isAnonymous do
      let bs := last cur
      for pre in ["instDecidableEq", "instBEq", "instRepr", "instHashable", "instOrd",
                  "instInhabited"] do
        if bs.startsWith pre then
          let suffix := (bs.drop pre.length).toString
          if !suffix.isEmpty then
            let cand := Name.mkStr cur.getPrefix suffix
            if modStructs.contains cand then
              return some cand
      cur := cur.getPrefix
    return none
  -- Walk every constant once:
  -- (a) Rules 1, 4, 5 intra-module on scanned modules;
  -- (b) Rule 6 kernel read collection (all 3 forms) in a single pointer-DAG pass sharing
  --     `sharedVisited` and `sharedSeenConsts` across the `CompactedRegion`.
  let emptyExpr : Expr := .bvar 0
  let emptyName : Name := .anonymous
  let mut sharedVisited : FlatPtrSet Expr := FlatPtrSet.mkEmpty emptyExpr 4096
  let mut sharedSeenConsts : FlatPtrSet Name := FlatPtrSet.mkEmpty emptyName 512
  let mut stack : Array Expr := Array.mkEmpty 256
  for c in data.constants do
    let cName := c.name
    let selfStruct? := selfStructOf cName
    -- Intra-module checks (Rules 1, 4, 5) on scanned modules.
    if spec.scan then
      let u := privateToUserName cName
      let isPriv := isPrivateName cName
      let isGen := isGenerated cName || numbered "congr_eq_" (last u)
      let isSkip := modSkip.contains cName
      if !isGen && !isSkip then
        match c with
        | .thmInfo v =>
          if inLib && !isPriv then
            scanned := scanned + 1
            let (hasPpt, hasJunk) := scanStmtTriggers v.type
            if hasPpt || hasJunk then
              let pptCalls := if hasPpt then collectPptCalls v.type else #[]
              let junkOps := if hasJunk then findUnguardedJunkOps false v.type else #[]
              if !pptCalls.isEmpty || !junkOps.isEmpty then
                if !modLinesBuilt then
                  for (part, _) in parts do
                    for (ext, es) in part.entries do
                      if ext == `Lean.declRangeExt then
                        for e in es do
                          let (n, r) := (unsafeCast e : Name × DeclarationRanges)
                          modLines := modLines.insert n r.selectionRange.pos.line
                  modLinesBuilt := true
                let line := detachNat (modLines.getD cName 0)
                unless pptCalls.isEmpty do
                  let (dn, det') := (internNameAux cName).run det
                  det := det'
                  let mut dCalls : Array (String × Expr × Expr) := Array.mkEmpty pptCalls.size
                  for (sc, dom, enc) in pptCalls do
                    let (ddom, det1) := (detachDomainAux dom).run det
                    let (denc, det2) := (detachEncAux enc).run det1
                    det := det2
                    dCalls := dCalls.push (detachString sc, ddom, denc)
                  pptCandidates := pptCandidates.push {
                    decl := dn, module := m, line, calls := dCalls
                  }
                unless junkOps.isEmpty do
                  let (dn, det') := (internNameAux cName).run det
                  det := det'
                  hits := hits.push {
                    rule := "unguarded-junk-op-in-prop", decl := dn, module := m, line,
                    detail := detachString ("unguarded " ++ ", ".intercalate junkOps.toList)
                  }
          if inLib || inTests then
            if let some detail := checkToyNonvacuity v then
              if !modLinesBuilt then
                for (part, _) in parts do
                  for (ext, es) in part.entries do
                    if ext == `Lean.declRangeExt then
                      for e in es do
                        let (n, r) := (unsafeCast e : Name × DeclarationRanges)
                        modLines := modLines.insert n r.selectionRange.pos.line
                modLinesBuilt := true
              let (dn, det') := (internNameAux cName).run det
              det := det'
              let line := detachNat (modLines.getD cName 0)
              hits := hits.push {
                rule := "toy-nonvacuity-witness", decl := dn, module := m, line,
                detail := detachString detail
              }
        | .defnInfo v =>
          if inLib && !isPriv && (stripForall v.type).consumeMData == .sort .zero then
            scanned := scanned + 1
            let (hasPpt, hasJunk) := scanStmtTriggers v.value
            if hasPpt || hasJunk then
              let pptCalls := if hasPpt then collectPptCalls v.value else #[]
              let junkOps := if hasJunk then findUnguardedJunkOps true v.value else #[]
              if !pptCalls.isEmpty || !junkOps.isEmpty then
                if !modLinesBuilt then
                  for (part, _) in parts do
                    for (ext, es) in part.entries do
                      if ext == `Lean.declRangeExt then
                        for e in es do
                          let (n, r) := (unsafeCast e : Name × DeclarationRanges)
                          modLines := modLines.insert n r.selectionRange.pos.line
                  modLinesBuilt := true
                let line := detachNat (modLines.getD cName 0)
                unless pptCalls.isEmpty do
                  let (dn, det') := (internNameAux cName).run det
                  det := det'
                  let mut dCalls : Array (String × Expr × Expr) := Array.mkEmpty pptCalls.size
                  for (sc, dom, enc) in pptCalls do
                    let (ddom, det1) := (detachDomainAux dom).run det
                    let (denc, det2) := (detachEncAux enc).run det1
                    det := det2
                    dCalls := dCalls.push (detachString sc, ddom, denc)
                  pptCandidates := pptCandidates.push {
                    decl := dn, module := m, line, calls := dCalls
                  }
                unless junkOps.isEmpty do
                  let (dn, det') := (internNameAux cName).run det
                  det := det'
                  hits := hits.push {
                    rule := "unguarded-junk-op-in-prop", decl := dn, module := m, line,
                    detail := detachString ("unguarded " ++ ", ".intercalate junkOps.toList)
                  }
        | _ => pure ()
    -- Rule 6 kernel read collection across ALL scanned modules (types + bodies/proofs).
    if spec.scan then
      let r1In := readProjH1; readProjH1 := {}
      let r2In := readProjH2; readProjH2 := {}
      let piIn := readProjIdx; readProjIdx := {}
      let rmIn := recMinArgs; recMinArgs := {}
      let raIn := recArgUsed; recArgUsed := {}
      let stIn := stack; stack := #[]
      if selfStruct?.isNone then
        let svIn := sharedVisited; sharedVisited := { empty := emptyExpr, slots := #[], size := 0 }
        let scIn := sharedSeenConsts; sharedSeenConsts := { empty := emptyName, slots := #[], size := 0 }
        let res := walkExprReads none c {
          visited := svIn, seenConsts := scIn, stack := stIn,
          readProjH1 := r1In, readProjH2 := r2In, readProjIdx := piIn,
          recMinArgs := rmIn, recArgUsed := raIn
        }
        sharedVisited := res.visited
        sharedSeenConsts := res.seenConsts
        stack := res.stack
        readProjH1 := res.readProjH1
        readProjH2 := res.readProjH2
        readProjIdx := res.readProjIdx
        recMinArgs := res.recMinArgs
        recArgUsed := res.recArgUsed
      else
        let res := walkExprReads selfStruct? c {
          visited := FlatPtrSet.mkEmpty emptyExpr 64,
          seenConsts := FlatPtrSet.mkEmpty emptyName 64,
          stack := stIn,
          readProjH1 := r1In, readProjH2 := r2In, readProjIdx := piIn,
          recMinArgs := rmIn, recArgUsed := raIn
        }
        stack := res.stack
        readProjH1 := res.readProjH1
        readProjH2 := res.readProjH2
        readProjIdx := res.readProjIdx
        recMinArgs := res.recMinArgs
        recArgUsed := res.recArgUsed
  return (det, {
    hits, scanned, pptCandidates, structFields, readProjH1, readProjH2, readProjIdx, recMinArgs,
    recArgUsed
  })

/-- Extract all needed detached metadata from `parts`, consuming `parts` by value so every
`ModuleData` reference into the mapped buffers is dropped before the caller frees the regions. -/
@[noinline] private unsafe def ingestModuleParts (spec : ModuleSpec) (env : Env) (det : Detacher)
    (sem : SemanticState) (requestNames : @& Std.HashSet Name) (needDocs needSemantic : Bool)
    (scopeSet : @& NameSet)
    (parts : Array (ModuleData × CompactedRegion)) :
    Env × Option ScannedMod × Detacher × SemanticState × Array CompactedRegion := Id.run do
  let mut det : Detacher := { namePool := det.namePool }
  let mut env := env
  let mut sem := sem
  let regs := parts.map (·.2)
  let some (exportedData, _) := parts[0]? | return (env, none, det, sem, regs)
  let some (data, _) := parts[if parts.size == 3 then 2 else 0]? | return (env, none, det, sem, regs)
  let (m, det0) := (internNameAux spec.mod.toName).run det
  det := det0
  env := { env with specsByMod := env.specsByMod.insert m spec }
  let mut imports : Array Name := #[]
  if spec.scan then
    imports := Array.mkEmpty exportedData.imports.size
    for imp in exportedData.imports do
      let (im, det') := (internNameAux imp.module).run det
      det := det'
      imports := imports.push im
  let recordScopeConsts := spec.scan && scopeSet.contains m
  let mut scopeConsts : Array Name := if recordScopeConsts then Array.mkEmpty data.constants.size else #[]
  let mut inScopeTheorems : Array TheoremVal := #[]
  for c in data.constants do
    let (dn, det1) := (internNameAux c.name).run det
    let ((dc, thm?), det2) := (detachConstAux m dn spec.scan requestNames c).run det1
    det := det2
    if recordScopeConsts && inScope m dn then
      scopeConsts := scopeConsts.push dn
    if let some tv := thm? then
      inScopeTheorems := inScopeTheorems.push tv
    env := { env with consts := env.consts.insert dn dc,
                      moduleOf := env.moduleOf.insert dn m }
  let mut modSkip : Std.HashSet Name := {}
  for n in skipped data.entries do
    if needSemantic && spec.scan then
      modSkip := modSkip.insert n
    let (dn, det') := (internNameAux n).run det
    det := det'
    env := { env with skip := env.skip.insert dn }
  for (part, _) in parts do
    for n in reducibles part.entries do
      let (dn, det') := (internNameAux n).run det
      det := det'
      env := { env with reducible := env.reducible.insert dn }
  for (part, _) in parts do
    for (n, numAlts) in matcherEntries part.entries do
      let (dn, det') := (internNameAux n).run det
      det := det'
      env := { env with matchers := env.matchers.insert dn (detachNat numAlts) }
  if needDocs then
    for (part, _) in parts do
      for (n, doc) in docEntries part.entries do
        if (spec.scan && inScope m n) || isSortValuedDecl env n then
          let (dn, det') := (internNameAux n).run det
          det := det'
          env := { env with docs := env.docs.insert dn (detachString doc) }
    if !spec.scan then
      let mut mdocs : Array String := #[]
      for (part, _) in parts do
        for mdoc in moduleDocEntries part.entries do
          mdocs := mdocs.push (detachString mdoc)
      unless mdocs.isEmpty do
        env := { env with moduleDocs :=
          env.moduleDocs.insert m (detachString ("\n\n".intercalate mdocs.toList)) }
  for (part, _) in parts do
    for (ext, es) in part.entries do
      if ext == `Lean.declRangeExt then
        for e in es do
          let (n, r) := (unsafeCast e : Name × DeclarationRanges)
          if inScope m n || numbered "congr_eq_" (last (privateToUserName n)) ||
              isSortValuedDecl env n then
            let (dn, det') := (internNameAux n).run det
            det := det'
            env := { env with lines := env.lines.insert dn (detachNat r.selectionRange.pos.line) }
  if needSemantic && spec.scan then
    let (det', sem') := ingestSemanticModule spec m data parts modSkip det sem
    det := det'
    sem := sem'
  let scannedMod := if spec.scan then
    some { name := m, imports, inScopeTheorems, scopeConsts }
  else
    none
  return (env, scannedMod, { namePool := det.namePool }, sem, regs)

/-- Read the `.olean` parts for every module in `specs`, detaching needed metadata onto the heap
and immediately releasing each module's `CompactedRegion` mappings so RSS does not accumulate
across thousands of `.olean.private` files. -/
unsafe def loadSpecs (specs : Array ModuleSpec)
    (requestNames : Std.HashSet Name := {}) (needDocs : Bool := true)
    (detInit : Detacher := {}) (scopeSet : NameSet := {})
    (needSemantic : Bool := false) (semInit : SemanticState := {}) :
    IO (Env × Array ScannedMod × Detacher × SemanticState × Array (Nat × String)) := do
  let mut missing : Array (Nat × String) := #[]
  let mut env : Env := {}
  let mut mods : Array ScannedMod := #[]
  let mut det : Detacher := detInit
  let mut sem : SemanticState := semInit
  for spec in specs do
    let some parts ← readModulePartsFor spec | do
      missing := missing.push (spec.index, spec.mod)
      continue
    let (env', mod?, det', sem', regs) :=
      ingestModuleParts spec env det sem requestNames needDocs needSemantic scopeSet parts
    for reg in regs.reverse do
      reg.free
    env := env'
    det := det'
    sem := sem'
    if let some sm := mod? then
      mods := mods.push sm
  return (env, mods, det, sem, missing)

/-- Merge `back` (context modules) into `front` (scanned library modules) without overwriting any
key already present in `front`. Assumes context (`<dir>\t<module>`) lines precede scanned library
modules on standard input (as passed by `check_hardness_assumptions.py`,
`check_reduction_witnesses.py`, and `run_post_build.py`), so scanned modules take precedence. -/
def mergeEnvBehind (front back : Env) : Env := Id.run do
  let { consts, moduleOf, skip, docs, moduleDocs, lines, reducible, matchers, specsByMod } := front
  let mut consts := consts
  let mut moduleOf := moduleOf
  let mut skip := skip
  let mut docs := docs
  let mut moduleDocs := moduleDocs
  let mut lines := lines
  let mut reducible := reducible
  let mut matchers := matchers
  let mut specsByMod := specsByMod
  for (k, v) in back.consts do
    unless consts.contains k do
      consts := consts.insert k v
  for (k, v) in back.moduleOf do
    unless moduleOf.contains k do
      moduleOf := moduleOf.insert k v
  for k in back.skip do
    skip := skip.insert k
  for (k, v) in back.docs do
    unless docs.contains k do
      docs := docs.insert k v
  for (k, v) in back.moduleDocs do
    unless moduleDocs.contains k do
      moduleDocs := moduleDocs.insert k v
  for (k, v) in back.lines do
    unless lines.contains k do
      lines := lines.insert k v
  for k in back.reducible do
    reducible := reducible.insert k
  for (k, v) in back.matchers do
    unless matchers.contains k do
      matchers := matchers.insert k v
  for (k, v) in back.specsByMod do
    unless specsByMod.contains k do
      specsByMod := specsByMod.insert k v
  return { consts, moduleOf, skip, docs, moduleDocs, lines, reducible, matchers, specsByMod }

/-- Read the modules listed on standard input, one per line. A line `<dir>\t<module>` reads a
*context* module from another build directory, such as CSLib's: its constants are in the
environment, so definitions can be followed into it, but its theorems are not scanned. A line
that starts with `via\t` is a request of the `--reductions` mode (`checkVia`), not a module.
Returns the environment, the scanned modules, the detacher name pool, the modules without build
outputs and the requests. -/
unsafe def load (libDir : System.FilePath) (needDocs : Bool := true)
    (needSemantic : Bool := false) :
    IO (Env × Array ScannedMod × Detacher × SemanticState × Array String ×
        Array (Array String) × Option ScopeFilter) := do
  let (specs, requests, scope?) ← readInput libDir
  let reqNames := collectRequestNames requests
  let scopeSet : NameSet := match scope? with
    | some sc => sc.modules
    | none => {}
  let (env, mods, det, sem, missingIndexed) ←
    loadSpecs specs reqNames needDocs (scopeSet := scopeSet) (needSemantic := needSemantic)
  return (env, mods, det, sem, missingIndexed.map (·.2), requests, scope?)

/-- Write the default security-premises scan rows and summary line to `out`. When `scope?` is
`some sc`, only theorems of modules in `sc.modules` are scanned (against the same loaded
environment) and the summary row records `"scoped": true` and `"scope_modules"`. -/
unsafe def writePremises (out : IO.FS.Stream) (env : Env) (mods : Array ScannedMod)
    (missing : Array String) (scope? : Option ScopeFilter := none) : IO Unit := do
  let mut scanned := 0
  let mut scannedMods := 0
  for mod in mods do
    if let some sc := scope? then
      unless sc.modules.contains mod.name do continue
    scannedMods := scannedMods + 1
    let m := mod.name
    for v in mod.inScopeTheorems do
      if isPrivateName v.name || isGeneratedInEnv env v.name || env.skip.contains v.name then
        continue
      scanned := scanned + 1
      let mut hyps : Array Json := #[]
      let mut t := v.type
      let mut index := 0
      -- The theorem's variables, and its premises as `(binder label, type)`.
      let mut vars : Array FVarId := #[]
      let mut premises : Array (String × Expr) := #[]
      repeat
        match t with
        | .mdata _ b => t := b
        | .forallE n ty b bi =>
          index := index + 1
          unless bi.isInstImplicit do
            premises := premises.push (binderLabel n index, ty)
            let fs := findings env 3 none ty
            unless fs.isEmpty do
              let kinds := (fs.map (·.1)).toList.eraseDups
              let cs := (fs.foldl (fun acc (_, cs) => acc ++ cs) #[]).toList.eraseDups
              hyps := hyps.push <| Json.mkObj [("b", toJson (binderLabel n index)),
                ("k", toJson kinds), ("c", toJson (cs.map (privateToUserName · |>.toString)))]
          let x : FVarId := ⟨.num `_binder index⟩
          vars := vars.push x
          t := b.instantiate1 (.fvar x)
        | _ => break
      let certified := premises.foldl (fun acc (_, ty) => acc ++ certifiedBy env vars ty) #[]
      unless certified.isEmpty do
        for (label, ty) in premises do
          let cs := (realizations env certified vars ty).toList.eraseDups
          unless cs.isEmpty do
            hyps := hyps.push <| Json.mkObj [("b", toJson label), ("k", toJson ["realization"]),
              ("c", toJson (cs.map (privateToUserName · |>.toString)))]
      let cs := (existentialFindings env #[] 0 t).toList.eraseDups
      unless cs.isEmpty do
        hyps := hyps.push <| Json.mkObj [("b", toJson "⊢"),
          ("k", toJson ["exists advantage"]),
          ("c", toJson (cs.map (privateToUserName · |>.toString)))]
      unless hyps.isEmpty do
        let line := (env.lines.get? v.name).getD 0
        out.putStrLn <| Json.compress <| Json.mkObj [("n", toJson v.name.toString),
          ("m", toJson m.toString), ("l", toJson line), ("h", Json.arr hyps)]
  let summaryFields : List (String × Json) :=
    [("theorems", toJson scanned), ("modules", toJson scannedMods), ("missing", toJson missing)] ++
      match scope? with
      | some sc => [("scoped", toJson true), ("scope_modules", toJson sc.rawNames)]
      | none => []
  out.putStrLn <| Json.compress <| Json.mkObj summaryFields

unsafe def run (libDir : System.FilePath) : IO Unit := do
  let stdout ← IO.getStdout
  let (env, mods, _, _, missing, _, scope?) ← load libDir (needDocs := false)
  writePremises stdout env mods missing scope?
  stdout.flush

/-- Write the `--assumptions` scan rows and summary line to `out`. -/
unsafe def writeAssumptions (out : IO.FS.Stream) (env : Env) (mods : Array ScannedMod)
    (missing : Array String) : IO Unit := do
  let record (key : String) (c : Name) (extra : List (String × Json)) : String :=
    Json.compress <| Json.mkObj <| [(key, toJson c.toString),
      ("m", toJson ((env.moduleOf.get? c).getD .anonymous).toString),
      ("l", toJson ((env.lines.get? c).getD 0)), ("doc", toJson ((env.docs.get? c).getD ""))] ++
      extra
  -- Named assumptions of context modules too: a theorem may assume a notion that CSLib defines.
  -- Filter before sorting (hundreds of assumptions rather than hundreds of thousands of constants)
  -- and reuse the resulting set for O(1) premise lookups across all scanned theorems.
  let mut assumptionSet : Std.HashSet Name := {}
  let mut assumptions : Array Name := #[]
  for (c, _) in env.consts do
    if namedAssumption env c then
      assumptionSet := assumptionSet.insert c
      assumptions := assumptions.push c
  for c in assumptions.qsort Name.lt do
    let extra := match (env.moduleOf.get? c).bind (env.moduleDocs.get? ·) with
      | some mdoc => [("mdoc", toJson mdoc)]
      | none => []
    out.putStrLn (record "a" c extra)
  let mut scanned := 0
  for mod in mods do
    for v in mod.inScopeTheorems do
      if isPrivateName v.name || isGeneratedInEnv env v.name || env.skip.contains v.name then
        continue
      scanned := scanned + 1
      let mut heads : Array Name := #[]
      let mut t := v.type
      repeat
        match t with
        | .mdata _ b => t := b
        | .forallE _ ty b bi =>
          unless bi.isInstImplicit do
            for a in atoms ty do
              if let .const h _ := a.getAppFn then
                if assumptionSet.contains h && !heads.contains h then
                  heads := heads.push h
          t := b
        | _ => break
      unless heads.isEmpty do
        out.putStrLn (record "t" v.name [("u", toJson (heads.map (·.toString)))])
  out.putStrLn <| Json.compress <| Json.mkObj [("theorems", toJson scanned),
    ("modules", toJson mods.size), ("missing", toJson missing)]

/-- The `--assumptions` mode (see the module docstring): every named assumption of the
environment with its module, line and docstring, and every scanned theorem whose premises it
heads, with the theorem's docstring. -/
unsafe def runAssumptions (libDir : System.FilePath) : IO Unit := do
  let stdout ← IO.getStdout
  let (env, mods, _, _, missing, _, _) ← load libDir (needDocs := true)
  writeAssumptions stdout env mods missing
  stdout.flush

/-! ### Reductions and efficiency witnesses, for `scripts/check_reduction_witnesses.py` -/

/-- Whether a last name component names an efficiency certificate: strict polynomial time for a
probabilistic or oracle program, or a machine-level time bound. A query or call bound
(`IsQueryBounded`) is not one. -/
def witnessName (s : String) : Bool :=
  efficiencyName s || s.startsWith "IsTidyOraclePPT" || s.startsWith "ComputableIn" ||
    s.startsWith "ComputableTidilyIn" || s.startsWith "IsPolyTime" || s.startsWith "IsEfficient" ||
    s.startsWith "Efficient"

/-- Type heads of computations: distributions, and programs with coins or oracles. -/
def computation : NameSet :=
  [`PMF, `PFunctor.FreeM].foldl (·.insert ·) {}

/-- Whether `type` is a program type: a computation with coins or oracles, or a function into a
computation other than an ensemble `ℕ → … → PMF _`. -/
def programType (env : Env) (type : Expr) : Bool :=
  match (unfoldSynonyms env 8 type).consumeMData with
  | u@(.forallE ..) =>
    match (finalResult env 8 u).getAppFn with
    | .const h _ =>
      h == `PFunctor.FreeM ||
        h == `PMF && !(forallDomains u).all (·.consumeMData.isConstOf `Nat)
    | _ => false
  | u => u.getAppFn.isConstOf `PFunctor.FreeM

/-- Whether `type` is a structure with a field of a program type, or (at most `fuel` deep) of
such a structure: an adversary, a simulator, a scheme. -/
partial def programStructure (env : Env) (fuel : Nat) (type : Expr) : Bool :=
  match (unfoldSynonyms env 8 type).consumeMData.getAppFn with
  | .const c _ =>
    match env.consts[c]? with
    | some (.inductInfo v) =>
      match v.ctors, v.isRec with
      | [k], false =>
        match env.consts[k]? with
        | some info =>
          (forallDomains (dropForall v.numParams info.type)).any fun d =>
            programType env d || fuel > 0 && programStructure env (fuel - 1) d
        | none => false
      | _, _ => false
    | _ => false
  | _ => false

/-- Whether a variable of this type is a program: the input adversary, or a component that runs. -/
def programVariable (env : Env) (type : Expr) : Bool :=
  programType env type || programStructure env 2 type

/-- Whether a constant of this type finally yields a program: a computation, a distribution (a
`PMF`-valued distinguisher or reduction) or a structure of programs. -/
def programResult (env : Env) (type : Expr) : Bool :=
  let result := finalResult env 8 type
  (match result.getAppFn with
    | .const h _ => computation.contains h
    | _ => false) || programStructure env 2 result

/-- The constructed constants of `e`, each with the positions in `vars` of the theorem's variables
that its arguments mention. -/
partial def constructedArgs (env : Env) (vars : Array FVarId) (e : Expr) :
    StateM (Std.HashMap Name (Array Nat)) Unit := do
  let note (c : Name) (args : Array Expr) : StateM (Std.HashMap Name (Array Nat)) Unit :=
    modify fun found =>
      let old := found.getD c #[]
      found.insert c <| old ++ (Array.range vars.size).filter fun i =>
        !old.contains i && args.any (·.containsFVar vars[i]!)
  match e with
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    match f with
    | .const c _ => if constructedAt env c args.size then note c args
    | _ => constructedArgs env vars f
    args.forM (constructedArgs env vars)
  | .const c _ => if constructedAt env c 0 then note c #[]
  | .lam _ t b _ | .forallE _ t b _ => constructedArgs env vars t; constructedArgs env vars b
  | .letE _ t v b _ =>
    constructedArgs env vars t; constructedArgs env vars v; constructedArgs env vars b
  | .mdata _ b | .proj _ _ b => constructedArgs env vars b
  | _ => pure ()

/-- Whether a last name component names an advantage, strictly excluding `succProbability` so
completeness probabilities unfolding to `Game.succProbability` are not misclassified. -/
def strictAdvantageName (s : String) : Bool :=
  s == "advantage" || s.endsWith "Advantage"

/-- Type heads of numeric advantage and probability codomains. -/
def numericCodomain : NameSet :=
  [`Real, `NNReal, `ENNReal, `Rat, `Nat, `Int].foldl (·.insert ·) {}

/-- Whether `c` is a constant whose final codomain is numeric. -/
def isNumericConst (env : Env) (c : Name) : Bool :=
  match env.consts[c]? with
  | some info =>
    match typeHead env (finalResult env 8 info.type) with
    | some h => numericCodomain.contains h
    | none => false
  | none => false

/-- Whether `c` is a numeric-valued short-named advantage (`adv` or `*Adv`), excluding adversary or
reduction definitions whose codomain is not numeric. -/
def isShortAdvantageConst (env : Env) (c : Name) : Bool :=
  let s := last c
  (s == "adv" || s.endsWith "Adv") && isNumericConst env c

/-- Whether `c` is a numeric-valued definition that unfolds in at most `fuel` steps to an
expression mentioning a strict advantage (`advantage` or `*Advantage`, strictly excluding
`succProbability` so completeness probabilities such as `acceptProb` remain excluded) or a
numeric-valued short-named advantage (`adv` or `*Adv`). -/
def unfoldsToAdvantage (env : Env) : Nat → Name → Bool
  | 0, _ => false
  | fuel + 1, c =>
    if !isNumericConst env c then false
    else
      match env.consts[c]? with
      | some (.defnInfo v) =>
        !v.value.isBVar &&
          v.value.getUsedConstants.any fun u =>
            u != c &&
              (strictAdvantageName (last u) || isShortAdvantageConst env u ||
                unfoldsToAdvantage env fuel u)
      | _ => false

/-- Whether a last name component names a completeness or correctness game rather than a security
game or experiment (exact `acceptGame`, `acceptExperiment`, `completenessGame`,
`completenessExperiment`, `correctnessGame`, `correctnessExperiment`, or suffixed `*CompleteGame`
excluding `*Incomplete*`, `*CompletenessGame` excluding `*Incomplete*`, or `*CorrectnessGame`
excluding `*Incorrect*`). Soundness `*AcceptGame` and failure `*IncorrectGame` definitions are not
completeness games. -/
def completenessGameName (s : String) : Bool :=
  let low := s.toLower
  low == "acceptgame" || low == "acceptexperiment" ||
    low == "completenessgame" || low == "completenessexperiment" ||
    low == "correctnessgame" || low == "correctnessexperiment" ||
    (low.endsWith "completegame" && !low.contains "incomplete") ||
    (low.endsWith "completenessgame" && !low.contains "incomplete") ||
    (low.endsWith "correctnessgame" && !low.contains "incorrect")

/-- Whether `c` is a non-type constant naming a security game or experiment (matching the
`"game"` / `"experiment"` convention of `constructedAt`, excluding completeness/correctness games
and bare type names such as `Cslib.Crypto.Game`). -/
def isSecurityGameConst (env : Env) (c : Name) : Bool :=
  let low := (last c).toLower
  (low.contains "game" || low.contains "experiment") &&
    !completenessGameName (last c) &&
    !isSortValuedDecl env c

/-- Whether `c` is a numeric-valued definition that unfolds in at most `fuel` steps to an
expression mentioning a security game or experiment (`isSecurityGameConst`), keeping numeric
search-game wrappers such as `def forgeProb S A n := Game.succProbability (forgeGame S A n)`
covered while completeness probabilities such as `acceptProb` remain excluded. -/
def unfoldsToSecurityGame (env : Env) : Nat → Name → Bool
  | 0, _ => false
  | fuel + 1, c =>
    if !isNumericConst env c then false
    else
      match env.consts[c]? with
      | some (.defnInfo v) =>
        !v.value.isBVar &&
          v.value.getUsedConstants.any fun u =>
            u != c && (isSecurityGameConst env u || unfoldsToSecurityGame env fuel u)
      | _ => false

/-- Whether `e` mentions a security game or experiment constant directly or through a numeric-valued
definition unfolding in at most two steps. -/
def mentionsSecurityGame (env : Env) (e : Expr) : Bool :=
  e.getUsedConstants.any fun c =>
    isSecurityGameConst env c || unfoldsToSecurityGame env 2 c

/-- Whether `e` mentions an advantage directly, via a numeric-valued `adv` / `*Adv` helper, or via
a numeric-valued definition that unfolds in at most two steps to a strict advantage (`advantage` or
`*Advantage`, excluding `succProbability`) or a numeric-valued `adv` / `*Adv` helper. -/
def mentionsBoundedAdvantage (env : Env) (e : Expr) : Bool :=
  e.getUsedConstants.any fun c =>
    advantageName (last c) || isShortAdvantageConst env c || unfoldsToAdvantage env 2 c

/-- The bounded and the bounding side of an advantage bound: `a ≤ b`, `a < b`, their reversals,
or `a = b` read as `a ≤ b`, where either the bounded side `a` mentions a bounded advantage
(`mentionsBoundedAdvantage`), or the bounding side `b` mentions a bounded advantage and the bounded
side `a` evaluates a security game or experiment (`mentionsSecurityGame`). This keeps security
reductions stated with `Adv(scheme, A) ≤ ...`, `Pr[...Game ...] ≤ ...`,
`ProbComp.eval (...Experiment ...) true ≤ ...`, or custom advantage aliases covered while excluding
impossibility lower bounds whose bounded side is a completeness or termination probability
(`acceptProb S ≤ 1 + advantage ...`, `hexTermOne + hexTermTwo ≤ ...`). -/
def boundSides? (env : Env) (e : Expr) : Option (Expr × Expr) :=
  match e.getAppFn with
  | .const f _ =>
    let args := e.getAppArgs
    let sides : Option (Expr × Expr) :=
      if (f == ``LE.le || f == ``LT.lt) && args.size == 4 then some (args[2]!, args[3]!)
      else if (f == ``GE.ge || f == ``GT.gt) && args.size == 4 then some (args[3]!, args[2]!)
      else if f == ``Eq && args.size == 3 then some (args[1]!, args[2]!)
      else none
    sides.filter fun (a, b) =>
      mentionsBoundedAdvantage env a ||
        (mentionsBoundedAdvantage env b && mentionsSecurityGame env a)
  | _ => none

/-- Push `x` onto the array at `key`, once. -/
def pushOnce (m : Std.HashMap Name (Array Name)) (key x : Name) : Std.HashMap Name (Array Name) :=
  let old := m.getD key #[]
  if old.contains x then m else m.insert key (old.push x)

/-- How the reduction `c` is certified, with the certifying declarations, or `none`: `direct` by
theorems that conclude an efficiency certificate mentioning it, `abbrev` when it is reducible and
the programs of the scanned modules in its body (`parts`) are all certified, or `wrapper` by
certified definitions whose bodies mention it. -/
partial def certificate? (env : Env) (witnesses wrappers : Std.HashMap Name (Array Name))
    (parts : Name → Array Name) (fuel : Nat) (c : Name) : Option (String × Array Name) :=
  match witnesses[c]? with
  | some ws => some ("direct", ws)
  | none =>
    let ps := parts c
    if fuel > 0 && env.reducible.contains c && !ps.isEmpty &&
        ps.all (certificate? env witnesses wrappers parts (fuel - 1) · |>.isSome) then
      some ("abbrev", ps)
    else (wrappers[c]?).map (("wrapper", ·))

/-- On-demand detached used-constants record for one constant, loaded only for the small subset
of modules visited by `via` verification (`proofConstants`, `buildRefIndex`, `proofPath`). -/
private structure ConstUsed where
  name : Name
  typeUsed : Array Name
  valUsed? : Option (Array Name)
  publicThmType? : Option Expr := none

/-- Bounded on-demand cache of used-constant lists for `via` requests, freeing each `.olean`
`CompactedRegion` immediately after extracting its `Name` lists. -/
private structure UsedCache where
  det : Detacher := {}
  byMod : Std.HashMap Name (Array ConstUsed) := {}
  byConst : Std.HashMap Name (Array Name × Option (Array Name)) := {}

private unsafe def detachConstUsedAux (needThmTypes : Bool) (c : ConstantInfo) :
    StateM Detacher ConstUsed := do
  let dn ← internNameAux c.name
  let tu ← c.type.getUsedConstants.mapM internNameAux
  let vu? ← match c.value? (allowOpaque := true) with
    | some v => some <$> v.getUsedConstants.mapM internNameAux
    | none => pure none
  let pubThmType? ← match needThmTypes, c with
    | true, .thmInfo v =>
      if isPrivateName dn then pure none else some <$> detachExprAux v.type
    | _, _ => pure none
  return { name := dn, typeUsed := tu, valUsed? := vu?, publicThmType? := pubThmType? }

@[noinline] private unsafe def extractModUsed (needThmTypes : Bool) (det : Detacher)
    (parts : Array (ModuleData × CompactedRegion)) :
    Array ConstUsed × Detacher × Array CompactedRegion := Id.run do
  let mut det : Detacher := { namePool := det.namePool }
  let regs := parts.map (·.2)
  let some (data, _) := parts[if parts.size == 3 then 2 else 0]? |
    return (#[], det, regs)
  let mut out : Array ConstUsed := Array.mkEmpty data.constants.size
  for c in data.constants do
    let (cu, det') := (detachConstUsedAux needThmTypes c).run det
    det := det'
    out := out.push cu
  return (out, { namePool := det.namePool }, regs)

private unsafe def ensureModUsedLoaded (env : Env) (cache : UsedCache) (m : Name)
    (needThmTypes : Bool := false) : IO (Env × UsedCache) := do
  if cache.byMod.contains m && !needThmTypes then
    return (env, cache)
  let some spec := env.specsByMod[m]? | return (env, cache)
  let some parts ← readModulePartsFor spec | return (env, cache)
  let (arr, det', regs) := extractModUsed needThmTypes cache.det parts
  for reg in regs.reverse do
    reg.free
  let mut env := env
  let mut byConst := cache.byConst
  for cu in arr do
    byConst := byConst.insert cu.name (cu.typeUsed, cu.valUsed?)
    if let some dt := cu.publicThmType? then
      if let some (.thmInfo v) := env.consts[cu.name]? then
        if v.type == .bvar 0 then
          env := { env with consts := env.consts.insert cu.name (.thmInfo {
            name := v.name, levelParams := [], type := dt, value := .bvar 0, all := []
          }) }
  return (env, { det := det', byMod := cache.byMod.insert m arr, byConst })

/-- The constants of a theorem's proof, with those of the auxiliary declarations that Lean
generates under its name (`h.proof_1`, `h.match_1`, …), followed at most `fuel` deep. -/
private unsafe def proofConstants (env : Env) (cache : UsedCache) (fuel : Nat) (h : Name) :
    IO (Array Name × UsedCache) := do
  let mut cache := cache
  if !cache.byConst.contains h then
    if let some hm := env.moduleOf[h]? then
      let (_, cache') ← ensureModUsedLoaded env cache hm
      cache := cache'
  match (cache.byConst[h]?).bind (·.2) with
  | none => return (#[], cache)
  | some cs =>
    let mut acc := cs
    for c in cs do
      if fuel > 0 && c != h && h.isPrefixOf c && isGeneratedInEnv env c then
        let (sub, cache') ← proofConstants env cache (fuel - 1) c
        acc := acc ++ sub
        cache := cache'
    return (acc, cache)

/-- Whether a proposition has a claim atom of one of the `kinds` of `classify`, directly or inside
Prop-valued definitions of the environment unfolded at most `fuel` times, as `INDCPAOf …` unfolds
through `Game.Indistinguishable` to a negligibility claim for every admitted adversary. -/
partial def securityConclusion (env : Env) (kinds : List String) (fuel : Nat) (e : Expr) : Bool :=
  (atoms e).any fun a =>
    (classify env a).any (kinds.contains ·.1) ||
      match fuel, unfoldProp? env a with
      | fuel + 1, some u => securityConclusion env kinds fuel u
      | _, _ => false

/-- The declaration that owns `c`: `c` itself, or, for a declaration that Lean generates under
another's name (`foo.proof_1`, `foo.eq_1`, `foo.match_1`, `foo.match_1.congr_eq_1`), the nearest
prefix of its name that Lean does not generate. -/
partial def ownerOf (env : Env) (c : Name) : Name :=
  if isGeneratedInEnv env c && !c.getPrefix.isAnonymous then ownerOf env c.getPrefix else c

/-- Precomputed reverse-import and reverse-use indices for `importersOf` and `referrersOf`, built
once across the modules reachable from the requested reductions so each constant's
`getUsedConstants` is computed at most once instead of on every fixpoint pass. -/
structure RefIndex where
  directImporters : Std.HashMap Name (Array Name) := {}
  ownedInMod : Std.HashMap Name (Array (Name × Name)) := {}
  usedBy : Std.HashMap Name (Array (Name × Name)) := {}

/-- Append `v` to `m[k]` in place, preserving linear ownership of the bucket array. -/
private def pushBucket {α : Type} (m : Std.HashMap Name (Array α)) (k : Name) (v : α) :
    Std.HashMap Name (Array α) :=
  m.alter k fun
    | some arr => some (arr.push v)
    | none => some #[v]

/-- Append `v` to `m[k]` unless it matches the last element already stored in that bucket. -/
private def pushPairDedup (m : Std.HashMap Name (Array (Name × Name))) (k : Name)
    (v : Name × Name) : Std.HashMap Name (Array (Name × Name)) :=
  m.alter k fun
    | some arr => some (if arr.back? == some v then arr else arr.push v)
    | none => some #[v]

/-- Direct reverse-import map: each module mapped to the scanned modules that directly import it. -/
def directImportersOf (mods : Array ScannedMod) : Std.HashMap Name (Array Name) := Id.run do
  let mut rev : Std.HashMap Name (Array Name) := {}
  for mod in mods do
    for imp in mod.imports do
      rev := pushBucket rev imp mod.name
  return rev

/-- The scanned modules that import `m`, directly or through other modules, and `m` itself: the
only modules whose declarations can mention a declaration of `m`. -/
def importersOf (directImporters : Std.HashMap Name (Array Name)) (m : Name) :
    Std.HashSet Name := Id.run do
  let mut found : Std.HashSet Name := ({} : Std.HashSet Name).insert m
  let mut stack := #[m]
  while let some cur := stack.back? do
    stack := stack.pop
    for n in directImporters.getD cur #[] do
      unless found.contains n do
        found := found.insert n
        stack := stack.push n
  return found

/-- Build reverse-use and generated-owner indices once across `relevantModules`. Only uses of
constants in `roots`, generated constants owned by a root, or private declarations of
`relevantModules` are indexed, because `referrersOf` never follows any other constant. -/
private def buildRefIndex (env : Env) (mods : Array ScannedMod) (cache : UsedCache)
    (directImporters : Std.HashMap Name (Array Name))
    (relevantModules roots : Std.HashSet Name) : RefIndex := Id.run do
  let mut tracked : Std.HashSet Name := roots
  let mut ownedInMod : Std.HashMap Name (Array (Name × Name)) := {}
  for mod in mods do
    let m := mod.name
    unless relevantModules.contains m do continue
    for cu in cache.byMod.getD m #[] do
      let o := ownerOf env cu.name
      if o != cu.name && roots.contains o then
        ownedInMod := pushBucket ownedInMod o (m, cu.name)
        tracked := tracked.insert cu.name
      else if isPrivateName o then
        tracked := tracked.insert cu.name
  let mut usedBy : Std.HashMap Name (Array (Name × Name)) := {}
  for mod in mods do
    let m := mod.name
    unless relevantModules.contains m do continue
    for cu in cache.byMod.getD m #[] do
      let entry := (cu.name, m)
      for u in cu.typeUsed do
        if tracked.contains u then
          usedBy := pushPairDedup usedBy u entry
      if let some vu := cu.valUsed? then
        for u in vu do
          if tracked.contains u then
            usedBy := pushPairDedup usedBy u entry
  return { directImporters, ownedInMod, usedBy }

/-- The *referrers* of `r`, a declaration of the module `rm`: the public declarations other than
`r` whose statement or proof mentions `r`, directly, through the declarations that Lean generates
(`ownerOf`: a mention by `foo.proof_1` is one by `foo`, and a mention of `r.eq_1` or `r.match_1`
is one of `r`), or through private declarations, which are followed to the declarations that
mention them. A mention through another public declaration does not count: that declaration is a
referrer itself. Only `rm` and the modules that import it, directly or through other modules, are
read. -/
def referrersOf (env : Env) (idx : RefIndex) (r : Name) (rm : Name) : NameSet := Id.run do
  let scope := importersOf idx.directImporters rm
  -- The declarations a mention of which is a mention of `r`: `r`, the declarations it owns, and
  -- private declarations that mention one of these.
  let mut stack : Array Name := #[r]
  let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert r
  for (m, cName) in idx.ownedInMod.getD r #[] do
    if m == rm && !seen.contains cName then
      seen := seen.insert cName
      stack := stack.push cName
  let mut found : NameSet := {}
  while let some target := stack.back? do
    stack := stack.pop
    for (cName, m) in idx.usedBy.getD target #[] do
      unless scope.contains m do continue
      if seen.contains cName then continue
      seen := seen.insert cName
      let owner := ownerOf env cName
      if owner == r || isPrivateName owner then
        stack := stack.push cName
      else
        found := found.insert owner
  return found

/-- The constants of the scanned modules that the statement and proof of `h` use, directly or
through other such constants, with `h` itself: `h`'s proof path. -/
private unsafe def proofPath (env : Env) (cache : UsedCache) (scanned : NameSet) (h : Name) :
    IO (NameSet × UsedCache) := do
  let mut cache := cache
  let mut seen : NameSet := ({} : NameSet).insert h
  let mut stack := #[h]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    unless env.consts.contains c do continue
    if !cache.byConst.contains c then
      if let some cm := env.moduleOf[c]? then
        let (_, cache') ← ensureModUsedLoaded env cache cm
        cache := cache'
    let some (tu, vu?) := cache.byConst[c]? | continue
    let used := tu ++ vu?.getD #[]
    for u in used do
      if seen.contains u then continue
      unless (env.moduleOf[u]?).any scanned.contains do continue
      seen := seen.insert u
      stack := stack.push u
  return (seen, cache)

/-- Why a theorem type is not *concrete*, or nothing when it is: a premise whose claim atoms are
headed by a named assumption (`assumptionHeads`, which sees through the Prop-valued definitions of
`securityShaped`), or a premise or conclusion that makes a negligibility claim, directly or inside
Prop-valued definitions unfolded at most five times (`securityConclusion`), as a conclusion
`IsEUFCMA …` does. Every premise counts, instance arguments included, so a class that packages an
assumption is seen. A Prop-valued definition heading the type after its leading premises, such as an
alias `P → Q` for the whole statement, is unfolded (at most five times, and never a claim atom
that `classify` recognizes) and its own premises are collected too. -/
def notConcrete (env : Env) (type : Expr) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut t := type
  let mut fuel := 5
  repeat
    match t with
    | .mdata _ b => t := b
    | .forallE _ ty b _ =>
      for a in assumptionHeads env ty do
        let s := s!"a premise rests on the named assumption `{a}`"
        unless out.contains s do out := out.push s
      if securityConclusion env ["negligible"] 5 ty then
        let s := "a premise makes a negligibility claim"
        unless out.contains s do out := out.push s
      t := b
    | _ =>
      -- A claim atom the checker recognizes, such as `Negligible …`, is not an alias.
      if (classify env t).isSome then break
      match fuel, unfoldProp? env t with
      | k + 1, some u => fuel := k; t := u
      | _, _ => break
  if securityConclusion env ["negligible"] 5 t then
    out := out.push "its conclusion makes a negligibility claim"
  return out

/-- The tags of a pinned consumer of an instance-scoped `via_certified_program` entry. -/
def consumerTags : List String := ["headline", "concrete", "reduction"]

/-- Resolve a declaration name that may be private in `mod`, or else public anywhere in `env`. -/
def resolveInModule (env : Env) (s mod : String) : Option Name :=
  let priv := mkPrivateNameCore mod.toName s.toName
  if env.consts.contains priv then some priv
  else
    let pub := s.toName
    if env.consts.contains pub then some pub else none

/-- Verify a request `#[reduction, its module, program, certificate, equality, the equality's
module, headline]` for a `via_certified_program` baseline entry (see the module docstring),
followed, for an entry scoped to one instance, by `instance` and its pinned consumers as
`tag:name`. `privateNames` holds the names of the private declarations without their prefix, used
only to explain a failure; `scanned` are the scanned modules; `refIndex` holds the precomputed
reverse-import and reverse-use indices; `witnessed` says whether a definition
has an efficiency witness of its own. Being mentioned in a certified definition's body, which
certifies a reduction as a `wrapper` (`certificate?`), does not count here: a generic wrapper of `R`
run inside one certified program at one instance would otherwise need no entry, and a headline
through it at another instance would go unseen. Returns `{"v": reduction, "p":
[problems], "at": "statement" | "proof" | "", "vm": [modules of the declarations found], "em":
module of the equality or "", "missing": [names not found], "refs": [referrers of the reduction
outside its module], "defs": [{"n": definition among the referrers without a witness of its own,
"m": its module}], "cdefs": [definitions among the referrers with one]}`, the last three for an
instance-scoped request, where `at` says whether the headline's statement or only its proof mentions
the program or the certificate. -/
private unsafe def checkVia (env : Env) (cache : UsedCache) (privateNames : Std.HashSet Name)
    (scanned : NameSet) (refIndex : RefIndex) (witnessed : Name → Bool) (fields : Array String) :
    IO (Json × UsedCache) := do
  let mut cache := cache
  let result (problems : Array String) (at_ em : String) (modules absent : Array String)
      (refs : Array String := #[]) (defs : Array Json := #[]) (cdefs : Array String := #[]) :
      Json :=
    Json.mkObj [("v", toJson (fields[0]?.getD "")), ("p", toJson problems), ("at", toJson at_),
      ("vm", toJson modules), ("em", toJson em), ("missing", toJson absent),
      ("refs", toJson refs), ("defs", Json.arr defs), ("cdefs", toJson cdefs)]
  let malformed := result #[s!"malformed request with {fields.size} fields"] "" "" #[] #[]
  let #[sr, rmod, sx, sy, se, emod, sh] := fields.extract 0 7 | return (malformed, cache)
  -- The pinned consumers of an entry scoped to one instance, as `(tag, name)`.
  let extra := (fields.extract 7).toList
  unless extra.isEmpty || extra.head? == some "instance" do return (malformed, cache)
  let pinned? : Option (Array (String × String)) := match extra with
    | "instance" :: cs => some <| cs.toArray.map fun c =>
        match c.splitOn ":" with
        | tag :: rest => (tag, ":".intercalate rest)
        | [] => ("", c)
    | _ => none
  -- A public declaration by its name. The reduction and the equality may also be private
  -- declarations of their recorded modules: a private declaration of that module comes first,
  -- so a public declaration of the same name in another module is not taken for it.
  let public? (s : String) : Option Name :=
    let n := s.toName
    if env.consts.contains n then some n else none
  let inModule? (s m : String) : Option Name := resolveInModule env s m
  let requests : Array (String × String × Option Name) := #[
    ("reduction", sr, inModule? sr rmod), ("program", sx, public? sx),
    ("certificate", sy, public? sy), ("equality", se, inModule? se emod),
    ("headline", sh, public? sh)]
  let mut problems : Array String := #[]
  let mut absent : Array String := #[]
  let mut modules : Array String := #[]
  let mut found : Array Name := #[]
  for (role, s, resolved) in requests do
    match resolved with
    | some n =>
      found := found.push n
      if let some m := env.moduleOf[n]? then
        unless modules.contains m.toString do modules := modules.push m.toString
    | none =>
      absent := absent.push s
      problems := problems.push <|
        if role == "equality" || role == "reduction" then
          s!"{role} `{s}` does not exist, publicly or as a private declaration of \
            {if role == "equality" then emod else rmod}"
        else if privateNames.contains s.toName then
          s!"{role} `{s}` is private; the program, its certificate and the headline must be \
            public"
        else s!"{role} `{s}` does not exist"
  let #[r, x, y, e, h] := found | return (result problems "" "" modules absent, cache)
  let some xi := env.consts[x]? | return (result problems "" "" modules absent, cache)
  let some yi := env.consts[y]? | return (result problems "" "" modules absent, cache)
  let some ei := env.consts[e]? | return (result problems "" "" modules absent, cache)
  let some hi := env.consts[h]? | return (result problems "" "" modules absent, cache)
  let em := ((env.moduleOf[e]?).map (·.toString)).getD ""
  -- The program: a definition that yields a program.
  match xi with
  | .defnInfo _ | .opaqueInfo _ =>
    unless programResult env xi.type do
      problems := problems.push s!"program `{sx}` does not yield a program"
  | _ => problems := problems.push s!"program `{sx}` is not a definition"
  -- The certificate: a theorem concluding an efficiency certificate that mentions the program.
  match yi with
  | .thmInfo _ =>
    let certifies := (atoms yi.type).any fun a =>
      match a.getAppFn with
      | .const f _ => witnessName (last f) && a.getUsedConstants.contains x
      | _ => false
    unless certifies do
      problems := problems.push s!"certificate `{sy}` does not conclude an efficiency \
        certificate (`IsPPT…`, `IsOraclePPT…`, `ComputableIn…`, …) that mentions `{sx}`"
  | _ => problems := problems.push s!"certificate `{sy}` is not a theorem"
  -- The equality: a theorem concluding an equation between a term that mentions the program
  -- and one that mentions the reduction.
  match ei with
  | .thmInfo _ =>
    let concl := (stripForall ei.type).consumeMData
    if concl.isAppOfArity ``Eq 3 then
      let has (side : Expr) (c : Name) : Bool := side.getUsedConstants.contains c
      let (lhs, rhs) := (concl.appFn!.appArg!, concl.appArg!)
      if concl.appFn!.appFn!.appArg!.consumeMData.isSort then
        problems := problems.push s!"equality `{se}` equates propositions"
      else unless has lhs x && has rhs r || has lhs r && has rhs x do
        problems := problems.push s!"equality `{se}` does not equate a term that mentions \
          `{sx}` with one that mentions `{sr}`"
    else
      let head := match concl.getAppFn with
        | .const f _ => s!"`{f}`"
        | _ => "no constant"
      problems := problems.push s!"equality `{se}` is not an equation (its conclusion is headed \
        by {head}); a step linked by a bound or a simulation stays a `gap`"
  | _ => problems := problems.push s!"equality `{se}` is not a theorem"
  -- The headline: a theorem other than the certificate and the equality, whose conclusion makes
  -- a negligibility or advantage claim, and whose statement, or else whose proof, mentions the
  -- program or the certificate.
  let mentions (cs : Array Name) : Bool := cs.any fun c => c == x || c == y
  let at_ ← if mentions hi.type.getUsedConstants then
      pure "statement"
    else do
      let (pcs, cache') ← proofConstants env cache 3 h
      cache := cache'
      pure (if mentions pcs then "proof" else "")
  if h == y || h == e then
    problems := problems.push s!"headline `{sh}` is the {if h == y then "certificate" else
      "equality"}; name the theorem that applies the hardness assumption to `{sx}`"
  else
    match hi with
    | .thmInfo _ =>
      unless securityConclusion env ["negligible", "advantage"] 5 hi.type do
        problems := problems.push s!"headline `{sh}` does not conclude a negligibility or \
          advantage claim, directly or through the notions it states"
      if at_.isEmpty then
        problems := problems.push s!"headline `{sh}` mentions neither `{sx}` nor `{sy}` in its \
          statement or proof"
    | _ => problems := problems.push s!"headline `{sh}` is not a theorem"
  let some pinned := pinned? | return (result problems at_ em modules absent, cache)
  -- An entry scoped to one instance (see the module docstring): the pinned consumers must be
  -- exactly the referrers of the reduction outside its module, each with a tag that holds; every
  -- referring theorem other than the headline must be concrete; and the Python checker requires
  -- every uncertified referring definition to have a baseline entry.
  let rm := (env.moduleOf[r]?).getD rmod.toName
  let refs := (referrersOf env refIndex r rm).toArray.qsort Name.lt
  let outside := refs.filter fun c => (env.moduleOf[c]?).all (· != rm)
  let (path, cache') ← proofPath env cache scanned h
  cache := cache'
  let addModule (modules : Array String) (n : Name) : Array String :=
    match env.moduleOf[n]? with
    | some m => if modules.contains m.toString then modules else modules.push m.toString
    | none => modules
  let pinnedNames := pinned.map (·.2.toName)
  let mut defs : Array Json := #[]
  let mut cdefs : Array String := #[]
  for c in refs do
    modules := addModule modules c
    let isOutside := outside.contains c
    if isOutside && !pinnedNames.contains c then
      problems := problems.push s!"`{c}` refers to `{sr}` outside its module but is not a pinned \
        consumer; pin it with its tag (`headline`, `concrete` or `reduction`), or make the \
        entry a `gap`"
    match env.consts[c]? with
    | some (.thmInfo v) =>
      let reasons := if c == h then #[] else notConcrete env v.type
      unless reasons.isEmpty do
        problems := problems.push s!"`{c}` refers to `{sr}`{if isOutside then "" else
          " in its module"} and is not concrete ({"; ".intercalate reasons.toList}): a second \
          headline, which the equality was not checked against; make the entry a `gap`"
    | some (.defnInfo _) | some (.opaqueInfo _) =>
      if witnessed c then cdefs := cdefs.push c.toString
      else defs := defs.push <| Json.mkObj [("n", toJson c.toString),
        ("m", toJson ((env.moduleOf[c]?).getD .anonymous).toString)]
    | _ =>
      problems := problems.push s!"`{c}` refers to `{sr}` and is neither a theorem nor a \
        definition"
  for (tag, s) in pinned do
    let n := s.toName
    let some info := env.consts[n]? |
      absent := absent.push s
      problems := problems.push s!"consumer `{s}` does not exist"
      continue
    modules := addModule modules n
    if !consumerTags.contains tag then
      problems := problems.push s!"consumer `{s}` has the tag `{tag}`, not one of `headline`, \
        `concrete` or `reduction`"
    else if !outside.contains n then
      problems := problems.push s!"consumer `{s}` does not refer to `{sr}` outside `{sr}`'s \
        module; unpin it"
    else if tag == "reduction" then
      unless info matches .defnInfo _ | .opaqueInfo _ do
        problems := problems.push s!"consumer `{s}` is tagged `reduction` but is not a definition"
    else if !(info matches .thmInfo _) then
      problems := problems.push s!"consumer `{s}` is tagged `{tag}` but is not a theorem; a \
        definition that uses `{sr}` is tagged `reduction`"
    else if tag == "headline" && !path.contains n then
      problems := problems.push s!"consumer `{s}` is tagged `headline` but is not on the proof \
        path of `{sh}`"
    else if tag == "concrete" && n == h then
      problems := problems.push s!"consumer `{s}` is the headline but is tagged `concrete`; tag \
        it `headline`"
  return (result problems at_ em modules absent (outside.map (·.toString)) defs cdefs, cache)

/-- Select the `via` requests that a scoped check over `sc` must verify so changed-module
enforcement matches the whole-library scan: any malformed request, any request with a missing
declaration or pinned consumer (enforced in every module), any request whose declared/resolved
modules or consumer modules intersect `sc`, and any instance-scoped request whose reverse-import
closure intersects `sc`. Returns `(active, skipped, activeRMods)` where `activeRMods` holds the
reduction modules (`rmod` and resolved `moduleOf r`) of active requests. -/
private def selectActiveViaRequests (env : Env)
    (directImporters : Std.HashMap Name (Array Name)) (requests : Array (Array String))
    (sc : ScopeFilter) : Array (Array String) × Array (Array String) × Std.HashSet Name := Id.run do
  let public? (s : String) : Option Name :=
    let n := s.toName
    if env.consts.contains n then some n else none
  let mut active : Array (Array String) := #[]
  let mut skipped : Array (Array String) := #[]
  let mut activeRMods : Std.HashSet Name := {}
  for fields in requests do
    if fields.size < 7 || (fields.size ≥ 8 && fields[7]? != some "instance") then
      active := active.push fields
      continue
    let sr := fields[0]!
    let rmod := fields[1]!
    let sx := fields[2]!
    let sy := fields[3]!
    let se := fields[4]!
    let emod := fields[5]!
    let sh := fields[6]!
    let r? := resolveInModule env sr rmod
    let x? := public? sx
    let y? := public? sy
    let e? := resolveInModule env se emod
    let h? := public? sh
    let mut keep := r?.isNone || x?.isNone || y?.isNone || e?.isNone || h?.isNone
    if !keep then
      let mut touchedMods : Array Name := #[rmod.toName, emod.toName]
      for opt in #[r?, x?, y?, e?, h?] do
        if let some n := opt then
          if let some m := env.moduleOf[n]? then
            touchedMods := touchedMods.push m
      keep := touchedMods.any sc.modules.contains
    if !keep && fields.size ≥ 8 && fields[7]? == some "instance" then
      for c in fields.extract 8 do
        let s := match c.splitOn ":" with
          | _ :: rest => ":".intercalate rest
          | [] => c
        let n := s.toName
        if !env.consts.contains n then
          keep := true
          break
        if let some cm := env.moduleOf[n]? then
          if sc.modules.contains cm then
            keep := true
            break
      if !keep then
        let rm := (r?.bind (env.moduleOf[·]?)).getD rmod.toName
        let imps := importersOf directImporters rm
        keep := sc.moduleNames.any imps.contains
    if keep then
      active := active.push fields
      activeRMods := activeRMods.insert rmod.toName
      if let some r := r? then
        if let some rm := env.moduleOf[r]? then
          activeRMods := activeRMods.insert rm
    else
      skipped := skipped.push fields
  return (active, skipped, activeRMods)

/-- Scan all `inScopeTheorems` of `mod`, recording efficiency witnesses and advantage-bound
reductions into `(scanned, stated, witnesses)`. When `statedFilter?` is `some allowed`, only
reductions in `allowed` are recorded in `stated` while all efficiency witnesses are still
recorded. -/
private def scanModReductions (env : Env) (scannedModules : NameSet) (mod : ScannedMod)
    (scanned : Nat) (stated witnesses : Std.HashMap Name (Array Name))
    (statedFilter? : Option (Std.HashSet Name) := none) :
    Nat × Std.HashMap Name (Array Name) × Std.HashMap Name (Array Name) := Id.run do
  let mut scanned := scanned
  let mut stated := stated
  let mut witnesses := witnesses
  for v in mod.inScopeTheorems do
    if isGeneratedInEnv env v.name || env.skip.contains v.name then continue
    scanned := scanned + 1
    let mut t := v.type
    let mut index := 0
    let mut vars : Array FVarId := #[]
    let mut programs : Array Bool := #[]
    repeat
      match t with
      | .mdata _ b => t := b
      | .forallE _ ty b _ =>
        index := index + 1
        programs := programs.push (programVariable env ty)
        let x : FVarId := ⟨.num `_binder index⟩
        vars := vars.push x
        t := b.instantiate1 (.fvar x)
      | _ => break
    for a in atoms t do
      if let .const f _ := a.getAppFn then
        if witnessName (last f) then
          for u in a.getUsedConstants do
            witnesses := pushOnce witnesses u v.name
      if isPrivateName v.name then continue
      let some (lower, upper) := boundSides? env a | continue
      let below := constructedOf env #[lower]
      for (r, positions) in ((constructedArgs env vars upper).run {}).2.toArray do
        if below.contains r then continue
        if let some allowed := statedFilter? then
          unless allowed.contains r do continue
        unless (env.moduleOf[r]?).any scannedModules.contains do continue
        unless (env.consts[r]?).any (programResult env ·.type) do continue
        if positions.any fun i => programs[i]! && lower.containsFVar vars[i]! then
          stated := pushOnce stated r v.name
  return (scanned, stated, witnesses)

/-- Write the `--reductions` scan rows, `via` verdicts, and summary line to `out`. When `scope?` is
`some sc`, only modules reachable for reductions touching `sc` (and `via` requests affecting `sc`
or missing a declaration) are scanned, preserving exact changed-module verdicts while avoiding
whole-library scans and `.olean.private` re-reads on untouched modules. Out-of-scope `via`
requests whose declarations are all present emit a lightweight `"skipped": true` marker row so
downstream scoped comparison distinguishes intentionally out-of-scope entries from missing
verdicts. -/
unsafe def writeReductions (out : IO.FS.Stream) (env : Env) (mods : Array ScannedMod)
    (missing : Array String) (requests : Array (Array String)) (detInit : Detacher := {})
    (scope? : Option ScopeFilter := none) : IO Unit := do
  let mut env := env
  let scannedModules : NameSet := mods.foldl (fun s mod => s.insert mod.name) {}
  let parts (c : Name) : Array Name :=
    match env.consts[c]? with
    | some (.defnInfo v) => (constructedOf env #[v.value]).toArray.filter fun p =>
        p != c && (env.moduleOf[p]?).any scannedModules.contains &&
          (env.consts[p]?).any (programResult env ·.type)
    | _ => #[]
  let mut scanned := 0
  let mut scannedModCount := 0
  -- A reduction's stating theorems, and a constant's efficiency theorems.
  let mut stated : Std.HashMap Name (Array Name) := {}
  let mut witnesses : Std.HashMap Name (Array Name) := {}
  let mut activeRequests := requests
  let mut skippedRequests : Array (Array String) := #[]
  let mut directImporters? : Option (Std.HashMap Name (Array Name)) := none
  let mut emitSet? : Option (Std.HashSet Name) := none
  match scope? with
  | none =>
    scannedModCount := mods.size
    for mod in mods do
      let (s', st', w') := scanModReductions env scannedModules mod scanned stated witnesses
      scanned := s'
      stated := st'
      witnesses := w'
  | some sc =>
    let directImporters := directImportersOf mods
    directImporters? := some directImporters
    let (filteredReqs, inactiveReqs, activeViaRMods) :=
      selectActiveViaRequests env directImporters requests sc
    activeRequests := filteredReqs
    skippedRequests := inactiveReqs
    let mut seedDefs : Std.HashSet Name := {}
    for m in activeViaRMods do
      seedDefs := seedDefs.insert m
    for mod in mods do
      if sc.modules.contains mod.name then
        if mod.scopeConsts.any fun c =>
            inScope mod.name c && (env.consts[c]?).any (programResult env ·.type) then
          seedDefs := seedDefs.insert mod.name
    let mut pass1Mods : Std.HashSet Name := {}
    for m in sc.moduleNames do
      pass1Mods := pass1Mods.insert m
    for m in seedDefs do
      for imp in importersOf directImporters m do
        pass1Mods := pass1Mods.insert imp
    for mod in mods do
      if pass1Mods.contains mod.name then
        scannedModCount := scannedModCount + 1
        let (s', st', w') := scanModReductions env scannedModules mod scanned stated witnesses
        scanned := s'
        stated := st'
        witnesses := w'
    -- Promote any inactive `via` request whose reduction was stated by a Pass-1 module so its
    -- full verdict is computed alongside its defining module's importers in Pass 2.
    let mut stillSkipped : Array (Array String) := #[]
    for fields in skippedRequests do
      let hit :=
        if fields.size ≥ 2 then
          (resolveInModule env fields[0]! fields[1]!).any stated.contains
        else
          false
      if hit then
        activeRequests := activeRequests.push fields
      else
        stillSkipped := stillSkipped.push fields
    skippedRequests := stillSkipped
    -- Snapshot the reductions whose rows should be emitted in scoped mode (Pass-1 reductions and
    -- resolved active `via` reductions) before Pass 2 adds out-of-scope `parts` into `stated`
    -- for internal `wrappers` / `certificate?` lookup.
    let mut emitSet : Std.HashSet Name := {}
    let mut seenDepth : Std.HashMap Name Nat := {}
    let mut seenDecl : Std.HashSet Name := {}
    let mut targetMods : Std.HashSet Name := {}
    let mut frontier : Array Name := #[]
    for (r, _) in stated.toArray do
      emitSet := emitSet.insert r
      unless seenDepth.contains r do
        seenDepth := seenDepth.insert r 4
        seenDecl := seenDecl.insert r
        if let some cm := env.moduleOf[r]? then
          targetMods := targetMods.insert cm
        frontier := frontier.push r
    for fields in activeRequests do
      if fields.size ≥ 2 then
        if let some r := resolveInModule env fields[0]! fields[1]! then
          emitSet := emitSet.insert r
          unless seenDepth.contains r do
            seenDepth := seenDepth.insert r 4
            seenDecl := seenDecl.insert r
            if let some cm := env.moduleOf[r]? then
              targetMods := targetMods.insert cm
            frontier := frontier.push r
    emitSet? := some emitSet
    -- Pass 2: 4-round BFS from `emitSet` following only reducible `parts` edges (matching
    -- `certificate? ... 4`), recording max remaining depth in `seenDepth` so shorter reducible
    -- paths always expand shared parts, and scanning remaining importers of every reached
    -- defining module so witnesses, wrappers, and `stated_in` match the whole-library scan.
    for rem in [3, 2, 1, 0] do
      if frontier.isEmpty then break
      let mut nextFrontier : Array Name := #[]
      for c in frontier do
        if env.reducible.contains c then
          for p in parts c do
            if (seenDepth[p]?).all (· < rem) then
              seenDepth := seenDepth.insert p rem
              seenDecl := seenDecl.insert p
              if let some pm := env.moduleOf[p]? then
                targetMods := targetMods.insert pm
              nextFrontier := nextFrontier.push p
      frontier := nextFrontier
    let mut pass2Mods : Std.HashSet Name := {}
    for m in targetMods do
      for imp in importersOf directImporters m do
        unless pass1Mods.contains imp do
          pass2Mods := pass2Mods.insert imp
    unless pass2Mods.isEmpty do
      for mod in mods do
        if pass2Mods.contains mod.name then
          scannedModCount := scannedModCount + 1
          let (s', st', w') := scanModReductions env scannedModules mod scanned stated witnesses
            (statedFilter? := some seenDecl)
          scanned := s'
          stated := st'
          witnesses := w'
  -- Certified definitions, by the reductions that their bodies mention.
  let mut wrappers : Std.HashMap Name (Array Name) := {}
  for (u, _) in witnesses.toArray do
    let some (.defnInfo v) := env.consts[u]? | continue
    unless (env.moduleOf[u]?).any (inScope · u) do continue
    for b in v.value.getUsedConstants do
      if b != u && stated.contains b then wrappers := pushOnce wrappers b u
  let names (ns : Array Name) : Json :=
    toJson ((ns.map (privateToUserName · |>.toString)).qsort (· < ·))
  for (r, theorems) in stated.toArray.qsort (fun a b => a.1.lt b.1) do
    if let some allowed := emitSet? then
      unless allowed.contains r do continue
    let (kind, by_) := (certificate? env witnesses wrappers parts 4 r).getD ("", #[])
    let modules := theorems.filterMap fun t => (env.moduleOf.get? t).map (·.toString)
    out.putStrLn <| Json.compress <| Json.mkObj [
      ("n", toJson (privateToUserName r).toString),
      ("m", toJson ((env.moduleOf.get? r).getD .anonymous).toString),
      ("l", toJson ((env.lines.get? r).getD 0)), ("t", names theorems),
      ("tm", toJson (modules.toList.eraseDups.toArray.qsort (· < ·))),
      ("k", toJson kind), ("w", names by_)]
  -- A definition among the referrers of an instance-scoped request counts as certified only by a
  -- witness of its own (see `checkVia`).
  let witnessed (c : Name) : Bool := witnesses.contains c
  -- The names of private declarations without their prefix, to explain a failure.
  let mut privateNames : Std.HashSet Name := {}
  unless activeRequests.isEmpty do
    for (c, _) in env.consts do
      if isPrivateName c then privateNames := privateNames.insert (privateToUserName c)
  let mut cache : UsedCache := { det := detInit }
  -- Build reverse-import and reverse-use indices once across modules reachable from any
  -- instance-scoped request.
  let mut refIndex : RefIndex := {}
  unless activeRequests.isEmpty do
    let mut instTargets : Array (Name × Name) := #[]
    for fields in activeRequests do
      if fields.size ≥ 8 && fields[7]? == some "instance" then
        if let some r := resolveInModule env fields[0]! fields[1]! then
          let rm := (env.moduleOf[r]?).getD fields[1]!.toName
          instTargets := instTargets.push (r, rm)
    unless instTargets.isEmpty do
      let directImporters := directImporters?.getD (directImportersOf mods)
      let mut relevantModules : Std.HashSet Name := {}
      let mut roots : Std.HashSet Name := {}
      for (r, rm) in instTargets do
        roots := roots.insert r
        for m in importersOf directImporters rm do
          relevantModules := relevantModules.insert m
      for mod in mods do
        if relevantModules.contains mod.name then
          let (env', cache') ← ensureModUsedLoaded env cache mod.name (needThmTypes := true)
          env := env'
          cache := cache'
      refIndex := buildRefIndex env mods cache directImporters relevantModules roots
  for fields in activeRequests do
    let (verdict, cache') ← checkVia env cache privateNames scannedModules refIndex witnessed fields
    cache := cache'
    out.putStrLn (Json.compress verdict)
  for fields in skippedRequests do
    out.putStrLn <| Json.compress <| Json.mkObj [
      ("v", toJson (fields[0]?.getD "")), ("p", Json.arr #[]), ("at", toJson ""),
      ("vm", Json.arr #[]), ("em", toJson ""), ("missing", Json.arr #[]),
      ("refs", Json.arr #[]), ("defs", Json.arr #[]), ("cdefs", Json.arr #[]),
      ("skipped", toJson true)]
  let summaryFields : List (String × Json) :=
    [("theorems", toJson scanned), ("modules", toJson scannedModCount),
     ("missing", toJson missing)] ++
      match scope? with
      | some sc => [("scoped", toJson true), ("scope_modules", toJson sc.rawNames)]
      | none => []
  out.putStrLn <| Json.compress <| Json.mkObj summaryFields

/-- The `--reductions` mode (see the module docstring): every reduction that a public theorem
states an advantage bound with, and how it is certified. -/
unsafe def runReductions (libDir : System.FilePath) : IO Unit := do
  let stdout ← IO.getStdout
  let (env, mods, det, _, missing, requests, scope?) ← load libDir (needDocs := false)
  writeReductions stdout env mods missing requests det scope?
  stdout.flush

/-! ### Post-load elaborated semantic checks (Rules 2, 3, 6, 7) and `--semantic` writer -/

/-- Whether unfolded type `ty` is an infinite variable-length carrier safe for a constant `Digest`
family (e.g. `List Bool`, `Array _`, `ByteArray`, `String`, `Nat`, `Int`). -/
private partial def isInfiniteVarLenType (env : Env) (fuel : Nat) (ty : Expr) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    let u := (unfoldSynonyms env 8 ty).consumeMData
    let f := u.getAppFn.consumeMData
    let args := u.getAppArgs
    match f with
    | .const c _ =>
      if c == ``List || c == ``Array || c == ``ByteArray || c == ``String ||
          c == ``Nat || c == ``Int || c == ``Sigma || c == ``PSigma then
        true
      else if c == ``Option && args.size >= 1 then
        isInfiniteVarLenType env fuel args[0]!
      else if (c == ``Prod || c == ``PProd) && args.size >= 2 then
        isInfiniteVarLenType env fuel args[0]! || isInfiniteVarLenType env fuel args[1]!
      else false
    | _ => false

private def isFrozenCrhfParam (env : Env) (ty : Expr) : Option String :=
  match (unfoldSynonyms env 8 ty).consumeMData.getAppFn.consumeMData with
  | .const c _ =>
    if c == ``Unit || c == ``PUnit || c == ``Empty || c == ``PEmpty then some (last c)
    else none
  | _ => none

private def constantDigestTarget? (e : Expr) : Option Expr :=
  match e.consumeMData with
  | .lam _ _ body _ => if !body.hasLooseBVar 0 then some body else none
  | e@(.app ..) =>
    if e.getAppFn.consumeMData.isConstOf ``Function.const && e.getAppNumArgs >= 3 then
      some e.getAppArgs[2]!
    else none
  | _ => none

private def prettyTypeHead (env : Env) (ty : Expr) : String :=
  match typeHead env ty with
  | some c => last c
  | none =>
    match (unfoldSynonyms env 8 ty).consumeMData.getAppFn.consumeMData with
    | .bvar _ | .fvar _ => "type parameter"
    | _ => "fixed type"

/-- Rule 2 (`fixed-digest-asymptotic-crhf`): check a Crypto theorem statement or `Prop`-valued
definition body for `CollisionResistantForOn` / `CollisionResistantFor` / `*CollisionResistant*` /
`*KeyCommitting*` instantiated with a frozen `Param` or a constant non-variable-length `Digest`. -/
private unsafe def findFixedDigestCrhf (env : Env) (e : Expr) : Option String := Id.run do
  let mut visited : Std.HashSet USize := {}
  let mut stack : Array Expr := #[e]
  while let some cur := stack.back? do
    stack := stack.pop
    let addr := ptrAddrUnsafe cur
    if visited.contains addr then continue
    visited := visited.insert addr
    match cur with
    | .app .. =>
      let f := cur.getAppFn.consumeMData
      let args := cur.getAppArgs
      -- Skip negated refutation theorems `¬ CollisionResistantForOn ...`.
      if f.isConstOf ``Not && args.size == 1 then
        continue
      if let .const c _ := f then
        let sc := last c
        if (sc == "CollisionResistantForOn" || sc == "CollisionResistantFor") &&
            args.size >= 2 then
          if let some pName := isFrozenCrhfParam env args[0]! then
            return some s!"`{sc}` with frozen Param `{pName}`"
          if let some dTy := constantDigestTarget? args[1]! then
            if !isInfiniteVarLenType env 3 dTy then
              return some s!"`{sc}` with constant Digest `fun _ => {prettyTypeHead env dTy}`"
        else if sc.contains "CollisionResistant" || sc.contains "KeyCommitting" then
          if let some info := env.consts[c]? then
            let mut ty := info.type
            for a in args do
              match ty.consumeMData with
              | .forallE bn bty b _ =>
                let bnl := (last bn).toLower
                if bnl == "param" && bty.consumeMData.isSort then
                  if let some pName := isFrozenCrhfParam env a then
                    return some s!"`{sc}` with frozen Param `{pName}`"
                else if bnl == "digest" && (stripForall bty).consumeMData.isSort then
                  if let some dTy := constantDigestTarget? a then
                    if !isInfiniteVarLenType env 3 dTy then
                      return some s!"`{sc}` with constant Digest `fun _ => {prettyTypeHead env dTy}`"
                ty := b
              | _ => break
      stack := stack.push f
      for a in args do
        stack := stack.push a
    | .lam _ t b _ | .forallE _ t b _ =>
      stack := stack.push t
      stack := stack.push b
    | .letE _ t v b _ =>
      stack := stack.push t
      stack := stack.push v
      stack := stack.push b
    | .mdata _ b | .proj _ _ b =>
      stack := stack.push b
    | _ => pure ()
  return none

/-- Rule 3 (`post-adversary-exists`): skip known unpack/advice/PPT helper theorems. -/
private def isPostAdversaryExcludedName (n : Name) : Bool :=
  let s := (last (privateToUserName n)).toLower
  let full := (privateToUserName n).toString.toLower
  s.contains "advice" || s.contains "unpack" || s.contains "exists_halting" ||
    s.contains "exists_polyclock" || s.contains "exists_tidy" || s.contains "exists_machine" ||
    s.contains "exists_control" || s.contains "exists_query" || s.contains "exists_budget" ||
    s.contains "query_bounds" || s.endsWith "_support" || s.contains "mem_support" ||
    s.endsWith "_iff" || s.startsWith "isppt" || s.startsWith "isoracleppt" ||
    s.startsWith "isquerybounded" || s.startsWith "ispolytime" ||
    s.startsWith "computablein" || full.contains ".advice." || full.contains ".unpack." ||
    full.contains ".isppt." || full.contains ".isoracleppt."

private def isAdversaryTypeName (n : Name) : Bool :=
  let s := (last n).toLower
  if s.contains "forgery" || s.contains "family" || s.contains "scheme" ||
      s.contains "protocol" || s.contains "params" || s.contains "game" ||
      s.contains "spec" || s.contains "outcome" || s.contains "transcript" ||
      s.contains "challenge" || s.contains "output" || s.contains "input" ||
      s.contains "query" || s.contains "view" || s.contains "state" ||
      s.contains "trace" || s.contains "log" || s.contains "result" ||
      s.contains "signature" || s.contains "proof" || s == "quantumsigningforger" then
    false
  else
    s.contains "adversary" || s.contains "distinguisher" || s.contains "forger" ||
      s.contains "attacker" || s.contains "collisionfinder" || s.contains "inverter" ||
      (!s.contains "commit" && (s == "mitm" || s.startsWith "mitm" || s.endsWith "mitm" ||
        s.contains "mitmadv")) ||
      s.contains "cheatingprover" || s.contains "maliciousprover" ||
      s.contains "dishonestprover" || s.contains "adversarial" || s.contains "breaker" ||
      s.contains "cheater"

private def isAdversaryBinderName (n : Name) : Bool :=
  if n.hasMacroScopes || n.isAnonymous then false
  else
    let s := last n
    let sl := s.toLower
    if sl == "advice" || sl.startsWith "advice" then false
    else
      s == "A" || s == "A₁" || s == "A₂" || s == "A'" || s == "D" || s == "D₁" || s == "D₂" ||
        s == "𝒜" || s == "𝒟" || s == "ℱ" ||
        sl == "adv" || sl == "adversary" || sl == "dist" || sl == "distinguisher" ||
        sl == "forger" || sl == "attacker" || sl == "finder" || sl == "inverter" ||
        sl == "mitm" || sl.startsWith "adv_" || sl.startsWith "adversary" ||
        sl.startsWith "distinguisher" || sl.startsWith "forger" || sl.startsWith "attacker"

private def isPropValuedHead (env : Env) (e : Expr) : Bool :=
  match e.consumeMData.getAppFn.consumeMData with
  | .const c _ =>
    match env.consts[c]? with
    | some info => (stripForall info.type).consumeMData == .sort .zero
    | none => false
  | _ => false

private def isAdversaryBinder (env : Env) (n : Name) (ty : Expr) : Bool :=
  let uTy := (unfoldSynonyms env 8 ty).consumeMData
  if (stripForall uTy).consumeMData == .sort .zero ||
      isPropValuedHead env ty || isPropValuedHead env uTy then
    false
  else
    let typeHit :=
      (match ty.consumeMData.getAppFn.consumeMData with
       | .const c _ => isAdversaryTypeName c
       | _ => false) ||
      (match uTy.getAppFn.consumeMData with
       | .const c _ => isAdversaryTypeName c
       | _ => false)
    typeHit || (programVariable env ty && isAdversaryBinderName n)

/-- Collect top-level `Exists` binder labels reachable strictly through positive `And` (never
inside antecedents, `Not`, `Iff`, or inner `∀` premises). -/
private partial def topLevelExistsBinders (env : Env) (e : Expr) : Array String :=
  match e.consumeMData with
  | e =>
    if e.isAppOfArity ``And 2 then
      topLevelExistsBinders env e.appFn!.appArg! ++ topLevelExistsBinders env e.appArg!
    else if e.isAppOfArity ``Exists 2 then
      match e.appArg!.consumeMData with
      | .lam bn bty body _ =>
        let skipProp := (stripForall (unfoldSynonyms env 8 bty)).consumeMData == .sort .zero
        let cur := if skipProp then #[] else #[if bn.hasMacroScopes || bn.isAnonymous then "_" else last bn]
        cur ++ topLevelExistsBinders env body
      | _ => #[]
    else #[]

/-- Rule 3 (`post-adversary-exists`): detect public Crypto theorems quantifying an adversary in
leading `∀` binders followed by a top-level `∃` in the positive conclusion (excluding duplicates
already caught by `existentialFindings`). -/
private def checkPostAdversaryExists (env : Env) (v : TheoremVal) : Option String := Id.run do
  if isPostAdversaryExcludedName v.name then return none
  let mut t := v.type
  let mut index := 0
  let mut advLabel? : Option String := none
  repeat
    match t with
    | .mdata _ b => t := b
    | .forallE n ty b bi =>
      index := index + 1
      if !bi.isInstImplicit && advLabel?.isNone then
        if isAdversaryBinder env n ty then
          advLabel? := some (binderLabel n index)
      let x : FVarId := ⟨.num `_sem_binder index⟩
      t := b.instantiate1 (.fvar x)
    | _ => break
  let some adv := advLabel? | return none
  -- Avoid redundant duplicates with default SecurityPremises `exists advantage`.
  unless (existentialFindings env #[] 0 t).isEmpty do return none
  let exBinders := topLevelExistsBinders env t
  if exBinders.isEmpty then return none
  let shown := (exBinders.toList.take 4)
  return some s!"adversary `{adv}` precedes conclusion `∃ {", ".intercalate shown}`"

/-- Rule 7 (`ideal-headline-standin`): skip algebraic/hybrid/bridge helper names ending in `_ideal`. -/
private def isIdealHelperName (s : String) : Bool :=
  s.startsWith "closeTo_" || s.startsWith "eval_" || s.startsWith "runWith_" ||
    s.startsWith "map_" || s.startsWith "advantage_" || s.startsWith "succProbability_" ||
    s.startsWith "prob_" || s.startsWith "game_" || s.startsWith "experiment_" ||
    s.startsWith "tvDist_" || s.startsWith "dist_" ||
    s.endsWith "_of_ideal" || s.endsWith "_eq_ideal" || s.endsWith "_closeTo_ideal" ||
    s.endsWith "_le_ideal" || s.endsWith "_to_ideal" || s.endsWith "_and_ideal"

/-- Resolve Rule 6 (`unread-structure-field`) across all loaded modules using all three kernel
read forms: `.const projName`, `.proj structName idx`, and `S.casesOn`/`S.recOn`/`S.rec` minor
premise `hasLooseBVar`. -/
private def resolveUnreadFields (sem : SemanticState) : Array SemanticHit := Id.run do
  let mut out : Array SemanticHit := #[]
  for f in sem.structFields do
    let ph1 := hash f.projName
    let ph2 := nameHashAlt f.projName
    if sem.readProjH1.contains ph1 && sem.readProjH2.contains ph2 then
      continue
    let sh1 := hash f.structName
    let sh2 := nameHashAlt f.structName
    if sem.readProjIdx.contains (sh1, sh2, f.fieldIdx) then
      continue
    let mut readByElim := false
    for isRec in [false, true] do
      let minorIdx := if isRec then f.numParams + 1 else f.numParams + 2
      if let some minA := sem.recMinArgs[(sh1, sh2, isRec)]? then
        if minA <= minorIdx then
          readByElim := true
      if let some (uMask, minDepth) := sem.recArgUsed[(sh1, sh2, isRec, minorIdx)]? then
        if f.fieldIdx >= 64 || f.fieldIdx >= minDepth ||
            ((uMask >>> f.fieldIdx.toUInt64) &&& 1) != 0 then
          readByElim := true
    unless readByElim do
      out := out.push {
        rule := "unread-structure-field"
        decl := f.projName
        module := f.module
        line := f.line
        detail := s!"field `{f.fieldName}` (index {f.fieldIdx}) of `{f.structName}` is never read across loaded modules"
      }
  return out

/-- Resolve Rule 1 (`frozen-domain-ppt`) across collected candidate calls using the full loaded
environment (type synonyms, finite enumerations/structures/inductives, and encoding aliases). -/
private def resolveFrozenDomainPpt (env : Env) (sem : SemanticState) : Array SemanticHit := Id.run do
  let mut out : Array SemanticHit := #[]
  for cand in sem.pptCandidates do
    for (sc, dom, enc) in cand.calls do
      let reason := frozenEncodingReason env 8 enc <|> frozenDomainReason env 8 4 dom
      if let some r := reason then
        out := out.push {
          rule := "frozen-domain-ppt"
          decl := cand.decl
          module := cand.module
          line := cand.line
          detail := s!"`{sc}` with frozen input ({r})"
        }
        break
  return out

/-- Write all `--semantic` findings (intra-module + post-load cross-module rules) and summary line
to `out`. -/
unsafe def writeSemantic (out : IO.FS.Stream) (env : Env) (mods : Array ScannedMod)
    (missing : Array String) (sem : SemanticState) : IO Unit := do
  let mut hits := sem.hits ++ resolveFrozenDomainPpt env sem
  let scannedMods : Std.HashSet Name := mods.foldl (fun s mod => s.insert mod.name) {}
  -- Rules 2, 3, 7 over public Crypto theorems in `mods`.
  for mod in mods do
    let m := mod.name
    let pubThms := mod.inScopeTheorems.filter fun v =>
      !isPrivateName v.name && !isGeneratedInEnv env v.name && !env.skip.contains v.name
    for v in pubThms do
      let line := (env.lines.get? v.name).getD 0
      -- Rule 2 (`fixed-digest-asymptotic-crhf`)
      if let some detail := findFixedDigestCrhf env v.type then
        hits := hits.push {
          rule := "fixed-digest-asymptotic-crhf", decl := v.name, module := m, line, detail
        }
      -- Rule 3 (`post-adversary-exists`)
      if let some detail := checkPostAdversaryExists env v then
        hits := hits.push {
          rule := "post-adversary-exists", decl := v.name, module := m, line, detail
        }
      -- Rule 7 (`ideal-headline-standin`)
      let s := last (privateToUserName v.name)
      if s.endsWith "_ideal" && s.length > "_ideal".length && !isIdealHelperName s then
        if securityConclusion env ["negligible", "indistinguishable"] 5 v.type then
          let base := (s.dropEnd "_ideal".length).toString
          let hasCompanion := pubThms.any fun w =>
            if w.name == v.name then false
            else
              let ws := last (privateToUserName w.name)
              ws == base || ws == base ++ "_real" ||
                (!ws.endsWith "_ideal" && ws.contains base &&
                  securityConclusion env ["negligible", "indistinguishable"] 5 w.type)
          unless hasCompanion do
            hits := hits.push {
              rule := "ideal-headline-standin", decl := v.name, module := m, line,
              detail := s!"`{s}` proves an ideal security claim with no non-`_ideal` companion `{base}` in `{m}`"
            }
  -- Rule 2 (`fixed-digest-asymptotic-crhf`) over public `Prop`-valued Crypto defs in scanned mods.
  for (c, info) in env.consts do
    if isPrivateName c || isGeneratedInEnv env c || env.skip.contains c then continue
    let some m := env.moduleOf[c]? | continue
    unless scannedMods.contains m && inScope m c do continue
    if let .defnInfo v := info then
      if (stripForall v.type).consumeMData == .sort .zero then
        if let some detail := findFixedDigestCrhf env v.value then
          let line := (env.lines.get? c).getD 0
          hits := hits.push {
            rule := "fixed-digest-asymptotic-crhf", decl := c, module := m, line, detail
          }
  -- Rule 6 (`unread-structure-field`) resolved once across all loaded modules.
  hits := hits ++ resolveUnreadFields sem
  -- Sort deterministically for stable output and byte-for-byte parity.
  let sorted := hits.qsort fun a b =>
    if a.module != b.module then a.module.lt b.module
    else if a.line != b.line then a.line < b.line
    else if a.decl != b.decl then a.decl.lt b.decl
    else if a.rule != b.rule then a.rule < b.rule
    else a.detail < b.detail
  for h in sorted do
    out.putStrLn <| Json.compress <| Json.mkObj [
      ("r", toJson h.rule),
      ("n", toJson (privateToUserName h.decl).toString),
      ("m", toJson h.module.toString),
      ("l", toJson h.line),
      ("d", toJson h.detail)
    ]
  out.putStrLn <| Json.compress <| Json.mkObj [
    ("theorems", toJson sem.scanned),
    ("modules", toJson mods.size),
    ("missing", toJson missing)
  ]

/-- Standalone `--semantic` mode: run all seven elaborated-type semantic faithfulness checks. -/
unsafe def runSemantic (libDir : System.FilePath) : IO Unit := do
  let stdout ← IO.getStdout
  let (env, mods, _, sem, missing, _, _) ← load libDir (needDocs := false) (needSemantic := true)
  writeSemantic stdout env mods missing sem
  stdout.flush

/-- Open `path` for writing, pass its stream to `action`, and flush before closing. -/
private def writeToPath (path : String) (action : IO.FS.Stream → IO Unit) : IO Unit := do
  IO.FS.withFile path .write fun handle => do
    let stream := IO.FS.Stream.ofHandle handle
    action stream
    stream.flush

/-- Single-pass `--bundle` mode: load the `.olean`s once and write whichever of premises,
assumptions, reductions, and semantic notices have non-`"-"` output paths. Scanned library modules
are loaded before context modules when premises are requested so `writePremises` sees the exact
same environment as standalone `run`. When `scope_mode\t1` / `scope\t<module>` lines are supplied
on stdin, `premises` and `reductions` are scoped to those changed modules while `assumptions` and
`semantic` stay whole-library. -/
unsafe def runBundle (libDir : System.FilePath)
    (premisesPath assumptionsPath reductionsPath : String)
    (semanticPath : String := "-") : IO Unit := do
  let wantPremises := premisesPath != "-"
  let wantAssumptions := assumptionsPath != "-"
  let wantReductions := reductionsPath != "-"
  let wantSemantic := semanticPath != "-"
  unless wantPremises || wantAssumptions || wantReductions || wantSemantic do return
  let (specs, requests, scope?) ← readInput libDir
  let reqNames := if wantReductions then collectRequestNames requests else {}
  let scopeSet : NameSet := match scope? with
    | some sc => sc.modules
    | none => {}
  let skipPremisesScan := match scope? with
    | some sc => sc.modules.isEmpty
    | none => false
  if !wantPremises || skipPremisesScan then
    let (env, mods, det, sem, missingIndexed) ←
      loadSpecs specs reqNames (needDocs := wantAssumptions) (scopeSet := scopeSet)
        (needSemantic := wantSemantic)
    let missing := missingIndexed.map (·.2)
    if wantPremises then
      let scanMissing := missingIndexed.filterMap fun (idx, m) =>
        if (specs[idx]?).any (·.scan) then some m else none
      writeToPath premisesPath (writePremises · env mods scanMissing scope?)
    if wantAssumptions then
      writeToPath assumptionsPath (writeAssumptions · env mods missing)
    if wantReductions then
      writeToPath reductionsPath (writeReductions · env mods missing requests det scope?)
    if wantSemantic then
      writeToPath semanticPath (writeSemantic · env mods missing sem)
  else
    let scanSpecs := specs.filter (·.scan)
    let ctxSpecs := specs.filter (!·.scan)
    let (envScan, mods, detScan, semScan, missingScanIndexed) ←
      loadSpecs scanSpecs reqNames (needDocs := wantAssumptions) (scopeSet := scopeSet)
        (needSemantic := wantSemantic)
    writeToPath premisesPath (writePremises · envScan mods (missingScanIndexed.map (·.2)) scope?)
    if wantAssumptions || wantReductions || wantSemantic then
      let (envCtx, _, detAll, _, missingCtxIndexed) ←
        loadSpecs ctxSpecs reqNames (needDocs := wantAssumptions) (detInit := detScan)
          (needSemantic := false)
      let env := mergeEnvBehind envScan envCtx
      let missing := (missingScanIndexed ++ missingCtxIndexed).qsort (fun a b => a.1 < b.1)
        |>.map (·.2)
      if wantAssumptions then
        writeToPath assumptionsPath (writeAssumptions · env mods missing)
      if wantReductions then
        writeToPath reductionsPath (writeReductions · env mods missing requests detAll scope?)
      if wantSemantic then
        writeToPath semanticPath (writeSemantic · env mods missing semScan)

end CslibFrontierScripts.SecurityPremises

unsafe def main (args : List String) : IO Unit :=
  match args with
  | [] => CslibFrontierScripts.SecurityPremises.run ".lake/build/lib/lean"
  | [libDir] => CslibFrontierScripts.SecurityPremises.run libDir
  | [libDir, "--assumptions"] => CslibFrontierScripts.SecurityPremises.runAssumptions libDir
  | [libDir, "--reductions"] => CslibFrontierScripts.SecurityPremises.runReductions libDir
  | [libDir, "--semantic"] => CslibFrontierScripts.SecurityPremises.runSemantic libDir
  | [libDir, "--bundle", premisesPath, assumptionsPath, reductionsPath] =>
      CslibFrontierScripts.SecurityPremises.runBundle libDir premisesPath assumptionsPath
        reductionsPath
  | [libDir, "--bundle", premisesPath, assumptionsPath, reductionsPath, semanticPath] =>
      CslibFrontierScripts.SecurityPremises.runBundle libDir premisesPath assumptionsPath
        reductionsPath semanticPath
  | _ => throw <| IO.userError <|
      "usage: SecurityPremises [<lib-dir> [--assumptions | --reductions | --semantic | " ++
        "--bundle <premises> <assumptions> <reductions> [<semantic>]]] < modules.txt"
