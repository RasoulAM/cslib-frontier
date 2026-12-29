/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean
import Std.Data.HashSet

/-!
# A VeriPB kernel-proof checker: cutting planes, RUP and proof by contradiction

This file checks the fragment of the kernel proof format of VeriPB version 3.0
[Bogaerts, Gocht, McCreesh and Nordström][BogaertsGochtMcCreeshNordstrom2023] made of the rules

* `pol`: a cutting-planes derivation in reverse Polish notation, over constraint numbers, literal
  axioms, addition, multiplication, division, saturation and weakening
  (`Cslib.Logic.PL.VeriPB.PolOp`);
* `rup`: a constraint implied by reverse unit propagation along ordered hints
  (`Cslib.Logic.PL.VeriPB.Hint`);
* `pbc`: proof by contradiction, a subproof from the negated constraint that ends at a
  contradiction;
* `del`: deletion;

with the conclusion `UNSAT` naming a contradiction (`Cslib.Logic.PL.VeriPB.Proof`). The steps are
abstract syntax, not text: a step `pol 3 5 + 2 d;` is `.pol [.id 3, .id 5, .add, .div 2]`, the
number operand of `*` and `d` written into the operation. As in the kernel format, that operand
must be positive: a `pol` step multiplying or dividing by `0` is rejected. The constraints of the
formula are numbered `1, 2, …`, and every step that derives a constraint, including the negated
constraint of a `pbc` and the steps of its subproof, takes the next number. A deletion takes no
number. After a `pbc` the constraints of its subproof are dropped and the proved constraint takes
the number after them.

**Scope.** Two points differ from the kernel format.
* *RUP without hints.* The kernel format requires hints on `rup`. The step `rupSearch C`
  (`Cslib.Logic.PL.VeriPB.Step.rupSearch`) is an extension outside the kernel format: it
  propagates every constraint of the database until a conflict or a fixpoint, as the VeriPB tool
  does for `rup C;` without hints.
* *Deletion.* The kernel format distinguishes deleting derived constraints (`deld`) from deleting
  constraints of the formula (`delc`) and checks each number against the matching set. Here `del`
  is a single untyped deletion: its numbers must be distinct and each must name a constraint of
  the database, core or derived, and those constraints are removed. Deleting
  constraints only enlarges the set of solutions of the database, so this is sound for `UNSAT`,
  the only conclusion checked here. The checker `Cslib.Logic.PL.VeriPB.checkRed` keeps the core
  set and has the typed and checked deletions of the kernel format; there, `del` is the deletion
  by reference of the augmented format (§5.7.2), unchecked when it deletes a core constraint.

**Unit propagation** on pseudo-Boolean constraints [Gocht and Nordström][GochtNordstrom2021]
works on a trail of literals taken to be true. The *slack* of `∑ aᵢ ℓᵢ ≥ d` is the sum of the
coefficients of the terms whose literals the trail does not falsify, minus `d`. A negative slack
is a conflict; otherwise every term not yet decided whose coefficient exceeds the slack must be
true (`Cslib.Logic.PL.VeriPB.propagate`). A `rup` step for `C` with hints propagates the hinted
constraints in order, `~` naming the negation of `C`, and succeeds at the first conflict. A
`rupSearch` step for `C` propagates all constraints of the database and the negation of `C` until
a conflict or until nothing changes.

**Soundness** (`Cslib.Logic.PL.VeriPB.not_satisfiable_of_check`): every constraint the checker
derives holds under every assignment satisfying the formula, so a checked proof of `UNSAT` shows
that the formula has no solution. For a CNF formula given as the constraints
`Cslib.Logic.PL.Clause.toPB` of its clauses, this is
`Cslib.Logic.PL.VeriPB.not_satisfiable_cnf_of_check`.

The checker is written with structural recursion on lists, so `decide` can run it on small
proofs.

## Main definitions

* `Cslib.Logic.PL.VeriPB.propagate`: unit propagation of one constraint.
* `Cslib.Logic.PL.VeriPB.rup`, `Cslib.Logic.PL.VeriPB.rupSearch`: RUP along hints, and the
  hintless extension.
* `Cslib.Logic.PL.VeriPB.rupSearchImpl`: compiled indexed-propagation backend for `rupSearch`.
* `Cslib.Logic.PL.VeriPB.namesContra`: a constraint number names a contradiction.
* `Cslib.Logic.PL.VeriPB.Step`, `Cslib.Logic.PL.VeriPB.Proof`: kernel proofs.
* `Cslib.Logic.PL.VeriPB.check`: the checker.
* `Cslib.Logic.PL.VeriPB.checkImpl`: compiled hash-indexed backend for `check`.
* `Cslib.Logic.PL.VeriPB.IdOk`: the numbers of a database are distinct and below a bound
  (CakePB's `id_ok`).
* `Cslib.Logic.PL.VeriPB.StepEffect`: the shape of a successful step: the constraint it adds and
  its number, or the constraints it deletes.

## Main results

* `Cslib.Logic.PL.VeriPB.rupSearch_eq_rupSearchImpl`, `Cslib.Logic.PL.VeriPB.check_eq_checkImpl`:
  unconditional `@[csimp]` equivalence of the compiled backends with `rupSearch` and `check`.
* `Cslib.Logic.PL.VeriPB.not_satisfiable_of_check`,
  `Cslib.Logic.PL.VeriPB.not_satisfiable_cnf_of_check`: soundness for `UNSAT`.
* `Cslib.Logic.PL.VeriPB.runStep_effect`: a successful step adds one constraint at a fresh
  number, after any `pbc` subproof, or deletes some.
* `Cslib.Logic.PL.VeriPB.IdOk.runStep`: a step numbers its new constraint from the next number
  on.

## References

* [B. Bogaerts, S. Gocht, C. McCreesh, J. Nordström, *Certified Dominance and Symmetry Breaking for
  Combinatorial Optimisation*][BogaertsGochtMcCreeshNordstrom2023]
* [S. Gocht, J. Nordström, *Certifying Parity Reasoning Efficiently Using Pseudo-Boolean
  Proofs*][GochtNordstrom2021]
-/

public section

namespace Cslib.Logic.PL

namespace VeriPB

open PBConstr

/-! ### Unit propagation -/

/-- The trail falsifies a term when the negation of its literal is on the trail. -/
@[expose] def falsified (ρ : List (Literal ℕ)) (t : ℕ × Literal ℕ) : Bool :=
  ρ.contains (Std.Internal.Sat.Literal.negate t.2)

/-- The coefficients of the terms the trail does not falsify, minus the degree. -/
@[expose] def slack (ρ : List (Literal ℕ)) (c : PBConstr) : ℤ :=
  (coeffSum (c.terms.filter fun t => !falsified ρ t) : ℤ) - c.degree

/-- **Unit propagation** of `c` on the trail `ρ`: `none` on a conflict, and otherwise the trail
extended by the literals `c` forces. -/
@[expose] def propagate (ρ : List (Literal ℕ)) (c : PBConstr) : Option (List (Literal ℕ)) :=
  if slack ρ c < 0 then none
  else some ((c.terms.filter fun t =>
    !falsified ρ t && !ρ.contains t.2 && decide (slack ρ c < t.1)).map (·.2) ++ ρ)

/-- `σ` makes every literal of the trail true. -/
@[expose] def Consistent (σ : ℕ → Bool) (ρ : List (Literal ℕ)) : Prop :=
  ∀ l ∈ ρ, Literal.eval σ l = true

theorem coeffSum_filter_add (ts : List (ℕ × Literal ℕ)) (p q : ℕ × Literal ℕ → Bool) :
    coeffSum (ts.filter p) =
      coeffSum (ts.filter fun t => p t && q t) + coeffSum (ts.filter fun t => p t && !q t) := by
  induction ts with
  | nil => simp
  | cons t ts ih => cases p t <;> cases q t <;> grind [coeffSum_cons]

theorem le_coeffSum_of_mem {ts : List (ℕ × Literal ℕ)} {t : ℕ × Literal ℕ} (h : t ∈ ts) :
    t.1 ≤ coeffSum ts := by
  induction ts <;> grind [coeffSum_cons]

theorem lhs_eq_coeffSum_filter (σ : ℕ → Bool) (ts : List (ℕ × Literal ℕ)) :
    lhs σ ts = coeffSum (ts.filter fun t => Literal.eval σ t.2) := by
  induction ts with
  | nil => simp
  | cons t ts ih => cases h : Literal.eval σ t.2 <;> simp [lhs_cons, termVal, ih, h]

/-- **Unit propagation is sound**: under an assignment consistent with the trail and satisfying
`c`, propagation finds no conflict and the extended trail stays consistent. -/
theorem propagate_sound {σ : ℕ → Bool} {ρ : List (Literal ℕ)} {c : PBConstr}
    (hρ : Consistent σ ρ) (hc : c.Holds σ) :
    ∃ ρ', propagate ρ c = some ρ' ∧ Consistent σ ρ' := by
  have hnf : ∀ t ∈ c.terms, Literal.eval σ t.2 = true → falsified ρ t = false :=
    fun t _ ht => Bool.eq_false_iff.mpr fun hf => by
      simpa [Literal.eval_negate, ht] using hρ _ (List.contains_iff_mem.mp hf)
  have hsplit := coeffSum_filter_add c.terms (fun t => !falsified ρ t) (fun t => Literal.eval σ t.2)
  have htrue : (c.terms.filter fun t => !falsified ρ t && Literal.eval σ t.2) =
      c.terms.filter fun t => Literal.eval σ t.2 := List.filter_congr fun t ht => by grind
  rw [htrue, ← lhs_eq_coeffSum_filter] at hsplit
  have hs : 0 ≤ slack ρ c := by grind [Holds, slack]
  refine ⟨_, by rw [propagate, ite_eq_right (not_lt.mpr hs)], fun l hl => ?_⟩
  rcases List.mem_append.mp hl with hl | hl
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
    by_contra hev
    have := le_coeffSum_of_mem (ts := c.terms.filter fun t =>
      !falsified ρ t && !Literal.eval σ t.2) (t := t) (by grind)
    grind [Holds, slack]
  · exact hρ l hl

/-- A conflict: no assignment consistent with the trail satisfies `c`. -/
theorem not_holds_of_propagate_eq_none {σ : ℕ → Bool} {ρ : List (Literal ℕ)} {c : PBConstr}
    (hρ : Consistent σ ρ) (h : propagate ρ c = none) : ¬ c.Holds σ := fun hc =>
  let ⟨_, h', _⟩ := propagate_sound hρ hc
  by simp [h] at h'

/-! ### The database -/

/-- The constraint numbered `n`. -/
@[expose] def lookup (db : List (ℕ × PBConstr)) (n : ℕ) : Option PBConstr :=
  (db.find? (·.1 == n)).map (·.2)

theorem lookup_cons (n m : ℕ) (c : PBConstr) (l : List (ℕ × PBConstr)) :
    lookup ((m, c) :: l) n = if m = n then some c else lookup l n := by
  by_cases h : m = n <;> simp [lookup, h]

theorem lookup_cons_self {m : ℕ} {c : PBConstr} {l : List (ℕ × PBConstr)} :
    lookup ((m, c) :: l) m = some c := by
  simp [lookup_cons]

theorem lookup_filter_ne (l : List (ℕ × PBConstr)) (i n : ℕ) :
    lookup (l.filter (·.1 != i)) n = if n = i then none else lookup l n := by
  induction l with
  | nil => simp [lookup]
  | cons e l ih =>
    rcases e with ⟨m, c⟩
    grind [lookup_cons]

theorem isSome_lookup_iff (l : List (ℕ × PBConstr)) (n : ℕ) :
    (lookup l n).isSome ↔ ∃ e ∈ l, e.1 = n := by
  simp [lookup, List.find?_isSome]

/-- `σ` satisfies every constraint of the database. -/
@[expose] def AllHold (σ : ℕ → Bool) (db : List (ℕ × PBConstr)) : Prop := ∀ e ∈ db, e.2.Holds σ

theorem AllHold.lookup {σ : ℕ → Bool} {db : List (ℕ × PBConstr)} (h : AllHold σ db) {n : ℕ}
    {c : PBConstr} (hc : VeriPB.lookup db n = some c) : c.Holds σ :=
  let ⟨e, he, h'⟩ := Option.map_eq_some_iff.mp hc
  h' ▸ h e (List.mem_of_find?_eq_some he)

/-- The constraint numbered `n` is a contradiction, as `conclusion UNSAT : n` and the end of a
`pbc` subproof require. -/
@[expose] def namesContra (db : List (ℕ × PBConstr)) (n : ℕ) : Bool :=
  (lookup db n).any fun c => decide c.IsContradiction

/-- A database naming a contradiction has no solution. -/
theorem AllHold.not_namesContra {σ : ℕ → Bool} {db : List (ℕ × PBConstr)} (h : AllHold σ db)
    {n : ℕ} : namesContra db n = false :=
  Bool.eq_false_iff.mpr fun hq =>
    let ⟨_, hc, hcon⟩ := (Option.any_eq_true _ _).mp hq
    (of_decide_eq_true hcon).not_holds σ (h.lookup hc)

/-! ### Reverse unit propagation -/

/-- A RUP hint: the negated constraint `~`, or a constraint number. -/
inductive Hint where
  /-- The negation of the constraint being proved. -/
  | neg
  /-- The constraint with this number. -/
  | id (n : ℕ)
  deriving @[expose] DecidableEq, Repr

/-- The constraint a hint names. -/
@[expose] def resolve (db : List (ℕ × PBConstr)) (neg : PBConstr) : Hint → Option PBConstr
  | .neg => some neg
  | .id n => lookup db n

/-- Propagate the hinted constraints in order; `true` at the first conflict. -/
@[expose] def rupHints (db : List (ℕ × PBConstr)) (neg : PBConstr) :
    List Hint → List (Literal ℕ) → Bool
  | [], _ => false
  | h :: hs, ρ =>
    match resolve db neg h with
    | none => false
    | some c =>
      match propagate ρ c with
      | none => true
      | some ρ' => rupHints db neg hs ρ'

/-- One round of propagation over a list of constraints: `none` on a conflict. -/
@[expose] def propRound : List PBConstr → List (Literal ℕ) → Option (List (Literal ℕ))
  | [], ρ => some ρ
  | c :: cs, ρ => (propagate ρ c).bind (propRound cs)

/-- Propagate all constraints, round after round, until a conflict (`true`) or a round that adds
nothing (`false`); `fuel` bounds the number of rounds. -/
@[expose] def rupFix (cs : List PBConstr) : ℕ → List (Literal ℕ) → Bool
  | 0, _ => false
  | fuel + 1, ρ =>
    match propRound cs ρ with
    | none => true
    | some ρ' => if ρ'.length = ρ.length then false else rupFix cs fuel ρ'

/-- **RUP**: `c` follows from the database by unit propagation from its negation, along the
hints. -/
@[expose] def rup (db : List (ℕ × PBConstr)) (c : PBConstr) (hs : List Hint) : Bool :=
  rupHints db c.negate hs []

/-- **RUP without hints**, an extension of the kernel format: propagate the negation of `c` and
every constraint of the database until a conflict or a fixpoint. -/
@[expose] def rupSearch (db : List (ℕ × PBConstr)) (c : PBConstr) : Bool :=
  let cs := c.negate :: db.map (·.2)
  rupFix cs ((cs.map (·.terms.length)).sum + 1) []

/-! ### Compiled indexed propagation backend for `rupSearch` -/

private abbrev OccMap := Std.HashMap (Literal ℕ) (Array (ℕ × ℕ))

private structure IndexAcc where
  sum : ℕ
  maxC : ℕ
  len : ℕ
  occ : OccMap

private structure TrailQueue where
  trail : Std.HashSet (Literal ℕ)
  queue : List (Literal ℕ)

private structure PropState where
  slacks : Array ℤ
  maxCoeffs : Array ℕ
  occ : OccMap
  trail : Std.HashSet (Literal ℕ)
  queue : List (Literal ℕ)
  totalTerms : ℕ

private def pushOcc (k a : ℕ) : Option (Array (ℕ × ℕ)) → Option (Array (ℕ × ℕ))
  | none => some #[(k, a)]
  | some arr =>
    if h : 0 < arr.size then
      let last := arr[arr.size - 1]
      if last.1 == k then some (arr.set (arr.size - 1) (k, last.2 + a))
      else some (arr.push (k, a))
    else some #[(k, a)]

private def indexTerms (k : ℕ) :
    List (ℕ × Literal ℕ) → ℕ → ℕ → ℕ → OccMap → IndexAcc
  | [], sum, maxC, len, occ => ⟨sum, maxC, len, occ⟩
  | (a, lit) :: ts, sum, maxC, len, occ =>
    let occ' :=
      if a = 0 then occ
      else occ.alter (Std.Internal.Sat.Literal.negate lit) (pushOcc k a)
    indexTerms k ts (sum + a) (max maxC a) (len + 1) occ'

private def scanTerms (s : ℤ) :
    List (ℕ × Literal ℕ) → Std.HashSet (Literal ℕ) → List (Literal ℕ) → TrailQueue
  | [], trail, queue => ⟨trail, queue⟩
  | (a, lit) :: ts, trail, queue =>
    if s < (a : ℤ) && !trail.contains lit &&
        !trail.contains (Std.Internal.Sat.Literal.negate lit) then
      scanTerms s ts (trail.insert lit) (lit :: queue)
    else
      scanTerms s ts trail queue

private def initLoop (cArr : Array PBConstr) (i : ℕ)
    (slacks : Array ℤ) (maxCoeffs : Array ℕ) (occ : OccMap)
    (trail : Std.HashSet (Literal ℕ)) (queue : List (Literal ℕ)) (totalTerms : ℕ) :
    Option PropState :=
  if h : i < cArr.size then
    let c := cArr[i]
    let acc := indexTerms i c.terms 0 0 0 occ
    let s : ℤ := (acc.sum : ℤ) - c.degree
    if s < 0 then none
    else
      let tq := if s < (acc.maxC : ℤ) then scanTerms s c.terms trail queue else ⟨trail, queue⟩
      initLoop cArr (i + 1) (slacks.push s) (maxCoeffs.push acc.maxC) acc.occ
        tq.trail tq.queue (totalTerms + acc.len)
  else
    some ⟨slacks, maxCoeffs, occ, trail, queue, totalTerms⟩
termination_by cArr.size - i

private def subSlacks (es : Array (ℕ × ℕ)) (slacks : Array ℤ) : Array ℤ :=
  es.foldl (fun sl e => sl.modify e.1 (· - (e.2 : ℤ))) slacks

private def checkAffected (cArr : Array PBConstr) (slacks : Array ℤ) (maxCoeffs : Array ℕ)
    (es : Array (ℕ × ℕ)) (trail : Std.HashSet (Literal ℕ)) (queue : List (Literal ℕ)) :
    Option TrailQueue :=
  go 0 trail queue
where
  go (idx : ℕ) (trail : Std.HashSet (Literal ℕ)) (queue : List (Literal ℕ)) :
      Option TrailQueue :=
    if h : idx < es.size then
      let ci := es[idx].1
      let s := slacks.getD ci 0
      if s < 0 then none
      else
        let tq := if s < (maxCoeffs.getD ci 0 : ℤ) then
          scanTerms s (cArr.getD ci ⟨[], 0⟩).terms trail queue
        else ⟨trail, queue⟩
        go (idx + 1) tq.trail tq.queue
    else
      some ⟨trail, queue⟩
  termination_by es.size - idx

private def propLoop (cArr : Array PBConstr) (maxCoeffs : Array ℕ) (occ : OccMap) :
    ℕ → Array ℤ → Std.HashSet (Literal ℕ) → List (Literal ℕ) → Bool
  | _, _, _, [] => false
  | 0, _, _, _ :: _ => false
  | fuel + 1, slacks, trail, l :: rest =>
    let es := occ.getD l #[]
    let slacks' := subSlacks es slacks
    match checkAffected cArr slacks' maxCoeffs es trail rest with
    | none => true
    | some tq => propLoop cArr maxCoeffs occ fuel slacks' tq.trail tq.queue

private def rupSearchArr (cArr : Array PBConstr) : Bool :=
  match initLoop cArr 0 (Array.emptyWithCapacity cArr.size) (Array.emptyWithCapacity cArr.size)
      (Std.HashMap.emptyWithCapacity cArr.size) (Std.HashSet.emptyWithCapacity 16) [] 0 with
  | none => true
  | some st => propLoop cArr st.maxCoeffs st.occ st.totalTerms st.slacks st.trail st.queue

/-- Compiled indexed-propagation backend for `Cslib.Logic.PL.VeriPB.rupSearch`, using an occurrence
map, per-constraint slack array, and hash-set trail. -/
def rupSearchImpl (db : List (ℕ × PBConstr)) (c : PBConstr) : Bool :=
  let cArr := db.foldl (fun a e => a.push e.2)
    ((Array.emptyWithCapacity (db.length + 1)).push c.negate)
  rupSearchArr cArr

private def slackPred (T : Literal ℕ → Bool) (c : PBConstr) : ℤ :=
  (coeffSum (c.terms.filter fun t => !T (Std.Internal.Sat.Literal.negate t.2)) : ℤ) - c.degree

private def Closed (cs : List PBConstr) (T : Literal ℕ → Bool) : Prop :=
  ∀ c ∈ cs, 0 ≤ slackPred T c ∧
    ∀ t ∈ c.terms, T (Std.Internal.Sat.Literal.negate t.2) = false →
      slackPred T c < t.1 → T t.2 = true

private def remTerms (cs : List PBConstr) (P : Literal ℕ → Bool) : ℕ :=
  ((cs.flatMap (·.terms)).filter fun t => !P t.2).length

private def occWeight (es : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  ((es.filter fun e => e.1 == i).map (·.2)).sum

private theorem slackPred_anti {T₁ T₂ : Literal ℕ → Bool} {c : PBConstr}
    (h : ∀ l, T₁ l = true → T₂ l = true) : slackPred T₂ c ≤ slackPred T₁ c := by
  have hs := coeffSum_filter_add c.terms
    (fun t => !T₁ (Std.Internal.Sat.Literal.negate t.2))
    (fun t => !T₂ (Std.Internal.Sat.Literal.negate t.2))
  have heq : (c.terms.filter fun t =>
      !T₁ (Std.Internal.Sat.Literal.negate t.2) && !T₂ (Std.Internal.Sat.Literal.negate t.2)) =
      c.terms.filter fun t => !T₂ (Std.Internal.Sat.Literal.negate t.2) :=
    List.filter_congr fun t _ => by grind
  rw [heq] at hs
  unfold slackPred
  omega

private theorem forced_of_closed {cs : List PBConstr} {P T : Literal ℕ → Bool} {c : PBConstr}
    {t : ℕ × Literal ℕ} (hT : Closed cs T) (hc : c ∈ cs) (hsub : ∀ l, P l = true → T l = true)
    (ht : t ∈ c.terms) (hnf : P (Std.Internal.Sat.Literal.negate t.2) = false)
    (hlt : slackPred P c < t.1) : T t.2 = true := by
  have ⟨hsn, hcl⟩ := hT c hc
  have hneg : T (Std.Internal.Sat.Literal.negate t.2) = false := by
    by_contra htr
    have hs := coeffSum_filter_add c.terms
      (fun u => !P (Std.Internal.Sat.Literal.negate u.2))
      (fun u => !T (Std.Internal.Sat.Literal.negate u.2))
    have h1 : (c.terms.filter fun u =>
        !P (Std.Internal.Sat.Literal.negate u.2) && !T (Std.Internal.Sat.Literal.negate u.2)) =
        c.terms.filter fun u => !T (Std.Internal.Sat.Literal.negate u.2) :=
      List.filter_congr fun u _ => by grind
    have h2 := le_coeffSum_of_mem (ts := c.terms.filter fun u =>
      !P (Std.Internal.Sat.Literal.negate u.2) && !!T (Std.Internal.Sat.Literal.negate u.2))
      (t := t) (by grind)
    grind [slackPred]
  exact hcl t ht hneg (Int.lt_of_le_of_lt (slackPred_anti hsub) hlt)

private theorem remTerms_lt {cs : List PBConstr} {P₁ P₂ : Literal ℕ → Bool}
    (hsub : ∀ l, P₁ l = true → P₂ l = true)
    (hex : ∃ c ∈ cs, ∃ t ∈ c.terms, P₁ t.2 = false ∧ P₂ t.2 = true) :
    remTerms cs P₂ < remTerms cs P₁ := by
  obtain ⟨c, hc, t, ht, h1, h2⟩ := hex
  have hf : ((cs.flatMap (·.terms)).filter fun u => !P₂ u.2) =
      (((cs.flatMap (·.terms)).filter fun u => !P₁ u.2).filter fun u => !P₂ u.2) := by
    rw [List.filter_filter]
    exact List.filter_congr fun u _ => by grind
  rw [remTerms, remTerms, hf, ← List.countP_eq_length_filter, List.countP_lt_length_iff]
  exact ⟨t, List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨c, hc, ht⟩, by simp [h1]⟩, by simp [h2]⟩

private theorem rupFix_eq_false_of_closed {cs : List PBConstr} {T : Literal ℕ → Bool}
    (hT : Closed cs T) : ∀ (fuel : ℕ) (ρ : List (Literal ℕ)),
      (∀ l ∈ ρ, T l = true) → rupFix cs fuel ρ = false := by
  have hround : ∀ (cs' : List PBConstr) (ρ : List (Literal ℕ)),
      (∀ c ∈ cs', c ∈ cs) → (∀ l ∈ ρ, T l = true) →
        ∃ ρ', propRound cs' ρ = some ρ' ∧ ∀ l ∈ ρ', T l = true := by
    intro cs'
    induction cs' with
    | nil => exact fun ρ _ hρ => ⟨ρ, rfl, hρ⟩
    | cons c cs' ih =>
      intro ρ hcs' hρ
      have hc := hcs' c List.mem_cons_self
      have hsub : ∀ l, ρ.contains l = true → T l = true := fun l hl => hρ l (by simpa using hl)
      have hs : 0 ≤ slack ρ c := (hT c hc).1.trans (slackPred_anti (c := c) hsub)
      obtain ⟨ρ₂, hp₂, hρ₂⟩ := ih
        ((c.terms.filter fun t =>
          !falsified ρ t && !ρ.contains t.2 && decide (slack ρ c < t.1)).map (·.2) ++ ρ)
        (fun _ hd => hcs' _ (List.mem_cons_of_mem _ hd)) fun l hl => by
          simp only [List.mem_append, List.mem_map, List.mem_filter, Bool.and_eq_true,
            Bool.not_eq_true', decide_eq_true_eq, falsified] at hl
          rcases hl with ⟨t, ⟨ht, ⟨hnf, _⟩, hlt⟩, rfl⟩ | hm
          · exact forced_of_closed hT hc hsub ht hnf hlt
          · exact hρ l hm
      exact ⟨ρ₂, by simp only [propRound, propagate, ite_eq_right (not_lt.mpr hs),
        Option.bind_some, hp₂], hρ₂⟩
  intro fuel
  induction fuel with
  | zero => exact fun _ _ => rfl
  | succ fuel ih =>
    intro ρ hρ
    obtain ⟨ρ', hr, hρ'⟩ := hround cs ρ (fun _ hc => hc) hρ
    simp only [rupFix, hr]
    split <;> first | rfl | exact ih ρ' hρ'

private theorem propRound_spec : ∀ (cs : List PBConstr) (ρ ρ' : List (Literal ℕ)),
    propRound cs ρ = some ρ' →
      (∀ l ∈ ρ, l ∈ ρ') ∧ ρ.length ≤ ρ'.length ∧
      (ρ'.length = ρ.length → Closed cs ρ.contains) ∧
      (ρ.length < ρ'.length → ∃ c ∈ cs, ∃ t ∈ c.terms, ρ.contains t.2 = false ∧ t.2 ∈ ρ')
  | [], ρ, ρ', h => by
    obtain rfl := Option.some.inj h
    exact ⟨fun _ hl => hl, le_rfl, (fun _ _ hc => nomatch hc), fun hlt => by omega⟩
  | c :: cs, ρ, ρ', h => by
    obtain ⟨ρ₁, hp, hr⟩ := Option.bind_eq_some_iff.1 h
    let fts := c.terms.filter fun t =>
      !falsified ρ t && !ρ.contains t.2 && decide (slack ρ c < t.1)
    have hs : ¬ slack ρ c < 0 := fun hlt => by simp [propagate, hlt] at hp
    have hρ₁eq : ρ₁ = fts.map (·.2) ++ ρ := by
      simpa [propagate, hs, fts] using hp.symm
    obtain ⟨hsub, hle, hcl, hlt⟩ := propRound_spec cs ρ₁ ρ' hr
    by_cases hfil : fts = []
    · have hρ₁ : ρ₁ = ρ := by simp [hρ₁eq, hfil]
      subst hρ₁
      refine ⟨hsub, hle, fun heq d hd => ?_, fun hlt' => ?_⟩
      · rcases List.mem_cons.1 hd with rfl | hd
        · refine ⟨not_lt.1 hs, fun t ht hnf hst => ?_⟩
          have := List.filter_eq_nil_iff.1 hfil t ht
          grind [slackPred, slack, falsified]
        · exact hcl heq d hd
      · obtain ⟨d, hd, t, ht, hnc, hm⟩ := hlt hlt'
        exact ⟨d, List.mem_cons_of_mem _ hd, t, ht, hnc, hm⟩
    · obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hfil
      have hlt1 : ρ.length < ρ₁.length := by
        rw [hρ₁eq, List.length_append, List.length_map]
        have := List.length_pos_of_mem ht
        omega
      refine ⟨fun l hl => hsub l (hρ₁eq ▸ List.mem_append_right _ hl), by omega,
        fun _ => by omega, fun _ => ?_⟩
      have ht' := List.mem_filter.1 ht
      have hnc : ρ.contains t.2 = false := by grind [ht'.2]
      exact ⟨c, List.mem_cons_self, t, ht'.1, hnc,
        hsub _ (hρ₁eq ▸ List.mem_append_left _ (List.mem_map_of_mem ht))⟩

private theorem exists_closed_of_rupFix_eq_false (cs : List PBConstr) :
    ∀ (fuel : ℕ) (ρ : List (Literal ℕ)),
      remTerms cs ρ.contains < fuel → rupFix cs fuel ρ = false → ∃ T, Closed cs T
  | 0, _, hlt, _ => by omega
  | fuel + 1, ρ, hlt, h => by
    rcases hr : propRound cs ρ with _ | ρ'
    · simp [rupFix, hr] at h
    · obtain ⟨hsub, hle, hcl, hinc⟩ := propRound_spec cs ρ ρ' hr
      simp only [rupFix, hr] at h
      split at h
      · exact ⟨ρ.contains, hcl ‹_›⟩
      · obtain ⟨c, hc, t, ht, hnc, hmem⟩ := hinc (by omega)
        have hrem : remTerms cs ρ'.contains < remTerms cs ρ.contains :=
          remTerms_lt (fun l hl => List.contains_iff_mem.2 (hsub l (List.contains_iff_mem.1 hl)))
            ⟨c, hc, t, ht, hnc, by simpa using hmem⟩
        exact exists_closed_of_rupFix_eq_false cs fuel ρ' (by omega) h

private theorem rupSearch_eq_true_iff (db : List (ℕ × PBConstr)) (c : PBConstr) :
    rupSearch db c = true ↔ ¬ ∃ T, Closed (c.negate :: db.map (·.2)) T := by
  let cs := c.negate :: db.map (·.2)
  have hrem : remTerms cs [].contains < (cs.map (·.terms.length)).sum + 1 := by
    simp [remTerms]
  constructor
  · rintro h ⟨T, hT⟩
    exact Bool.false_ne_true
      ((rupFix_eq_false_of_closed hT _ [] fun _ hl => nomatch hl).symm.trans h)
  · intro hno
    cases h : rupSearch db c
    · exact absurd (exists_closed_of_rupFix_eq_false cs _ [] hrem h) hno
    · rfl

private theorem occWeight_append (l₁ l₂ : List (ℕ × ℕ)) (i : ℕ) :
    occWeight (l₁ ++ l₂) i = occWeight l₁ i + occWeight l₂ i := by
  simp only [occWeight, List.filter_append, List.map_append, List.sum_append]

private theorem pushOcc_spec (k a n : ℕ) (o : Option (Array (ℕ × ℕ)))
    (hb : ∀ e ∈ (o.getD #[]).toList, e.1 < n) (hk : k < n) :
    (∀ e ∈ ((pushOcc k a o).getD #[]).toList, e.1 < n) ∧
    ∀ j, occWeight ((pushOcc k a o).getD #[]).toList j =
      occWeight (o.getD #[]).toList j + if k = j then a else 0 := by
  cases o with
  | none =>
    exact ⟨fun e he => by grind [pushOcc],
      fun j => by by_cases hkj : k = j <;> simp [pushOcc, occWeight, hkj]⟩
  | some arr =>
    simp only [pushOcc]
    split
    · rename_i hpos
      have hne : arr.toList ≠ [] := by grind [Array.length_toList]
      have hsplit : arr.toList = arr.toList.dropLast ++ [arr[arr.size - 1]] := by
        simpa [List.getLast_eq_getElem] using (List.dropLast_append_getLast hne).symm
      split
      · rename_i heq
        have hset : (arr.set (arr.size - 1) (k, arr[arr.size - 1].2 + a)).toList =
            arr.toList.dropLast ++ [(k, arr[arr.size - 1].2 + a)] := by
          simp [Array.toList_set, List.set_eq_take_append_cons_drop, List.dropLast_eq_take,
            Nat.sub_lt hpos Nat.zero_lt_one, Nat.sub_add_cancel hpos]
        refine ⟨fun e he => by grind, fun j => ?_⟩
        rw [Option.getD_some, hset, occWeight_append, Option.getD_some, hsplit, occWeight_append]
        by_cases hkj : k = j <;> grind [occWeight, eq_of_beq heq]
      · refine ⟨fun e he => by grind [Array.toList_push], fun j => by
          by_cases hkj : k = j <;> simp [Array.toList_push, occWeight, hkj]⟩
    · have hemp : arr.toList = [] := List.eq_nil_of_length_eq_zero (by grind [Array.length_toList])
      exact ⟨fun e he => by grind, fun j => by
        by_cases hkj : k = j <;> simp [occWeight, hemp, hkj]⟩

private theorem indexTerms_spec (k n : ℕ) (hk : k < n) :
    ∀ (ts : List (ℕ × Literal ℕ)) (sum maxC len : ℕ) (occ : OccMap),
      (∀ l e, e ∈ (occ.getD l #[]).toList → e.1 < n) →
      let r := indexTerms k ts sum maxC len occ
      r.sum = sum + coeffSum ts ∧
      (∀ t ∈ ts, t.1 ≤ r.maxC) ∧
      maxC ≤ r.maxC ∧
      r.len = len + ts.length ∧
      (∀ l e, e ∈ (r.occ.getD l #[]).toList → e.1 < n) ∧
      ∀ l j, occWeight (r.occ.getD l #[]).toList j =
        occWeight (occ.getD l #[]).toList j +
          if k = j then coeffSum (ts.filter fun t => Std.Internal.Sat.Literal.negate t.2 == l)
          else 0
  | [], sum, maxC, len, occ, hb =>
    ⟨by simp [indexTerms], (fun _ ht => nomatch ht), le_rfl, by simp [indexTerms], hb,
      fun _ _ => by simp [indexTerms]⟩
  | (a, lit) :: ts, sum, maxC, len, occ, hb => by
    let occ' := if a = 0 then occ else occ.alter (Std.Internal.Sat.Literal.negate lit) (pushOcc k a)
    have hocc' : (∀ l e, e ∈ (occ'.getD l #[]).toList → e.1 < n) ∧
        ∀ l j, occWeight (occ'.getD l #[]).toList j =
          occWeight (occ.getD l #[]).toList j +
            if k = j ∧ Std.Internal.Sat.Literal.negate lit = l then a else 0 := by
      by_cases ha : a = 0
      · exact ⟨fun l e he => hb l e (by simpa [occ', ha] using he), fun l j => by simp [occ', ha]⟩
      · have hp := pushOcc_spec k a n (occ[Std.Internal.Sat.Literal.negate lit]?)
          (fun x hx => hb _ x (by rwa [Std.HashMap.getD_eq_getD_getElem?])) hk
        simp only [occ', ha, ↓reduceIte, Std.HashMap.getD_eq_getD_getElem?,
          Std.HashMap.getElem?_alter]
        refine ⟨fun l e he => by
            split at he <;> first
              | exact hp.1 e he
              | exact hb l e (by rwa [Std.HashMap.getD_eq_getD_getElem?]),
          fun l j => by split <;> first | simpa [eq_of_beq ‹_›] using hp.2 j | grind⟩
    have hstep : indexTerms k ((a, lit) :: ts) sum maxC len occ =
        indexTerms k ts (sum + a) (max maxC a) (len + 1) occ' := rfl
    obtain ⟨hsum, hmax, hmaxle, hlen, hb', hw'⟩ :=
      indexTerms_spec k n hk ts (sum + a) (max maxC a) (len + 1) occ' hocc'.1
    rw [hstep]
    refine ⟨by grind [coeffSum_cons], fun t ht => by grind, by grind, by grind, hb', fun l j => ?_⟩
    rw [hw' l j, hocc'.2 l j, List.filter_cons]
    grind [coeffSum_cons]

private theorem size_subSlacks (es : Array (ℕ × ℕ)) (slacks : Array ℤ) :
    (subSlacks es slacks).size = slacks.size :=
  es.foldl_induction (motive := fun _ (sl : Array ℤ) => sl.size = slacks.size) rfl fun _ _ h => by
    simpa [Array.size_modify] using h

private theorem subSlacks_getElem (es : Array (ℕ × ℕ)) (slacks : Array ℤ) (i : ℕ)
    (hi : i < slacks.size) :
    (subSlacks es slacks)[i]'(size_subSlacks es slacks ▸ hi) =
      slacks[i] - (occWeight es.toList i : ℤ) := by
  simpa [subSlacks, List.take_of_length_le (by simp : es.toList.length ≤ es.size)] using
    (es.foldl_induction
      (motive := fun k (sl : Array ℤ) => ∃ hs : sl.size = slacks.size,
        sl[i]'(hs ▸ hi) = slacks[i] - (occWeight (es.toList.take k) i : ℤ))
      (f := fun sl e => sl.modify e.1 (· - (e.2 : ℤ))) (init := slacks)
      ⟨rfl, by simp [occWeight]⟩ fun j sl ⟨hs, hget⟩ =>
        ⟨by simpa [Array.size_modify] using hs, by
          rw [Array.getElem_modify, hget, List.take_succ_eq_append_getElem (by simp),
            occWeight_append, Array.getElem_toList, Fin.getElem_fin]
          by_cases he : es[j.val].1 = i <;> grind [occWeight]⟩).2

private theorem slackPred_insert {P : Literal ℕ → Bool} {l : Literal ℕ} {c : PBConstr}
    (hl : P l = false) :
    slackPred (fun x => (l == x) || P x) c =
      slackPred P c -
        (coeffSum (c.terms.filter fun t => Std.Internal.Sat.Literal.negate t.2 == l) : ℤ) := by
  let neg : Literal ℕ → Literal ℕ := Std.Internal.Sat.Literal.negate
  have hs := coeffSum_filter_add c.terms (fun t => !P (neg t.2)) (fun t => neg t.2 == l)
  have h1 := List.filter_congr (l := c.terms) (p := fun t => !P (neg t.2) && (neg t.2 == l))
    (q := fun t => neg t.2 == l) fun _ _ => by grind
  have h2 := List.filter_congr (l := c.terms) (p := fun t => !P (neg t.2) && !(neg t.2 == l))
    (q := fun t => !((l == neg t.2) || P (neg t.2))) fun _ _ => by grind
  grind [slackPred]

private def ForcedOn (trail : Std.HashSet (Literal ℕ)) (ts : List (ℕ × Literal ℕ))
    (s : ℤ) : Prop :=
  ∀ t ∈ ts, trail.contains (Std.Internal.Sat.Literal.negate t.2) = false → s < t.1 →
    trail.contains t.2 = true

private theorem ForcedOn.mono {t₁ t₂ : Std.HashSet (Literal ℕ)} {ts : List (ℕ × Literal ℕ)}
    {s : ℤ} (h : ForcedOn t₁ ts s) (hg : ∀ l, t₁.contains l = true → t₂.contains l = true) :
    ForcedOn t₂ ts s :=
  fun t ht hnf hst => hg _ (h t ht (by grind) hst)

private structure QueueInv (cs : List PBConstr) (P : Literal ℕ → Bool)
    (trail : Std.HashSet (Literal ℕ)) (queue : List (Literal ℕ)) : Prop where
  part : ∀ l, trail.contains l = true ↔ P l = true ∨ l ∈ queue
  fresh : ∀ l ∈ queue, P l = false
  nodup : queue.Nodup
  inLits : ∀ l, trail.contains l = true → ∃ c ∈ cs, ∃ t ∈ c.terms, t.2 = l
  sound : ∀ T, Closed cs T → ∀ l, trail.contains l = true → T l = true

private theorem scanTerms_spec {cs : List PBConstr} {P : Literal ℕ → Bool} {c : PBConstr}
    (hc : c ∈ cs) {s : ℤ} (hs : s = slackPred P c) :
    ∀ (ts : List (ℕ × Literal ℕ)), (∀ t ∈ ts, t ∈ c.terms) →
      ∀ (trail : Std.HashSet (Literal ℕ)) (queue : List (Literal ℕ)),
      QueueInv cs P trail queue →
      let r := scanTerms s ts trail queue
      QueueInv cs P r.trail r.queue ∧
      (∀ l, trail.contains l = true → r.trail.contains l = true) ∧
      ForcedOn r.trail ts s
  | [], _, trail, queue, hq =>
    ⟨hq, fun _ h => h, fun _ ht => nomatch ht⟩
  | (a, lit) :: ts, hts, trail, queue, hq => by
    have hts' : ∀ t ∈ ts, t ∈ c.terms := fun t ht => hts t (List.mem_cons_of_mem _ ht)
    have hmem : (a, lit) ∈ c.terms := hts _ List.mem_cons_self
    unfold scanTerms
    split
    · rename_i hcond
      have hq' : QueueInv cs P (trail.insert lit) (lit :: queue) :=
        { part := fun l => by grind [hq.part l]
          fresh := fun l hl => by grind [hq.part lit, hq.fresh l]
          nodup := List.nodup_cons.2 ⟨by grind [hq.part lit], hq.nodup⟩
          inLits := fun l hl => by
            simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hl
            exact hl.elim (fun h => h ▸ ⟨c, hc, (a, lit), hmem, rfl⟩) (hq.inLits l)
          sound := fun T hT l hl => by
            simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hl
            exact hl.elim (fun h => h ▸ forced_of_closed hT hc
              (fun x hx => hq.sound T hT x ((hq.part x).2 (Or.inl hx))) hmem
              (by grind [hq.part (Std.Internal.Sat.Literal.negate lit)]) (hs ▸ by grind))
              (hq.sound T hT l) }
      obtain ⟨hq'', hgrow, hfor⟩ :=
        scanTerms_spec hc hs ts hts' (trail.insert lit) (lit :: queue) hq'
      refine ⟨hq'', fun l hl => hgrow l (by simp [hl]), fun t ht hnf hst => ?_⟩
      exact (List.mem_cons.1 ht).elim (fun h => h ▸ hgrow lit (by simp)) (fun h => hfor t h hnf hst)
    · rename_i hcond
      obtain ⟨hq'', hgrow, hfor⟩ := scanTerms_spec hc hs ts hts' trail queue hq
      refine ⟨hq'', hgrow, fun t ht hnf hst => ?_⟩
      rcases List.mem_cons.1 ht with rfl | ht
      · exact hgrow lit (by grind)
      · exact hfor t ht hnf hst

private theorem scanTerms_if_spec {cs : List PBConstr} {P : Literal ℕ → Bool} {c : PBConstr}
    (hc : c ∈ cs) {s : ℤ} (hs : s = slackPred P c) {maxC : ℕ} (hmax : ∀ t ∈ c.terms, t.1 ≤ maxC)
    (trail : Std.HashSet (Literal ℕ)) (queue : List (Literal ℕ)) (hq : QueueInv cs P trail queue) :
    let r : TrailQueue := if s < (maxC : ℤ) then scanTerms s c.terms trail queue else ⟨trail, queue⟩
    QueueInv cs P r.trail r.queue ∧
    (∀ l, trail.contains l = true → r.trail.contains l = true) ∧
    ForcedOn r.trail c.terms s := by
  dsimp only
  split_ifs
  · exact scanTerms_spec hc hs c.terms (fun _ ht => ht) trail queue hq
  · exact ⟨hq, fun _ h => h, fun t ht _ hst => by grind [hmax t ht]⟩

private structure PropInv (cArr : Array PBConstr) (maxCoeffs : Array ℕ) (occ : OccMap)
    (P : Literal ℕ → Bool) (slacks : Array ℤ) (trail : Std.HashSet (Literal ℕ))
    (queue : List (Literal ℕ)) : Prop where
  slacksSize : slacks.size = cArr.size
  maxSize : maxCoeffs.size = cArr.size
  maxBound : ∀ i (hi : i < cArr.size), ∀ t ∈ cArr[i].terms, t.1 ≤ maxCoeffs[i]'(maxSize ▸ hi)
  occBounds : ∀ l e, e ∈ (occ.getD l #[]).toList → e.1 < cArr.size
  occEq : ∀ l i (hi : i < cArr.size),
    occWeight (occ.getD l #[]).toList i =
      coeffSum (cArr[i].terms.filter fun t => Std.Internal.Sat.Literal.negate t.2 == l)
  slacksEq : ∀ i (hi : i < cArr.size), slacks[i]'(slacksSize ▸ hi) = slackPred P cArr[i]
  quiescent : ∀ i (hi : i < cArr.size),
    0 ≤ slacks[i]'(slacksSize ▸ hi) ∧
    ForcedOn trail cArr[i].terms (slacks[i]'(slacksSize ▸ hi))
  qinv : QueueInv cArr.toList P trail queue

private theorem checkAffected_go_spec {cArr : Array PBConstr} {slacks : Array ℤ}
    {maxCoeffs : Array ℕ} {es : Array (ℕ × ℕ)} {P : Literal ℕ → Bool}
    (hss : slacks.size = cArr.size) (hms : maxCoeffs.size = cArr.size)
    (hmb : ∀ i (hi : i < cArr.size), ∀ t ∈ cArr[i].terms, t.1 ≤ maxCoeffs[i]'(hms ▸ hi))
    (heb : ∀ e ∈ es.toList, e.1 < cArr.size)
    (hseq : ∀ i (hi : i < cArr.size), slacks[i]'(hss ▸ hi) = slackPred P cArr[i])
    (idx : ℕ) (trail : Std.HashSet (Literal ℕ)) (queue : List (Literal ℕ))
    (hq : QueueInv cArr.toList P trail queue) :
    match checkAffected.go cArr slacks maxCoeffs es idx trail queue with
    | none => ∃ ci, ∃ hci : ci < cArr.size, slacks[ci]'(hss ▸ hci) < 0
    | some tq =>
      QueueInv cArr.toList P tq.trail tq.queue ∧
      (∀ l, trail.contains l = true → tq.trail.contains l = true) ∧
      ∀ (j : ℕ), idx ≤ j → ∀ (hje : j < es.size),
        let ci := es[j].1
        have hci : ci < cArr.size := heb es[j] (Array.getElem_mem_toList hje)
        0 ≤ slacks[ci]'(hss ▸ hci) ∧
        ForcedOn tq.trail cArr[ci].terms (slacks[ci]'(hss ▸ hci)) := by
  rw [checkAffected.go]
  by_cases hlt : idx < es.size
  · have hci : es[idx].1 < cArr.size := heb es[idx] (Array.getElem_mem_toList hlt)
    simp only [hlt, ↓reduceDIte, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hci,
      Array.getElem?_eq_getElem (hss ▸ hci), Array.getElem?_eq_getElem (hms ▸ hci),
      Option.getD_some]
    by_cases hneg : slacks[es[idx].1]'(hss ▸ hci) < 0
    · simpa only [hneg, ↓reduceIte] using ⟨es[idx].1, hci, hneg⟩
    · simp only [hneg, ↓reduceIte]
      obtain ⟨hq1, hgrow1, hfor1⟩ := scanTerms_if_spec (Array.getElem_mem_toList hci) (hseq _ hci)
        (hmb _ hci) trail queue hq
      have ih := checkAffected_go_spec hss hms hmb heb hseq (idx + 1) _ _ hq1
      rcases hrec : checkAffected.go cArr slacks maxCoeffs es (idx + 1) _ _ with _ | tq
      · simpa [hrec] using ih
      · exact ⟨(hrec ▸ ih).1, fun l hl => (hrec ▸ ih).2.1 l (hgrow1 l hl), fun j hj hje =>
          (Nat.eq_or_lt_of_le hj).elim
            (fun h => h ▸ ⟨not_lt.1 hneg, ForcedOn.mono hfor1 (hrec ▸ ih).2.1⟩)
            fun hjlt => (hrec ▸ ih).2.2 j hjlt hje⟩
  · simpa only [hlt, ↓reduceDIte] using ⟨hq, fun _ h => h, fun j hj hje => by omega⟩
termination_by es.size - idx

private theorem propLoop_spec (cArr : Array PBConstr) (maxCoeffs : Array ℕ) (occ : OccMap) :
    ∀ (fuel : ℕ) (P : Literal ℕ → Bool) (slacks : Array ℤ) (trail : Std.HashSet (Literal ℕ))
      (queue : List (Literal ℕ)),
      PropInv cArr maxCoeffs occ P slacks trail queue →
      remTerms cArr.toList P ≤ fuel →
      (propLoop cArr maxCoeffs occ fuel slacks trail queue = true ↔ ¬ ∃ T, Closed cArr.toList T)
  | _, P, slacks, trail, [], hinv, _ => by
    simp only [propLoop, Bool.false_eq_true, false_iff, Classical.not_not]
    refine ⟨fun l => trail.contains l, fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
    have hpeq : ∀ l, trail.contains l = P l := fun l => by grind [hinv.qinv.part l]
    simpa only [Array.getElem_toList, hinv.slacksEq i (by simpa using hi), slackPred, hpeq,
      ForcedOn] using hinv.quiescent i (by simpa using hi)
  | 0, P, _, trail, l :: _, hinv, hrem => by
    obtain ⟨c, hc, t, ht, rfl⟩ :=
      hinv.qinv.inLits l ((hinv.qinv.part l).2 (Or.inr List.mem_cons_self))
    exact absurd hrem <| Nat.not_le.2 <| List.length_pos_of_mem <|
      List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨c, hc, ht⟩,
        by simp [hinv.qinv.fresh t.2 List.mem_cons_self]⟩
  | fuel + 1, P, slacks, trail, l :: rest, hinv, hrem => by
    let P' : Literal ℕ → Bool := fun x => (l == x) || P x
    let es := occ.getD l #[]
    let slacks' := subSlacks es slacks
    have hss : slacks'.size = cArr.size := (size_subSlacks es slacks).trans hinv.slacksSize
    have hslEq' : ∀ i (hi : i < cArr.size), slacks'[i]'(hss ▸ hi) = slackPred P' cArr[i] :=
      fun i hi => by rw [subSlacks_getElem es slacks i (hinv.slacksSize ▸ hi), hinv.slacksEq i hi,
        hinv.occEq l i hi, slackPred_insert (hinv.qinv.fresh l List.mem_cons_self)]
    have hqrest : QueueInv cArr.toList P' trail rest :=
      ⟨fun x => by grind [hinv.qinv.part x],
       fun x hx => by grind [(List.nodup_cons.1 hinv.qinv.nodup).1,
         hinv.qinv.fresh x (List.mem_cons_of_mem _ hx)],
       (List.nodup_cons.1 hinv.qinv.nodup).2, hinv.qinv.inLits, hinv.qinv.sound⟩
    have hca := checkAffected_go_spec hss hinv.maxSize hinv.maxBound (hinv.occBounds l) hslEq'
      0 trail rest hqrest
    simp only [propLoop, checkAffected]
    rcases hres : checkAffected.go cArr slacks' maxCoeffs es 0 trail rest with _ | tq
    · obtain ⟨ci, hci, hneg⟩ := hres ▸ hca
      refine ⟨fun _ ⟨T, hT⟩ => ?_, fun _ => rfl⟩
      grind [hslEq' ci hci, (hT cArr[ci] (Array.getElem_mem_toList hci)).1,
        slackPred_anti (c := cArr[ci]) fun x hx =>
          hqrest.sound T hT x ((hqrest.part x).2 (Or.inl hx))]
    · obtain ⟨hq', hgrow, hvis⟩ := hres ▸ hca
      have hlt : remTerms cArr.toList P' < remTerms cArr.toList P :=
        let ⟨c₀, hc₀, t₀, ht₀, hl₀⟩ :=
          hinv.qinv.inLits l ((hinv.qinv.part l).2 (Or.inr List.mem_cons_self))
        remTerms_lt (fun x hx => by simp [P', hx])
          ⟨c₀, hc₀, t₀, ht₀, hl₀ ▸ hinv.qinv.fresh l List.mem_cons_self, by simp [P', hl₀]⟩
      refine propLoop_spec cArr maxCoeffs occ fuel P' slacks' tq.trail tq.queue
        ⟨hss, hinv.maxSize, hinv.maxBound, hinv.occBounds, hinv.occEq, hslEq', fun i hi => ?_, hq'⟩
        (by omega)
      by_cases hm : ∃ a, (i, a) ∈ es.toList
      · obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.1 hm.choose_spec
        simpa only [show ((occ.getD l #[])[j]'(by simpa [es] using hj)).1 = i from
          congrArg Prod.fst hje] using hvis j (Nat.zero_le _) (by simpa [es] using hj)
      · have hseq : slacks'[i]'(hss ▸ hi) = slacks[i]'(hinv.slacksSize ▸ hi) := by
          rw [subSlacks_getElem es slacks i (hinv.slacksSize ▸ hi), occWeight,
            List.filter_eq_nil_iff.2 fun _ _ => by grind]
          simp
        exact ⟨hseq ▸ (hinv.quiescent i hi).1, hseq ▸ ForcedOn.mono (hinv.quiescent i hi).2 hgrow⟩

private structure InitInv (cArr : Array PBConstr) (i : ℕ) (slacks : Array ℤ)
    (maxCoeffs : Array ℕ) (occ : OccMap) (trail : Std.HashSet (Literal ℕ))
    (queue : List (Literal ℕ)) (totalTerms : ℕ) : Prop where
  le : i ≤ cArr.size
  slacksSize : slacks.size = i
  maxSize : maxCoeffs.size = i
  maxBound : ∀ j (hj : j < i), ∀ t ∈ (cArr[j]'(hj.trans_le le)).terms,
    t.1 ≤ maxCoeffs[j]'(maxSize ▸ hj)
  occBounds : ∀ l e, e ∈ (occ.getD l #[]).toList → e.1 < cArr.size
  occEq : ∀ l j (hj : j < cArr.size),
    occWeight (occ.getD l #[]).toList j =
      if j < i then
        coeffSum (cArr[j].terms.filter fun t => Std.Internal.Sat.Literal.negate t.2 == l)
      else 0
  slacksEq : ∀ j (hj : j < i),
    slacks[j]'(slacksSize ▸ hj) = slackPred (fun _ => false) (cArr[j]'(hj.trans_le le))
  quiescent : ∀ j (hj : j < i),
    0 ≤ slacks[j]'(slacksSize ▸ hj) ∧
    ForcedOn trail (cArr[j]'(hj.trans_le le)).terms (slacks[j]'(slacksSize ▸ hj))
  qinv : QueueInv cArr.toList (fun _ => false) trail queue
  termsEq : totalTerms = ((cArr.toList.take i).map (·.terms.length)).sum

private theorem initLoop_push_inv {cArr : Array PBConstr} {i : ℕ} (hi : i < cArr.size)
    {slacks : Array ℤ} {maxCoeffs : Array ℕ} {occ : OccMap}
    {trail : Std.HashSet (Literal ℕ)} {queue : List (Literal ℕ)} {totalTerms : ℕ}
    (hinv : InitInv cArr i slacks maxCoeffs occ trail queue totalTerms)
    {acc : IndexAcc} (hmax : ∀ t ∈ cArr[i].terms, t.1 ≤ acc.maxC)
    (hlen : acc.len = 0 + cArr[i].terms.length)
    (hb' : ∀ l e, e ∈ (acc.occ.getD l #[]).toList → e.1 < cArr.size)
    (hw' : ∀ l j, occWeight (acc.occ.getD l #[]).toList j =
      occWeight (occ.getD l #[]).toList j +
        if i = j then coeffSum (cArr[i].terms.filter fun t =>
          Std.Internal.Sat.Literal.negate t.2 == l) else 0)
    (hsEq : (acc.sum : ℤ) - cArr[i].degree = slackPred (fun _ => false) cArr[i])
    (hneg : ¬ (acc.sum : ℤ) - cArr[i].degree < 0) {tq : TrailQueue}
    (htq : QueueInv cArr.toList (fun _ => false) tq.trail tq.queue ∧
      (∀ l, trail.contains l = true → tq.trail.contains l = true) ∧
      ForcedOn tq.trail cArr[i].terms ((acc.sum : ℤ) - cArr[i].degree)) :
    InitInv cArr (i + 1) (slacks.push ((acc.sum : ℤ) - cArr[i].degree))
      (maxCoeffs.push acc.maxC) acc.occ tq.trail tq.queue (totalTerms + acc.len) :=
  ⟨hi, by simp [hinv.slacksSize], by simp [hinv.maxSize],
   fun j hj t ht => by
     rw [Array.getElem_push]
     split <;> first | exact hinv.maxBound j (hinv.maxSize ▸ ‹_›) t ht | grind [hinv.maxSize],
   hb',
   fun l j hj => by grind [hw' l j, hinv.occEq l j hj],
   fun j hj => by
     rw [Array.getElem_push]
     split <;> first | exact hinv.slacksEq j (hinv.slacksSize ▸ ‹_›) | grind [hinv.slacksSize],
   fun j hj => by
     rw [Array.getElem_push]
     split
     · exact ⟨(hinv.quiescent j (hinv.slacksSize ▸ ‹_›)).1,
         ForcedOn.mono (hinv.quiescent j (hinv.slacksSize ▸ ‹_›)).2 htq.2.1⟩
     · obtain rfl : j = i := by grind [hinv.slacksSize]
       exact ⟨not_lt.1 hneg, htq.2.2⟩,
   htq.1, by
     rw [List.take_succ_eq_append_getElem (by simpa using hi)]
     simp [hinv.termsEq, hlen]⟩

private theorem initLoop_spec (cArr : Array PBConstr) (i : ℕ) (slacks : Array ℤ)
    (maxCoeffs : Array ℕ) (occ : OccMap) (trail : Std.HashSet (Literal ℕ))
    (queue : List (Literal ℕ)) (totalTerms : ℕ)
    (hinv : InitInv cArr i slacks maxCoeffs occ trail queue totalTerms) :
    match initLoop cArr i slacks maxCoeffs occ trail queue totalTerms with
    | none => ¬ ∃ T, Closed cArr.toList T
    | some st =>
      PropInv cArr st.maxCoeffs st.occ (fun _ => false) st.slacks st.trail st.queue ∧
      remTerms cArr.toList (fun _ => false) ≤ st.totalTerms := by
  rw [initLoop]
  by_cases hi : i < cArr.size
  · simp only [hi, ↓reduceDIte]
    set acc := indexTerms i cArr[i].terms 0 0 0 occ
    obtain ⟨hsum, hmax, _, hlen, hb', hw'⟩ :=
      indexTerms_spec i cArr.size hi cArr[i].terms 0 0 0 occ hinv.occBounds
    have hsEq : (acc.sum : ℤ) - cArr[i].degree = slackPred (fun _ => false) cArr[i] := by
      simp [slackPred, acc, hsum]
    by_cases hneg : (acc.sum : ℤ) - cArr[i].degree < 0
    · simp only [hneg, ↓reduceIte]
      rintro ⟨T, hT⟩
      have := (hT cArr[i] (Array.getElem_mem_toList hi)).1
      grind [slackPred_anti (T₁ := fun _ => false) (T₂ := T) (c := cArr[i]) (fun _ h => nomatch h)]
    · simp only [hneg, ↓reduceIte]
      exact initLoop_spec cArr (i + 1) _ _ _ _ _ _
        (initLoop_push_inv hi hinv hmax hlen hb' hw' hsEq hneg
          (scanTerms_if_spec (Array.getElem_mem_toList hi) hsEq hmax trail queue hinv.qinv))
  · obtain rfl : i = cArr.size := Nat.le_antisymm hinv.le (Nat.not_lt.1 hi)
    simp only [hi, ↓reduceDIte]
    exact ⟨⟨hinv.slacksSize, hinv.maxSize, hinv.maxBound, hinv.occBounds,
      fun l j hj => by simpa [hj] using hinv.occEq l j hj,
      hinv.slacksEq, hinv.quiescent, hinv.qinv⟩,
      by simp [remTerms, hinv.termsEq, List.take_of_length_le]⟩
termination_by cArr.size - i

private theorem rupSearchArr_eq_true_iff (cArr : Array PBConstr) :
    rupSearchArr cArr = true ↔ ¬ ∃ T, Closed cArr.toList T := by
  have hspec := initLoop_spec cArr 0 (Array.emptyWithCapacity cArr.size)
    (Array.emptyWithCapacity cArr.size) (Std.HashMap.emptyWithCapacity cArr.size)
    (Std.HashSet.emptyWithCapacity 16) [] 0
    ⟨Nat.zero_le _, by simp, by simp, fun _ hj => by omega, fun _ _ he => by simp at he,
     fun _ _ _ => by simp [occWeight], fun _ hj => by omega, fun _ hj => by omega,
     ⟨fun _ => by simp, (fun _ hl => nomatch hl), List.nodup_nil,
      fun _ hl => by simp at hl, fun _ _ _ hl => by simp at hl⟩, by simp⟩
  unfold rupSearchArr
  cases hres : initLoop cArr 0 _ _ _ _ _ _ with
  | none =>
    rw [hres] at hspec
    exact ⟨fun _ => hspec, fun _ => rfl⟩
  | some st =>
    rw [hres] at hspec
    exact propLoop_spec cArr st.maxCoeffs st.occ st.totalTerms (fun _ => false)
      st.slacks st.trail st.queue hspec.1 hspec.2

/-- Unconditional `@[csimp]` equivalence between `Cslib.Logic.PL.VeriPB.rupSearch` and its
compiled indexed-propagation backend `Cslib.Logic.PL.VeriPB.rupSearchImpl`. -/
@[csimp] theorem rupSearch_eq_rupSearchImpl : @rupSearch = @rupSearchImpl := by
  funext db c
  rw [Bool.eq_iff_iff, rupSearch_eq_true_iff, rupSearchImpl, rupSearchArr_eq_true_iff]
  simp

theorem rupHints_sound {σ : ℕ → Bool} {db : List (ℕ × PBConstr)} {neg : PBConstr}
    (hdb : AllHold σ db) (hneg : neg.Holds σ) :
    ∀ (hs : List Hint) (ρ : List (Literal ℕ)), Consistent σ ρ → rupHints db neg hs ρ = false
  | [], _, _ => rfl
  | h :: hs, ρ, hρ => by
    unfold rupHints
    rcases hcm : resolve db neg h with _ | c
    · rfl
    · obtain ⟨ρ', hp, hρ'⟩ := propagate_sound hρ (by
        cases h <;> first | exact Option.some.inj hcm ▸ hneg | exact hdb.lookup hcm)
      simpa only [hp] using rupHints_sound hdb hneg hs ρ' hρ'

theorem propRound_sound {σ : ℕ → Bool} :
    ∀ (cs : List PBConstr) (ρ : List (Literal ℕ)), (∀ c ∈ cs, c.Holds σ) → Consistent σ ρ →
      ∃ ρ', propRound cs ρ = some ρ' ∧ Consistent σ ρ'
  | [], ρ, _, hρ => ⟨ρ, rfl, hρ⟩
  | c :: cs, ρ, hcs, hρ =>
    let ⟨ρ', hp, hρ'⟩ := propagate_sound hρ (hcs c List.mem_cons_self)
    let ⟨ρ'', hr, hρ''⟩ := propRound_sound cs ρ' (fun _ hc => hcs _ (List.mem_cons_of_mem _ hc)) hρ'
    ⟨ρ'', by simp [propRound, hp, hr], hρ''⟩

theorem rupFix_sound {σ : ℕ → Bool} {cs : List PBConstr} (hcs : ∀ c ∈ cs, c.Holds σ) :
    ∀ (fuel : ℕ) (ρ : List (Literal ℕ)), Consistent σ ρ → rupFix cs fuel ρ = false
  | 0, _, _ => rfl
  | fuel + 1, ρ, hρ => by
    obtain ⟨ρ', hp, hρ'⟩ := propRound_sound cs ρ hcs hρ
    simp only [rupFix, hp]
    split <;> first | rfl | exact rupFix_sound hcs fuel ρ' hρ'

/-- **RUP is sound**: a constraint accepted by RUP holds wherever the database does. -/
theorem rup_sound {σ : ℕ → Bool} {db : List (ℕ × PBConstr)} {c : PBConstr}
    {hs : List Hint} (hdb : AllHold σ db) (h : rup db c hs = true) : c.Holds σ := by
  by_contra hc
  simp [rup, rupHints_sound hdb ((holds_negate σ c).mpr hc) hs [] (List.forall_mem_nil _)] at h

theorem rupSearch_sound {σ : ℕ → Bool} {db : List (ℕ × PBConstr)} {c : PBConstr}
    (hdb : AllHold σ db) (h : rupSearch db c = true) : c.Holds σ := by
  by_contra hc
  have hcs : ∀ c' ∈ c.negate :: db.map (·.2), c'.Holds σ :=
    List.forall_mem_cons.2 ⟨(holds_negate σ c).mpr hc, List.forall_mem_map.2 hdb⟩
  simp [rupSearch, rupFix_sound hcs _ [] (List.forall_mem_nil _)] at h

/-! ### Cutting planes in reverse Polish notation -/

/-- An operation of a `pol` step. The number operand of `*` and `d` is written into the
operation. -/
inductive PolOp where
  /-- Push the constraint with this number. -/
  | id (n : ℕ)
  /-- Push the literal axiom `ℓ ≥ 0`. -/
  | lit (l : Literal ℕ)
  /-- `+`: add the top two constraints. -/
  | add
  /-- `k *`: multiply the top constraint by `k`, which must be positive. -/
  | mul (k : ℕ)
  /-- `k d`: divide the top constraint by `k`, rounding up; `k` must be positive. -/
  | div (k : ℕ)
  /-- `s`: saturate the top constraint. -/
  | sat
  /-- `x w`: weaken the top constraint on the variable `x`. -/
  | weaken (v : ℕ)
  deriving @[expose] DecidableEq, Repr

/-- Run the operations of a `pol` step on a stack of constraints, top first. A missing operand,
an unknown constraint number, or a multiplication or division by `0` fails. -/
@[expose] def polEval (db : List (ℕ × PBConstr)) :
    List PolOp → List PBConstr → Option (List PBConstr)
  | [], st => some st
  | .id n :: ops, st => (lookup db n).bind fun c => polEval db ops (c :: st)
  | .lit l :: ops, st => polEval db ops (litAxiom l :: st)
  | .add :: ops, c₂ :: c₁ :: st => polEval db ops (c₁.add c₂ :: st)
  | .mul (k + 1) :: ops, c :: st => polEval db ops (c.mul (k + 1) :: st)
  | .div (k + 1) :: ops, c :: st => polEval db ops (c.div (k + 1) :: st)
  | .sat :: ops, c :: st => polEval db ops (c.saturate :: st)
  | .weaken v :: ops, c :: st => polEval db ops (c.weaken v :: st)
  | _, _ => none

theorem polEval_sound {σ : ℕ → Bool} {db : List (ℕ × PBConstr)} (hdb : AllHold σ db) :
    ∀ (ops : List PolOp) (st st' : List PBConstr), (∀ c ∈ st, c.Holds σ) →
      polEval db ops st = some st' → ∀ c ∈ st', c.Holds σ := by
  intro ops st st'
  have pop {c : PBConstr} {l : List PBConstr} (f : PBConstr → PBConstr)
      (hf : c.Holds σ → (f c).Holds σ) (h : ∀ d ∈ c :: l, d.Holds σ) : ∀ d ∈ f c :: l, d.Holds σ :=
    List.forall_mem_cons.2 ⟨hf (List.forall_mem_cons.1 h).1, (List.forall_mem_cons.1 h).2⟩
  fun_induction polEval db ops st with
  | case1 => exact fun hst h => Option.some.inj h ▸ hst
  | case2 _ _ _ ih =>
    exact fun hst h => (Option.bind_eq_some_iff.1 h).elim fun c ⟨hc, h⟩ =>
      ih c (List.forall_mem_cons.2 ⟨hdb.lookup hc, hst⟩) h
  | case3 l _ _ ih => exact fun hst => ih (List.forall_mem_cons.2 ⟨holds_litAxiom σ l, hst⟩)
  | case4 _ c₂ _ _ ih =>
    exact fun hst =>
      ih (pop (·.add c₂) (·.add (List.forall_mem_cons.1 hst).1) (List.forall_mem_cons.1 hst).2)
  | case5 k _ _ _ ih => exact fun hst => ih (pop _ (·.mul (k + 1)) hst)
  | case6 k _ _ _ ih => exact fun hst => ih (pop _ (·.div (k + 1)) hst)
  | case7 _ _ _ ih => exact fun hst => ih (pop _ Holds.saturate hst)
  | case8 v _ _ _ ih => exact fun hst => ih (pop _ (·.weaken v) hst)
  | case9 => exact fun _ h => nomatch h

/-! ### Subproofs by contradiction -/

/-- **A scoped subproof by contradiction** of `G`, the subproof given by its runner `run`: the
negation of `G` takes the number `n`, the subproof runs from the database extended by it, and its
result must name a contradiction `q`. Returns the next number after the subproof; the subproof's
constraints are dropped. Used by `pbc` and by the `proofgoal` blocks of `red`. -/
@[expose] def subproofRefutes (run : List (ℕ × PBConstr) → ℕ → Option (List (ℕ × PBConstr) × ℕ))
    (db : List (ℕ × PBConstr)) (n : ℕ) (G : PBConstr) (q : ℕ) : Option ℕ :=
  match run ((n, G.negate) :: db) (n + 1) with
  | some (db', n') => if namesContra db' q then some n' else none
  | none => none

/-- **A scoped subproof by contradiction is sound**: if the runner keeps every solution of the
extended database, `G` holds under every solution of the database. -/
theorem holds_of_subproofRefutes {σ : ℕ → Bool}
    {run : List (ℕ × PBConstr) → ℕ → Option (List (ℕ × PBConstr) × ℕ)}
    {db : List (ℕ × PBConstr)} {n n' : ℕ} {G : PBConstr} {q : ℕ}
    (hrun : ∀ db' n'', AllHold σ ((n, G.negate) :: db) →
      run ((n, G.negate) :: db) (n + 1) = some (db', n'') → AllHold σ db')
    (hdb : AllHold σ db) (h : subproofRefutes run db n G q = some n') : G.Holds σ := by
  by_contra hG
  rcases hr : run ((n, G.negate) :: db) (n + 1) with _ | ⟨db', n''⟩ <;>
    simp [subproofRefutes, hr] at h
  simp [(hrun _ _ (List.forall_mem_cons.2 ⟨(holds_negate σ G).2 hG, hdb⟩) hr).not_namesContra] at h

/-! ### Steps and proofs -/

/-- A step of a kernel proof. -/
inductive Step where
  /-- `pol ops;`: a cutting-planes derivation, which must leave exactly one constraint. -/
  | pol (ops : List PolOp)
  /-- `rup C : hints;`. -/
  | rup (c : PBConstr) (hints : List Hint)
  /-- `rup C;` without hints: an extension outside the kernel format, checked by propagating the
  whole database (`Cslib.Logic.PL.VeriPB.rupSearch`). -/
  | rupSearch (c : PBConstr)
  /-- `pbc C : subproof … qed : n;`: the subproof starts from the negation of `C` and must
  derive the contradiction numbered `n`. -/
  | pbc (c : PBConstr) (sub : List Step) (qed : ℕ)
  /-- `del id ids;`: delete the constraints with these distinct numbers, each of which must be in
  the database. This untyped deletion is `del id` of the augmented format and takes no number; it
  only enlarges the set of solutions of the database. -/
  | del (ids : List ℕ)
  deriving Repr

mutual

/-- Run one step on the database `db`, whose next number is `n`. -/
@[expose] def runStep (db : List (ℕ × PBConstr)) (n : ℕ) : Step → Option (List (ℕ × PBConstr) × ℕ)
  | .pol ops =>
    match polEval db ops [] with
    | some [c] => some ((n, c) :: db, n + 1)
    | _ => none
  | .rup c hs => if rup db c hs then some ((n, c.normalize) :: db, n + 1) else none
  | .rupSearch c => if rupSearch db c then some ((n, c.normalize) :: db, n + 1) else none
  | .pbc c sub q =>
    (subproofRefutes (fun db n => runSteps db n sub) db n c q).map
      fun n' => ((n', c.normalize) :: db, n' + 1)
  | .del ids =>
    if decide ids.Nodup && ids.all (fun i => (lookup db i).isSome) then
      some (db.filter fun e => !ids.contains e.1, n)
    else none

/-- Run the steps in order. -/
@[expose] def runSteps (db : List (ℕ × PBConstr)) (n : ℕ) :
    List Step → Option (List (ℕ × PBConstr) × ℕ)
  | [] => some (db, n)
  | s :: ss =>
    match runStep db n s with
    | some (db', n') => runSteps db' n' ss
    | none => none

end

/-- A kernel proof of `UNSAT`: its steps, and the number of the contradiction named by
`conclusion UNSAT : n;`. -/
structure Proof where
  /-- The steps. -/
  steps : List Step
  /-- The number of the contradiction. -/
  conclusion : ℕ
  deriving Repr

/-- The database of a formula: its constraints numbered from `1`, normalized. -/
@[expose] def initDb (F : List PBConstr) : List (ℕ × PBConstr) :=
  F.zipIdx.map fun e => (e.2 + 1, e.1.normalize)

/-- **The checker**: run the steps from the formula and check that the conclusion names a
contradiction. -/
@[expose] def check (F : List PBConstr) (P : Proof) : Bool :=
  match runSteps (initDb F) (F.length + 1) P.steps with
  | some (db, _) => namesContra db P.conclusion
  | none => false

/-! ### Soundness -/

mutual

theorem runStep_sound {σ : ℕ → Bool} :
    ∀ (db : List (ℕ × PBConstr)) (n : ℕ) (s : Step) (db' : List (ℕ × PBConstr)) (n' : ℕ),
      AllHold σ db → runStep db n s = some (db', n') → AllHold σ db'
  | db, n, .pol ops, _, _, hdb, h => by
    rcases hp : polEval db ops [] with _ | (_ | ⟨c, _ | _⟩) <;>
      simp only [runStep, hp, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    exact h.1 ▸ List.forall_mem_cons.2 ⟨polEval_sound hdb ops [] _ (by simp) hp _ (by simp), hdb⟩
  | db, n, .rup c hs, _, _, hdb, h => by
    obtain ⟨hrup, rfl, -⟩ := by simpa [runStep] using h
    exact List.forall_mem_cons.2 ⟨(holds_normalize σ c).2 (rup_sound hdb hrup), hdb⟩
  | db, n, .rupSearch c, _, _, hdb, h => by
    obtain ⟨hrup, rfl, -⟩ := by simpa [runStep] using h
    exact List.forall_mem_cons.2 ⟨(holds_normalize σ c).2 (rupSearch_sound hdb hrup), hdb⟩
  | db, n, .pbc c sub q, _, _, hdb, h => by
    obtain ⟨_, hq, rfl, -⟩ := by simpa [runStep] using h
    exact List.forall_mem_cons.2 ⟨(holds_normalize σ c).2
      (holds_of_subproofRefutes (fun _ _ => runSteps_sound _ _ sub _ _) hdb hq), hdb⟩
  | db, n, .del ids, _, _, hdb, h => by
    obtain ⟨-, rfl, -⟩ := by simpa [runStep] using h
    exact fun e he => hdb e (List.mem_of_mem_filter he)

theorem runSteps_sound {σ : ℕ → Bool} :
    ∀ (db : List (ℕ × PBConstr)) (n : ℕ) (ss : List Step) (db' : List (ℕ × PBConstr)) (n' : ℕ),
      AllHold σ db → runSteps db n ss = some (db', n') → AllHold σ db'
  | _, _, [], _, _, hdb, h => by grind [runSteps]
  | db, n, s :: ss, db', n', hdb, h => by
    rcases hs : runStep db n s with _ | ⟨db₁, n₁⟩ <;> simp only [runSteps, hs, reduceCtorEq] at h
    exact runSteps_sound _ _ ss db' n' (runStep_sound db n s _ _ hdb hs) h

end

theorem allHold_initDb {σ : ℕ → Bool} {F : List PBConstr} (hF : ∀ c ∈ F, c.Holds σ) :
    AllHold σ (initDb F) := fun e he => by
  obtain ⟨⟨c, _⟩, hci, rfl⟩ := List.mem_map.mp he
  exact (holds_normalize σ c).2 (hF c (List.fst_mem_of_mem_zipIdx hci))

/-! ### Fresh numbers -/

/-- **The numbers of the database `db` are fresh from `n` on**: every number is below `n`, and no
two constraints share one. This is CakePB's `id_ok fml n`, with the distinctness that CakePB's
finite maps have built in. -/
structure IdOk (db : List (ℕ × PBConstr)) (n : ℕ) : Prop where
  /-- Every number is below `n`. -/
  lt : ∀ e ∈ db, e.1 < n
  /-- No two constraints share a number. -/
  nodup : (db.map (·.1)).Nodup

namespace IdOk

variable {db : List (ℕ × PBConstr)} {n : ℕ}

/-- Two constraints with the same number are the same. -/
theorem eq_of_mem (h : IdOk db n) {i : ℕ} {c c' : PBConstr} (hc : (i, c) ∈ db)
    (hc' : (i, c') ∈ db) : c = c' :=
  (Prod.ext_iff.1 (List.inj_on_of_nodup_map h.nodup hc hc' rfl)).2

/-- The numbers stay fresh from a later number on. -/
theorem mono (h : IdOk db n) {m : ℕ} (hm : n ≤ m) : IdOk db m :=
  ⟨fun e he => (h.lt e he).trans_le hm, h.nodup⟩

/-- A constraint numbered `m ≥ n` may join the database, and the numbers are fresh from `m + 1`
on. -/
theorem cons (h : IdOk db n) {m : ℕ} (hm : n ≤ m) (c : PBConstr) :
    IdOk ((m, c) :: db) (m + 1) :=
  ⟨fun e he => (List.mem_cons.1 he).elim (fun h' => h' ▸ Nat.lt_succ_self m)
      fun he => Nat.lt_succ_of_le ((h.lt e he).le.trans hm),
    List.nodup_cons.2 ⟨fun hm' => let ⟨e, he, h'⟩ := List.mem_map.1 hm'
      Nat.not_lt_of_ge (h' ▸ hm) (h.lt e he), h.nodup⟩⟩

/-- Deleting constraints keeps the numbers fresh. -/
theorem filter (h : IdOk db n) (p : ℕ × PBConstr → Bool) : IdOk (db.filter p) n :=
  ⟨fun e he => h.lt e (List.mem_of_mem_filter he), h.nodup.sublist (List.filter_sublist.map _)⟩

end IdOk

/-- The input database is numbered from `1` to the number of its constraints. -/
theorem idOk_initDb (F : List PBConstr) : IdOk (initDb F) (F.length + 1) :=
  have hmap : (initDb F).map (·.1) = List.range' 1 F.length :=
    List.ext_getElem (by simp [initDb]) fun i hi _ => by simp [initDb, Nat.add_comm]
  ⟨fun e he => by grind [List.mem_range'_1.1 (hmap ▸ List.mem_map_of_mem (f := Prod.fst) he)],
    hmap ▸ List.nodup_range'⟩

/-- **The shape of a successful step on the database `db`, whose next number is `n`**: which
constraint it adds, at which number, and what it deletes. Each addition puts its constraint in
front and continues from the number after it: `pol`, `rup` and `rupSearch` at `n`, and `pbc` at
some number `m > n`. `rup`, `rupSearch` and `pbc` add their stated constraint, normalized; for
`pol` the relation records only that one constraint is added, not which. A deletion `del ids`
drops the constraints numbered in `ids` and keeps the next number. The relation does not record
that a step's check passed, nor, for `pbc`, which number its subproof stops at: any `m > n` is
allowed. `Cslib.Logic.PL.VeriPB.runStep_effect` shows that a successful `runStep` has this
shape, taking `m` from the counter at which the subproof of a `pbc` step stops, above `n` since
the negated constraint takes `n`. -/
inductive StepEffect (db : List (ℕ × PBConstr)) (n : ℕ) :
    Step → List (ℕ × PBConstr) → ℕ → Prop where
  /-- `pol ops` adds the constraint `c` that its derivation leaves, at `n`. -/
  | pol {ops : List PolOp} (c : PBConstr) : StepEffect db n (.pol ops) ((n, c) :: db) (n + 1)
  /-- `rup c hs` adds `c` at `n`. -/
  | rup {c : PBConstr} {hs : List Hint} :
      StepEffect db n (.rup c hs) ((n, c.normalize) :: db) (n + 1)
  /-- `rupSearch c` adds `c` at `n`. -/
  | rupSearch {c : PBConstr} :
      StepEffect db n (.rupSearch c) ((n, c.normalize) :: db) (n + 1)
  /-- `pbc c sub q` adds `c`, normalized, at some number `m > n`; `m` does not depend on
  `sub`. -/
  | pbc {c : PBConstr} {sub : List Step} {q m : ℕ} (hm : n < m) :
      StepEffect db n (.pbc c sub q) ((m, c.normalize) :: db) (m + 1)
  /-- `del ids` drops the constraints numbered in `ids`. -/
  | del (ids : List ℕ) : StepEffect db n (.del ids) (db.filter fun e => !ids.contains e.1) n

namespace StepEffect

variable {db db' : List (ℕ × PBConstr)} {n n' : ℕ} {s : Step}

/-- A step only advances the numbering. -/
theorem le (h : StepEffect db n s db' n') : n ≤ n' := by
  cases h with
  | pbc hm => exact hm.le.trans (Nat.le_succ _)
  | del => exact le_rfl
  | _ => exact Nat.le_succ n

/-- A step keeps the numbers fresh. -/
theorem idOk (h : StepEffect db n s db' n') (hid : IdOk db n) : IdOk db' n' := by
  cases h with
  | pbc hm => exact hid.cons hm.le _
  | del => exact hid.filter _
  | _ => exact hid.cons le_rfl _

/-- A step keeps every constraint whose number it does not delete. -/
theorem mem (h : StepEffect db n s db' n') {e : ℕ × PBConstr} (he : e ∈ db)
    (hd : ∀ ids, s = .del ids → ids.contains e.1 = false) : e ∈ db' := by
  cases h <;> simp_all

end StepEffect

mutual

/-- **The effect of a successful step** (`Cslib.Logic.PL.VeriPB.StepEffect`). For `pbc`, the
number of the added constraint is the counter at which the successful subproof stops. -/
theorem runStep_effect :
    ∀ (db : List (ℕ × PBConstr)) (n : ℕ) (s : Step) (db' : List (ℕ × PBConstr)) (n' : ℕ),
      runStep db n s = some (db', n') → StepEffect db n s db' n'
  | db, _, .pol ops, _, _, h => by
    rcases hp : polEval db ops [] with _ | (_ | ⟨c, _ | _⟩) <;>
      simp only [runStep, hp, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    exact h.1 ▸ h.2 ▸ .pol c
  | _, _, .rup _ _, _, _, h => by
    obtain ⟨-, rfl, rfl⟩ := by simpa [runStep] using h
    exact .rup
  | _, _, .rupSearch _, _, _, h => by
    obtain ⟨-, rfl, rfl⟩ := by simpa [runStep] using h
    exact .rupSearch
  | db, n, .pbc c sub q, _, _, h => by
    obtain ⟨n'', hq, rfl, rfl⟩ := by simpa [runStep] using h
    rcases hr : runSteps ((n, c.negate) :: db) (n + 1) sub with _ | ⟨db₁, n₁⟩ <;>
      simp only [subproofRefutes, hr, reduceCtorEq] at hq
    obtain ⟨-, rfl⟩ := by simpa using hq
    exact .pbc (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (runSteps_le _ _ sub _ _ hr))
  | _, _, .del ids, _, _, h => by
    obtain ⟨-, rfl, rfl⟩ := by simpa [runStep] using h
    exact .del ids

/-- Steps only advance the numbering. -/
theorem runSteps_le :
    ∀ (db : List (ℕ × PBConstr)) (n : ℕ) (ss : List Step) (db' : List (ℕ × PBConstr)) (n' : ℕ),
      runSteps db n ss = some (db', n') → n ≤ n'
  | _, _, [], _, _, h => by grind [runSteps]
  | db, n, s :: ss, db', n', h => by
    rcases hs : runStep db n s with _ | ⟨db₁, n₁⟩ <;> simp only [runSteps, hs, reduceCtorEq] at h
    exact (runStep_effect db n s _ _ hs).le.trans (runSteps_le _ _ ss db' n' h)

end

/-- A step only advances the numbering. -/
theorem runStep_le (db : List (ℕ × PBConstr)) (n : ℕ) (s : Step) (db' : List (ℕ × PBConstr))
    (n' : ℕ) (h : runStep db n s = some (db', n')) : n ≤ n' :=
  (runStep_effect db n s db' n' h).le

/-- **A step keeps the numbers fresh**: a new constraint takes a number from `n` on. -/
theorem IdOk.runStep {db db' : List (ℕ × PBConstr)} {n n' : ℕ} {s : Step} (h : IdOk db n)
    (hs : runStep db n s = some (db', n')) : IdOk db' n' :=
  (runStep_effect _ _ _ _ _ hs).idOk h

/-- **Soundness of the checker**: a formula with a checked proof of `UNSAT` has no solution. -/
theorem not_satisfiable_of_check {F : List PBConstr} {P : Proof} (h : check F P = true)
    (σ : ℕ → Bool) : ¬ ∀ c ∈ F, c.Holds σ := fun hF => by
  rcases hr : runSteps (initDb F) (F.length + 1) P.steps with _ | ⟨db, _⟩ <;> simp [check, hr] at h
  simp [(runSteps_sound _ _ _ _ _ (allHold_initDb hF) hr).not_namesContra] at h

/-- **Soundness for CNF**: a CNF whose clauses, as pseudo-Boolean constraints, have a checked
proof of `UNSAT` is unsatisfiable. -/
theorem not_satisfiable_cnf_of_check {φ : CNF ℕ} {P : Proof}
    (h : check (φ.map Clause.toPB) P = true) : ¬ φ.Satisfiable := fun ⟨σ, hσ⟩ =>
  not_satisfiable_of_check h σ (List.forall_mem_map.2 fun cl hcl =>
    (Clause.holds_toPB_iff σ cl).2 ((CNF.eval_eq_true_iff σ φ).1 hσ cl hcl))

/-! ### Compiled hash-indexed backend for `check` -/

private abbrev DbMap := Std.HashMap ℕ PBConstr

private def initDbMapLoop (i : ℕ) : List PBConstr → DbMap → DbMap
  | [], m => m
  | c :: cs, m => initDbMapLoop (i + 1) cs (m.insert i c.normalize)

private def initDbMap (F : List PBConstr) : DbMap :=
  initDbMapLoop 1 F (Std.HashMap.emptyWithCapacity F.length)

private def polEvalMap (m : DbMap) : List PolOp → List PBConstr → Option (List PBConstr)
  | [], st => some st
  | .id n :: ops, st => (m[n]?).bind fun c => polEvalMap m ops (c :: st)
  | .lit l :: ops, st => polEvalMap m ops (litAxiom l :: st)
  | .add :: ops, c₂ :: c₁ :: st => polEvalMap m ops (c₁.add c₂ :: st)
  | .mul (k + 1) :: ops, c :: st => polEvalMap m ops (c.mul (k + 1) :: st)
  | .div (k + 1) :: ops, c :: st => polEvalMap m ops (c.div (k + 1) :: st)
  | .sat :: ops, c :: st => polEvalMap m ops (c.saturate :: st)
  | .weaken v :: ops, c :: st => polEvalMap m ops (c.weaken v :: st)
  | _, _ => none

private def slackTrail (T : Std.HashSet (Literal ℕ)) : List (ℕ × Literal ℕ) → ℕ → ℕ
  | [], acc => acc
  | (a, lit) :: ts, acc =>
    if T.contains (Std.Internal.Sat.Literal.negate lit) then slackTrail T ts acc
    else slackTrail T ts (acc + a)

private def collectForced (T : Std.HashSet (Literal ℕ)) (s : ℤ) :
    List (ℕ × Literal ℕ) → List (Literal ℕ) → List (Literal ℕ)
  | [], acc => acc
  | (a, lit) :: ts, acc =>
    if !T.contains (Std.Internal.Sat.Literal.negate lit) && !T.contains lit && s < (a : ℤ) then
      collectForced T s ts (lit :: acc)
    else collectForced T s ts acc

private def propagateTrail (T : Std.HashSet (Literal ℕ)) (c : PBConstr) :
    Option (Std.HashSet (Literal ℕ)) :=
  let s : ℤ := (slackTrail T c.terms 0 : ℤ) - c.degree
  if s < 0 then none
  else some (T.insertMany (collectForced T s c.terms []))

private def rupHintsMap (m : DbMap) (neg : PBConstr) :
    List Hint → Std.HashSet (Literal ℕ) → Bool
  | [], _ => false
  | h :: hs, T =>
    match (match h with | .neg => some neg | .id n => m[n]?) with
    | none => false
    | some c =>
      match propagateTrail T c with
      | none => true
      | some T' => rupHintsMap m neg hs T'

private def delCheck (m : DbMap) : List ℕ → Std.HashSet ℕ → Bool
  | [], _ => true
  | i :: is, seen =>
    if seen.contains i || !m.contains i then false
    else delCheck m is (seen.insert i)

mutual

private def runStepMap (m : DbMap) (n : ℕ) : Step → Option (DbMap × ℕ)
  | .pol ops =>
    match polEvalMap m ops [] with
    | some [c] => some (m.insert n c, n + 1)
    | _ => none
  | .rup c hs =>
    if rupHintsMap m c.negate hs (Std.HashSet.emptyWithCapacity 16) then
      some (m.insert n c.normalize, n + 1)
    else none
  | .rupSearch c =>
    let cArr := m.fold (fun a _ v => a.push v)
      ((Array.emptyWithCapacity (m.size + 1)).push c.negate)
    if rupSearchArr cArr then some (m.insert n c.normalize, n + 1) else none
  | .pbc c sub q =>
    match runStepsMap (m.insert n c.negate) (n + 1) sub with
    | some (m', n') =>
      if (m'[q]?).any fun d => decide d.IsContradiction then
        some (m.insert n' c.normalize, n' + 1)
      else none
    | none => none
  | .del ids =>
    if delCheck m ids (Std.HashSet.emptyWithCapacity ids.length) then
      some (ids.foldl (·.erase ·) m, n)
    else none

private def runStepsMap (m : DbMap) (n : ℕ) : List Step → Option (DbMap × ℕ)
  | [] => some (m, n)
  | s :: ss =>
    match runStepMap m n s with
    | some (m', n') => runStepsMap m' n' ss
    | none => none

end

/-- Compiled hash-indexed backend for `Cslib.Logic.PL.VeriPB.check`, storing the live database in
a `Std.HashMap` and using hash-set and occurrence-indexed unit propagation. -/
def checkImpl (F : List PBConstr) (P : Proof) : Bool :=
  match runStepsMap (initDbMap F) (F.length + 1) P.steps with
  | some (m, _) => (m[P.conclusion]?).any fun c => decide c.IsContradiction
  | none => false

private def DbRep (m : DbMap) (db : List (ℕ × PBConstr)) : Prop :=
  ∀ k, m[k]? = lookup db k

private theorem dbRep_insert {m : DbMap} {db : List (ℕ × PBConstr)} (h : DbRep m db)
    (n : ℕ) (c : PBConstr) : DbRep (m.insert n c) ((n, c) :: db) := fun k => by
  grind [lookup_cons, h k]

private theorem initDbMapLoop_getElem? (i : ℕ) : ∀ (cs : List PBConstr) (m : DbMap) (k : ℕ),
    (∀ j, i ≤ j → m[j]? = none) →
    (initDbMapLoop i cs m)[k]? =
      (lookup ((cs.zipIdx i).map fun e => (e.2, e.1.normalize)) k).or m[k]?
  | [], _, _, _ => by simp [initDbMapLoop, lookup]
  | c :: cs, m, k, hm => by
    rw [initDbMapLoop, initDbMapLoop_getElem? (i + 1) cs (m.insert i c.normalize) k
      (fun j hj => by grind), List.zipIdx_cons, List.map_cons, lookup_cons]
    by_cases hik : i = k
    · have hnone : (cs.zipIdx (k + 1)).find? (·.2 == k) = none :=
        List.find?_eq_none.2 fun p hp => by grind [List.mem_zipIdx hp]
      simp [hik, lookup, Function.comp_def, hnone]
    · simp [Std.HashMap.getElem?_insert, hik]

private theorem dbRep_initDbMap (F : List PBConstr) : DbRep (initDbMap F) (initDb F) :=
  fun k => by simpa [initDbMap, initDb, List.zipIdx_succ, Function.comp_def] using
    initDbMapLoop_getElem? 1 F (Std.HashMap.emptyWithCapacity F.length) k fun _ _ => by simp

private theorem polEvalMap_eq {m : DbMap} {db : List (ℕ × PBConstr)} (h : DbRep m db)
    (ops : List PolOp) (st : List PBConstr) : polEvalMap m ops st = polEval db ops st := by
  fun_induction polEval db ops st <;> simp_all [polEvalMap, DbRep]

private theorem slackTrail_eq (T : Std.HashSet (Literal ℕ)) (ts : List (ℕ × Literal ℕ)) (acc : ℕ) :
    slackTrail T ts acc =
      acc + coeffSum (ts.filter fun t => !T.contains (Std.Internal.Sat.Literal.negate t.2)) := by
  induction ts generalizing acc
  · simp [slackTrail]
  · simp only [slackTrail, List.filter_cons]
    split <;> grind [coeffSum_cons]

private theorem mem_collectForced (T : Std.HashSet (Literal ℕ)) (s : ℤ)
    (ts : List (ℕ × Literal ℕ)) (acc : List (Literal ℕ)) (l : Literal ℕ) :
    l ∈ collectForced T s ts acc ↔
      l ∈ acc ∨ l ∈ (ts.filter fun t =>
        !T.contains (Std.Internal.Sat.Literal.negate t.2) && !T.contains t.2 &&
          decide (s < t.1)).map (·.2) := by
  induction ts generalizing acc
  · simp [collectForced]
  · simp only [collectForced, List.filter_cons]
    split <;> grind

private theorem propagateTrail_eq {T : Std.HashSet (Literal ℕ)} {ρ : List (Literal ℕ)}
    (hT : ∀ l, T.contains l = ρ.contains l) (c : PBConstr) :
    match propagateTrail T c, propagate ρ c with
    | none, none => True
    | some T', some ρ' => ∀ l, T'.contains l = ρ'.contains l
    | _, _ => False := by
  simp only [propagateTrail, propagate, show (slackTrail T c.terms 0 : ℤ) - c.degree = slack ρ c by
    simp [slackTrail_eq, slack, falsified, hT]]
  split_ifs <;> first | trivial | intro l
  rw [Std.HashSet.contains_insertMany_list, List.contains_append, hT, Bool.eq_iff_iff]
  simp [mem_collectForced, falsified, hT, or_comm]

private theorem rupHintsMap_eq {m : DbMap} {db : List (ℕ × PBConstr)} (h : DbRep m db)
    (neg : PBConstr) : ∀ (hs : List Hint) (T : Std.HashSet (Literal ℕ)) (ρ : List (Literal ℕ)),
      (∀ l, T.contains l = ρ.contains l) → rupHintsMap m neg hs T = rupHints db neg hs ρ
  | [], _, _, _ => rfl
  | ht :: hs, T, ρ, hT => by
    simp only [rupHintsMap, rupHints, show (match ht with | .neg => some neg | .id n => m[n]?) =
      resolve db neg ht by cases ht <;> simp [resolve, show ∀ n, m[n]? = lookup db n from h]]
    rcases resolve db neg ht with _ | c
    · rfl
    · have hp := propagateTrail_eq hT c
      cases h₁ : propagateTrail T c <;> cases h₂ : propagate ρ c <;> simp only [h₁, h₂] at hp ⊢
      exact rupHintsMap_eq h neg hs _ _ hp

private theorem delCheck_eq (m : DbMap) :
    ∀ (ids : List ℕ) (seen : Std.HashSet ℕ),
      delCheck m ids seen = true ↔
        ids.Nodup ∧ ∀ i ∈ ids, seen.contains i = false ∧ m[i]?.isSome = true
  | [], seen => by simp [delCheck]
  | i :: ids, seen => by
    rw [delCheck]
    split <;> simp_all [delCheck_eq, Std.HashMap.isSome_getElem?_eq_contains] <;> grind

private theorem dbRep_eraseAll : ∀ (ids : List ℕ) {m : DbMap} {db : List (ℕ × PBConstr)},
    DbRep m db → DbRep (ids.foldl (·.erase ·) m) (db.filter fun e => !ids.contains e.1)
  | [], _, _, h => by simpa using h
  | i :: ids, m, db, h => by
    rw [List.foldl_cons, show (db.filter fun e => !(i :: ids).contains e.1) =
        (db.filter (·.1 != i)).filter fun e => !ids.contains e.1 from
      (List.filter_filter ..).symm ▸ List.filter_congr fun _ _ => by grind]
    exact dbRep_eraseAll ids fun k => by
      by_cases hki : k = i <;>
        simp [Std.HashMap.getElem?_erase, hki, Ne.symm, lookup_filter_ne, h k]

private theorem mem_map_toList_iff {m : DbMap} {db : List (ℕ × PBConstr)} {n : ℕ}
    (h : DbRep m db) (hid : IdOk db n) (d : PBConstr) :
    d ∈ m.toList.map (·.2) ↔ d ∈ db.map (·.2) := by
  simp only [List.mem_map, Prod.exists, Std.HashMap.mem_toList_iff_getElem?_eq_some,
    show ∀ k, m[k]? = lookup db k from h]
  refine ⟨fun ⟨_, _, hv, hvd⟩ => let ⟨e, he, h2⟩ := Option.map_eq_some_iff.1 hv
      ⟨e.1, e.2, List.mem_of_find?_eq_some he, h2.trans hvd⟩, fun ⟨k, v, hkv, hvd⟩ => ?_⟩
  obtain ⟨_, hv'⟩ := Option.isSome_iff_exists.1 ((isSome_lookup_iff db k).2 ⟨(k, v), hkv, rfl⟩)
  obtain ⟨⟨ek, ev⟩, he, rfl⟩ := Option.map_eq_some_iff.1 hv'
  exact ⟨k, v, hid.eq_of_mem ((by simpa using List.find?_some he : ek = k) ▸
    List.mem_of_find?_eq_some he) hkv ▸ hv', hvd⟩

private theorem rupSearchArr_map_eq {m : DbMap} {db : List (ℕ × PBConstr)} {n : ℕ}
    (h : DbRep m db) (hid : IdOk db n) (c : PBConstr) :
    rupSearchArr (m.fold (fun a _ v => a.push v)
      ((Array.emptyWithCapacity (m.size + 1)).push c.negate)) = rupSearch db c := by
  have hmem : ∀ d, d ∈ (m.fold (fun a _ v => a.push v)
      ((Array.emptyWithCapacity (m.size + 1)).push c.negate)).toList ↔
      d ∈ c.negate :: db.map (·.2) := fun d => by
    simp [Std.HashMap.fold_eq_foldl_toList, mem_map_toList_iff h hid]
  rw [Bool.eq_iff_iff, rupSearchArr_eq_true_iff, rupSearch_eq_true_iff]
  exact not_congr (exists_congr fun T => forall_congr' fun d => imp_congr_left (hmem d))

mutual

private theorem runStepMap_eq (m : DbMap) (db : List (ℕ × PBConstr)) (n : ℕ) (s : Step)
    (h : DbRep m db) (hid : IdOk db n) :
    match runStepMap m n s, runStep db n s with
    | none, none => True
    | some (m', n₁), some (db', n₂) => n₁ = n₂ ∧ DbRep m' db'
    | _, _ => False := by
  cases s with
  | pol ops =>
    simp only [runStepMap, runStep, polEvalMap_eq h ops []]
    rcases polEval db ops [] with _ | (_ | ⟨c, _ | _⟩) <;> simp [dbRep_insert h]
  | rup c hs =>
    by_cases hb : rupHints db c.negate hs [] = true <;> simp [runStepMap, runStep, rup,
      rupHintsMap_eq h c.negate hs (Std.HashSet.emptyWithCapacity 16) [] (fun _ => by simp),
      hb, dbRep_insert h]
  | rupSearch c =>
    simp only [runStepMap, runStep, rupSearchArr_map_eq h hid c]
    by_cases hb : rupSearch db c = true <;> simp [hb, dbRep_insert h]
  | pbc c sub q =>
    have hsub := runStepsMap_eq _ _ _ sub (dbRep_insert h n c.negate) (hid.cons le_rfl c.negate)
    rcases h₁ : runStepsMap (m.insert n c.negate) (n + 1) sub with _ | ⟨m₁, n₁⟩ <;>
      rcases h₂ : runSteps ((n, c.negate) :: db) (n + 1) sub with _ | ⟨db₁, n₂⟩ <;>
      simp only [runStepMap, runStep, subproofRefutes, h₁, h₂] at hsub ⊢ <;> try trivial
    by_cases hb : (lookup db₁ q).any (fun d => decide d.IsContradiction) = true <;>
      simp [namesContra, hsub.1, hsub.2 q, hb, dbRep_insert h]
  | del ids =>
    have hdel : delCheck m ids (Std.HashSet.emptyWithCapacity ids.length) =
        (decide ids.Nodup && ids.all fun i => (lookup db i).isSome) := by
      rw [Bool.eq_iff_iff, delCheck_eq]
      simp [show ∀ k, m[k]? = lookup db k from h]
    simp only [runStepMap, runStep, hdel]
    split_ifs <;> first | exact ⟨rfl, dbRep_eraseAll ids h⟩ | trivial

private theorem runStepsMap_eq (m : DbMap) (db : List (ℕ × PBConstr)) (n : ℕ) :
    ∀ (ss : List Step), DbRep m db → IdOk db n →
      match runStepsMap m n ss, runSteps db n ss with
      | none, none => True
      | some (m', n₁), some (db', n₂) => n₁ = n₂ ∧ DbRep m' db'
      | _, _ => False
  | [], h, _ => ⟨rfl, h⟩
  | s :: ss, h, hid => by
    have hst := runStepMap_eq m db n s h hid
    cases h₁ : runStepMap m n s <;> cases h₂ : runStep db n s <;>
      simp_all only [runStepsMap, runSteps]
    exact runStepsMap_eq _ _ _ ss hst.2 (hid.runStep h₂)

end

/-- Unconditional `@[csimp]` equivalence between `Cslib.Logic.PL.VeriPB.check` and its compiled
hash-indexed backend `Cslib.Logic.PL.VeriPB.checkImpl`. -/
@[csimp] theorem check_eq_checkImpl : @check = @checkImpl := by
  funext F P
  have hrun := runStepsMap_eq _ _ _ P.steps (dbRep_initDbMap F) (idOk_initDb F)
  simp only [check, checkImpl]
  cases h₁ : runStepsMap (initDbMap F) (F.length + 1) P.steps <;>
    cases h₂ : runSteps (initDb F) (F.length + 1) P.steps <;> simp_all [namesContra, DbRep]

end VeriPB

end Cslib.Logic.PL

end
