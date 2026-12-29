/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.Occurrence.Enumeration
public import CslibFrontier.Logics.Propositional.CSP.Edge.DAGPaths
public import CslibFrontier.Logics.Propositional.CSP.Edge.Walk.Operations
import CslibFrontier.Foundations.Data.List.KeyedFlatMap

/-!
# Chronological edge-CSP forest search

The executable forest-growing part of Algorithm 1, steps 1–5, of
[KazdaKolmogorovRolinek2018], arXiv:1602.03124v6, printed p. 10. A run stops at
exhaustion, augmentation, or the first blossom; contraction and recursive solving are separate.
The input is the existing positional `CSP`, Boolean occurrence labeling and relation evaluator.
Variable names need only decidable equality. No finite universe of variable names is scanned.

Expansion records are stored newest first. An expansion's timestamp is the number of older
records, starting at zero rather than the paper's one. The scan order is constraint position
then port position. Each newly added variable records its actual parent ports, so ancestry
reconstruction is executable structural recursion through older records. The search itself
recurses on the remaining incidence list: every continuation removes its chosen input port.

Step 4b compares the **original constraint position**, not the copied node. Meeting data retain
the partially expanded copy, both ancestral paths and the meeting ports. `Meeting.prunedDAG`
removes all outgoing arcs at that copy before inserting the second incoming arc, as required
by Lemma 34's moreover clause (printed p. 16).

This module defines the executable search and elementary scan/termination properties. The
mathematical correctness of its returned events and exhaustion requires separate proofs.

## Main definitions

* `search`: total deterministic forest-growing search.
* `searchImpl`: pre-indexed, incremental compiler backend for `search`.
* `Meeting.prunedDAG`: the terminal graph required by Lemma 34's moreover clause.
* `Log.ancestry`: actual parent-port reconstruction through older expansions.

## Main results

* `search_eq_searchImpl`: unconditional `@[csimp]` equivalence between `search` and `searchImpl`.
-/

public section

namespace Cslib.Logic.PL.CSP.Forest

open DAG

variable {Rel V : Type*} {F : CSP Rel V} [DecidableEq V]

/-- One chronological expansion: its input port and the children discovered during its scan.
The original constraint is the input port's constraint position. -/
structure Expansion (F : CSP Rel V) where
  /-- Actual unused incidence selected in step 2. -/
  input : Occurrence F
  /-- Actual output ports inserted by step 4a, in scan order. -/
  outputs : List (Occurrence F)

omit [DecidableEq V] in
instance : DecidableEq (Expansion F) := fun ⟨input, outputs⟩ ⟨input', outputs'⟩ =>
  decidable_of_iff (input = input' ∧ outputs = outputs') (by simp only [Expansion.mk.injEq])

/-- Expansion records in reverse chronological order. Timestamps count older records. -/
abbrev Log (F : CSP Rel V) := List (Expansion F)

/-- The ports and timestamp witnessing one variable's discovery. -/
structure Parent (F : CSP Rel V) where
  /-- Port of the already visited variable that expanded this copied constraint. -/
  input : Occurrence F
  /-- Port of the newly discovered variable. -/
  output : Occurrence F
  /-- Number of expansions preceding discovery. -/
  time : ℕ

/-- A root path together with its copied constraint timestamps, in traversal order.
The mathematical walk is the library's existing `Walk`. -/
structure Ancestry (F : CSP Rel V) where
  /-- The root-to-variable walk, forgetting timestamps. -/
  walk : Walk F
  /-- One copy timestamp per step of the walk. -/
  times : List ℕ

namespace Log

/-- Used positional ports, independent of their orientation and copy. -/
@[expose] def used : Log F → List (Occurrence F)
  | [] => []
  | e :: es => e.input :: (e.outputs ++ used es)

/-- Variables discovered by step 4a, with discovery order irrelevant to membership. -/
@[expose] def children : Log F → List V
  | [] => []
  | e :: es => e.outputs.map Occurrence.var ++ children es

/-- Actual parent ports of a visited nonroot variable, found without choosing a witness. -/
@[expose] def parent? : Log F → V → Option (Parent F)
  | [], _ => none
  | e :: es, v =>
    match e.outputs.find? (fun o => o.var == v) with
    | some o => some ⟨e.input, o, es.length⟩
    | none => parent? es v

/-- Follow parents through strictly older expansion records. An undiscovered variable has
the length-zero path at itself; on a search event both requested variables are visited. -/
@[expose] def ancestry : Log F → V → Ancestry F
  | [], v => ⟨⟨v, []⟩, []⟩
  | e :: es, v =>
    match e.outputs.find? (fun o => o.var == v) with
    | some o =>
      let p := ancestry es e.input.var
      ⟨p.walk.snoc e.input o, p.times ++ [es.length]⟩
    | none => ancestry es v

/-- Chronological arcs of the recorded expansions, with actual positional incidences. -/
@[expose] def arcs : Log F → List (Arc F)
  | [] => []
  | e :: es =>
    ⟨e.input, es.length, true⟩ ::
      (e.outputs.map (fun o => ⟨o, es.length, false⟩) ++ arcs es)

/-- Convert the executable log to the existing finite incidence DAG, retaining isolated roots.
This is a representation conversion, not an invariant assertion. -/
@[expose] def toDAG (roots : List V) (es : Log F) : DAG F where
  vars := (roots ++ es.used.map Occurrence.var).toFinset
  copies := (es.arcs.map Arc.copy).toFinset
  arcs := es.arcs.toFinset

/-- A variable is visited if it is a root or was discovered as an output. -/
@[expose] def Visited (roots : List V) (es : Log F) (v : V) : Prop :=
  v ∈ roots ∨ v ∈ es.children

instance (roots : List V) (es : Log F) (v : V) : Decidable (Visited roots es v) :=
  inferInstanceAs (Decidable (v ∈ roots ∨ v ∈ es.children))

/-- Step 4b: the variable's predecessor is a copy of the same original constraint.
The timestamp of that predecessor need not be the current timestamp. -/
@[expose] def SameParent (es : Log F) (v : V) (i : Fin F.length) : Prop :=
  match es.parent? v with
  | none => False
  | some p => p.output.constraint = i

instance (es : Log F) (v : V) (i : Fin F.length) : Decidable (SameParent es v i) := by
  unfold SameParent
  split <;> infer_instance

/-- Timestamps along every reconstructed ancestry have exactly one entry per walk step. -/
theorem ancestry_length (es : Log F) (v : V) :
    (es.ancestry v).times.length = (es.ancestry v).walk.steps.length := by
  induction es generalizing v with
  | nil => rfl
  | cons e es ih =>
    simp only [ancestry]
    split
    · simp [Walk.snoc, ih]
    · exact ih v

/-- Every reconstructed ancestry has length at most the number of expansions. -/
theorem ancestry_length_le (es : Log F) (v : V) :
    (es.ancestry v).walk.steps.length ≤ es.length := by
  induction es generalizing v with
  | nil => rfl
  | cons e es ih =>
    simp only [ancestry]
    split
    · simpa [Walk.snoc] using Nat.add_le_add_right (ih e.input.var) 1
    · exact (ih v).trans (Nat.le_succ _)

/-- Every copy along a reconstructed ancestral path strictly predates the next expansion. -/
theorem ancestry_time_lt (es : Log F) (v : V) {t : ℕ}
    (ht : t ∈ (es.ancestry v).times) : t < es.length := by
  induction es generalizing v with
  | nil => simp [ancestry] at ht
  | cons e es ih =>
    simp only [ancestry] at ht
    split at ht
    · rcases List.mem_append.mp ht with ht | ht
      · exact (ih e.input.var ht).trans (Nat.lt_succ_self _)
      · simp [List.mem_singleton.mp ht]
    · exact (ih v ht).trans (Nat.lt_succ_self _)

end Log

/-- Inconsistent roots in positional incidence order, without a finite variable universe. -/
@[expose] def roots (f : OccurrenceLabeling F Bool) : List V :=
  (((incidenceList F).filter fun o => decide (Inconsistent f o.var)).map
    Occurrence.var).eraseDups

/-- Every inconsistent variable, and only an inconsistent variable, is an initial root. -/
@[simp] theorem mem_roots (f : OccurrenceLabeling F Bool) (v : V) :
    v ∈ roots f ↔ Inconsistent f v := by
  simp only [roots, List.mem_eraseDups, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨_, ho⟩, rfl⟩
    exact ho
  · intro h
    have ⟨o, _, ho, _, _⟩ := h
    exact ⟨o, ⟨mem_incidenceList o, ho ▸ h⟩, ho⟩

/-- The distinct same-constraint partners whose two-port flip is valid, in positional order.
Testing global validity is equivalent to the source's local test when the base is valid. -/
@[expose] def partners (sem : Rel → List Bool → Bool)
    (f : OccurrenceLabeling F Bool) (a : Occurrence F) : List (Occurrence F) :=
  (incidenceList F).filter fun b => decide
    (a.constraint = b.constraint ∧ a.var ≠ b.var ∧ ValidLabeling sem (pairFlip f a b))

/-- Exact feasible-partner scan specification. -/
@[simp] theorem mem_partners (sem : Rel → List Bool → Bool)
    (f : OccurrenceLabeling F Bool) (a b : Occurrence F) :
    b ∈ partners sem f a ↔
      a.constraint = b.constraint ∧ a.var ≠ b.var ∧ ValidLabeling sem (pairFlip f a b) := by
  simp [partners, mem_incidenceList]

/-- Terminal scan data before augmentation or contraction. Both ancestry walks and their
timestamps are retained, including shared copied constraints. -/
structure Meeting (F : CSP Rel V) where
  /-- Inconsistent variables initially inserted as isolated roots. -/
  roots : List V
  /-- Completed older expansions, newest first. -/
  older : Log F
  /-- Current expansion up to, but excluding, the meeting output. -/
  current : Expansion F
  /-- Feasible output already visited, with no predecessor at this original constraint. -/
  output : Occurrence F

instance : DecidableEq (Meeting F) :=
  fun ⟨roots, older, current, output⟩ ⟨roots', older', current', output'⟩ =>
    decidable_of_iff (roots = roots' ∧ older = older' ∧ current = current' ∧ output = output')
      (by simp only [Meeting.mk.injEq])

namespace Meeting

/-- Root-to-input ancestry before inserting the current copy. -/
@[expose] def left (m : Meeting F) : Ancestry F := m.older.ancestry m.current.input.var

/-- Root-to-output ancestry before inserting the current copy.
Step 4b ensures a terminal output was not newly discovered at the current copy. -/
@[expose] def right (m : Meeting F) : Ancestry F := m.older.ancestry m.output.var

/-- Terminal copied constraint and its actual chronological timestamp. -/
@[expose] def copy (m : Meeting F) : Copy F := ⟨m.current.input.constraint, m.older.length⟩

/-- The forest at the instant the feasible already-visited output is encountered. -/
@[expose] def toDAG (m : Meeting F) : DAG F :=
  Log.toDAG m.roots (m.current :: m.older)

/-- Lemma 34's terminal graph: prune all current-copy children and add the meeting incoming
arc. Newly discovered variables remain supported as isolated nodes. -/
@[expose] def prunedDAG (m : Meeting F) : DAG F where
  vars := m.toDAG.vars
  copies := m.toDAG.copies
  arcs := insert ⟨m.output, m.older.length, true⟩
    (m.toDAG.arcs.filter fun a => a.copy ≠ m.copy ∨ a.incoming = true)

/-- Candidate augmentation from step 4c: left ancestry, the two meeting ports, reversed right
ancestry. Its validity needs the meeting-DAG argument, not reversal of an arbitrary f-walk. -/
@[expose] def walk (m : Meeting F) : Walk F :=
  (m.left.walk.snoc m.current.input m.output).append m.right.walk.reverse

end Meeting

/-- Result of one complete feasible-partner scan. -/
inductive ScanResult (F : CSP Rel V) where
  /-- All feasible partners were either inserted or skipped by source step 4b. -/
  | continued (outputs : List (Occurrence F))
  /-- First previously visited partner that is not skipped by source step 4b. -/
  | meeting (outputs : List (Occurrence F)) (output : Occurrence F)

omit [DecidableEq V] in
instance : DecidableEq (ScanResult F)
  | .continued outputs, .continued outputs' =>
    decidable_of_iff (outputs = outputs') (by simp only [ScanResult.continued.injEq])
  | .meeting outputs output, .meeting outputs' output' =>
    decidable_of_iff (outputs = outputs' ∧ output = output')
      (by simp only [ScanResult.meeting.injEq])
  | .continued _, .meeting _ _ => isFalse (by intro h; cases h)
  | .meeting _ _, .continued _ => isFalse (by intro h; cases h)

/-- Scan step 4 in positional order. `outputs` contains the children already inserted at
this copy; they participate in both the visited and same-original-parent tests. -/
@[expose] def scan (roots : List V) (older : Log F) (input : Occurrence F) :
    List (Occurrence F) → List (Occurrence F) → ScanResult F
  | outputs, [] => .continued outputs
  | outputs, b :: bs =>
    let es : Log F := (⟨input, outputs⟩ : Expansion F) :: older
    if ¬ es.Visited roots b.var then scan roots older input (outputs ++ [b]) bs
    else if es.SameParent b.var input.constraint then scan roots older input outputs bs
    else .meeting outputs b

/-- A forest-growing run stops at exhaustion or the first augmentation/blossom event.
The event retains actual ancestor paths and positional local data for the contraction layer. -/
inductive Result (F : CSP Rel V) where
  /-- There is no unused incidence at any visited variable. -/
  | exhausted (log : Log F)
  /-- First meeting between different rooted trees. -/
  | augment (meeting : Meeting F)
  /-- First meeting within one rooted tree. -/
  | blossom (meeting : Meeting F)

instance : DecidableEq (Result F)
  | .exhausted log, .exhausted log' =>
    decidable_of_iff (log = log') (by simp only [Result.exhausted.injEq])
  | .augment meeting, .augment meeting' =>
    decidable_of_iff (meeting = meeting') (by simp only [Result.augment.injEq])
  | .blossom meeting, .blossom meeting' =>
    decidable_of_iff (meeting = meeting') (by simp only [Result.blossom.injEq])
  | .exhausted _, .augment _ => isFalse (by intro h; cases h)
  | .exhausted _, .blossom _ => isFalse (by intro h; cases h)
  | .augment _, .exhausted _ => isFalse (by intro h; cases h)
  | .augment _, .blossom _ => isFalse (by intro h; cases h)
  | .blossom _, .exhausted _ => isFalse (by intro h; cases h)
  | .blossom _, .augment _ => isFalse (by intro h; cases h)

/-- Erasing a member of `remaining` and then filtering strictly decreases its length. -/
theorem length_filter_erase_lt {α : Type*} [BEq α] [LawfulBEq α] {remaining : List α} {a : α}
    {p : α → Bool} (ha : a ∈ remaining) :
    ((remaining.erase a).filter p).length < remaining.length :=
  (Nat.lt_succ_of_le (List.length_filter_le p _)).trans_eq (List.length_erase_add_one ha)

/-- Run steps 2–5. The remaining incidence list is the termination measure; each continuation
erases the selected input, regardless of any newly discovered children. The final filter only
removes additional used ports. No unbounded fresh timestamp or variable-label scan is used. -/
@[expose] def run (sem : Rel → List Bool → Bool) (f : OccurrenceLabeling F Bool)
    (rs : List V) (es : Log F) (remaining : List (Occurrence F)) : Result F :=
  match _hnext : remaining.find? (fun a => decide (es.Visited rs a.var)) with
  | none => .exhausted es
  | some input =>
    match scan rs es input [] (partners sem f input) with
    | .meeting outputs output =>
      let m : Meeting F := ⟨rs, es, ⟨input, outputs⟩, output⟩
      if m.left.walk.start = m.right.walk.start then .blossom m else .augment m
    | .continued outputs =>
      let next : Log F := (⟨input, outputs⟩ : Expansion F) :: es
      run sem f rs next ((remaining.erase input).filter fun a => decide (a ∉ next.used))
termination_by remaining.length
decreasing_by exact length_filter_erase_lt (List.mem_of_find?_eq_some _hnext)

/-- Fresh Algorithm 1 forest search. Preconditions about edge instances, validity and even
delta-matroids belong to correctness theorems; the program itself is total on arbitrary CSPs. -/
@[expose] def search (sem : Rel → List Bool → Bool) (f : OccurrenceLabeling F Bool) :
    Result F := run sem f (roots f) [] (incidenceList F)

/-- Base constraint validity summary: zero, one, or at least two invalid constraints. -/
private inductive ValidityStatus (n : ℕ) where
  | allValid
  | oneInvalid (idx : Fin n)
  | manyInvalid

/-- Whether every constraint other than `i` is valid under the base labeling. -/
private def ValidityStatus.otherValid {n : ℕ} : ValidityStatus n → Fin n → Bool
  | .allValid, _ => true
  | .oneInvalid j, i => decide (i = j)
  | .manyInvalid, _ => false

/-- Pre-indexed data for one constraint: its relation, typed ports with cached variables and base
labels, and base Boolean tuple. -/
private structure CEntry (Rel V : Type*) (F : CSP Rel V) where
  rel : Rel
  ports : List (Occurrence F × V × Bool)
  tuple : Array Bool

/-- Outcome of an incremental local-partner scan, carrying newly discovered variables and the
updated parent-constraint lookup table when the scan continues. -/
private inductive ScanOut (F : CSP Rel V) where
  | continued (outputs : List (Occurrence F)) (newVars : List V)
      (vis : List (V × Option (Fin F.length)))
  | meeting (outputs : List (Occurrence F)) (output : Occurrence F)

omit [DecidableEq V] in
/-- Filter out `input` and `outputs` from remaining occurrences while marking variables in
`newVars` as visited. -/
private def updateRem [BEq (Occurrence F)] [BEq V]
    (input : Occurrence F) (outputs : List (Occurrence F)) (newVars : List V) :
    List (Occurrence F × V × Bool) → List (Occurrence F × V × Bool) →
    List (Occurrence F × V × Bool)
  | [], acc => acc.reverse
  | (o, v, vis) :: rest, acc =>
    if o != input && !outputs.contains o then
      updateRem input outputs newVars rest ((o, v, vis || newVars.contains v) :: acc)
    else updateRem input outputs newVars rest acc

omit [DecidableEq V] in
private theorem updateRem_eq [BEq (Occurrence F)] [BEq V]
    (input : Occurrence F) (os : List (Occurrence F)) (nv : List V)
    (rem acc : List (Occurrence F × V × Bool)) :
    updateRem input os nv rem acc = acc.reverse ++
      (rem.filter fun p => p.1 != input && !os.contains p.1).map
        fun p => (p.1, p.2.1, p.2.2 || nv.contains p.2.1) := by
  induction rem generalizing acc with
  | nil => simp [updateRem]
  | cons e rest ih =>
    simp only [updateRem, List.filter_cons]
    split <;> simp [ih, List.reverse_cons, List.append_assoc]

omit [DecidableEq V] in
/-- Scan constraint entries by descending index to classify base validity as zero, one, or at
least two invalid constraints. -/
private def statusOf (sem : Rel → List Bool → Bool) (info : Array (CEntry Rel V F))
    (hsz : info.size = F.length) :
    (k : ℕ) → k ≤ info.size → ValidityStatus F.length → ValidityStatus F.length
  | 0, _, st => st
  | k + 1, hk, st =>
    let ce := info[k]
    if sem ce.rel ce.tuple.toList then
      statusOf sem info hsz k (Nat.le_of_lt hk) st
    else
      match st with
      | .allValid => statusOf sem info hsz k (Nat.le_of_lt hk) (.oneInvalid ⟨k, hsz ▸ hk⟩)
      | .oneInvalid _ | .manyInvalid => .manyInvalid

omit [DecidableEq V] in
/-- Fused local-partner filter and step-4 scan over one constraint's ports. -/
private def scanPorts [BEq V] (sem : Rel → List Bool → Bool) (rel : Rel)
    (c : Fin F.length) (iv : V) (t1 : Array Bool) :
    List (Occurrence F) → List V → List (V × Option (Fin F.length)) →
    List (Occurrence F × V × Bool) → ScanOut F
  | outRev, nv, vis, [] => .continued outRev.reverse nv vis
  | outRev, nv, vis, (b, bv, _) :: bs =>
    if iv != bv && sem rel (t1.modify b.pos.val (!·)).toList then
      match vis.lookup bv with
      | none =>
        scanPorts sem rel c iv t1 (b :: outRev) (bv :: nv) ((bv, some b.constraint) :: vis) bs
      | some (some pc) =>
        if pc.val == c.val then scanPorts sem rel c iv t1 outRev nv vis bs
        else .meeting outRev.reverse b
      | some none => .meeting outRev.reverse b
    else scanPorts sem rel c iv t1 outRev nv vis bs

omit [DecidableEq V] in
/-- Run the fused local-partner scan for one expansion, skipping immediately when another
constraint is base-invalid. -/
private def stepScan [BEq V] (sem : Rel → List Bool → Bool) (info : Array (CEntry Rel V F))
    (hsz : info.size = F.length) (status : ValidityStatus F.length)
    (vis : List (V × Option (Fin F.length))) (input : Occurrence F) (iv : V) : ScanOut F :=
  if status.otherValid input.constraint then
    let ce := info[input.constraint.val]'(input.constraint.isLt.trans_eq hsz.symm)
    scanPorts sem ce.rel input.constraint iv (ce.tuple.modify input.pos.val (!·))
      [] [] vis ce.ports
  else .continued [] [] vis

omit [DecidableEq V] in
/-- Incremental forest-search loop matching `run` with pre-indexed constraint tables and cached
remaining-port reachability. -/
private def runImpl [BEq (Occurrence F)] [BEq V]
    (sem : Rel → List Bool → Bool) (info : Array (CEntry Rel V F))
    (hsz : info.size = F.length) (status : ValidityStatus F.length)
    (rs : List V) (classify : Meeting F → Result F) :
    ℕ → Log F → List (V × Option (Fin F.length)) → List (Occurrence F × V × Bool) → Result F
  | 0, es, _, _ => .exhausted es
  | fuel + 1, es, vis, rem =>
    match rem.find? (·.2.2) with
    | none => .exhausted es
    | some e =>
      match stepScan sem info hsz status vis e.1 e.2.1 with
      | .meeting outputs output => classify ⟨rs, es, ⟨e.1, outputs⟩, output⟩
      | .continued outputs newVars vis' =>
        runImpl sem info hsz status rs classify fuel (⟨e.1, outputs⟩ :: es) vis'
          (updateRem e.1 outputs newVars rem [])

omit [DecidableEq V] in
/-- Build typed port triples and base Boolean tuple for constraint `i` by descending index. -/
private def buildPorts (f : OccurrenceLabeling F Bool) (i : Fin F.length) (sc : Array V)
    (hsc : sc.size = F[i.val].scope.length) :
    (k : ℕ) → k ≤ sc.size → List (Occurrence F × V × Bool) → List Bool →
    List (Occurrence F × V × Bool) × List Bool
  | 0, _, ps, bs => (ps, bs)
  | k + 1, hk, ps, bs =>
    let o : Occurrence F := ⟨i, ⟨k, hsc ▸ hk⟩⟩
    let b := f o
    buildPorts f i sc hsc k (Nat.le_of_lt hk) ((o, sc[k], b) :: ps) (b :: bs)

omit [DecidableEq V] in
/-- Build pre-indexed constraint entries by descending index over `F.toArray`. -/
private def buildInfoAux (f : OccurrenceLabeling F Bool) (cs : Array (Constraint Rel V))
    (hcs : cs.toList = F) :
    (k : ℕ) → k ≤ cs.size → List (CEntry Rel V F) → List (CEntry Rel V F)
  | 0, _, acc => acc
  | k + 1, hk, acc =>
    let i : Fin F.length := ⟨k, by simpa [← hcs] using hk⟩
    let c := cs[k]
    let sc := c.scope.toArray
    have hsc : sc.size = F[i.val].scope.length := by simp [sc, c, i, ← hcs]
    let p := buildPorts f i sc hsc sc.size (Nat.le_refl _) [] []
    buildInfoAux f cs hcs k (Nat.le_of_lt hk) (⟨c.rel, p.1, p.2.toArray⟩ :: acc)

omit [DecidableEq V] in
/-- Pre-index each constraint's relation, typed ports, and base Boolean tuple once. -/
private def buildInfo (f : OccurrenceLabeling F Bool) : Array (CEntry Rel V F) :=
  let cs := F.toArray
  (buildInfoAux f cs List.toList_toArray cs.size (Nat.le_refl _) []).toArray

omit [DecidableEq V] in
private theorem buildPorts_eq (f : OccurrenceLabeling F Bool) (i : Fin F.length) (k : ℕ)
    (hk : k ≤ F[i.val].scope.toArray.size)
    (ps : List (Occurrence F × V × Bool)) (bs : List Bool) :
    buildPorts f i F[i.val].scope.toArray (by simp) k hk ps bs =
      (((List.finRange F[i.val].scope.length).take k).map
          (fun q => (⟨i, q⟩, (⟨i, q⟩ : Occurrence F).var, f ⟨i, q⟩)) ++ ps,
        ((List.finRange F[i.val].scope.length).take k).map (fun q => f ⟨i, q⟩) ++ bs) := by
  induction k generalizing ps bs with
  | zero => rfl
  | succ k ih =>
    rw [buildPorts, ih (by omega), List.take_add_one, List.getElem?_eq_getElem (by simpa using hk)]
    simp [Occurrence.var]

omit [DecidableEq V] in
private theorem buildInfoAux_eq (f : OccurrenceLabeling F Bool) (k : ℕ) (hk : k ≤ F.toArray.size)
    (acc : List (CEntry Rel V F)) :
    buildInfoAux f F.toArray List.toList_toArray k hk acc =
      ((List.finRange F.length).take k).map (fun i =>
        ⟨F[i.val].rel,
          List.ofFn fun j => (⟨i, j⟩, (⟨i, j⟩ : Occurrence F).var, f ⟨i, j⟩),
          (localTuple f i).toArray⟩) ++ acc := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    simp only [buildInfoAux, ih (by omega), List.take_add_one, List.getElem_toArray]
    rw [buildPorts_eq, List.getElem?_eq_getElem (by simpa using hk)]
    simp [List.ofFn_eq_map, localTuple]

omit [DecidableEq V] in
private theorem buildInfo_eq (f : OccurrenceLabeling F Bool) :
    buildInfo f = Array.ofFn fun i : Fin F.length =>
      ⟨F[i.val].rel,
        List.ofFn fun j => (⟨i, j⟩, (⟨i, j⟩ : Occurrence F).var, f ⟨i, j⟩),
        (localTuple f i).toArray⟩ :=
  Array.toList_inj.mp (by simp [buildInfo, buildInfoAux_eq, List.ofFn_eq_map])

omit [DecidableEq V] in
/-- Compute inconsistent roots from cached occurrence-variable-label triples in incidence order. -/
private def rootsImpl [BEq V] (baseOccs : List (Occurrence F × V × Bool)) : List V :=
  let fs := (baseOccs.filter fun e => !e.2.2).map (·.2.1)
  let ts := (baseOccs.filter fun e => e.2.2).map (·.2.1)
  ((baseOccs.map (·.2.1)).filter fun v => fs.contains v && ts.contains v).eraseDups

/-- Pre-indexed, incremental compiler backend for `search`. Evaluates `f` once per occurrence and
`sem` at most once per constraint up front, then checks only local two-port flips of the expanded
constraint while maintaining incremental visited and parent-constraint metadata. -/
def searchImpl (sem : Rel → List Bool → Bool) (f : OccurrenceLabeling F Bool) : Result F :=
  letI : BEq (Occurrence F) := @instBEqOfDecidableEq _ Occurrence.instDecidableEq
  letI : BEq V := instBEqOfDecidableEq
  let info := buildInfo f
  have hsz : info.size = F.length := by simp [info, buildInfo_eq]
  let status := statusOf sem info hsz info.size (Nat.le_refl _) .allValid
  let baseOccs := info.toList.flatMap (·.ports)
  let rs := rootsImpl baseOccs
  let rem := baseOccs.map fun (o, v, _) => (o, v, rs.contains v)
  let classify (m : Meeting F) : Result F :=
    if m.left.walk.start = m.right.walk.start then .blossom m else .augment m
  runImpl sem info hsz status rs classify rem.length [] (rs.map fun v => (v, none)) rem

private def parentSpec (rs : List V) (es : Log F) (v : V) : Option (Option (Fin F.length)) :=
  if es.Visited rs v then some ((es.parent? v).map fun p => p.output.constraint) else none

private def ScanOk (rs : List V) (older : Log F) (input : Occurrence F)
    (out : ScanOut F) (res : ScanResult F) : Prop :=
  match out, res with
  | .meeting os b, .meeting os' b' => os = os' ∧ b = b'
  | .continued os nv vis, .continued os' =>
    os = os' ∧ (∀ v, List.lookup v vis = parentSpec rs (⟨input, os⟩ :: older) v) ∧
      (∀ v, v ∈ nv ↔ v ∈ os.map Occurrence.var)
  | _, _ => False

omit [DecidableEq V] in
private theorem statusOf_otherValid (sem : Rel → List Bool → Bool)
    (info : Array (CEntry Rel V F)) (hsz : info.size = F.length) (k : ℕ) (hk : k ≤ info.size)
    (st : ValidityStatus F.length) (hst : ∀ a, st = .oneInvalid a → k ≤ a.val) (i : Fin F.length) :
    (statusOf sem info hsz k hk st).otherValid i = true ↔
      st.otherValid i = true ∧ ∀ j : Fin F.length, j.val < k → j ≠ i →
        sem (info[j.val]'(j.isLt.trans_eq hsz.symm)).rel
          (info[j.val]'(j.isLt.trans_eq hsz.symm)).tuple.toList = true := by
  induction k generalizing st with
  | zero => simp [statusOf]
  | succ k ih =>
    simp only [statusOf]
    split
    · grind [ih (Nat.le_of_lt hk) st fun a ha => Nat.le_of_succ_le (hst a ha)]
    · cases st <;> simp only [ValidityStatus.otherValid] <;>
        grind [ih (by omega) (.oneInvalid ⟨k, hk.trans_eq hsz⟩) fun _ h =>
          ValidityStatus.oneInvalid.inj h ▸ Nat.le_refl k, ValidityStatus.otherValid, Fin.ext_iff,
          Nat.lt_succ_self (⟨k, hk.trans_eq hsz⟩ : Fin F.length).val]

private theorem partners_eq (sem : Rel → List Bool → Bool) (f : OccurrenceLabeling F Bool)
    (status : ValidityStatus F.length)
    (hstat : ∀ i, status.otherValid i = true ↔
      ∀ j : Fin F.length, j ≠ i → sem F[j.val].rel (localTuple f j) = true)
    (ci : Fin F.length) (pi : Fin F[ci.val].scope.length) :
    partners sem f ⟨ci, pi⟩ =
      (List.ofFn fun q : Fin F[ci.val].scope.length => (⟨ci, q⟩ : Occurrence F)).filter fun b =>
        status.otherValid ci && ((⟨ci, pi⟩ : Occurrence F).var != b.var && sem F[ci.val].rel
          (((localTuple f ci).toArray.modify pi.val (!·)).modify b.pos.val (!·)).toList) := by
  rw [partners, incidenceList, List.ofFn_eq_map, ← List.flatMap_def, List.filter_flatMap,
    List.flatMap_eq_if_mem_of_eq_nil (List.nodup_finRange _) _ ci fun k _ hk => by
      simp [List.filter_eq_nil_iff, List.mem_ofFn, Ne.symm hk], ite_eq_left (List.mem_finRange ci)]
  refine List.filter_congr fun b hb => ?_
  obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hb
  have hmod : (((localTuple f ci).toArray.modify pi.val (!·)).modify q.val (!·)).toList =
      localTuple (pairFlip f ⟨ci, pi⟩ ⟨ci, q⟩) ci := List.ext_getElem (by simp [localTuple])
    fun m _ _ => by by_cases h1 : q.val = m <;> by_cases h2 : pi.val = m <;>
      simp [localTuple, pairFlip, BitString.flipOn_apply, h1, h2, Fin.ext_iff, Ne.symm]
  have hne (j : Fin F.length) (hj : j ≠ ci) : localTuple (pairFlip f ⟨ci, pi⟩ ⟨ci, q⟩) j =
      localTuple f j := by simp [localTuple, pairFlip, BitString.flipOn_apply, hj]
  grind [ValidLabeling]

private theorem lookup_cons_parentSpec {rs : List V} {older : Log F} {input b : Occurrence F}
    {outRev : List (Occurrence F)} {vis : List (V × Option (Fin F.length))}
    (hvis : ∀ v, List.lookup v vis = parentSpec rs (⟨input, outRev.reverse⟩ :: older) v)
    (hf : ¬ Log.Visited rs (⟨input, outRev.reverse⟩ :: older) b.var) (v : V) :
    List.lookup v ((b.var, some b.constraint) :: vis) =
      parentSpec rs (⟨input, (b :: outRev).reverse⟩ :: older) v := by
  have hnone : outRev.reverse.find? (fun o => o.var == b.var) = none :=
    List.find?_eq_none.mpr fun o ho => by grind [Log.Visited, Log.children]
  grind [hvis v, parentSpec, Log.Visited, Log.children, Log.parent?, List.reverse_cons]

private theorem scanPorts_spec {sem : Rel → List Bool → Bool} {rel : Rel} {t1 : Array Bool}
    {rs : List V} {older : Log F} {input : Occurrence F} {f : OccurrenceLabeling F Bool}
    (outRev : List (Occurrence F)) (nv : List V) (vis : List (V × Option (Fin F.length)))
    (bs : List (Occurrence F))
    (hvis : ∀ v, List.lookup v vis = parentSpec rs (⟨input, outRev.reverse⟩ :: older) v)
    (hnv : ∀ v, v ∈ nv ↔ v ∈ outRev.map Occurrence.var) :
    ScanOk rs older input
      (scanPorts sem rel input.constraint input.var t1 outRev nv vis
        (bs.map fun b => (b, b.var, f b)))
      (scan rs older input outRev.reverse
        (bs.filter fun b =>
          input.var != b.var && sem rel (t1.modify b.pos.val (!·)).toList)) := by
  induction bs generalizing outRev nv vis with
  | nil => exact ⟨rfl, hvis, fun v => by simpa [List.map_reverse] using hnv v⟩
  | cons b bs ih =>
    simp only [List.map_cons, scanPorts, List.filter_cons]
    split
    · simp only [scan, hvis b.var, parentSpec]
      by_cases hv : Log.Visited rs (⟨input, outRev.reverse⟩ :: older) b.var
      · rcases hpar : Log.parent? (⟨input, outRev.reverse⟩ :: older) b.var with _ | pa <;>
          simp_all [Log.SameParent, Fin.val_inj, ScanOk]
        by_cases hc : pa.output.constraint = input.constraint <;> simp_all
      · simpa [hv, ← List.reverse_cons] using ih (b :: outRev) (b.var :: nv)
          ((b.var, some b.constraint) :: vis) (lookup_cons_parentSpec hvis hv) (by grind)
    · next hp => simpa only [hp, Bool.false_eq_true, ↓reduceIte] using ih outRev nv vis hvis hnv

private theorem runImpl_eq_run {sem : Rel → List Bool → Bool} {f : OccurrenceLabeling F Bool}
    (hsz : (buildInfo f).size = F.length) (status : ValidityStatus F.length)
    (hstat : ∀ i, status.otherValid i = true ↔
      ∀ j : Fin F.length, j ≠ i → sem F[j.val].rel (localTuple f j) = true)
    (rs : List V) (fuel : ℕ) (es : Log F) (vis : List (V × Option (Fin F.length)))
    (rem : List (Occurrence F × V × Bool)) (hfuel : rem.length ≤ fuel)
    (hvis : ∀ v, List.lookup v vis = parentSpec rs es v)
    (hrem : ∀ e ∈ rem, e.2.1 = e.1.var ∧ e.2.2 = decide (es.Visited rs e.1.var))
    (hfresh : ∀ e ∈ rem, e.1 ∉ es.used) :
    runImpl sem (buildInfo f) hsz status rs
      (fun m => if m.left.walk.start = m.right.walk.start then .blossom m else .augment m)
      fuel es vis rem = run sem f rs es (rem.map Prod.fst) := by
  induction fuel generalizing es vis rem with
  | zero => simp [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hfuel), runImpl, run]
  | succ fuel ih =>
    rw [runImpl, run, List.find?_map, ← List.head?_filter (p := _ ∘ Prod.fst), Function.comp_def,
      List.filter_congr fun e he => (hrem e he).2.symm, List.head?_filter]
    cases hnext : rem.find? (·.2.2) with
    | none => rfl
    | some e =>
      simp only [Option.map_some]
      have hvis0 (v : V) : List.lookup v vis = parentSpec rs (⟨e.1, []⟩ :: es) v := by
        grind [hvis v, parentSpec, Log.Visited, Log.children, Log.parent?]
      have hscan : ScanOk rs es e.1 (stepScan sem (buildInfo f) hsz status vis e.1 e.2.1)
          (scan rs es e.1 [] (partners sem f e.1)) := by
        rw [(hrem e (List.mem_of_find?_eq_some hnext)).1, stepScan, partners_eq sem f status hstat]
        cases status.otherValid e.1.constraint
        · simp [scan, ScanOk, hvis0]
        · simpa [buildInfo_eq, Occurrence.var, List.map_ofFn, Function.comp_def] using
            scanPorts_spec [] [] vis (List.ofFn fun q => ⟨e.1.constraint, q⟩) hvis0 (by simp)
      rcases hso : stepScan sem (buildInfo f) hsz status vis e.1 e.2.1 with
        ⟨os, nv', vis'⟩ | ⟨os, b⟩ <;> rcases hs : scan rs es e.1 [] (partners sem f e.1) with
        ⟨os'⟩ | ⟨os', b'⟩ <;> simp only [hso, hs, ScanOk] at hscan
      · rcases hscan with ⟨rfl, hvis', hnv'⟩
        have hmap : (updateRem e.1 os nv' rem []).map Prod.fst =
          ((rem.map Prod.fst).erase e.1).filter fun a => decide (a ∉ Log.used (⟨e.1, os⟩ :: es)) :=
          by rw [updateRem_eq, List.reverse_nil, List.nil_append, List.map_map, ← List.erase_filter,
               List.erase_of_not_mem (by simp [Log.used]), List.filter_map]
             exact congrArg _ (List.filter_congr fun p hp => by grind [Log.used, hfresh p hp])
        simpa only [← hmap] using ih _ _ _ (by grind [congrArg List.length hmap,
            length_filter_erase_lt (List.mem_map_of_mem (List.mem_of_find?_eq_some hnext))]) hvis'
          (fun x hx => by grind [updateRem_eq, Log.Visited, Log.children])
          (fun x hx => by grind [updateRem_eq, Log.used])
      · grind

omit [DecidableEq V] in
/-- Unconditional compiler equivalence between `search` and `searchImpl`. -/
@[csimp] theorem search_eq_searchImpl.{u, v} : @search.{u, v} = @searchImpl.{u, v} := by
  funext Rel V F _ sem f
  simp only [search, searchImpl, show (buildInfo f).toList.flatMap (·.ports) =
    (incidenceList F).map fun o => (o, o.var, f o) by simp [buildInfo_eq, incidenceList,
      Occurrence.var, List.ofFn_eq_map, List.flatMap_def, Function.comp_def],
    show rootsImpl ((incidenceList F).map fun o => (o, o.var, f o)) = roots f by
      simp only [rootsImpl, roots, List.map_map, Function.comp_def, List.filter_map]
      exact congrArg (List.eraseDups ∘ List.map Occurrence.var)
        (List.filter_congr fun o _ => by grind [mem_incidenceList, Inconsistent])]
  rw [runImpl_eq_run _ _ (fun i => (statusOf_otherValid sem _ (by simp [buildInfo_eq]) _ le_rfl
    .allValid (by simp) i).trans (by simp [ValidityStatus.otherValid, buildInfo_eq])) (roots f) _
    [] _ _ le_rfl (fun v => by induction roots f <;> grind [parentSpec, Log.Visited, Log.children,
      Log.parent?]) (by simp [Log.Visited, Log.children]) (by simp [Log.used])]
  simp [Function.comp_def]

end Cslib.Logic.PL.CSP.Forest
