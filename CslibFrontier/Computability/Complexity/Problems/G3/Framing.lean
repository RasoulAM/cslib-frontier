/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.G3.Game
public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CNF.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.ZipIdxFind
import CslibFrontier.Foundations.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-!
# Guarded clauses in the G₃ encoding

Binary names identify the bits in the two banks. The writer emits compiled clock tests and
short guarded clauses in the order of the game's binary encoding.

## Main definitions

* `Cslib.Complexity.G3ClockEmitter.emitClock`: the indexed clock terms with numeric variable names.

## Main results

* `Cslib.Complexity.G3Framing.position_logSpace`: framing preserves logspace computability.
* `Cslib.Complexity.G3Framing.length_valid_position_le`: a framed length bound for valid games.

## References

* [Stockmeyer and Chandra, *Provably Difficult Combinatorial Games*][StockmeyerChandra1979]
-/

/-!
## Binary framing from bounded local emitters

Each outer index emits a bounded number of terms, possibly none. Each term contains
at most twelve literals. The emitters name variables with unary counters internally;
the outgoing framed formula contains binary names.
-/

namespace Cslib.Complexity.G3Framing

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInLogSpace

variable {α : Type}

private def emitDNF (outer : α → ℕ) (terms : α × ℕ → ℕ) (size : (α × ℕ) × ℕ → ℕ)
    (name : ((α × ℕ) × ℕ) × ℕ → ℕ) (polarity : ((α × ℕ) × ℕ) × ℕ → Bool) (x : α) : DNF ℕ :=
  (List.range (outer x)).flatMap fun i =>
    (List.range (terms (x, i))).map fun j =>
      (List.range (size ((x, i), j))).map fun k =>
        (name (((x, i), j), k), polarity (((x, i), j), k))

/-- Input paired with a unary outer emitter index. -/
private abbrev encChunk (enc : α ↪ List Bool) := encProd enc encUnary

/-- Input paired with its unary emitter and term indices. -/
private abbrev encTermIndex (enc : α ↪ List Bool) := encProd (encChunk enc) encUnary

/-- Input paired with its unary emitter, term, and literal indices. -/
private abbrev encLiteralIndex (enc : α ↪ List Bool) := encProd (encTermIndex enc) encUnary

private theorem emitDNF_logSpace {enc : α ↪ List Bool} {outer : α → ℕ}
    {terms : α × ℕ → ℕ} {size : (α × ℕ) × ℕ → ℕ}
    {name : ((α × ℕ) × ℕ) × ℕ → ℕ} {polarity : ((α × ℕ) × ℕ) × ℕ → Bool}
    (houter : ComputableInLogSpace outer enc encUnary)
    (hterms : ComputableInLogSpace terms (encChunk enc) encUnary)
    (hsize : ComputableInLogSpace size (encTermIndex enc) encUnary)
    (hname : ComputableInLogSpace name (encLiteralIndex enc) encUnary)
    (hpolarity : ComputableInLogSpace polarity (encLiteralIndex enc) encBool)
    (bound : ℕ) (hbound : ∀ i, terms i ≤ bound) (hwidth : ∀ j, size j ≤ 12) :
    ComputableInLogSpace (emitDNF outer terms size name polarity) enc (encDNFOver encNat) := by
  have hliteral := hname.unaryToBinary.pair hpolarity
  have hterm := map_range_of_le 12 hsize hwidth hliteral
  have hchunk := map_range_of_le bound hterms hbound hterm
  exact flatMap_range_of_logSpace houter hchunk

public theorem position_logSpace {enc : α ↪ List Bool} {turn : α → Bool}
    {first second : α → List Bool} {firstLoses secondLoses : α → DNF ℕ}
    (hturn : ComputableInLogSpace turn enc encBool)
    (hfirst : ComputableInLogSpace first enc encBits)
    (hsecond : ComputableInLogSpace second enc encBits)
    (hfirstLoses : ComputableInLogSpace firstLoses enc (encDNFOver encNat))
    (hsecondLoses : ComputableInLogSpace secondLoses enc (encDNFOver encNat)) :
    ComputableInLogSpace (fun x => {
      secondToMove := turn x
      firstBits := first x
      secondBits := second x
      firstLoses := firstLoses x
      secondLoses := secondLoses x }) enc encG3Binary :=
  (hturn.pair (hfirst.pair (hsecond.pair (hfirstLoses.pair hsecondLoses)))).congr fun x => by
    rw [encG3Binary_apply]

private theorem length_binaryDNF_le (formula : DNF ℕ) {width maxName : ℕ}
    (hwidth : ∀ t ∈ formula, t.length ≤ width)
    (hname : ∀ t ∈ formula, ∀ l ∈ t, l.1 ≤ maxName) :
    (encDNFOver encNat formula).length ≤
      formula.length * (2 * (width * (4 * (Nat.log2 maxName + 1) + 5)) + 1) := by
  apply length_encList_le
  intro t ht
  calc
    (encTermOver encNat t).length ≤ t.length * (2 * (2 * (Nat.log2 maxName + 1) + 2) + 1) := by
      apply length_encList_le
      intro l hl
      have h := length_encNat_le_log2 (hname t ht l hl)
      simp only [length_encProd, encBool_apply, List.length_singleton]
      omega
    _ ≤ width * (2 * (2 * (Nat.log2 maxName + 1) + 2) + 1) :=
      Nat.mul_le_mul_right _ (hwidth t ht)
    _ = _ := by ring

private theorem length_position (p : G3Instance) :
    (encG3Binary p).length = 6 + 2 * p.firstBits.length + 2 * p.secondBits.length +
      2 * (encDNFOver encNat p.firstLoses).length + (encDNFOver encNat p.secondLoses).length := by
  simp only [encG3Binary_apply, encG3BinaryFields, length_encProd, encBool_apply, encBits_apply,
    List.length_singleton]
  omega

public theorem length_valid_position_le (p : G3Instance) (hp : p.Valid) :
    let bits := p.firstBits.length + p.secondBits.length
    (encG3Binary p).length ≤ 6 + 2 * bits +
      (2 * p.firstLoses.length + p.secondLoses.length) *
        (2 * (12 * (4 * (Nat.log2 bits + 1) + 5)) + 1) := by
  let bits := p.firstBits.length + p.secondBits.length
  let valid (f : DNF ℕ) :=
    !f.isEmpty && f.all fun t =>
      !t.isEmpty && decide (t.length ≤ 12) && t.all (fun l => decide (l.1 < bits))
  change valid p.firstLoses = true ∧ valid p.secondLoses = true at hp
  let cost := 2 * (12 * (4 * (Nat.log2 bits + 1) + 5)) + 1
  have size (f : DNF ℕ) (hf : valid f = true) : (encDNFOver encNat f).length ≤ f.length * cost := by
    simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hf
    exact length_binaryDNF_le f (fun t ht => (hf.2 t ht).1.2)
      (fun t ht l hl => ((hf.2 t ht).2 l hl).le)
  have hfirst := Nat.mul_le_mul_left 2 (size p.firstLoses hp.1)
  have hsecond := size p.secondLoses hp.2
  rw [length_position]
  change 6 + 2 * p.firstBits.length + 2 * p.secondBits.length + _ + _ ≤
    6 + 2 * bits + (2 * p.firstLoses.length + p.secondLoses.length) * cost
  rw [Nat.add_mul, Nat.mul_assoc]
  dsimp only [bits]
  omega

variable {V : Type*}

private def splitChunk (fresh : ℕ → V) (start : ℕ) (carry : Literal V) (rest : Clause V)
    (i : ℕ) : Clause V :=
  (if i = 0 then carry else (fresh (start + i - 1), false)) ::
    (rest[i]?.toList ++
      if i + 2 < rest.length then [(fresh (start + i), true)] else rest[i + 1]?.toList)

private theorem splitChunk_succ (fresh : ℕ → V) (start : ℕ) (carry b : Literal V)
    (rest : Clause V) (i : ℕ) :
    splitChunk fresh start carry (b :: rest) (i + 1) =
      splitChunk fresh (start + 1) (fresh start, false) rest i := by
  have hsize : i + 1 + 2 < (b :: rest).length ↔ i + 2 < rest.length := by
    simp only [List.length_cons]
    omega
  have hnext : start + (i + 1) = start + 1 + i := by omega
  simp only [splitChunk, Nat.succ_ne_zero, ite_false, List.getElem?_cons_succ, hsize, hnext]
  cases i <;> simp

private theorem splitChunk_zero_short (fresh : ℕ → V) (start : ℕ) (carry : Literal V)
    (rest : Clause V) (h : rest.length ≤ 2) :
    splitChunk fresh start carry rest 0 = carry :: rest := by
  match rest with
  | [] | [_] | [_, _] => simp [splitChunk]
  | _ :: _ :: _ :: _ =>
    simp only [List.length_cons] at h
    omega

private theorem getElem?_splitAux (fresh : ℕ → V) (start : ℕ) (carry : Literal V)
    (rest : Clause V) (i : ℕ) (hi : i < max 1 (rest.length - 1)) :
    (Clause.splitAux fresh start carry rest)[i]? = some (splitChunk fresh start carry rest i) := by
  fun_induction Clause.splitAux fresh start carry rest generalizing i with
  | case1 start carry b c d rest ih =>
    cases i with
    | zero => simp [splitChunk]
    | succ i =>
      have hs : i < max 1 ((c :: d :: rest).length - 1) := by
        simp only [List.length_cons] at hi ⊢
        omega
      rw [List.getElem?_cons_succ, ih i hs, splitChunk_succ]
  | case2 start carry rest hrest =>
    have hshort : rest.length ≤ 2 := by
      match rest with
      | [] | [_] | [_, _] => simp
      | b :: c :: d :: ds => exact (hrest b c d ds rfl).elim
    have hzero : i = 0 := by omega
    subst i
    rw [splitChunk_zero_short _ _ _ _ hshort]
    rfl

private def indexedSplit (fresh : ℕ → V) (start : ℕ) (c : Clause V) (i : ℕ) : Clause V :=
  match c with
  | [] => []
  | carry :: rest => splitChunk fresh start carry rest i

private theorem getElem?_split3 (fresh : ℕ → V) (start : ℕ) (c : Clause V) (i : ℕ)
    (hi : i < max 1 (c.length - 2)) :
    (Clause.split3 fresh start c)[i]? = some (indexedSplit fresh start c i) := by
  cases c with
  | nil =>
    have hzero : i = 0 := by simpa using hi
    subst i
    rfl
  | cons carry rest =>
    apply getElem?_splitAux
    simp only [List.length_cons] at hi
    omega

end Cslib.Complexity.G3Framing

/-!
## Indexed serialization of the G₃ clock DNFs

Each unary pair index visits the adjacency table followed by the synchronization table.
The tables are the resident fixed-width truth tables; only the endpoint seam flags vary.
Quotient and remainder by four select the frontier check and the slot within that check.
Every occurrence is emitted, including those that share a variable name.

The callbacks `termCount`, `termSize`, `literalName`, and `literalPolarity` specify the indexed
terms. `emitClock_eq_illDNF` checks their order and `illDNF_logSpace` gives the logspace writer.

## References

This serializes the clock part of Stockmeyer–Chandra's Lemma 3.2 as implemented in
`G3ClockDNF`. It does not serialize the successor clauses or a complete game instance.
-/

namespace Cslib.Complexity.G3ClockEmitter

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInLogSpace
open Cslib.BitString (blocksEquiv length_enum)
open G3Clock (Index next)
open G3ClockDNF (FrontierTest adjacency synchronization illAt illDNF rowTerm
  compileFrontiers compileFrontiers_eq_rows clockRows clockRows_logSpace)
open G3ClockPosition (varIndex varIndex_eq)
open G3Framing (emitDNF emitDNF_logSpace encChunk encTermIndex encLiteralIndex)

private def nextPair (pairs i : ℕ) : ℕ := (i + 1) % pairs

private def prevPair (pairs i : ℕ) : ℕ := if i = 0 then pairs - 1 else i - 1

private abbrev arity (sync : Bool) : ℕ := if sync then 3 else 2

private def endpoint (second sync : Bool) (pairs i block : ℕ) : ℕ :=
  if block = 0 then i
  else if sync then
    if block = 1 then
      if second then nextPair pairs (nextPair pairs i) else nextPair pairs i
    else if second then i else prevPair pairs i
  else nextPair pairs i

private def owner (second sync : Bool) (block : ℕ) : Bool :=
  if sync then (if block = 0 then second else !second) else second

private def expected (sync : Bool) (block : ℕ) : Bool :=
  if sync then decide (block < 2) else true

private def localRows (second sync : Bool) (pairs i : ℕ) :
    List (BitString (arity sync * 4)) :=
  clockRows (fun b => decide (endpoint second sync pairs i b.val = 0))
    (fun b => expected sync b.val)

private def blockName (pairs : ℕ) (second : Bool) (e slot : ℕ) : ℕ :=
  (if second then 2 * pairs else 0) +
    2 * (if slot < 2 then prevPair pairs e else e) + slot % 2

private def slotName (second sync : Bool) (pairs i k : ℕ) : ℕ :=
  blockName pairs (owner second sync (k / 4)) (endpoint second sync pairs i (k / 4)) (k % 4)

private def checks {n : ℕ} (second : Bool) (i : Index n) :
    (sync : Bool) → Fin (arity sync) → FrontierTest n
  | false => adjacency second i
  | true => synchronization second i

private theorem endpoint_eq {n : ℕ} (second sync : Bool) (i : Index n) (b : Fin (arity sync)) :
    (checks second i sync b).index.val = endpoint second sync (n + 3) i.val b.val := by
  have hn : (next i).val = nextPair (n + 3) i.val := val_finRotate_eq_mod i
  have hnn : (next (next i)).val = nextPair (n + 3) (nextPair (n + 3) i.val) :=
    (val_finRotate_eq_mod (next i)).trans (congrArg (nextPair (n + 3)) hn)
  have hp : ((finRotate (n + 3)).symm i).val = prevPair (n + 3) i.val := val_finRotate_symm i
  cases sync <;> cases second <;> fin_cases b <;> first | exact hn | exact hnn | exact hp | rfl

private theorem owner_eq {n : ℕ} (second sync : Bool) (i : Index n) (b : Fin (arity sync)) :
    (checks second i sync b).second = owner second sync b.val := by
  cases sync <;> fin_cases b <;> rfl

private theorem expected_eq {n : ℕ} (second sync : Bool) (i : Index n) (b : Fin (arity sync)) :
    (checks second i sync b).expected = expected sync b.val := by
  cases sync <;> fin_cases b <;> rfl

private theorem seam_eq {n : ℕ} (e : Index n) : decide (e = 0) = decide (e.val = 0) := by
  rw [decide_eq_decide]
  exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext (show e.val = (0 : Index n).val from h)⟩

private theorem varIndex_frontierVars {n : ℕ} (c : FrontierTest n) (k : Fin 4) :
    varIndex (c.vars k) = blockName (n + 3) c.second c.index.val k.val := by
  have hp : ((finRotate (n + 3)).symm c.index).val = prevPair (n + 3) c.index.val :=
    val_finRotate_symm c.index
  let base : ℕ := if c.second then 2 * (n + 3) else 0
  rw [varIndex_eq]
  fin_cases k
  · exact congrArg (fun j => base + 2 * j + 0) hp
  · exact congrArg (fun j => base + 2 * j + 1) hp
  · rfl
  · rfl

private theorem varIndex_scope {n : ℕ} (second sync : Bool) (i : Index n)
    (k : Fin (arity sync * 4)) :
    varIndex (blocksEquiv.symm (fun b => (checks second i sync b).vars) k) =
      slotName second sync (n + 3) i.val k.val := by
  let slot := (finProdFinEquiv (m := arity sync) (n := 4)).symm k
  let b := slot.1
  let s := slot.2
  change varIndex ((checks second i sync b).vars s) =
    blockName (n + 3) (owner second sync b.val) (endpoint second sync (n + 3) i.val b.val) s.val
  rw [varIndex_frontierVars, owner_eq, endpoint_eq]

-- The middle synchronization check for II starts at zero when advancing twice across the seam.
private example : (List.range 4).map (fun k => slotName true true 4 2 (k + 4)) = [6, 7, 0, 1] := by
  decide

private def templateTerm {w : ℕ} (name : ℕ → ℕ) (row : BitString w) : Term ℕ :=
  List.ofFn (fun k => (name k.val, row k))

private def templateChunk (second : Bool) (n i : ℕ) : DNF ℕ :=
  (localRows second false (n + 3) i).map (templateTerm (slotName second false (n + 3) i)) ++
  (localRows second true (n + 3) i).map (templateTerm (slotName second true (n + 3) i))

private theorem relabel_compileFrontiers_eq_template {n : ℕ} (second sync : Bool) (i : Index n) :
    CNF.relabel varIndex (compileFrontiers (checks second i sync)) =
      (localRows second sync (n + 3) i.val).map
        (templateTerm (slotName second sync (n + 3) i.val)) := by
  have hs : (fun b : Fin (arity sync) => decide ((checks second i sync b).index = 0)) =
      fun b => decide (endpoint second sync (n + 3) i.val b.val = 0) := by
    funext b
    rw [seam_eq, endpoint_eq]
  have he : (fun b : Fin (arity sync) => (checks second i sync b).expected) =
      fun b => expected sync b.val := funext (expected_eq second sync i)
  rw [compileFrontiers_eq_rows, hs, he, CNF.relabel, List.map_map, localRows]
  apply List.map_congr_left
  intro row _
  simp only [Function.comp_apply, rowTerm, Clause.relabel, List.map_ofFn, templateTerm]
  apply congrArg List.ofFn
  funext k
  exact congrArg (fun j => (j, row k)) (varIndex_scope second sync i k)

private theorem relabel_illAt_eq_template {n : ℕ} (second : Bool) (i : Index n) :
    CNF.relabel varIndex (illAt second i) = templateChunk second n i.val := by
  change List.map (Clause.relabel varIndex)
      (compileFrontiers (checks second i false) ++ compileFrontiers (checks second i true)) = _
  rw [List.map_append]
  exact congrArg₂ List.append (relabel_compileFrontiers_eq_template second false i)
    (relabel_compileFrontiers_eq_template second true i)

private def adjacencyCount (second : Bool) (n i : ℕ) : ℕ :=
  (localRows second false (n + 3) i).length

private def useSync (second : Bool) (n i j : ℕ) : Bool :=
  decide (adjacencyCount second n i ≤ j)

private def termCount (second : Bool) : ℕ × ℕ → ℕ
  | (n, i) => adjacencyCount second n i + (localRows second true (n + 3) i).length

private def termSize (second : Bool) : (ℕ × ℕ) × ℕ → ℕ
  | ((n, i), j) => arity (useSync second n i j) * 4

private def literalName (second : Bool) : ((ℕ × ℕ) × ℕ) × ℕ → ℕ
  | (((n, i), j), k) => slotName second (useSync second n i j) (n + 3) i k

private def rowPolarity {w : ℕ} (rows : List (BitString w)) (j k : ℕ) : Bool :=
  (List.ofFn (rows.getD j (fun _ => false))).getD k false

private def literalPolarity (second : Bool) : ((ℕ × ℕ) × ℕ) × ℕ → Bool
  | (((n, i), j), k) =>
    if useSync second n i j then
      rowPolarity (localRows second true (n + 3) i) (j - adjacencyCount second n i) k
    else rowPolarity (localRows second false (n + 3) i) j k

private theorem range_templateTerm {w : ℕ} (name : ℕ → ℕ) (rows : List (BitString w)) (j : ℕ) :
    ((List.range w).map fun k => (name k, rowPolarity rows j k)) =
      templateTerm name (rows.getD j (fun _ => false)) := by
  rw [List.map_range_eq_ofFn, templateTerm]
  apply congrArg List.ofFn
  funext k
  rw [rowPolarity, List.getD_ofFn]

private theorem map_range_templateRows {w : ℕ} (name : ℕ → ℕ) (rows : List (BitString w)) :
    ((List.range rows.length).map fun j =>
      (List.range w).map fun k => (name k, rowPolarity rows j k)) =
      rows.map (templateTerm name) := by
  calc
    _ = (List.range rows.length).map (fun j => templateTerm name (rows.getD j (fun _ => false))) :=
      List.map_congr_left fun j _ => range_templateTerm name rows j
    _ = _ := by
      simpa only [List.map_map, Function.comp_def] using
        congrArg (List.map (templateTerm name)) (List.map_getD_range rows (fun _ => false))

private theorem range_templateChunk (second : Bool) (n i : ℕ) :
    ((List.range (termCount second (n, i))).map fun j =>
      (List.range (termSize second ((n, i), j))).map fun k =>
        (literalName second (((n, i), j), k), literalPolarity second (((n, i), j), k))) =
      templateChunk second n i := by
  rw [termCount, List.range_add, List.map_append, List.map_map, templateChunk]
  congr 1
  · refine (List.map_congr_left ?_).trans (map_range_templateRows _ _)
    intro j hj
    have h : j < adjacencyCount second n i := List.mem_range.mp hj
    have hs : useSync second n i j = false := decide_eq_false (Nat.not_le_of_lt h)
    simp only [termSize, literalName, literalPolarity, hs, Bool.false_eq_true, ite_false]
  · refine (List.map_congr_left ?_).trans (map_range_templateRows _ _)
    intro j _
    have hs : useSync second n i (adjacencyCount second n i + j) = true :=
      decide_eq_true (Nat.le_add_right _ _)
    simp only [Function.comp_apply, termSize, literalName, literalPolarity, hs, ite_true,
      Nat.add_sub_cancel_left]

private theorem illDNF_eq_flatMap_template (second : Bool) (n : ℕ) :
    CNF.relabel varIndex (illDNF n second) =
      (List.range (n + 3)).flatMap (templateChunk second n) := by
  rw [illDNF, CNF.relabel, List.map_flatMap, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  exact relabel_illAt_eq_template second i

/-- Emit the chosen owner's clock-loss DNF using numbered variables and indexed term templates. -/
public def emitClock (second : Bool) : ℕ → DNF ℕ :=
  emitDNF (· + 3) (termCount second) (termSize second) (literalName second) (literalPolarity second)

/-- The indexed emitter preserves the source's term order and each term's literal order. -/
public theorem emitClock_eq_illDNF (second : Bool) (n : ℕ) :
    emitClock second n = CNF.relabel varIndex (illDNF n second) := by
  rw [illDNF_eq_flatMap_template, emitClock, emitDNF]
  apply List.flatMap_congr
  intro i _
  exact range_templateChunk second n i

section Space

variable {α : Type} {enc : α ↪ List Bool}

private theorem nextPair_logSpace {pairs i : α → ℕ}
    (hp : ComputableInLogSpace pairs enc encUnary) (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun a => nextPair (pairs a) (i a)) enc encUnary :=
  (hi.unaryAdd (.const 1)).unaryMod hp

private theorem prevPair_logSpace {pairs i : α → ℕ}
    (hp : ComputableInLogSpace pairs enc encUnary) (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun a => prevPair (pairs a) (i a)) enc encUnary :=
  (hi.unaryEq (.const 0)).ite_decide (hp.unarySub (.const 1)) (hi.unarySub (.const 1))

private theorem endpoint_logSpace (second sync : Bool) {pairs i block : α → ℕ}
    (hp : ComputableInLogSpace pairs enc encUnary) (hi : ComputableInLogSpace i enc encUnary)
    (hb : ComputableInLogSpace block enc encUnary) :
    ComputableInLogSpace (fun a => endpoint second sync (pairs a) (i a) (block a))
      enc encUnary := by
  have hn := nextPair_logSpace hp hi
  have h₀ := hb.unaryEq (.const 0)
  have h₁ := hb.unaryEq (.const 1)
  cases sync
  · exact h₀.ite_decide hi hn
  · cases second
    · exact h₀.ite_decide hi (h₁.ite_decide hn (prevPair_logSpace hp hi))
    · exact h₀.ite_decide hi (h₁.ite_decide (nextPair_logSpace hp hn) hi)

private theorem owner_logSpace (second sync : Bool) {block : α → ℕ}
    (hb : ComputableInLogSpace block enc encUnary) :
    ComputableInLogSpace (fun a => owner second sync (block a)) enc encBool := by
  cases sync
  · exact .const second
  · exact (hb.unaryEq (.const 0)).ite_decide (.const second) (.const (!second))

private theorem blockName_logSpace {pairs endpoint slot : α → ℕ} {second : α → Bool}
    (hp : ComputableInLogSpace pairs enc encUnary)
    (he : ComputableInLogSpace endpoint enc encUnary)
    (hs : ComputableInLogSpace slot enc encUnary)
    (ho : ComputableInLogSpace second enc encBool) :
    ComputableInLogSpace (fun a => blockName (pairs a) (second a) (endpoint a) (slot a))
      enc encUnary := by
  have hpair := (hs.unaryLt (.const 2)).ite_decide (prevPair_logSpace hp he) he
  have htwo : ComputableInLogSpace (fun _ : α => 2) enc encUnary := .const 2
  have hbase := ho.ite (htwo.unaryMul hp) (.const 0)
  exact (hbase.unaryAdd (htwo.unaryMul hpair)).unaryAdd (hs.unaryMod (.const 2))

private theorem slotName_logSpace (second sync : Bool) {pairs i k : α → ℕ}
    (hp : ComputableInLogSpace pairs enc encUnary) (hi : ComputableInLogSpace i enc encUnary)
    (hk : ComputableInLogSpace k enc encUnary) :
    ComputableInLogSpace (fun a => slotName second sync (pairs a) (i a) (k a)) enc encUnary := by
  have hb := hk.unaryDiv (.const 4)
  have hs := hk.unaryMod (.const 4)
  have he := endpoint_logSpace second sync hp hi hb
  exact blockName_logSpace hp he hs (owner_logSpace second sync hb)

private theorem rowPolarity_logSpace {w : ℕ} {rows : α → List (BitString w)} {j k : α → ℕ}
    (hr : ComputableInLogSpace rows enc (encList (encBitString w)))
    (hj : ComputableInLogSpace j enc encUnary) (hk : ComputableInLogSpace k enc encUnary) :
    ComputableInLogSpace (fun a => rowPolarity (rows a) (j a) (k a)) enc encBool := by
  have hrow := (optionGetD (fun _ : Fin w => false)).comp' (hr.getElem?' hj)
  have hofFn : ComputableInLogSpace (List.ofFn : BitString w → List Bool)
      (encBitString w) (encList encBool) := .of_finite _
  refine ((optionGetD false).comp' ((hofFn.comp' hrow).getElem?' hk)).congr_fun fun a => ?_
  simp only [rowPolarity, List.getD_eq_getElem?_getD]

end Space

private theorem outer_logSpace : ComputableInLogSpace (fun n => n + 3) encUnary encUnary :=
  (ComputableInLogSpace.id (encIn := encUnary)).unaryAdd (.const 3)

private theorem localRows_logSpace (second sync : Bool) :
    ComputableInLogSpace (fun p : ℕ × ℕ => localRows second sync (p.1 + 3) p.2)
      (encChunk encUnary) (encList (encBitString (arity sync * 4))) := by
  let hchunk := fst (encChunk encUnary) encUnary
  let hblock := snd (encChunk encUnary) encUnary
  have hp := outer_logSpace.comp' (fst' hchunk)
  have hi := snd' hchunk
  have hseam := (endpoint_logSpace second sync hp hi hblock).unaryEq (.const 0)
  have hexpected : ComputableInLogSpace (fun p : (ℕ × ℕ) × ℕ => expected sync p.2)
      (encTermIndex encUnary) encBool := by
    cases sync
    · exact .const true
    · exact hblock.unaryLt (.const 2)
  exact clockRows_logSpace (arity sync) hseam hexpected

private theorem adjacencyCount_logSpace (second : Bool) :
    ComputableInLogSpace (fun p : ℕ × ℕ => adjacencyCount second p.1 p.2)
      (encChunk encUnary) encUnary :=
  listLength.comp' (localRows_logSpace second false)

private theorem termCount_logSpace (second : Bool) :
    ComputableInLogSpace (termCount second) (encChunk encUnary) encUnary :=
  (adjacencyCount_logSpace second).unaryAdd (listLength.comp' (localRows_logSpace second true))

private theorem useSync_logSpace (second : Bool) :
    ComputableInLogSpace (fun ((n, i), j) => useSync second n i j)
      (encTermIndex encUnary) encBool :=
  ((adjacencyCount_logSpace second).comp' (fst (encChunk encUnary) encUnary)).unaryLe
    (snd (encChunk encUnary) encUnary)

private theorem termSize_logSpace (second : Bool) :
    ComputableInLogSpace (termSize second) (encTermIndex encUnary) encUnary :=
  (of_finite (fun sync : Bool => arity sync * 4)).comp' (useSync_logSpace second)

private theorem literalName_logSpace (second : Bool) :
    ComputableInLogSpace (literalName second) (encLiteralIndex encUnary) encUnary := by
  let hterm := fst (encTermIndex encUnary) encUnary
  let hk := snd (encTermIndex encUnary) encUnary
  let hchunk := fst' hterm
  have hp := outer_logSpace.comp' (fst' hchunk)
  have hi := snd' hchunk
  have hs := (useSync_logSpace second).comp' hterm
  refine (hs.ite (slotName_logSpace second true hp hi hk)
    (slotName_logSpace second false hp hi hk)).congr_fun ?_
  rintro ⟨⟨⟨n, i⟩, j⟩, k⟩
  cases h : useSync second n i j <;>
    simp only [literalName, h, Bool.false_eq_true, ite_false, ite_true]

private theorem literalPolarity_logSpace (second : Bool) :
    ComputableInLogSpace (literalPolarity second) (encLiteralIndex encUnary) encBool := by
  let hterm := fst (encTermIndex encUnary) encUnary
  let hk := snd (encTermIndex encUnary) encUnary
  let hchunk := fst' hterm
  have hj := snd' hterm
  have ha := (adjacencyCount_logSpace second).comp' hchunk
  have hs := (useSync_logSpace second).comp' hterm
  exact hs.ite
    (rowPolarity_logSpace ((localRows_logSpace second true).comp' hchunk) (hj.unarySub ha) hk)
    (rowPolarity_logSpace ((localRows_logSpace second false).comp' hchunk) hj hk)

private theorem length_localRows_le (second sync : Bool) (pairs i : ℕ) :
    (localRows second sync pairs i).length ≤ 2 ^ (arity sync * 4) := by
  rw [localRows, clockRows, ← length_enum (arity sync * 4)]
  exact List.length_filter_le _ _

private theorem termCount_le (second : Bool) (p : ℕ × ℕ) :
    termCount second p ≤ 2 ^ 8 + 2 ^ 12 := by
  rcases p with ⟨n, i⟩
  exact Nat.add_le_add (length_localRows_le second false (n + 3) i)
    (length_localRows_le second true (n + 3) i)

private theorem termSize_le (second : Bool) (p : (ℕ × ℕ) × ℕ) : termSize second p ≤ 12 := by
  rcases p with ⟨⟨n, i⟩, j⟩
  change arity (useSync second n i j) * 4 ≤ 12
  cases useSync second n i j <;> decide

/-- Encode the existing numerically named clock DNF with binary names and the existing framing. -/
public theorem illDNF_logSpace (second : Bool) :
    ComputableInLogSpace (fun n => CNF.relabel varIndex (illDNF n second))
      encUnary (encDNFOver encNat) :=
  (emitDNF_logSpace outer_logSpace (termCount_logSpace second) (termSize_logSpace second)
    (literalName_logSpace second) (literalPolarity_logSpace second) (2 ^ 8 + 2 ^ 12)
    (termCount_le second) (termSize_le second)).congr_fun
      (fun n => (emitClock_eq_illDNF second n).symm)

end Cslib.Complexity.G3ClockEmitter

/-!
## Exact term order for the streamed formula

An outer index addresses an unsplit clause. Its bounded inner loop emits the
split clauses in order; negating them under a fixed frontier term gives the
successor part of the losing formula. Independent inner occurrence counters
preserve the literal order required by the binary record encoding.
-/

namespace Cslib.Complexity.G3OrderedEmitter

open Cslib.Logic.PL
open G3Framing (getElem?_split3 indexedSplit)

private theorem split3_eq_range {V : Type*} (fresh : ℕ → V) (c : Clause V) :
    Clause.split3 fresh 0 c =
      (List.range (max 1 (c.length - 2))).map (indexedSplit fresh 0 c) := by
  apply List.ext_getElem
  · simp only [Clause.length_split3, List.length_map, List.length_range]
  · intro i hi hj
    have hb : i < max 1 (c.length - 2) := by
      simpa only [Clause.length_split3] using hi
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hi, getElem?_split3 _ _ _ _ hb,
      List.getElem_map, List.getElem_range]

/-- Read the unsplit clause at index `q`, defaulting to the empty clause outside the formula. -/
@[expose] public def rawAt {V : Type*} (φ : CNF V) (q : ℕ) : Clause V :=
  φ.getD q []

/-- Emit the 3-CNF clauses for one input clause, naming fresh variables by clause and slot. -/
public def splitAt {V : Type*} (φ : CNF V) (q : ℕ) : List (Clause (V ⊕ (ℕ × ℕ))) :=
  let c := rawAt φ q
  (List.range (max 1 (c.length - 2))).map
    (indexedSplit (fun i => .inr (q, i)) 0 (c.relabel Sum.inl))

public theorem to3CNF_eq_flatMap_splitAt {V : Type*} (φ : CNF V) :
    φ.to3CNF = (List.range φ.length).flatMap (splitAt φ) := by
  rw [CNF.to3CNF, Cslib.ForMathlib.List.zipIdx_eq_ofFn, List.ofFn_eq_map, List.flatMap_map,
    ← List.map_coe_finRange_eq_range, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  simp only [splitAt, rawAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem i.isLt, Option.getD_some]
  rw [split3_eq_range, Clause.length_relabel]

end Cslib.Complexity.G3OrderedEmitter

/-!
## Binary names for the boundary guard

The boundary endpoint is not the seam for either player. Thus the same
constant frontier truth table supplies the phase guard at every ring
size. Only the numeric names of its four variable occurrences vary.
-/

namespace Cslib.Complexity.G3GuardEmitter

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInLogSpace
open G3ClockDNF (frontierDNF frontierDNF_eq_rows frontierRows rowTerm)
open G3ClockPosition (varIndex)
open G3ClockEmitter (blockName blockName_logSpace range_templateTerm rowPolarity
  rowPolarity_logSpace seam_eq templateTerm varIndex_frontierVars)
open G3WriteBlock (guardEndpoint)

private def boundary (second : Bool) (m : ℕ) : ℕ :=
  if second then 2 * m + 3 else m + 1

private theorem boundary_eq (second : Bool) (m : ℕ) :
    (guardEndpoint m second).val = boundary second m := by
  cases second <;> rfl

private theorem boundary_ne_zero (second : Bool) (m : ℕ) : boundary second m ≠ 0 := by
  cases second <;> simp only [boundary, Bool.false_eq_true, ite_false, ite_true] <;> omega

private def guardName (second : Bool) (m occurrence : ℕ) : ℕ :=
  blockName (2 * m + 4) second (boundary second m) occurrence

private theorem guardName_logSpace {α : Type} {enc : α ↪ List Bool} (second : Bool)
    {m occurrence : α → ℕ} (hm : ComputableInLogSpace m enc encUnary)
    (hl : ComputableInLogSpace occurrence enc encUnary) :
    ComputableInLogSpace (fun x => guardName second (m x) (occurrence x)) enc encUnary := by
  have htwo := (const (encIn := enc) (encMid := encUnary) 2).unaryMul hm
  have hp := htwo.unaryAdd (.const 4)
  cases second
  · exact blockName_logSpace hp (hm.unaryAdd (.const 1)) hl (.const false)
  · exact blockName_logSpace hp (htwo.unaryAdd (.const 3)) hl (.const true)

/-- Emit the numbered frontier test at the end of the selected owner's write block. -/
public def guardTerms (second : Bool) (m : ℕ) : DNF ℕ :=
  (frontierRows false).map (templateTerm (guardName second m))

public theorem guardTerms_eq (second : Bool) (m : ℕ) :
    guardTerms second m = CNF.relabel varIndex (frontierDNF second (guardEndpoint m second)) := by
  rw [guardTerms, frontierDNF_eq_rows, seam_eq, boundary_eq,
    decide_eq_false (boundary_ne_zero second m), CNF.relabel, List.map_map]
  apply List.map_congr_left
  intro row _
  simp only [Function.comp_apply, rowTerm, Clause.relabel, List.map_ofFn, templateTerm]
  apply congrArg List.ofFn
  funext j
  apply congrArg (fun name => (name, row j))
  rw [varIndex_frontierVars, guardName, boundary_eq]

public theorem guardTerms_logSpace (second : Bool) :
    ComputableInLogSpace (guardTerms second) encUnary (encDNFOver encNat) := by
  let e := encProd encUnary encUnary
  let rows := frontierRows false
  have hm := (fst encUnary encUnary).comp' (fst e encUnary)
  have hj := (snd encUnary encUnary).comp' (fst e encUnary)
  have hk := snd e encUnary
  have hn := guardName_logSpace second hm hk
  have hb := rowPolarity_logSpace (.const rows) hj hk
  have hterms := map_range_const 4 (hn.unaryToBinary.pair hb)
  refine (map_range_const rows.length hterms).congr_fun fun m => ?_
  symm
  change (List.range rows.length).map (fun j =>
      (List.range 4).map fun k => (guardName second m k, rowPolarity rows j k)) =
    rows.map (templateTerm (guardName second m))
  trans (List.range rows.length).map (fun j =>
    templateTerm (guardName second m) (rows.getD j (fun _ => false)))
  · apply List.map_congr_left
    intro j _
    exact range_templateTerm _ _ _
  · simpa only [List.map_map, Function.comp_def] using
      congrArg (List.map (templateTerm (guardName second m)))
        (List.map_getD_range rows (fun _ => false))

end Cslib.Complexity.G3GuardEmitter

/-!
## Local framed clauses

The row compiler uses pins, writes, and four-clause implications for moving a
marker. These certificates emit exactly those lists, including tautologies
in unused slots. Intermediate names may have unary encodings.
-/

namespace Cslib.Complexity.G3ClauseEmitter

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInLogSpace
open G3IndexedRow (tautology pin writeClause markerClause)

variable {α V : Type} {enc : α ↪ List Bool} {encV : V ↪ List Bool}

private abbrev encLiteral (encV : V ↪ List Bool) := encProd encV encBool

public theorem absent_logSpace {f : α → Option V}
    (hf : ComputableInLogSpace f enc (encSilentOption encV)) :
    ComputableInLogSpace (fun x => (f x).isNone) enc encBool :=
  (of_isEmpty (encIn := encSilentOption encV) fun o => by cases o <;> rfl).comp' hf

private theorem tautology_logSpace {v : α → V} (hv : ComputableInLogSpace v enc encV) :
    ComputableInLogSpace (fun x => tautology (v x)) enc (encClause encV) :=
  (hv.pair (.const false)).listCons (listSingleton.comp' (hv.pair (.const true)))

public theorem pin_logSpace {v : α → V} {p : α → Option Bool}
    (hv : ComputableInLogSpace v enc encV)
    (hp : ComputableInLogSpace p enc (encSilentOption encBool)) :
    ComputableInLogSpace (fun x => pin (v x) (p x)) enc (encClause encV) := by
  have hbit := (optionGetD false).comp' hp
  refine ((absent_logSpace hp).ite (tautology_logSpace hv)
    (listSingleton.comp' (hv.pair hbit))).congr_fun fun x => ?_
  cases p x <;> simp only [pin, Option.elim_none, Option.elim_some, Option.isNone_none,
    Option.isNone_some, Option.getD_some, Bool.false_eq_true, ite_false, ite_true]

public theorem write_logSpace {dst src : α → V} {copied value direction : α → Bool}
    (hd : ComputableInLogSpace dst enc encV) (hs : ComputableInLogSpace src enc encV)
    (hc : ComputableInLogSpace copied enc encBool) (hv : ComputableInLogSpace value enc encBool)
    (hb : ComputableInLogSpace direction enc encBool) :
    ComputableInLogSpace
      (fun x => writeClause (dst x) (if copied x then .inr (src x) else .inl (value x))
        (direction x))
      enc (encClause encV) := by
  have hcopy := (hs.pair hb.bool_not).listCons (listSingleton.comp' (hd.pair hb))
  have hwrite := hb.ite (tautology_logSpace hd) (listSingleton.comp' (hd.pair hv))
  refine (hc.ite hcopy hwrite).congr_fun fun x => ?_
  cases copied x <;> simp only [Bool.false_eq_true, ite_false, ite_true, writeClause]

private theorem markerBackLiteral_logSpace (default : V) {dst : α → V}
    {src : α → Option V} (hd : ComputableInLogSpace dst enc encV)
    (hs : ComputableInLogSpace src enc (encSilentOption encV)) :
    ComputableInLogSpace (fun x => (src x).elim (dst x, false) fun v => (v, true))
      enc (encLiteral encV) := by
  have hi := (optionGetD default).comp' hs
  refine ((absent_logSpace hs).ite (hd.pair (.const false)) (hi.pair (.const true))).congr_fun
    fun x => ?_
  cases src x <;> simp only [Option.elim_none, Option.elim_some, Option.isNone_none,
    Option.isNone_some, Option.getD_some, Bool.false_eq_true, ite_false, ite_true]

public theorem marker_logSpace {dst : α → V} {src : α → Fin 3 → Option V}
    (hd : ComputableInLogSpace dst enc encV)
    (hs : ∀ i, ComputableInLogSpace (fun x => src x i) enc (encSilentOption encV))
    (j : Fin 4) :
    ComputableInLogSpace (fun x => markerClause (dst x) (src x) j) enc (encClause encV) := by
  rcases isEmpty_or_nonempty V with h | h
  · exact (const []).congr_fun fun x => (h.false (dst x)).elim
  obtain ⟨default⟩ := h
  refine Fin.cases ?_ (fun i => ?_) j
  · have hl i := markerBackLiteral_logSpace default hd (hs i)
    have h := (hd.pair (.const false)).listCons ((hl 0).listCons
      ((hl 1).listCons (listSingleton.comp' (hl 2))))
    exact h.congr_fun fun _ => rfl
  · have hi := hs i
    have hv := (optionGetD default).comp' hi
    have hpair : ComputableInLogSpace (fun x => [((src x i).getD default, false), (dst x, true)])
        enc (encClause encV) :=
      (hv.pair (.const false)).listCons (listSingleton.comp' (hd.pair (.const true)))
    refine ((absent_logSpace hi).ite (tautology_logSpace hd) hpair).congr_fun fun x => ?_
    change (src x i).elim _ _ = _
    cases src x i <;> simp only [Option.elim_none, Option.elim_some, Option.isNone_none,
      Option.isNone_some, Option.getD_some, Bool.false_eq_true, ite_false, ite_true]

public theorem select_logSpace {count : ℕ} (f : Fin count → α → V) (fallback : α → V)
    {index : α → ℕ} (hi : ComputableInLogSpace index enc encUnary)
    (hf : ∀ i, ComputableInLogSpace (f i) enc encV)
    (hd : ComputableInLogSpace fallback enc encV) :
    ComputableInLogSpace (fun x => if h : index x < count then f ⟨index x, h⟩ x else fallback x)
      enc encV := by
  induction count generalizing index with
  | zero =>
    exact hd.congr_fun fun _ => dite_eq_right (Nat.not_lt_zero _)
  | succ count ih =>
    have hrest := ih (fun i => f i.succ) (hi.unarySub (.const 1)) (fun i => hf i.succ)
    refine ((hi.unaryEq (.const 0)).ite_decide (hf 0) hrest).congr_fun fun x => ?_
    by_cases hz : index x = 0
    · have hlt : index x < count + 1 := by omega
      rw [dite_eq_left hlt, ite_eq_left hz]
      exact congrArg (fun i => f i x) (Fin.ext hz)
    · rw [ite_eq_right hz]
      by_cases hlt : index x < count + 1
      · have hb : index x - 1 < count := by omega
        rw [dite_eq_left hlt, dite_eq_left hb]
        apply congrArg (fun i => f i x)
        apply Fin.ext
        change index x = index x - 1 + 1
        omega
      · have hb : ¬index x - 1 < count := by omega
        rw [dite_eq_right hlt, dite_eq_right hb]

end Cslib.Complexity.G3ClauseEmitter

/-!
## Emit the width-three chunks of a clause

A chunk reads at most two original occurrences and names its incident links
using its own index. It does not construct any of the preceding chunks.
The output order is the order of `Clause.split3`, even for empty clauses.
-/

namespace Cslib.Complexity.G3SplitEmitter

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInLogSpace
open G3ClauseEmitter (absent_logSpace encLiteral)
open G3Framing (indexedSplit splitChunk)
open G3OrderedEmitter (split3_eq_range)

private def numericChunk (fresh : ℕ → ℕ) (c : Clause ℕ) (i : ℕ) : Clause ℕ :=
  if 0 < c.length then
    (if i = 0 then c.headD (0, false) else (fresh (i - 1), false)) ::
      (c[i + 1]?.toList ++ if i + 3 < c.length then [(fresh i, true)] else c[i + 2]?.toList)
  else []

private theorem numericChunk_eq (fresh : ℕ → ℕ) (c : Clause ℕ) (i : ℕ) :
    numericChunk fresh c i = indexedSplit fresh 0 c i := by
  cases c with
  | nil => rfl
  | cons l rest =>
    have hlen : i + 3 < rest.length + 1 ↔ i + 2 < rest.length := by omega
    simp only [numericChunk, indexedSplit, splitChunk, List.length_cons, Nat.zero_lt_succ,
      ite_true, List.headD_cons, Nat.zero_add, List.getElem?_cons_succ, hlen]

variable {α V : Type} {enc : α ↪ List Bool} {encV : V ↪ List Bool}

private theorem optionList_logSpace (default : V) {f : α → Option V}
    (h : ComputableInLogSpace f enc (encSilentOption encV)) :
    ComputableInLogSpace (fun x => (f x).toList) enc (encList encV) := by
  refine ((absent_logSpace h).ite (.const [])
    (listSingleton.comp' ((optionGetD default).comp' h))).congr_fun fun x => ?_
  cases f x <;> rfl

private theorem numericChunk_logSpace {c : α → Clause ℕ} {i : α → ℕ} {fresh : α → ℕ → ℕ}
    (hc : ComputableInLogSpace c enc (encClause encUnary))
    (hi : ComputableInLogSpace i enc encUnary)
    (hf : ComputableInLogSpace (fun p : α × ℕ => fresh p.1 p.2)
      (encProd enc encUnary) encUnary) :
    ComputableInLogSpace (fun x => numericChunk (fresh x) (c x) (i x))
      enc (encClause encUnary) := by
  have hlen := listLength.comp' hc
  have ha := ComputableInLogSpace.id (encIn := enc)
  have hcurrent := hf.comp' (ha.pair hi)
  have hprevious := hf.comp' (ha.pair (hi.unarySub (.const 1)))
  have hcarry : ComputableInLogSpace
      (fun x => if i x = 0 then (c x).headD (0, false) else (fresh x (i x - 1), false))
      enc (encLiteral encUnary) :=
    (hi.unaryEq (.const 0)).ite_decide
      ((listHeadD (0, false)).comp' hc) (hprevious.pair (.const false))
  have hmiddle := optionList_logSpace (0, false) (hc.getElem?' (hi.unaryAdd (.const 1)))
  have hlast : ComputableInLogSpace
      (fun x => if i x + 3 < (c x).length then [(fresh x (i x), true)] else (c x)[i x + 2]?.toList)
      enc (encClause encUnary) :=
    ((hi.unaryAdd (.const 3)).unaryLt hlen).ite_decide
      (listSingleton.comp' (hcurrent.pair (.const true)))
      (optionList_logSpace (0, false) (hc.getElem?' (hi.unaryAdd (.const 2))))
  exact ((const (encIn := enc) (encMid := encUnary) 0).unaryLt hlen).ite_decide
    (hcarry.listCons (hmiddle.listAppend hlast)) (.const [])

private theorem split3_logSpace {c : α → Clause ℕ} {fresh : α → ℕ → ℕ}
    (hc : ComputableInLogSpace c enc (encClause encUnary))
    (hf : ComputableInLogSpace (fun p : α × ℕ => fresh p.1 p.2)
      (encProd enc encUnary) encUnary) :
    ComputableInLogSpace (fun x => Clause.split3 (fresh x) 0 (c x))
      enc (encList (encClause encUnary)) := by
  have hone : ComputableInLogSpace (fun _ : α => 1) enc encUnary := .const 1
  have hcount := hone.unaryMax ((listLength.comp' hc).unarySub (.const 2))
  have hchunk := numericChunk_logSpace (fresh := fun (p : α × ℕ) i => fresh p.1 i)
    (hc.comp' (fst enc encUnary)) (snd enc encUnary)
    (hf.comp' (((fst enc encUnary).comp' (fst (encProd enc encUnary) encUnary)).pair
      (snd (encProd enc encUnary) encUnary)))
  refine (hcount.map_range hchunk).congr_fun fun x => ?_
  rw [split3_eq_range]
  apply List.map_congr_left
  intro i _
  exact (numericChunk_eq (fresh x) (c x) i).symm

private theorem indexedSplit_relabel {A B : Type} (fresh : ℕ → A) (name : A → B)
    (c : Clause A) (i : ℕ) :
    (indexedSplit fresh 0 c i).relabel name =
      indexedSplit (name ∘ fresh) 0 (c.relabel name) i := by
  cases c with
  | nil => rfl
  | cons first rest =>
    simp only [indexedSplit, splitChunk, Clause.relabel, List.map_cons, List.map_append,
      List.length_map, List.getElem?_map, Option.toList_map]
    split_ifs <;> rfl

end Cslib.Complexity.G3SplitEmitter

/-!
## Binary output of guarded successor clauses

Split each addressed raw clause, negate its literals, and convert the numeric
names to binary. For the loss test, prepend each enabled frontier term to
each negated clause. The order follows the original guarded DNF exactly.
-/

namespace Cslib.Complexity.G3LossEmitter

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInLogSpace
open G3ClauseEmitter (encLiteral)
open G3SplitEmitter (split3_logSpace indexedSplit_relabel)
open G3OrderedEmitter (rawAt splitAt split3_eq_range)

variable {α : Type} {enc : α ↪ List Bool}

public theorem splitFormula_logSpace {count : α → ℕ} {raw : α × ℕ → Clause ℕ}
    {fresh : (α × ℕ) × ℕ → ℕ}
    (hc : ComputableInLogSpace count enc encUnary)
    (hr : ComputableInLogSpace raw (encProd enc encUnary) (encClause encUnary))
    (hf : ComputableInLogSpace fresh (encProd (encProd enc encUnary) encUnary) encUnary) :
    ComputableInLogSpace (fun x => (List.range (count x)).flatMap fun q =>
      Clause.split3 (fun i => fresh ((x, q), i)) 0 (raw (x, q))) enc (encCNFOver encUnary) :=
  hc.flatMap_range_of_logSpace (split3_logSpace (fresh := fun p i => fresh (p, i)) hr hf)

private theorem clauseNegate_logSpace :
    ComputableInLogSpace (fun c : Clause ℕ => c.negate)
      (encClause encUnary) (encTermOver encNat) := by
  have hl := snd (encClause encUnary) (encLiteral encUnary)
  exact (ComputableInLogSpace.id (encIn := encClause encUnary)).mapWithInput
    (hl.fst'.unaryToBinary.pair hl.snd'.bool_not)

public theorem formulaNegate_logSpace {f : α → CNF ℕ}
    (hf : ComputableInLogSpace f enc (encCNFOver encUnary)) :
    ComputableInLogSpace (fun x => CNF.negate (f x)) enc (encDNFOver encNat) :=
  hf.mapWithInput (clauseNegate_logSpace.comp' (snd enc (encClause encUnary)))

public theorem guardPrepend_logSpace {guards negative : α → DNF ℕ}
    (hg : ComputableInLogSpace guards enc (encDNFOver encNat))
    (hn : ComputableInLogSpace negative enc (encDNFOver encNat)) :
    ComputableInLogSpace (fun x => (guards x).flatMap fun term => (negative x).map (term ++ ·))
      enc (encDNFOver encNat) := by
  let e := encTermOver encNat
  let f := encProd enc e
  have hrows := hn.comp' (fst enc e)
  have hp := (snd enc e).comp' (fst f e)
  have hr := snd f e
  refine ((listFlatten e).comp' (hg.mapWithInput (hrows.mapWithInput (hp.listAppend hr)))).congr_fun
    fun _ => List.flatMap_def

public theorem splitAt_relabel_eq {V : Type} (name : V ⊕ (ℕ × ℕ) → ℕ)
    (φ : CNF V) (q : ℕ) :
    (splitAt φ q).map (Clause.relabel name) =
      Clause.split3 (fun i => name (.inr (q, i))) 0 ((rawAt φ q).relabel (name ∘ Sum.inl)) := by
  rw [splitAt, split3_eq_range, List.map_map]
  simp only [Clause.length_relabel]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  rw [indexedSplit_relabel]
  simp only [Clause.relabel, List.map_map, Function.comp_def]
  have h : (rawAt φ q).map (fun x => Prod.map name id (Prod.map Sum.inl id x)) =
      (rawAt φ q).map (Prod.map (fun x => name (Sum.inl x)) id) := by
    apply List.map_congr_left
    rintro ⟨_, _⟩ _
    rfl
  rw [h]

public theorem relabelLoss_eq {V W : Type} (clock guards : DNF V) (step : CNF V) (name : V → W) :
    CNF.relabel name (G3LossGuard.lossFormula clock guards step) =
      CNF.relabel name clock ++ (CNF.relabel name guards).flatMap fun t =>
        ((step.relabel name).negate).map (t ++ ·) := by
  rw [G3LossGuard.lossFormula]
  simp only [CNF.relabel, CNF.negate, List.map_append, List.map_flatMap, List.flatMap_map,
    List.map_map, List.append_right_inj]
  apply List.flatMap_congr
  intro t _
  apply List.map_congr_left
  intro clause _
  simp only [Function.comp_apply, Clause.relabel, List.map_append, Clause.negate, List.map_map]
  apply congrArg ((Clause.relabel name t) ++ ·)
  apply List.map_congr_left
  rintro ⟨_, _⟩ _
  rfl

end Cslib.Complexity.G3LossEmitter
