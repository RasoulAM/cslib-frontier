/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.DynamicProgramming
public import CslibFrontier.Logics.Propositional.PseudoBoolean.Graph.Clique

/-!
# Certified weighted interval scheduling: a dynamic program that writes a VeriPB proof

Weighted interval scheduling takes `n` half-open intervals `[a i, f i)` with values `v i`, and asks
for the largest value `∑ i ∈ S, v i` of a set `S : Finset (Fin n)` of pairwise disjoint intervals:
`min (f i) (f j) ≤ max (a i) (a j)` for distinct `i, j ∈ S`. This file writes it as a
pseudo-Boolean problem and gives a dynamic program that writes, with its answer, a proof in the
kernel format of VeriPB that the answer is optimal, after §3.2 of [Demirović, McCreesh, McIlree,
Nordström, Oertel and Sidorov][DemirovicMcCreeshMcIlreeNordstromOertelSidorov2024] and the
interval-scheduling solver of its supplement. The proof is checked by
`Cslib.Logic.PL.VeriPB.checkRed`; nothing about the dynamic program is proved.

**The encoding.** Interval `i` is the variable `i`. A set of pairwise disjoint intervals is a
clique of the *compatibility graph* `Cslib.Logic.PL.VeriPB.IntervalScheduling.compat a f`, in which
distinct intervals are adjacent when they are disjoint, so the formula is the clique encoding of
that graph, `Cslib.Logic.PL.VeriPB.Graph.cliqueConstraints`: the clause `¬xᵢ ∨ ¬xⱼ` for each pair
`i < j` of overlapping intervals. The objective, to be minimized, is the negated value
`Cslib.Logic.PL.VeriPB.negProfit v`. The formula and objective encode the problem
(`Cslib.Logic.PL.VeriPB.IntervalScheduling.encodes`), so an accepted proof with the conclusion
`BOUNDS lb : q lb` certifies the optimum `-lb`
(`Cslib.Logic.PL.VeriPB.Encodes.isGreatest_of_checkRed`).

**The dynamic program** (`Cslib.Logic.PL.VeriPB.IntervalScheduling.certify`). It orders the
intervals by finishing time, empty intervals first, as `i₁, …, iₙ`, and computes the optimum `O_k`
of the first `k` of them: `O_k` is the larger of `O_{k-1}`, without `i_k`, and `O_p + v_{i_k}`,
with it, where `i_{p+1}, …, i_{k-1}` are the intervals before `i_k`, counted back from it, that
overlap it. The states are a simple sum, as the paper says: for each `k` the proof reifies, by
`Cslib.Logic.PL.VeriPB.reify`, the variable `P_k ⇔ ∑_{j ≤ k} v_{i_j} x_{i_j} ≤ O_k`, and derives
`P_k` as a unit:
* `P_{k-1} ∧ ¬x_{i_k} ⇒ P_k`, by adding the forward half of `P_{k-1}` to the backward half of
  `P_k`;
* `P_p ∧ x_{i_k} ⇒ P_k`, by adding the forward half of `P_p`, the backward half of `P_k` and the
  clauses `¬x_{i_j} ∨ ¬x_{i_k}` for `p < j < k`, each times `v_{i_j}`;
* `P_k` by RUP from these and the units `P_{k-1}` and `P_p`, after which the two sums are deleted.

The proof logs an optimal selection with `soli`, which adds the improving constraint
`∑ vᵢ xᵢ ≥ O_n + 1`; the forward half of `P_n` plus that constraint is refuted by `P_n`. The
conclusion is `BOUNDS -O_n : q -O_n`. The order is not trusted: in another order the derivations
fail, and the checker rejects the proof. That the checker accepts it is not proved, nor that the
claimed optimum is right; the theorem
`Cslib.Logic.PL.VeriPB.IntervalScheduling.isGreatest_of_checkRed_certify` turns acceptance into
optimality.

## Main definitions

* `Cslib.Logic.PL.VeriPB.IntervalScheduling.compat`: the compatibility graph of the intervals.
* `Cslib.Logic.PL.VeriPB.IntervalScheduling.certify`: the proof-logging dynamic program.
* `Cslib.Logic.PL.VeriPB.IntervalScheduling.certifyImpl`: the compiled `O(n^2)` implementation of
  `certify`.

## Main results

* `Cslib.Logic.PL.VeriPB.IntervalScheduling.encodes`: the encoding is correct.
* `Cslib.Logic.PL.VeriPB.IntervalScheduling.isGreatest_of_checkRed_certify`: if the checker
  accepts the proof of the dynamic program, its answer is the optimum.
* `Cslib.Logic.PL.VeriPB.IntervalScheduling.certify_eq_certifyImpl`: unconditional `@[csimp]`
  equivalence between `certify` and `certifyImpl`.

## References

* [E. Demirović, C. McCreesh, M. J. McIlree, J. Nordström, A. Oertel, K. Sidorov, *Pseudo-Boolean
  Reasoning About States and Transitions to Certify Dynamic Programming and Decision Diagram
  Algorithms*][DemirovicMcCreeshMcIlreeNordstromOertelSidorov2024]
-/

public section

namespace Cslib.Logic.PL.VeriPB.IntervalScheduling

open Graph

variable {n : ℕ}

/-! ### The encoding -/

/-- **The compatibility graph** of the intervals `[a i, f i)`: distinct intervals are adjacent when
they are disjoint, `min (f i) (f j) ≤ max (a i) (a j)`. -/
@[expose]
def compat (a f : Fin n → ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ min (f i) (f j) ≤ max (a i) (a j)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    rw [min_comm, max_comm]
    exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (a f : Fin n → ℕ) : DecidableRel (compat a f).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- **The interval scheduling encoding is correct**: the clique encoding of the compatibility
graph and the negated value encode the maximization of the value over the sets of pairwise
disjoint intervals. -/
theorem encodes (a f v : Fin n → ℕ) :
    Encodes (cliqueConstraints (compat a f)) (negProfit v)
      {S : Finset (Fin n) | (S : Set (Fin n)).Pairwise fun i j => min (f i) (f j) ≤ max (a i) (a j)}
      fun S => ∑ i ∈ S, (v i : ℤ) :=
  encodes_negProfit v fun σ => by
    rw [forall_holds_cliqueConstraints_iff]
    exact ⟨fun h _ hi _ hj hij => (h hi hj hij).2, fun h _ hi _ hj hij => ⟨hij, h hi hj hij⟩⟩

/-! ### The proof-logging dynamic program -/

/-- The intervals `i` and `j` overlap. -/
@[expose] def overlaps (a f : Fin n → ℕ) (i j : Fin n) : Bool :=
  decide (max (a i) (a j) < min (f i) (f j))

/-- Insert `x` into a list sorted by `key`, preserving order on ties. -/
@[expose] def insertBy (key : Fin n → ℕ) (x : Fin n) : List (Fin n) → List (Fin n)
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insertBy key x ys

/-- The order of the dynamic program: by finishing time, empty intervals first. -/
@[expose] def order (a f : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).foldr (insertBy fun i => if a i < f i then f i else 0) []

/-- A prefix of the order: its optimum, an optimal selection, and the numbers of the forward and
backward halves of its reified bound `P` and of the unit `P`. -/
structure Pref where
  /-- The optimum of the prefix. -/
  opt : ℕ
  /-- An optimal selection of interval indices. -/
  sel : List ℕ
  /-- The constraint number of the forward reification half. -/
  fwd : ℕ
  /-- The constraint number of the backward reification half. -/
  bwd : ℕ
  /-- The constraint number of the derived unit `P`. -/
  unit : ℕ

/-- A placeholder prefix, never reached. -/
@[expose] def noPref : Pref := ⟨0, [], 0, 0, 0⟩

/-- The bound `∑ vᵢ xᵢ ≤ O` on the intervals `is`, as `∑ vᵢ ¬xᵢ ≥ ∑ vᵢ - O`, without zero
coefficients. -/
@[expose] def bound (v : Fin n → ℕ) (is : List (Fin n)) (O : ℕ) : PBConstr :=
  ⟨(is.filter (v · ≠ 0)).map fun i => (v i, (i.val, false)), (is.map v).sum - O⟩

/-- The number of the clause `¬xᵢ ∨ ¬xⱼ` in the formula `F`. -/
@[expose] def clauseId (F : List PBConstr) (i j : Fin n) : ℕ :=
  F.idxOf ⟨[(1, ((min i j).val, false)), (1, ((max i j).val, false))], 1⟩ + 1

/-- One step of the dynamic program, for the next interval `i` of the order `ord`: reify the bound
of the prefix ending at `i` and derive it as a unit. -/
@[expose] def step (a f v : Fin n → ℕ) (F : List PBConstr) (ord : List (Fin n))
    (X : ProofLog × List Pref) (i : Fin n) : ProofLog × List Pref :=
  let (e, Ps) := X
  let k := Ps.length
  let prev := Ps.getLastD noPref
  -- The intervals before `i`, counted back from it, that overlap it.
  let over := ((ord.take (k - 1)).reverse.takeWhile (overlaps a f i)).reverse
  let pp := Ps.getD (k - 1 - over.length) noPref
  let (O, sel) := if prev.opt < pp.opt + v i then (pp.opt + v i, i.val :: pp.sel)
    else (prev.opt, prev.sel)
  let (e, z, fw, bw) := e.reify (bound v (ord.take k) O)
  let (e, t₀) := e.pol [.id prev.fwd, .id bw, .add]
  let (e, t₁) := e.pol ([.id pp.fwd, .id bw, .add] ++
    (over.filter (v · ≠ 0)).flatMap fun j => [.id (clauseId F j i), .mul (v j), .add])
  let (e, u) := e.rup (Clause.toPB [(z, true)]) [.neg, .id prev.unit, .id t₀, .id pp.unit, .id t₁]
  (e.deld [t₀, t₁], Ps ++ [⟨O, sel, fw, bw, u⟩])

/-- **The proof-logging dynamic program** for the intervals `[a i, f i)` of values `v`. It returns a
claimed optimum and a candidate VeriPB proof with the conclusion `BOUNDS -optimum : q -optimum` for
the clique encoding of the compatibility graph and the negated value. No theorem says that the
checker accepts the proof or that the claimed optimum is right; when
`Cslib.Logic.PL.VeriPB.checkRed` accepts the proof on an instance, the claimed optimum is the
optimum there (`Cslib.Logic.PL.VeriPB.IntervalScheduling.isGreatest_of_checkRed_certify`). -/
@[expose] def certify (a f v : Fin n → ℕ) : Certificate ℕ :=
  let F := cliqueConstraints (compat a f)
  let ord := order a f
  -- The solution is logged first, so its improving constraint is `F.length + 1`.
  let (e, z, fw, bw) := ProofLog.reify ⟨[], F.length + 2, n⟩ (bound v [] 0)
  let (e, u) := e.rup (Clause.toPB [(z, true)]) [.neg, .id bw]
  let (e, Ps) := ord.foldl (step a f v F ord) (e, [⟨0, [], fw, bw, u⟩])
  let last := Ps.getLastD noPref
  let (e, r) := e.pol [.id last.fwd, .id (F.length + 1), .add]
  let (e, q) := e.rup ⟨[], 1⟩ [.id last.unit, .id r]
  ⟨last.opt, e.proof [.soli ((List.finRange n).map fun i => (i.val, decide (i.val ∈ last.sel)))]
    (.bounds (some (-last.opt)) q (some (-last.opt)) none)⟩

/-- **If the checker accepts the proof of the dynamic program, its answer is the optimum**: the
largest value of a set of pairwise disjoint intervals. -/
theorem isGreatest_of_checkRed_certify {a f v : Fin n → ℕ}
    (h : checkRed (cliqueConstraints (compat a f)) (some (negProfit v)) (certify a f v).proof =
      true) :
    IsGreatest ((fun S : Finset (Fin n) => ∑ i ∈ S, v i) ''
      {S : Finset (Fin n) |
        (S : Set (Fin n)).Pairwise fun i j => min (f i) (f j) ≤ max (a i) (a j)})
      (certify a f v).optimum :=
  (encodes a f v).isGreatest_natCast_of_checkRed (fun _ => by
    push_cast
    rfl) h rfl

/-! ### Compiled `O(n^2)` implementation -/

/-- Extract `(u, v)` from a non-edge clause `¬x_u ∨ ¬x_v`. -/
@[inline]
private def clausePair? : PBConstr → Option (ℕ × ℕ)
  | ⟨[(1, (u, false)), (1, (v, false))], 1⟩ => some (u, v)
  | _ => none

/-- Index the `1`-based first occurrence of each non-edge clause `¬x_u ∨ ¬x_v` (`u, v < n`) of a
formula in an `n × n` table (`0` denotes absence). -/
private def indexClauses (n : ℕ) :
    List PBConstr → ℕ → Vector (Vector ℕ n) n → Vector (Vector ℕ n) n
  | [], _, tbl => tbl
  | c :: cs, idx, tbl =>
    let tbl' := match clausePair? c with
      | some (u, v) =>
        if h : u < n ∧ v < n then
          if tbl[u][v] = 0 then tbl.modify u (·.set v idx) else tbl
        else tbl
      | none => tbl
    indexClauses n cs (idx + 1) tbl'

/-- `O(1)` lookup matching `clauseId F i j` via the `n × n` clause table `ids` and `fLen`. -/
@[inline]
private def lookupClause (ids : Vector (Vector ℕ n) n) (fLen : ℕ) (i j : Fin n) : ℕ :=
  let id := ids[min i j][max i j]
  if id = 0 then fLen + 1 else id

/-- Result of scanning overlapping predecessors immediately before an interval in `ord`. -/
private structure OverScan where
  /-- Prefix index `k - 1 - over.length` preceding the overlapping suffix. -/
  pred : ℕ
  /-- Cutting-planes operations for overlapping predecessors with nonzero value. -/
  ops : List PolOp

/-- Scan `ordArr` backward from `idx` while intervals overlap `i`, accumulating `pol` operations
in forward order without materializing an intermediate overlap list. -/
private def scanOver (aArr fArr vArr : Vector ℕ n) (ids : Vector (Vector ℕ n) n) (fLen : ℕ)
    (ordArr : Array (Fin n)) (i : Fin n) (ai fi : ℕ) : ℕ → List PolOp → OverScan
  | 0, acc => ⟨0, acc⟩
  | idx + 1, acc =>
    if h : idx < ordArr.size then
      let j := ordArr[idx]
      if max ai aArr[j] < min fi fArr[j] then
        let vj := vArr[j]
        let acc' := if vj ≠ 0 then
          .id (lookupClause ids fLen j i) :: .mul vj :: .add :: acc
        else acc
        scanOver aArr fArr vArr ids fLen ordArr i ai fi idx acc'
      else ⟨idx + 1, acc⟩
    else ⟨idx + 1, acc⟩

/-- Accumulator for the `O(n^2)` interval-scheduling dynamic program. -/
private structure DPState where
  /-- Kernel proof log accumulated so far. -/
  log : ProofLog
  /-- Prefix states stored in an array for `O(1)` random access and amortized `O(1)` push. -/
  ps : Array Pref
  /-- Nonzero prefix terms `(v j, (j, false))` stored in reverse prefix order. -/
  revNeg : List (ℕ × Std.Internal.Sat.Literal ℕ)
  /-- Negated nonzero prefix terms `(v j, (j, true))` stored in reverse prefix order. -/
  revPos : List (ℕ × Std.Internal.Sat.Literal ℕ)
  /-- Running sum of `v j` over the processed prefix. -/
  valSum : ℕ

/-- One `O(k)` step of the compiled dynamic program, matching `step` on interval `i` via `O(1)`
clause lookup and incremental bound reification. -/
private def stepImpl (aArr fArr vArr : Vector ℕ n) (ids : Vector (Vector ℕ n) n) (fLen : ℕ)
    (ordArr : Array (Fin n)) (st : DPState) (i : Fin n) : DPState :=
  let ⟨log, ps, revNeg, revPos, valSum⟩ := st
  let m := ps.size - 1
  let prev := ps.getD m noPref
  let scan := scanOver aArr fArr vArr ids fLen ordArr i aArr[i] fArr[i] m []
  let pp := ps.getD scan.pred noPref
  let vi := vArr[i]
  let (O, sel) := if prev.opt < pp.opt + vi then (pp.opt + vi, i.val :: pp.sel)
    else (prev.opt, prev.sel)
  let valSum' := valSum + vi
  let revNeg' := if vi ≠ 0 then (vi, (i.val, false)) :: revNeg else revNeg
  let revPos' := if vi ≠ 0 then (vi, (i.val, true)) :: revPos else revPos
  let deg := valSum' - O
  let z := log.var
  let fw := log.next + 1
  let bw := log.next + 3
  let fwdStep : TopStep :=
    .red ⟨(deg, (z, false)) :: revNeg'.reverse, deg⟩ [(z, .zero)] (some []) none
  let negDeg := valSum' + 1 - deg
  let bwdStep : TopStep :=
    .red ⟨(negDeg, (z, true)) :: revPos', negDeg⟩ [(z, .one)] (some []) none
  let e : ProofLog := ⟨bwdStep :: fwdStep :: log.steps, log.next + 4, z + 1⟩
  let (e, t₀) := e.pol [.id prev.fwd, .id bw, .add]
  let (e, t₁) := e.pol (.id pp.fwd :: .id bw :: .add :: scan.ops)
  let (e, u) := e.rup (Clause.toPB [(z, true)]) [.neg, .id prev.unit, .id t₀, .id pp.unit, .id t₁]
  ⟨e.deld [t₀, t₁], ps.push ⟨O, sel, fw, bw, u⟩, revNeg', revPos', valSum'⟩

/-- **Compiled `O(n^2)` implementation** of `Cslib.Logic.PL.VeriPB.IntervalScheduling.certify`:
indexes `cliqueConstraints (compat a f)` into an `n × n` table in one `O(n^2)` pass, keeps prefix
states in an array updated in place, maintains prefix bound terms and their normal-form negations
incrementally, and builds the `soli` assignment via an `O(n)` boolean array. -/
def certifyImpl (a f v : Fin n → ℕ) : Certificate ℕ :=
  let aArr := Vector.ofFn a
  let fArr := Vector.ofFn f
  let vArr := Vector.ofFn v
  let F := cliqueConstraints (compat (fun i => aArr[i]) (fun i => fArr[i]))
  let fLen := F.length
  let ids := indexClauses n F 1 (Vector.ofFn fun _ => Vector.replicate n 0)
  let keys := Vector.ofFn fun i : Fin n => if aArr[i] < fArr[i] then fArr[i] else 0
  let ord := (List.finRange n).foldr (insertBy fun i => keys[i]) []
  let ordArr := ord.toArray
  let (e, z, fw, bw) := ProofLog.reify ⟨[], fLen + 2, n⟩ (bound v [] 0)
  let (e, u) := e.rup (Clause.toPB [(z, true)]) [.neg, .id bw]
  let init : DPState :=
    ⟨e, (Array.emptyWithCapacity (ordArr.size + 1)).push ⟨0, [], fw, bw, u⟩, [], [], 0⟩
  let final := ord.foldl (stepImpl aArr fArr vArr ids fLen ordArr) init
  let last := final.ps.getD (final.ps.size - 1) noPref
  let (e, r) := final.log.pol [.id last.fwd, .id (fLen + 1), .add]
  let (e, q) := e.rup ⟨[], 1⟩ [.id last.unit, .id r]
  let inSel := last.sel.foldl (fun arr x => arr.setIfInBounds x true) (Array.replicate n false)
  let soli := (List.finRange n).map fun i => (i.val, inSel.getD i.val false)
  ⟨last.opt, e.proof [.soli soli] (.bounds (some (-last.opt)) q (some (-last.opt)) none)⟩

private theorem indexClauses_spec (n : ℕ) :
    ∀ (cs : List PBConstr) (idx : ℕ) (tbl : Vector (Vector ℕ n) n) (u v : Fin n), 0 < idx →
      (indexClauses n cs idx tbl)[u][v] =
        let c : PBConstr := ⟨[(1, (u.val, false)), (1, (v.val, false))], 1⟩
        if tbl[u][v] = 0 then if c ∈ cs then idx + cs.idxOf c else 0 else tbl[u][v]
  | [], _, _, _, _, _ => by simp [indexClauses]
  | c :: cs, idx, tbl, u, v, hpos => by
    rw [indexClauses, indexClauses_spec n cs (idx + 1) _ u v (Nat.succ_pos _)]
    unfold clausePair?
    split <;> grind

private theorem nodup_order (a f : Fin n → ℕ) : (order a f).Nodup := by
  have hins (k : Fin n → ℕ) (x : Fin n) (l : List (Fin n)) : (insertBy k x l).Perm (x :: l) := by
    induction l with
    | nil => exact .refl _
    | cons y ys ih =>
      exact if h : k x ≤ k y then by simp [insertBy, h]
        else by simpa [insertBy, h] using (ih.cons y).trans (.swap x y ys)
  have hfold (k : Fin n → ℕ) (l : List (Fin n)) : (l.foldr (insertBy k) []).Perm l := by
    induction l with | nil => exact .nil | cons x _ ih => exact (hins k x _).trans (ih.cons x)
  exact (hfold _ (List.finRange n)).nodup_iff.2 (List.nodup_finRange n)

private theorem scanOver_eq (a f v : Fin n → ℕ) (ids : Vector (Vector ℕ n) n) (fLen : ℕ)
    (ord : List (Fin n)) (i : Fin n) : ∀ (idx : ℕ) (_ : idx ≤ ord.length) (acc : List PolOp),
      let over := ((ord.take idx).reverse.takeWhile (overlaps a f i)).reverse
      scanOver (Vector.ofFn a) (Vector.ofFn f) (Vector.ofFn v) ids fLen ord.toArray i (a i) (f i)
          idx acc =
        ⟨idx - over.length,
          ((over.filter (v · ≠ 0)).flatMap fun j =>
            [.id (lookupClause ids fLen j i), .mul (v j), .add]) ++ acc⟩
  | 0, _, acc => by simp [scanOver]
  | idx + 1, hidx, acc => by
    have hlt : idx < ord.length := Nat.lt_of_succ_le hidx
    simp only [scanOver, List.size_toArray, hlt, ↓reduceDIte, List.getElem_toArray, Fin.getElem_fin,
      Vector.getElem_ofFn, List.take_succ_eq_append_getElem hlt, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.takeWhile_cons]
    by_cases hov : max (a i) (a ord[idx]) < min (f i) (f ord[idx])
    · simp only [hov, overlaps, decide_true, ↓reduceIte,
        scanOver_eq a f v ids fLen ord i idx (Nat.le_of_lt hlt)]
      by_cases hv : v ord[idx] ≠ 0 <;> simp [hv, List.append_assoc]
    · simp [hov, overlaps]

private theorem negate_bound_of_nodup {v : Fin n → ℕ} {is : List (Fin n)} (hnd : is.Nodup)
    (O : ℕ) :
    (bound v is O).negate =
      ⟨((is.filter (v · ≠ 0)).map fun j => (v j, (j.val, true))).reverse,
        (is.map v).sum + 1 - ((is.map v).sum - O)⟩ := by
  have hsum (l : List (Fin n)) : ((l.filter (v · ≠ 0)).map v).sum = (l.map v).sum := by
    induction l with | nil => rfl | cons _ _ ih => grind
  have hvars : ((bound v is O).terms.map PBConstr.termVar).Nodup := by
    simpa [bound, List.map_map, Function.comp_def] using (hnd.filter _).map Fin.val_injective
  rw [PBConstr.negate, PBConstr.normalize_of_nodup hvars (by grind [bound])]
  simp only [bound, PBConstr.coeffSum, List.map_reverse, List.sum_reverse, List.map_map,
    Function.comp_def, Std.Internal.Sat.Literal.negate, Bool.not_false, hsum]

private theorem getD_foldl_setIfInBounds_true :
    ∀ (l : List ℕ) (arr : Array Bool) (x : ℕ), x < arr.size →
      (l.foldl (fun a k => a.setIfInBounds k true) arr).getD x false =
        (decide (x ∈ l) || arr.getD x false)
  | [], _, _, _ => by simp
  | k :: ks, arr, x, hx => by
    rw [List.foldl_cons, getD_foldl_setIfInBounds_true ks _ x (by simpa using hx)]
    by_cases hkx : k = x <;> simp [hkx, eq_comm, Array.getD_eq_getD_getElem?, hx]

/-- **Unconditional `@[csimp]` equivalence** between `IntervalScheduling.certify` and its
`O(n^2)` compiled implementation `IntervalScheduling.certifyImpl`. -/
@[csimp] theorem certify_eq_certifyImpl : @certify = @certifyImpl := by
  funext n a f v
  simp only [certify, certifyImpl, order, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
  set F := cliqueConstraints (compat a f)
  set ord := (List.finRange n).foldr (insertBy fun i => if a i < f i then f i else 0) []
  set ids := indexClauses n F 1 (Vector.ofFn fun _ => Vector.replicate n 0)
  have hlook (i j : Fin n) : lookupClause ids F.length i j = clauseId F i j := by
    rw [lookupClause, clauseId, indexClauses_spec n F 1 _ (min i j) (max i j) Nat.one_pos]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_replicate, ↓reduceIte]
    split_ifs <;> grind [List.idxOf_eq_length]
  have hgetLast (ps : Array Pref) : ps.getD (ps.size - 1) noPref = ps.toList.getLastD noPref := by
    simp [Array.getD_eq_getD_getElem?, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  have hgetD (ps : Array Pref) (p : ℕ) : ps.getD p noPref = ps.toList.getD p noPref := by
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  set initReify := ProofLog.reify ⟨[], F.length + 2, n⟩ (bound v [] 0)
  set initRup := initReify.1.rup (Clause.toPB [(initReify.2.1, true)]) [.neg, .id initReify.2.2.2]
  let P₀ : Pref := ⟨0, [], initReify.2.2.1, initReify.2.2.2, initRup.2⟩
  let fImpl := stepImpl (Vector.ofFn a) (Vector.ofFn f) (Vector.ofFn v) ids F.length ord.toArray
  let inv (pref : List (Fin n)) (st : DPState) (X : ProofLog × List Pref) : Prop :=
    st.log = X.1 ∧ st.ps.toList = X.2 ∧ st.ps.size = pref.length + 1 ∧
      st.revNeg = ((pref.filter (v · ≠ 0)).map fun j => (v j, (j.val, false))).reverse ∧
      st.revPos = ((pref.filter (v · ≠ 0)).map fun j => (v j, (j.val, true))).reverse ∧
      st.valSum = (pref.map v).sum
  have hloop : ∀ rest pref st X, pref ++ rest = ord → inv pref st X →
      (rest.foldl fImpl st).log = (rest.foldl (step a f v F ord) X).1 ∧
      (rest.foldl fImpl st).ps.toList = (rest.foldl (step a f v F ord) X).2 := fun rest => by
    induction rest with
    | nil => exact fun _ _ _ _ h => ⟨h.1, h.2.1⟩
    | cons i rest ih =>
      intro pref st X hsplit ⟨hlog, hps, hsz, hneg, hpos, hsum⟩
      have htake0 : ord.take pref.length = pref := by rw [← hsplit, List.take_left]
      have htake1 : ord.take (pref.length + 1) = pref ++ [i] := by
        simpa [← hsplit, List.append_assoc] using List.take_left (l₁ := pref ++ [i]) (l₂ := rest)
      have hprev : st.ps.getD pref.length noPref = X.2.getLastD noPref := by
        rw [← Nat.add_sub_cancel pref.length 1, ← hsz, hgetLast, hps]
      have hlenX : X.2.length = pref.length + 1 := by rw [← hps, Array.length_toList, hsz]
      have hscan := scanOver_eq a f v ids F.length ord i pref.length
        ((Nat.le_add_right _ _).trans_eq (by rw [← List.length_append, hsplit])) []
      have hnegb := negate_bound_of_nodup (v := v)
        ((nodup_order a f).sublist (List.take_sublist (pref.length + 1) ord))
      refine ih (pref ++ [i]) _ _ (by simpa [List.append_assoc] using hsplit) ?_
      simp only [fImpl, stepImpl, step, hlog, hsz, hlenX, Nat.add_sub_cancel, hprev, hgetD, hps,
        hscan, hlook, Fin.getElem_fin, Vector.getElem_ofFn, ProofLog.reify, reifyFwd, reifyBwd,
        hnegb]
      by_cases hvi : v i ≠ 0 <;>
        simp [inv, hvi, htake0, htake1, bound, PBConstr.impl, hneg, hpos, hsum, hps, hsz,
          Std.Internal.Sat.Literal.negate, List.cons_append]
  obtain ⟨hlog, hps⟩ := hloop ord []
    ⟨initRup.1, (Array.emptyWithCapacity (ord.toArray.size + 1)).push P₀, [], [], 0⟩
    (initRup.1, [P₀]) rfl (by simp [inv, Array.emptyWithCapacity])
  rw [hgetLast, hps, hlog]
  simp only [P₀, getD_foldl_setIfInBounds_true, Array.size_replicate, Fin.is_lt]
  simp [ord, Array.getD_eq_getD_getElem?, Fin.is_lt]

end Cslib.Logic.PL.VeriPB.IntervalScheduling

end
