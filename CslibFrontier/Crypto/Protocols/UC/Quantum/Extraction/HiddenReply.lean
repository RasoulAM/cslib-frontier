/-
Copyright (c) 2026 Peter Rindal, Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal, Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Extraction.Recording
import CslibFrontier.Crypto.Protocols.UC.Quantum.Extraction.LateHits
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Expect

/-!
# Hidden-reply online extraction for the quantum UC random oracle

This module lifts the two-stage recording and late-hit bounds from
`CslibFrontier.Crypto.Protocols.UC.Quantum.Extraction.{Recording,LateHits}` to full adaptive
`QMachine` executions on `HiddenPort`, including runs with zero extraction requests and runs with
multiple extraction requests.

An adaptive caller `Z` on `HiddenPort` interacts with a routed random oracle (coherent queries and
classical reads) and may issue extraction requests `.extract t` whose reply is hidden (`Unit`).
`tableHiddenRO` answers `.extract t` as a no-op on a uniform random table, whereas
`layoutExtractRO` records the first-hit database address on the first `.extract t` call into
private recording wires `rec` (via `recordFirstHitStep`), ignores subsequent `.extract` calls, and
sets `lateDisagree` whenever a post-request classical read returns `t` at an address other than the
recorded first hit.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.HiddenPort`, `.Lend`, `.Reply`,
  `.queryReadCost`, `.readCost`: ports and query/read cost functions for the hidden-reply
  extractable random oracle.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.ExtractState`: classical state recording the first
  extraction target/answer pair and whether a subsequent classical read disagreed with it.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.tableHiddenRO`, `.layoutExtractRO`,
  `.runLayoutExtractRO`: the ideal uniform-table and layout-parameterized extractable oracle
  machines and full-state runner.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.ExtractWires`, `.extractLayout`, `.extractRec`,
  `.extractRecEnc`, `.extractRO`, `.runExtractRO`: concrete default wire layout instantiation of
  `layoutExtractRO`.

## Main results

* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.abs_expect_layoutExtractRO_sub_tableHiddenRO_le`:
  any `[0, 1]`-valued score on the caller's output under `layoutExtractRO` differs from
  `tableHiddenRO` by at most `8 * q * √(2 / 2 ^ n)` for any mixed initial state `ρ`.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.abs_extractRO_sub_tableHiddenRO_le`:
  Boolean distinguishing specialization for `extractRO`.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.prob_layoutExtractRO_lateDisagree_le`:
  the probability that `layoutExtractRO` flags `lateDisagree` is at most
  `8 * q * √(2 / 2 ^ n) + 2 * r / 2 ^ n + (32 / 9) * q ^ 3 / 2 ^ n` for any mixed initial state
  `ρ` and arbitrary return type `β`.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.prob_extractRO_lateDisagree_le`:
  specialization of the late-disagreement bound to `extractRO`.

## References

* [J. Don, S. Fehr, C. Majenz, C. Schaffner, *Online-Extractability in the Quantum
  Random-Oracle Model*][DonFehrMajenzSchaffner2022]
-/

namespace Cslib.Crypto.Protocols.UC.Quantum.Extraction

open Cslib.Quantum

public section

/-- Ports of a routed random oracle augmented with a hidden-reply extraction request `.extract t`.
-/
inductive HiddenPort (X : Type) (n : ℕ) : Type
  /-- A standard routed random-oracle call (coherent query or classical read). -/
  | ro (p : RoutedOracle.Port X)
  /-- A hidden-reply extraction request for target bit string `t`. -/
  | extract (t : Fin n → Bool)

/-- Wires lent by a caller on `HiddenPort`: routed oracle calls lend their usual wires, while
extraction requests lend no wires. -/
abbrev HiddenPort.Lend {X : Type} (a n : ℕ) : HiddenPort X n → Type
  | .ro p => RoutedOracle.Port.Lend a n p
  | .extract _ => Empty

/-- Classical replies on `HiddenPort`: routed oracle calls return their usual replies, while
extraction requests return `Unit` (the extracted address is hidden from the caller). -/
abbrev HiddenPort.Reply {X : Type} {n : ℕ} : HiddenPort X n → Type
  | .ro p => RoutedOracle.Port.Reply (fun _ => Fin n → Bool) p
  | .extract _ => Unit

/-- Cost charging `1` for every routed oracle query or classical read and `0` for extraction
requests. -/
@[expose] def HiddenPort.queryReadCost {X : Type} {n : ℕ} : HiddenPort X n → ℕ
  | .ro _ => 1
  | .extract _ => 0

/-- Cost charging `1` only for classical reads and `0` for coherent queries and extraction requests.
-/
@[expose] def HiddenPort.readCost {X : Type} {n : ℕ} : HiddenPort X n → ℕ
  | .ro (.read _) => 1
  | _ => 0

/-- Classical state of `layoutExtractRO`: the first extraction target and recorded address (if any
extraction request has occurred) together with the late-disagreement flag. -/
structure ExtractState (X : Type) (n : ℕ) : Type where
  /-- First extraction target `t` and recorded first-hit address `ξ`, once requested. -/
  recorded : Option ((Fin n → Bool) × Option X)
  /-- Whether a post-request classical read returned `t` at an address other than `ξ`. -/
  lateDisagree : Bool

/-- Ideal uniform-table random oracle answering `.extract` requests as no-ops. -/
noncomputable abbrev tableHiddenRO {X : Type} [Fintype X] [DecidableEq X] {a n : ℕ}
    (addr : (Fin a → Bool) → Option X) :
    QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty
      (HiddenPort.Lend (X := X) a n) HiddenPort.Reply where
  State := Cslib.Quantum.TableRegister.Table (fun _ : X => Fin n → Bool)
  init := ProbComp.uniform _
  handle
    | .ro p => (RoutedOracle.TableRO (fun _ => Fin n → Bool) addr
        (fun _ => Function.Embedding.refl _)).handle p
    | .extract _ => fun T => pure ((), T)

/-- Layout-parameterized compressed random oracle that records the first-hit address on the first
`.extract t` request, ignores further `.extract` requests, and tracks late classical read
disagreements. -/
noncomputable abbrev layoutExtractRO {X : Type} [Fintype X] [LinearOrder X] {a n m : ℕ}
    (addr : (Fin a → Bool) → Option X) {O : Type} [Wires O]
    (L : OracleLayout.DBLayout O X n) (rec : Fin m ↪ O) (hrec : L.MissesDB rec)
    (recEnc : Option X ↪ (Fin m → Bool)) :
    QMachine O (fun _ : Empty => Empty) OracleSpec.empty
      (HiddenPort.Lend (X := X) a n) HiddenPort.Reply where
  State := ExtractState X n
  init := pure ⟨none, false⟩
  handle
    | .ro (.query S) => fun s => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl
        ⟨a + n + Fintype.card X * (n + 1), RoutedOracle.layoutQueryActWires L,
          .unitary (Cslib.Quantum.CompressedOracle.typedQueryGate
            (fun _ => Function.Embedding.refl _) (RoutedOracle.routedAddr addr S))⟩))
        fun _ => pure ((), s)
    | .ro (.read x) => fun s =>
        RoutedOracle.readStep (fun _ => Function.Embedding.refl _)
          (L.map Function.Embedding.inl) x fun v =>
          pure (v, ⟨s.recorded, s.lateDisagree || match s.recorded with
            | none => false
            | some (t, ξ) => decide (v = t ∧ some x ≠ ξ)⟩)
    | .extract t => fun s =>
        match s.recorded with
        | none => recordFirstHitStep (L.map Function.Embedding.inl)
            (rec.trans Function.Embedding.inl)
            (fun i q h => hrec i q (Sum.inl.inj h)) recEnc t fun ξ =>
            pure ((), ⟨some (t, ξ), s.lateDisagree⟩)
        | some _ => pure ((), s)

/-- Joint distribution of caller output and final `ExtractState` when running `Z` against
`layoutExtractRO` from initial device state `ρ`. -/
@[expose] noncomputable def runLayoutExtractRO {X : Type} [Fintype X] [LinearOrder X]
    {a n m : ℕ} (addr : (Fin a → Bool) → Option X) {O : Type} [Wires O]
    (L : OracleLayout.DBLayout O X n) (rec : Fin m ↪ O) (hrec : L.MissesDB rec)
    (recEnc : Option X ↪ (Fin m → Bool)) {WZ β : Type} [Wires WZ]
    (Z : ProbOracleComp (QPorts WZ (HiddenPort.Lend (X := X) a n) HiddenPort.Reply) β)
    {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ρ : DeviceState (Wires.card WZ) Ref Unit) : PMF (β × ExtractState X n) :=
  (ProbOracleComp.runWith (closedHandler (WZ ⊕ O))
    (((layoutExtractRO addr L rec hrec recEnc).host WZ).runFrom Z ⟨none, false⟩)
    (zeroExtend ρ (Wires.card O))).map Prod.fst

/-- Default private wire register for `extractRO`: standard compressed-oracle wires plus one
recording wire per `Option X` value. -/
abbrev ExtractWires (X : Type) [Fintype X] (n : ℕ) : Type :=
  RoutedOracle.ROWires X n ⊕ Fin (Fintype.card (Option X))

/-- Default database layout on `ExtractWires X n`. -/
@[expose] noncomputable def extractLayout (X : Type) [Fintype X] (n : ℕ) :
    OracleLayout.DBLayout (ExtractWires X n) X n :=
  RoutedOracle.roLayout.map Function.Embedding.inl

/-- Default recording-register embedding into `ExtractWires X n`. -/
@[expose] def extractRec (X : Type) [Fintype X] (n : ℕ) :
    Fin (Fintype.card (Option X)) ↪ ExtractWires X n :=
  Function.Embedding.inr

/-- The default recording wires are disjoint from the database wires of `extractLayout`. -/
theorem extractRec_missesDB (X : Type) [Fintype X] (n : ℕ) :
    (extractLayout X n).MissesDB (extractRec X n) :=
  fun _ _ => Sum.inr_ne_inl

/-- One-hot encoding of `Option X` into `Fin (Fintype.card (Option X)) → Bool`. -/
@[expose] noncomputable def extractRecEnc (X : Type) [Fintype X] :
    Option X ↪ (Fin (Fintype.card (Option X)) → Bool) :=
  ⟨fun o i => decide (Fintype.equivFin (Option X) o = i), fun o₁ o₂ h => by
    have h' := congrFun h (Fintype.equivFin (Option X) o₁)
    simp only [decide_true] at h'
    exact (Fintype.equivFin (Option X)).injective (of_decide_eq_true h'.symm).symm⟩

/-- Default hidden-reply extractable random oracle on `ExtractWires X n`. -/
noncomputable abbrev extractRO {X : Type} [Fintype X] [LinearOrder X] {a n : ℕ}
    (addr : (Fin a → Bool) → Option X) :
    QMachine (ExtractWires X n) (fun _ : Empty => Empty) OracleSpec.empty
      (HiddenPort.Lend (X := X) a n) HiddenPort.Reply :=
  layoutExtractRO addr (extractLayout X n) (extractRec X n)
    (extractRec_missesDB X n) (extractRecEnc X)

/-- Joint distribution of caller output and final `ExtractState` under `extractRO`. -/
@[expose] noncomputable def runExtractRO {X : Type} [Fintype X] [LinearOrder X]
    {a n : ℕ} (addr : (Fin a → Bool) → Option X) {WZ β : Type} [Wires WZ]
    (Z : ProbOracleComp (QPorts WZ (HiddenPort.Lend (X := X) a n) HiddenPort.Reply) β)
    {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ρ : DeviceState (Wires.card WZ) Ref Unit) : PMF (β × ExtractState X n) :=
  runLayoutExtractRO addr (extractLayout X n) (extractRec X n)
    (extractRec_missesDB X n) (extractRecEnc X) Z ρ

end

/-! ### Internal two-stage decomposition at the first extraction request -/

section Internal

open Cslib.Quantum.CompressedOracle (typedDecode typedQueryGate typedTableAnswer)
open Cslib.Quantum.TableRegister (Table)
open OracleHistory OracleLayout

/-- Shorthand for an adaptive caller program on `HiddenPort`. -/
private abbrev HiddenProg (WZ X : Type) (a n : ℕ) (β : Type) : Type :=
  ProbOracleComp (QPorts WZ (HiddenPort.Lend (X := X) a n) HiddenPort.Reply) β

/-- A continuation program carrying a fixed `queryReadCost` budget `q`. -/
private abbrev BoundedHiddenProg (WZ X : Type) (a n q : ℕ) (β : Type) : Type :=
  { c : HiddenProg WZ X a n β //
      OracleComp.IsCostBounded (portCost HiddenPort.queryReadCost) c q }

/-- Embedding the oracle's recording wires into the hosted register `WZ ⊕ O`. -/
private abbrev jointRec {WZ O : Type} {m : ℕ} (rec : Fin m ↪ O) : Fin m ↪ WZ ⊕ O :=
  rec.trans Function.Embedding.inr

private theorem jointRec_missesDB {WZ O X : Type} [Wires WZ] [Wires O] {n m : ℕ}
    {L : DBLayout O X n} {rec : Fin m ↪ O} (hrec : L.MissesDB rec) :
    (jointLayout L WZ).MissesDB (jointRec rec) :=
  fun i q h => hrec i q (Sum.inr_injective h)

private theorem jointRec_ne_progEmb {WZ O : Type} {m : ℕ} (rec : Fin m ↪ O) :
    ∀ i j, jointRec (WZ := WZ) rec i ≠ progEmb WZ j :=
  fun _ => fun
    | .inl _ => Sum.inr_ne_inl
    | .inr e => e.elim

/-- Device operation implementing a routed coherent query on the table side. -/
private noncomputable abbrev tableQueryOp {X WZ : Type} {a n : ℕ}
    (addr : (Fin a → Bool) → Option X) (T : Table (fun _ : X => Fin n → Bool))
    (S : X → Bool) (l : Fin (a + n) ↪ WZ) : QOp (WZ ⊕ Empty) :=
  ⟨a + n, (Function.Embedding.inr : Fin (a + n) ↪ Empty ⊕ Fin (a + n)).trans (resolve l),
    .unitary (xorGate (typedTableAnswer (fun _ => .refl _) (RoutedOracle.routedAddr addr S) T))⟩

/-- Device operation implementing a routed coherent query on the compressed side. -/
private noncomputable abbrev layoutQueryOp {X O WZ : Type} [Fintype X] [DecidableEq X] [Wires O]
    {a n : ℕ} (L : DBLayout O X n) (addr : (Fin a → Bool) → Option X)
    (S : X → Bool) (l : Fin (a + n) ↪ WZ) : QOp (WZ ⊕ O) :=
  ⟨a + n + Fintype.card X * (n + 1), (RoutedOracle.layoutQueryActWires L).trans (resolve l),
    .unitary (typedQueryGate (fun _ => .refl _) (RoutedOracle.routedAddr addr S))⟩

/-- Pre-request table-side stage: executes `Z` against `tableHiddenRO` up to the first `.extract t`
call, returning `.inl (b, ∅)` on runs with no extraction request and `.inr (t, cont)` at the first
`.extract t` call. -/
private noncomputable def preTable {X : Type} [Fintype X] [DecidableEq X] {a n : ℕ}
    (addr : (Fin a → Bool) → Option X) {WZ β : Type} [Wires WZ] (q : ℕ) :
    (Z : HiddenProg WZ X a n β) →
    OracleComp.IsCostBounded (portCost HiddenPort.queryReadCost) Z q →
    Table (fun _ : X => Fin n → Bool) →
    ProbOracleComp (ClosedPorts (WZ ⊕ Empty))
      ((β × Finset X) ⊕ (Fin n → Bool) × BoundedHiddenProg WZ X a n q β)
  | .pure b, _, _ => pure (Sum.inl (b, ∅))
  | .liftBind (.inl k) cont, hZ, T =>
      PFunctor.FreeM.liftBind (Sum.inl k) fun i =>
        preTable addr q (cont i) (hZ.cont_of_liftBind i) T
  | .liftBind (.inr (.inl op)) cont, hZ, T =>
      PFunctor.FreeM.liftBind (Sum.inr (Sum.inl (op.map Function.Embedding.inl))) fun x =>
        preTable addr q (cont x) (hZ.cont_of_liftBind x) T
  | .liftBind (.inr (.inr ⟨.ro (.query S), l⟩)) cont, hZ, T =>
      PFunctor.FreeM.liftBind (Sum.inr (Sum.inl (tableQueryOp addr T S l))) fun _ =>
        preTable addr q (cont ()) (hZ.cont_of_liftBind ()) T
  | .liftBind (.inr (.inr ⟨.ro (.read x), _⟩)) cont, hZ, T =>
      preTable addr q (cont (T x)) (hZ.cont_of_liftBind (T x)) T
  | .liftBind (.inr (.inr ⟨.extract t, _⟩)) cont, hZ, _ =>
      pure (Sum.inr (t, ⟨cont (), hZ.cont_of_liftBind ()⟩))

/-- Pre-request compressed-side stage: executes `Z` against `layoutExtractRO` up to the first
`.extract t` call, returning `.inl (b, ∅)` on runs with no extraction request and `.inr (t, cont)`
at the first `.extract t` call. -/
private noncomputable def preCompressed {X : Type} [Fintype X] [LinearOrder X] {a n : ℕ}
    {O : Type} [Wires O] (L : DBLayout O X n)
    (addr : (Fin a → Bool) → Option X) {WZ β : Type} [Wires WZ] (q : ℕ) :
    (Z : HiddenProg WZ X a n β) →
    OracleComp.IsCostBounded (portCost HiddenPort.queryReadCost) Z q →
    ProbOracleComp (ClosedPorts (WZ ⊕ O))
      ((β × Finset X) ⊕ (Fin n → Bool) × BoundedHiddenProg WZ X a n q β)
  | .pure b, _ => pure (Sum.inl (b, ∅))
  | .liftBind (.inl k) cont, hZ =>
      PFunctor.FreeM.liftBind (Sum.inl k) fun i =>
        preCompressed L addr q (cont i) (hZ.cont_of_liftBind i)
  | .liftBind (.inr (.inl op)) cont, hZ =>
      PFunctor.FreeM.liftBind (Sum.inr (Sum.inl (op.map Function.Embedding.inl))) fun x =>
        preCompressed L addr q (cont x) (hZ.cont_of_liftBind x)
  | .liftBind (.inr (.inr ⟨.ro (.query S), l⟩)) cont, hZ =>
      PFunctor.FreeM.liftBind (Sum.inr (Sum.inl (layoutQueryOp L addr S l))) fun _ =>
        preCompressed L addr q (cont ()) (hZ.cont_of_liftBind ())
  | .liftBind (.inr (.inr ⟨.ro (.read x), _⟩)) cont, hZ =>
      RoutedOracle.readStep (fun _ => .refl _) (jointLayout L WZ) x fun v =>
        preCompressed L addr q (cont v) (hZ.cont_of_liftBind v)
  | .liftBind (.inr (.inr ⟨.extract t, _⟩)) cont, hZ =>
      pure (Sum.inr (t, ⟨cont (), hZ.cont_of_liftBind ()⟩))

/-- Post-request table-side continuation: executes `c` against `tableHiddenRO` while treating all
further `.extract` calls as no-ops and accumulating read addresses `x` with `T x = t` into `acc`.
-/
private noncomputable def postTable {X : Type} [Fintype X] [DecidableEq X] {a n : ℕ}
    (addr : (Fin a → Bool) → Option X) {WZ β : Type} [Wires WZ] (t : Fin n → Bool) :
    HiddenProg WZ X a n β → Finset X → Table (fun _ : X => Fin n → Bool) →
    ProbOracleComp (ClosedPorts (WZ ⊕ Empty)) (β × Finset X)
  | .pure b, acc, _ => pure (b, acc)
  | .liftBind (.inl k) cont, acc, T =>
      PFunctor.FreeM.liftBind (Sum.inl k) fun i => postTable addr t (cont i) acc T
  | .liftBind (.inr (.inl op)) cont, acc, T =>
      PFunctor.FreeM.liftBind (Sum.inr (Sum.inl (op.map Function.Embedding.inl))) fun x =>
        postTable addr t (cont x) acc T
  | .liftBind (.inr (.inr ⟨.ro (.query S), l⟩)) cont, acc, T =>
      PFunctor.FreeM.liftBind (Sum.inr (Sum.inl (tableQueryOp addr T S l))) fun _ =>
        postTable addr t (cont ()) acc T
  | .liftBind (.inr (.inr ⟨.ro (.read x), _⟩)) cont, acc, T =>
      postTable addr t (cont (T x)) (if T x = t then insert x acc else acc) T
  | .liftBind (.inr (.inr ⟨.extract _, _⟩)) cont, acc, T =>
      postTable addr t (cont ()) acc T

/-- Post-request compressed-side continuation: executes `c` against `layoutExtractRO` while treating
all further `.extract` calls as no-ops and accumulating classical read hits `v = t` into `acc`. -/
private noncomputable def postCompressed {X : Type} [Fintype X] [LinearOrder X] {a n : ℕ}
    {O : Type} [Wires O] (L : DBLayout O X n)
    (addr : (Fin a → Bool) → Option X) {WZ β : Type} [Wires WZ] (t : Fin n → Bool) :
    HiddenProg WZ X a n β → Finset X → ProbOracleComp (ClosedPorts (WZ ⊕ O)) (β × Finset X)
  | .pure b, acc => pure (b, acc)
  | .liftBind (.inl k) cont, acc =>
      PFunctor.FreeM.liftBind (Sum.inl k) fun i => postCompressed L addr t (cont i) acc
  | .liftBind (.inr (.inl op)) cont, acc =>
      PFunctor.FreeM.liftBind (Sum.inr (Sum.inl (op.map Function.Embedding.inl))) fun x =>
        postCompressed L addr t (cont x) acc
  | .liftBind (.inr (.inr ⟨.ro (.query S), l⟩)) cont, acc =>
      PFunctor.FreeM.liftBind (Sum.inr (Sum.inl (layoutQueryOp L addr S l))) fun _ =>
        postCompressed L addr t (cont ()) acc
  | .liftBind (.inr (.inr ⟨.ro (.read x), _⟩)) cont, acc =>
      RoutedOracle.readStep (fun _ => .refl _) (jointLayout L WZ) x fun v =>
        postCompressed L addr t (cont v) (if v = t then insert x acc else acc)
  | .liftBind (.inr (.inr ⟨.extract _, _⟩)) cont, acc =>
      postCompressed L addr t (cont ()) acc

/-- Two-stage compressed recording program splitting `Z` at its first `.extract` call. -/
private noncomputable abbrev twoStageRecord {X : Type} [Fintype X] [LinearOrder X]
    {a n m q : ℕ} (addr : (Fin a → Bool) → Option X) {O : Type} [Wires O]
    (L : DBLayout O X n) (rec : Fin m ↪ O) (hrec : L.MissesDB rec)
    (recEnc : Option X ↪ (Fin m → Bool)) {WZ β : Type} [Wires WZ]
    (Z : HiddenProg WZ X a n β)
    (hZ : OracleComp.IsCostBounded (portCost HiddenPort.queryReadCost) Z q) :
    ProbOracleComp (ClosedPorts (WZ ⊕ O)) ((β × Finset X) × Option (Option X)) :=
  preCompressed L addr q Z hZ >>=
    Sum.elim (fun b => pure (b, none)) fun p =>
      recordFirstHitStep (jointLayout L WZ) (jointRec rec) (jointRec_missesDB hrec) recEnc p.1
        fun ξ => (fun b => (b, some ξ)) <$> postCompressed L addr p.1 p.2.val ∅

/-- Boolean late-disagreement indicator for a `twoStageRecord` outcome. -/
private def lateDisagreeInd {X β : Type} [DecidableEq X]
    (p : (β × Finset X) × Option (Option X)) : Bool :=
  match p.2 with
  | none => false
  | some ξ => decide (∃ x ∈ p.1.2, some x ≠ ξ)

section Compressed

open QMachine (host_runFrom_port_bind)

variable {X : Type} [Fintype X] [LinearOrder X] {a n m q : ℕ}
  (addr : (Fin a → Bool) → Option X) {O : Type} [Wires O]
  (L : DBLayout O X n) (rec : Fin m ↪ O) (hrec : L.MissesDB rec)
  (recEnc : Option X ↪ (Fin m → Bool)) {WZ β : Type} [Wires WZ]

/-- After the first extraction has recorded `some (t, ξ)`, running `c` against `layoutExtractRO`
keeps `recorded = some (t, ξ)` and computes `lateDisagree` from the accumulated read hits of
`postCompressed`. -/
private theorem runFrom_layoutExtractRO_of_some (t : Fin n → Bool) (ξ : Option X)
    (c : HiddenProg WZ X a n β) (acc : Finset X) (d : Bool) :
    ((layoutExtractRO addr L rec hrec recEnc).host WZ).runFrom c
        ⟨some (t, ξ), d || decide (∃ x ∈ acc, some x ≠ ξ)⟩ =
      (fun p => (p.1, ⟨some (t, ξ), d || decide (∃ x ∈ p.2, some x ≠ ξ)⟩)) <$>
        postCompressed L addr t c acc := by
  let M := layoutExtractRO addr L rec hrec recEnc
  let flag (s : Finset X) : Bool := d || decide (∃ x ∈ s, some x ≠ ξ)
  induction c using PFunctor.FreeM.rec generalizing acc with
  | pure _ => rfl
  | liftBind qq cont ih =>
    rcases qq with k | op | ⟨(S | x) | _, l⟩
    · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun i => ih i acc)
    · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun x => ih x acc)
    · refine (host_runFrom_port_bind (M := M) (.ro (.query S)) l cont _).trans ?_
      exact congrArg (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl (layoutQueryOp L addr S l))))
        (funext fun _ => ih () acc)
    · refine (host_runFrom_port_bind (M := M) (.ro (.read x)) l cont _).trans ?_
      rw [show (M.handle (.ro (.read x))).run _ = RoutedOracle.readStep (fun _ => .refl _)
          (L.map Function.Embedding.inl) x fun v =>
            pure (v, ⟨some (t, ξ), flag acc || decide (v = t ∧ some x ≠ ξ)⟩) from rfl,
        RoutedOracle.simulate_read]
      refine congrArg (PFunctor.FreeM.liftBind _) (funext fun _ =>
        congrArg (PFunctor.FreeM.liftBind _) (funext fun h =>
          congrArg (PFunctor.FreeM.liftBind _) (funext fun _ =>
            (congrArg (fun d' => (M.host WZ).runFrom _ ⟨some (t, ξ), d'⟩) (by
              by_cases hv : typedDecode (.refl _) h = t
              · rw [Bool.eq_iff_iff]
                simp only [flag, hv, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, true_and,
                  Finset.mem_insert, exists_eq_or_imp]
                exact or_assoc.trans (or_congr_right or_comm)
              · simp only [flag, hv, ↓reduceIte, false_and, decide_false, Bool.or_false])).trans
              (ih _ _))))
    · exact ih () acc

/-- Full hosted `layoutExtractRO` execution projected to `(output, lateDisagree)` equals the
two-stage `recordFirstHitStep` program built from `preCompressed` and `postCompressed`. -/
private theorem map_runFrom_layoutExtractRO_eq (Z : HiddenProg WZ X a n β)
    (hZ : OracleComp.IsCostBounded (portCost HiddenPort.queryReadCost) Z q) :
    (fun p => (p.1, p.2.lateDisagree)) <$>
        ((layoutExtractRO addr L rec hrec recEnc).host WZ).runFrom Z ⟨none, false⟩ =
      (fun p => (p.1.1, lateDisagreeInd p)) <$> twoStageRecord addr L rec hrec recEnc Z hZ := by
  let M := layoutExtractRO addr L rec hrec recEnc
  induction Z using PFunctor.FreeM.rec with
  | pure _ => rfl
  | liftBind qq cont ih =>
    rcases qq with k | op | ⟨(S | x) | t, l⟩
    · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun i => ih i (hZ.cont_of_liftBind i))
    · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun x => ih x (hZ.cont_of_liftBind x))
    · exact congrArg (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl (layoutQueryOp L addr S l))))
        (funext fun _ => ih () (hZ.cont_of_liftBind ()))
    · refine (congrArg _ (host_runFrom_port_bind (M := M) (.ro (.read x)) l cont _)).trans ?_
      rw [show (M.handle (.ro (.read x))).run ⟨none, false⟩ =
          RoutedOracle.readStep (fun _ => .refl _) (L.map Function.Embedding.inl) x
            fun v => pure (v, (⟨none, false⟩ : ExtractState X n)) from rfl,
        RoutedOracle.simulate_read]
      exact congrArg (PFunctor.FreeM.liftBind _) (funext fun _ =>
        congrArg (PFunctor.FreeM.liftBind _) (funext fun _ =>
          congrArg (PFunctor.FreeM.liftBind _) (funext fun _ => ih _ (hZ.cont_of_liftBind _))))
    · refine (congrArg _ (host_runFrom_port_bind (M := M) (.extract t) l cont _)).trans ?_
      refine (congrArg (fun a => (fun p => (p.1, p.2.lateDisagree)) <$>
        (a >>= fun r => (M.host WZ).runFrom (cont r.1) r.2))
        (simulate_recordFirstHitStep (L.map Function.Embedding.inl)
          (rec.trans Function.Embedding.inl) (fun i q h => hrec i q (Sum.inl.inj h))
          recEnc (resolve l) t fun ξ => pure ((), ⟨some (t, ξ), false⟩))).trans ?_
      refine congrArg (PFunctor.FreeM.liftBind _) (funext fun _ =>
        congrArg (PFunctor.FreeM.liftBind _) (funext fun h =>
          congrArg (PFunctor.FreeM.liftBind _) (funext fun _ => ?_)))
      have hpost := runFrom_layoutExtractRO_of_some addr L rec hrec recEnc t
        (typedDecode recEnc h) (cont ()) ∅ false
      simp only [Finset.notMem_empty, false_and, exists_false, decide_false, Bool.false_or] at hpost
      simp only [M, ProbOracleComp.simulate_pure, PFunctor.FreeM.bind_eq_bind, pure_bind,
        hpost, PFunctor.FreeM.map_eq_map, Functor.map_map, lateDisagreeInd]

/-- Erasing the extraction state from hosted `layoutExtractRO` execution matches the hidden-reply
two-stage recording program. -/
private theorem fst_runFrom_layoutExtractRO_eq (Z : HiddenProg WZ X a n β)
    (hZ : OracleComp.IsCostBounded (portCost HiddenPort.queryReadCost) Z q) :
    Prod.fst <$> ((layoutExtractRO addr L rec hrec recEnc).host WZ).runFrom Z ⟨none, false⟩ =
      Prod.fst <$> (preCompressed L addr q Z hZ >>=
        Sum.elim pure fun p =>
          recordFirstHitStep (jointLayout L WZ) (jointRec rec) (jointRec_missesDB hrec) recEnc p.1
            fun _ => postCompressed L addr p.1 p.2.val ∅) := by
  have hmap := congrArg (Prod.fst <$> ·)
    (map_runFrom_layoutExtractRO_eq addr L rec hrec recEnc Z hZ)
  simp only [Functor.map_map, map_bind] at hmap ⊢
  refine hmap.trans (congrArg (preCompressed L addr q Z hZ >>= ·) (funext ?_))
  rintro (b | p)
  · rfl
  · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun _ =>
      congrArg (PFunctor.FreeM.liftBind _) (funext fun _ =>
        congrArg (PFunctor.FreeM.liftBind _) (funext fun _ => by
          simp only [PFunctor.FreeM.map_eq_map, Functor.map_map])))

end Compressed

section TableAndCoupling

/-- Erasing the table state from hosted `tableHiddenRO` execution on a continuation matches
`postTable`. -/
private theorem fst_runFrom_tableHiddenRO_post {X : Type} [Fintype X] [DecidableEq X] {a n : ℕ}
    (addr : (Fin a → Bool) → Option X) {WZ β : Type} [Wires WZ]
    (t : Fin n → Bool) (c : HiddenProg WZ X a n β) (acc : Finset X)
    (T : Table (fun _ : X => Fin n → Bool)) :
    Prod.fst <$> ((tableHiddenRO addr).host WZ).runFrom c T =
      Prod.fst <$> postTable addr t c acc T := by
  induction c using PFunctor.FreeM.rec generalizing acc with
  | pure _ => rfl
  | liftBind qq cont ih =>
    rcases qq with k | op | ⟨(S | x) | _, l⟩
    · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun i => ih i acc)
    · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun x => ih x acc)
    · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun _ => ih () acc)
    · exact ih (T x) _
    · exact ih () acc

/-- Erasing the table state from hosted `tableHiddenRO` execution matches the two-stage table
program built from `preTable` and `postTable`. -/
private theorem fst_runFrom_tableHiddenRO_eq {X : Type} [Fintype X] [DecidableEq X]
    {a n q : ℕ} (addr : (Fin a → Bool) → Option X) {WZ β : Type} [Wires WZ]
    (Z : HiddenProg WZ X a n β)
    (hZ : OracleComp.IsCostBounded (portCost HiddenPort.queryReadCost) Z q)
    (T : Table (fun _ : X => Fin n → Bool)) :
    Prod.fst <$> ((tableHiddenRO addr).host WZ).runFrom Z T =
      Prod.fst <$> (preTable addr q Z hZ T >>=
        Sum.elim pure fun p => postTable addr p.1 p.2.val ∅ T) := by
  induction Z using PFunctor.FreeM.rec with
  | pure _ => rfl
  | liftBind qq cont ih =>
    rcases qq with k | op | ⟨(S | x) | t, l⟩
    · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun i => ih i (hZ.cont_of_liftBind i))
    · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun x => ih x (hZ.cont_of_liftBind x))
    · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun _ => ih () (hZ.cont_of_liftBind ()))
    · exact ih (T x) (hZ.cont_of_liftBind (T x))
    · exact fst_runFrom_tableHiddenRO_post addr t (cont ()) ∅ T

private theorem coupled_roQuery {X O WZ γ : Type} [Fintype X] [DecidableEq X] [Wires O] [Wires WZ]
    {a n : ℕ} (L : DBLayout O X n) (addr : (Fin a → Bool) → Option X)
    (S : X → Bool) (l : Fin (a + n) ↪ WZ)
    {k : Table (fun _ : X => Fin n → Bool) → ProbOracleComp (ClosedPorts (WZ ⊕ Empty)) γ}
    {k' : ProbOracleComp (ClosedPorts (WZ ⊕ O)) γ}
    (hk : RoutedOracle.Coupled (fun _ => .refl _) (jointLayout L WZ) (progEmb WZ) k k') :
    RoutedOracle.Coupled (fun _ => .refl _) (jointLayout L WZ) (progEmb WZ)
      (fun T => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl (tableQueryOp addr T S l))) fun _ => k T)
      (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl (layoutQueryOp L addr S l))) fun _ => k') := by
  have h := RoutedOracle.Coupled.query (L := jointLayout L WZ) (ι := progEmb WZ)
    (enc := fun _ => .refl _)
    ((Fin.castAddEmb n).trans (l.trans Function.Embedding.inl))
    ((Fin.natAddEmb a).trans (l.trans Function.Embedding.inl))
    (lentQuery L l) (RoutedOracle.routedAddr addr S) (fun T _ => k T) (fun _ => k') hk
  rwa [appendEmb_lent l _, RoutedOracle.queryWires_resolve L l] at h

private theorem dbLocal_roQuery {X O WZ γ : Type} [Fintype X] [LinearOrder X] [Wires O] [Wires WZ]
    {a n q : ℕ} (L : DBLayout O X n) (addr : (Fin a → Bool) → Option X)
    (S : X → Bool) (l : Fin (a + n) ↪ WZ)
    {k : ProbOracleComp (ClosedPorts (WZ ⊕ O)) γ} (hk : DBLocal (jointLayout L WZ) q k) :
    DBLocal (jointLayout L WZ) (q + 1)
      (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl (layoutQueryOp L addr S l))) fun _ => k) := by
  have h := DBLocal.query (L := jointLayout L WZ)
    (((Fin.castAddEmb n).trans (l.trans Function.Embedding.inl)).trans (progEmb WZ))
    (((Fin.natAddEmb a).trans (l.trans Function.Embedding.inl)).trans (progEmb WZ))
    (lentQuery L l) (RoutedOracle.routedAddr addr S) (fun _ => k) hk
  rwa [RoutedOracle.queryWires_resolve L l] at h

variable {X : Type} [Fintype X] [LinearOrder X] {a n : ℕ} {O : Type} [Wires O]
  (L : DBLayout O X n) (addr : (Fin a → Bool) → Option X) {WZ β : Type} [Wires WZ]

/-- The pre-request table and compressed stages are coupled under `jointLayout L WZ` and
`progEmb WZ`. -/
private theorem pre_coupled {q : ℕ} (Z : HiddenProg WZ X a n β)
    (hZ : OracleComp.IsCostBounded (portCost HiddenPort.queryReadCost) Z q) :
    RoutedOracle.Coupled (fun _ => .refl _) (jointLayout L WZ) (progEmb WZ)
      (preTable addr q Z hZ) (preCompressed L addr q Z hZ) := by
  induction Z using PFunctor.FreeM.rec with
  | pure b => exact .pure (Sum.inl (b, ∅))
  | liftBind qq cont ih =>
    rcases qq with k | ⟨k, w, U | _⟩ | ⟨(S | x) | t, l⟩
    · exact .sample k _ _ fun i => ih i (hZ.cont_of_liftBind i)
    · exact .same (w.trans Function.Embedding.inl) U _ _ (ih () (hZ.cont_of_liftBind ()))
    · exact .measure (w.trans Function.Embedding.inl) _ _ fun x => ih x (hZ.cont_of_liftBind x)
    · exact coupled_roQuery L addr S l (ih () (hZ.cont_of_liftBind ()))
    · exact .read x _ _ fun v => ih v (hZ.cont_of_liftBind v)
    · exact .pure (Sum.inr (t, Subtype.mk (cont ()) (hZ.cont_of_liftBind ())))

/-- Every post-request table and compressed continuation pair is coupled under `jointLayout L WZ`
and `progEmb WZ`. -/
private theorem post_coupled (t : Fin n → Bool) (c : HiddenProg WZ X a n β) (acc : Finset X) :
    RoutedOracle.Coupled (fun _ => .refl _) (jointLayout L WZ) (progEmb WZ)
      (postTable addr t c acc) (postCompressed L addr t c acc) := by
  induction c using PFunctor.FreeM.rec generalizing acc with
  | pure b => exact .pure (b, acc)
  | liftBind qq cont ih =>
    rcases qq with k | ⟨k, w, U | _⟩ | ⟨(S | x) | _, l⟩
    · exact .sample k _ _ fun i => ih i acc
    · exact .same (w.trans Function.Embedding.inl) U _ _ (ih () acc)
    · exact .measure (w.trans Function.Embedding.inl) _ _ fun x => ih x acc
    · exact coupled_roQuery L addr S l (ih () acc)
    · exact .read x (fun v T => postTable addr t (cont v) (if v = t then insert x acc else acc) T)
        _ fun v => ih v _
    · exact ih () acc

/-- A `queryReadCost`-bounded post-request continuation is `DBLocal` with the same budget. -/
private theorem dbLocal_postCompressed {q : ℕ} (t : Fin n → Bool) (c : HiddenProg WZ X a n β)
    (acc : Finset X) (hc : OracleComp.IsCostBounded (portCost HiddenPort.queryReadCost) c q) :
    DBLocal (jointLayout L WZ) q (postCompressed L addr t c acc) := by
  induction hc generalizing acc with
  | pure b _ => exact .pure (b, acc)
  | liftBind qq cont _ _ ih =>
    rcases qq with k | ⟨k, w, U | _⟩ | ⟨(S | x) | _, l⟩
    · exact .sample k _ fun i => ih i acc
    · exact DBLocal.same (L := jointLayout L WZ) (w.trans Function.Embedding.inl)
        ⟨fun _ _ => Sum.inl_ne_inr, fun _ _ => Sum.inl_ne_inr⟩ U _ (ih () acc)
    · exact DBLocal.measure (L := jointLayout L WZ) (w.trans Function.Embedding.inl)
        ⟨fun _ _ => Sum.inl_ne_inr, fun _ _ => Sum.inl_ne_inr⟩ _ fun x => ih x acc
    · exact dbLocal_roQuery L addr S l (ih () acc)
    · exact .read x _ fun v => ih v (if v = t then insert x acc else acc)
    · exact ih () acc

/-- Erasing the extraction recording step yields a combined two-stage compressed program that is
`DBLocal` with the caller's total `queryReadCost` budget `q`. -/
private theorem dbLocal_twoStage_erased {q₀ q : ℕ} (Z : HiddenProg WZ X a n β)
    (hZ₀ : OracleComp.IsCostBounded (portCost HiddenPort.queryReadCost) Z q₀)
    (hq : OracleComp.IsCostBounded (portCost HiddenPort.queryReadCost) Z q) :
    DBLocal (jointLayout L WZ) q
      (preCompressed L addr q₀ Z hZ₀ >>=
        Sum.elim pure fun p => postCompressed L addr p.1 p.2.val ∅) := by
  induction hq with
  | pure b _ => exact .pure (b, ∅)
  | liftBind qq cont _ hcont ih =>
    rcases qq with k | ⟨k, w, U | _⟩ | ⟨(S | x) | t, l⟩
    · exact .sample k _ fun i => ih i (hZ₀.cont_of_liftBind i)
    · exact DBLocal.same (L := jointLayout L WZ) (w.trans Function.Embedding.inl)
        ⟨fun _ _ => Sum.inl_ne_inr, fun _ _ => Sum.inl_ne_inr⟩ U _
        (ih () (hZ₀.cont_of_liftBind ()))
    · exact DBLocal.measure (L := jointLayout L WZ) (w.trans Function.Embedding.inl)
        ⟨fun _ _ => Sum.inl_ne_inr, fun _ _ => Sum.inl_ne_inr⟩ _
        fun x => ih x (hZ₀.cont_of_liftBind x)
    · exact dbLocal_roQuery L addr S l (ih () (hZ₀.cont_of_liftBind ()))
    · exact .read x _ fun v => ih v (hZ₀.cont_of_liftBind v)
    · exact dbLocal_postCompressed L addr t (cont ()) ∅ (hcont ())

end TableAndCoupling

section ReadHits

/-- Soundness of the accumulated read-hit set on every table-side post-request history: every
recorded hit `x` satisfies `T x = t`. -/
private theorem postTable_hits_sound {X : Type} [Fintype X] [DecidableEq X] {a n : ℕ}
    (addr : (Fin a → Bool) → Option X) {WZ β : Type} [Wires WZ]
    (t : Fin n → Bool) (c : HiddenProg WZ X a n β) (acc : Finset X)
    (T : Table (fun _ : X => Fin n → Bool))
    (hacc : ∀ x ∈ acc, T x = t) (h : History (postTable addr t c acc T)) :
    ∀ x ∈ (History.output (postTable addr t c acc T) h).2, T x = t := by
  induction c generalizing acc with
  | pure _ => exact hacc
  | liftBind q cont ih =>
    rcases q with _ | ⟨_, _, _ | _⟩ | ⟨(_ | _) | _, _⟩
    · exact ih h.1 acc hacc h.2
    · exact ih () acc hacc h
    · exact ih h.1 acc hacc h.2
    · exact ih () acc hacc h
    · refine ih (T _) _ (fun y hy => ?_) h
      split_ifs at hy with ht
      · exact (Finset.mem_insert.mp hy).elim (· ▸ ht) (hacc y)
      · exact hacc y hy
    · exact ih () acc hacc h

/-- Cardinality bound on the accumulated read-hit set along every compressed post-request history
of a `readCost`-bounded continuation. -/
private theorem postCompressed_hits_card_le {X : Type} [Fintype X] [LinearOrder X] {a n r : ℕ}
    {O : Type} [Wires O] (L : DBLayout O X n) (addr : (Fin a → Bool) → Option X)
    {WZ β : Type} [Wires WZ] (t : Fin n → Bool) (c : HiddenProg WZ X a n β) (acc : Finset X)
    (hr : OracleComp.IsCostBounded (portCost HiddenPort.readCost) c r)
    (h : History (postCompressed L addr t c acc)) :
    (History.output (postCompressed L addr t c acc) h).2.card ≤ acc.card + r := by
  induction hr generalizing acc with
  | pure _ m => exact Nat.le_add_right acc.card m
  | liftBind qq cont _ _ ih =>
    rcases qq with _ | ⟨_, _, _ | _⟩ | ⟨(_ | x) | _, _⟩
    · exact ih h.1 acc h.2
    · exact ih () acc h
    · exact ih h.1 acc h.2
    · exact ih () acc h
    · let v := typedDecode ((fun _ : X => Function.Embedding.refl (Fin n → Bool)) x) h.1
      have hcard : (if v = t then insert x acc else acc).card ≤ acc.card + 1 :=
        by split_ifs <;> [exact Finset.card_insert_le x acc; exact Nat.le_succ acc.card]
      exact (ih v (if v = t then insert x acc else acc) h.2).trans (by
        change (if v = t then insert x acc else acc).card + _ ≤ acc.card + (_ + 1)
        omega)
    · exact ih () acc h

/-- Every continuation reached by `preCompressed` on a `readCost`-bounded caller inherits the
caller's read budget `r`. -/
private theorem preCompressed_cont_readBounded {X : Type} [Fintype X] [LinearOrder X] {a n q r : ℕ}
    {O : Type} [Wires O] (L : DBLayout O X n) (addr : (Fin a → Bool) → Option X)
    {WZ β : Type} [Wires WZ] (Z : HiddenProg WZ X a n β)
    (hZ : OracleComp.IsCostBounded (portCost HiddenPort.queryReadCost) Z q)
    (hr : OracleComp.IsCostBounded (portCost HiddenPort.readCost) Z r)
    (h : History (preCompressed L addr q Z hZ)) :
    match History.output (preCompressed L addr q Z hZ) h with
    | .inl p => p.2.card ≤ r
    | .inr p => OracleComp.IsCostBounded (portCost HiddenPort.readCost) p.2.val r := by
  induction Z with
  | pure _ => exact Nat.zero_le r
  | liftBind qq cont ih =>
    rcases qq with _ | ⟨_, _, _ | _⟩ | ⟨(_ | _) | _, _⟩
    · exact ih h.1 (hZ.cont_of_liftBind _) (hr.cont_of_liftBind _) h.2
    · exact ih () (hZ.cont_of_liftBind _) (hr.cont_of_liftBind _) h
    · exact ih h.1 (hZ.cont_of_liftBind _) (hr.cont_of_liftBind _) h.2
    · exact ih () (hZ.cont_of_liftBind _) (hr.cont_of_liftBind _) h
    · exact ih _ (hZ.cont_of_liftBind _) (hr.cont_of_liftBind _) h.2
    · exact hr.cont_of_liftBind ()

/-- On a `readCost`-bounded caller, capping the read-hit set at cardinality `r` does not change
the late-disagreement `histMass` of `twoStageRecord`. -/
private theorem histMass_twoStage_capped_eq {X : Type} [Fintype X] [LinearOrder X]
    {a n m q r : ℕ} (addr : (Fin a → Bool) → Option X) {O : Type} [Wires O]
    (L : DBLayout O X n) (rec : Fin m ↪ O) (hrec : L.MissesDB rec)
    (recEnc : Option X ↪ (Fin m → Bool)) {WZ β : Type} [Wires WZ]
    (Z : HiddenProg WZ X a n β)
    (hZ : OracleComp.IsCostBounded (portCost HiddenPort.queryReadCost) Z q)
    (hr : OracleComp.IsCostBounded (portCost HiddenPort.readCost) Z r)
    {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (u : EuclideanSpace ℂ (ClosedDev (WZ ⊕ O) Ref)) :
    histMass (twoStageRecord addr L rec hrec recEnc Z hZ) u
        (fun p => match p.2 with
          | none => (0 : ℝ)
          | some ξ => if ∃ x ∈ p.1.2, some x ≠ ξ then 1 else 0) =
      histMass (twoStageRecord addr L rec hrec recEnc Z hZ) u
        (fun p => match p.2 with
          | none => (0 : ℝ)
          | some ξ =>
              if ∃ x ∈ (if p.1.2.card ≤ r then p.1.2 else ∅), some x ≠ ξ then 1 else 0) := by
  rw [histMass_bind, histMass_bind]
  refine Finset.sum_congr rfl fun h _ => congrArg (History.weight _ h * ·) ?_
  have hbound := preCompressed_cont_readBounded L addr Z hZ hr h
  cases ho : History.output (preCompressed L addr q Z hZ) h with
  | inl _ => simp only [Sum.elim_inl, pure, histMass_pure]
  | inr p =>
    rw [ho] at hbound
    simp only [Sum.elim_inr, recordFirstHitStep, histMass_unitary, histMass_measure]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [histMass_map, histMass_map, histMass_eq_sum, histMass_eq_sum]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    have hc := postCompressed_hits_card_le L addr p.1 p.2.val ∅ hbound h₂
    simp only [Finset.card_empty, zero_add] at hc
    simp only [Function.comp_apply, hc, ↓reduceIte]

end ReadHits

section PureBounds

/-- Pure-state expected-score comparison between `layoutExtractRO` and `tableHiddenRO`. -/
private theorem abs_expect_extract_pure_le
    {X : Type} [Fintype X] [LinearOrder X] {a n m q : ℕ}
    (addr : (Fin a → Bool) → Option X) {O : Type} [Wires O]
    (L : DBLayout O X n) (rec : Fin m ↪ O) (hrec : L.MissesDB rec)
    (recEnc : Option X ↪ (Fin m → Bool)) {WZ β : Type} [Wires WZ] [Fintype β]
    (Z : HiddenProg WZ X a n β)
    (hZ : OracleComp.IsCostBounded (portCost HiddenPort.queryReadCost) Z q)
    {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ψ : EuclideanSpace ℂ (ClosedDev WZ Ref)) (hψ : ‖ψ‖ = 1)
    (f : β → ℝ) (hf0 : ∀ b, 0 ≤ f b) (hf1 : ∀ b, f b ≤ 1) :
    |∑ b, f b * (((layoutExtractRO addr L rec hrec recEnc).run Z (pureDeviceState ψ hψ)) b).toReal -
      ∑ b, f b * (((tableHiddenRO addr).run Z (pureDeviceState ψ hψ)) b).toReal| ≤
      8 * (q : ℝ) * √(2 / (2 : ℝ) ^ n) := by
  let ψ₀ := zeroExtVec (Wires.card Empty) ψ
  have hψ₀ : ‖ψ₀‖ = 1 := (norm_zeroExtVec _ ψ).trans hψ
  have hsum_fst {V : Type} [Wires V] (Y : ProbOracleComp (ClosedPorts V) (β × Finset X))
      (ρ : DeviceState (Wires.card V) Ref Unit) :
      ∑ b, f b * (((ProbOracleComp.runWith (closedHandler V) (Prod.fst <$> Y) ρ).map
          Prod.fst) b).toReal =
        ∑ p, f p.1 * ((ProbOracleComp.runWith (closedHandler V) Y ρ).map Prod.fst p).toReal := by
    rw [ProbOracleComp.runWith_map, PMF.map_comp,
      show PMF.map (Prod.fst ∘ Prod.map (Prod.fst : β × Finset X → β) id)
          (ProbOracleComp.runWith (closedHandler V) Y ρ) =
        ((ProbOracleComp.runWith (closedHandler V) Y ρ).map Prod.fst).map Prod.fst by
        rw [PMF.map_comp]
        rfl]
    simpa only [mul_comm] using
      Cslib.Probability.PMF.sum_map_mul
        ((ProbOracleComp.runWith (closedHandler V) Y ρ).map Prod.fst) Prod.fst f
  have hbound := abs_expect_recordFirstHit_sub_table_le
    (avoids_progEmb L WZ) (jointRec rec) (jointRec_missesDB hrec) (jointRec_ne_progEmb rec)
    recEnc Ref (pre_coupled L addr Z hZ) (fun t c => post_coupled L addr t c.val ∅)
    (fun t c => dbLocal_postCompressed L addr t c.val ∅ c.property)
    ψ₀ hψ₀ (fun p : β × Finset X => f p.1) (fun p => hf0 p.1) (fun p => hf1 p.1)
  have hpd : pureDeviceState (zeroExtVec (Wires.card O) ψ) ((norm_zeroExtVec _ ψ).trans hψ) =
      pureDeviceState (CompressedOracle.embedVec (DBLayout.devEmb Ref (jointLayout L WZ)
        (progEmb WZ)) ψ₀) ((CompressedOracle.norm_embedVec ψ₀).trans hψ₀) :=
    DeviceState.ext (congrArg Cslib.Quantum.pureState (embedVec_devEmb_zeroExtVec L ψ).symm) rfl
  rw [QMachine.run_of_init_pure (layoutExtractRO addr L rec hrec recEnc) Z _ ⟨none, false⟩ rfl,
    fst_runFrom_layoutExtractRO_eq addr L rec hrec recEnc Z hZ,
    zeroExtend_pureDeviceState, hsum_fst, hpd, QMachine.run_eq_bind, zeroExtend_pureDeviceState]
  simp_rw [fst_runFrom_tableHiddenRO_eq addr Z hZ]
  -- Expose `ProbComp.eval` on the uniform table draw to pull out `(Fintype.card _)⁻¹ * ∑ T`.
  change |_ - ∑ b, f b * (((ProbComp.uniform _).eval.bind _) b).toReal| ≤ _
  simp_rw [ProbComp.eval_uniform, Cslib.Probability.PMF.toReal_uniformOfFintype_bind_apply,
    Fintype.expect_eq_sum_div_card, ← inv_mul_eq_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm (f _), ← Finset.mul_sum]
  simp_rw [hsum_fst]
  rw [inv_mul_eq_div ((2 : ℝ) ^ n) 2]
  exact hbound.trans_eq (by ring)

/-- Pure-state late-disagreement bound for `runLayoutExtractRO` with arbitrary return type `β`. -/
private theorem prob_lateDisagree_pure_le
    {X : Type} [Fintype X] [LinearOrder X] {a n m q r : ℕ}
    (addr : (Fin a → Bool) → Option X) {O : Type} [Wires O]
    (L : DBLayout O X n) (rec : Fin m ↪ O) (hrec : L.MissesDB rec)
    (recEnc : Option X ↪ (Fin m → Bool)) {WZ β : Type} [Wires WZ]
    (Z : HiddenProg WZ X a n β)
    (hq : OracleComp.IsCostBounded (portCost HiddenPort.queryReadCost) Z q)
    (hr : OracleComp.IsCostBounded (portCost HiddenPort.readCost) Z r)
    {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ψ : EuclideanSpace ℂ (ClosedDev WZ Ref)) (hψ : ‖ψ‖ = 1) :
    (((runLayoutExtractRO addr L rec hrec recEnc Z (pureDeviceState ψ hψ)).map
      (fun p => p.2.lateDisagree)) true).toReal ≤
      8 * (q : ℝ) * √(2 / (2 : ℝ) ^ n) + 2 * (r : ℝ) / (2 : ℝ) ^ n +
        (32 / 9 : ℝ) * (q : ℝ) ^ 3 / (2 : ℝ) ^ n := by
  let ψ₀ := zeroExtVec (Wires.card Empty) ψ
  have h₀ : ‖ψ₀‖ = 1 := (norm_zeroExtVec _ ψ).trans hψ
  let u := zeroExtVec (Wires.card O) ψ
  have hu : ‖u‖ = 1 := (norm_zeroExtVec _ ψ).trans hψ
  have hlate : (fun p => p.2.lateDisagree) <$>
      ((layoutExtractRO addr L rec hrec recEnc).host WZ).runFrom Z ⟨none, false⟩ =
      lateDisagreeInd <$> twoStageRecord addr L rec hrec recEnc Z hq := by
    simpa only [Functor.map_map] using
      congrArg (Prod.snd <$> ·) (map_runFrom_layoutExtractRO_eq addr L rec hrec recEnc Z hq)
  unfold runLayoutExtractRO
  rw [PMF.map_comp,
    show (fun p : β × ExtractState X n => p.2.lateDisagree) ∘ Prod.fst =
      Prod.fst ∘ Prod.map (fun p => p.2.lateDisagree) id from rfl,
    ← PMF.map_comp, ← ProbOracleComp.runWith_map, hlate, zeroExtend_pureDeviceState]
  have hsum := histMass_eq_sum_runWith (V := WZ ⊕ O)
    (lateDisagreeInd <$> twoStageRecord addr L rec hrec recEnc Z hq) u hu
    (fun b => if b then (1 : ℝ) else 0)
  rw [histMass_map] at hsum
  simp only [Fintype.sum_bool, ↓reduceIte, one_mul, Bool.false_eq_true, zero_mul, add_zero] at hsum
  rw [← hsum]
  have hscore : (fun b => if b then (1 : ℝ) else 0) ∘ lateDisagreeInd =
      fun p : (β × Finset X) × Option (Option X) => match p.2 with
        | none => 0
        | some ξ => if ∃ x ∈ p.1.2, some x ≠ ξ then 1 else 0 := by
    funext ⟨_, o⟩
    cases o with
    | none => rfl
    | some ξ => simp only [Function.comp_apply, lateDisagreeInd, decide_eq_true_eq]
  rw [hscore, histMass_twoStage_capped_eq addr L rec hrec recEnc Z hq hr u,
    show u = DBLayout.typedBridge Ref (fun _ => .refl _) (avoids_progEmb L WZ)
      (PurifiedOracle.allPlus ψ₀) by
      rw [DBLayout.typedBridge_allPlus, embedVec_devEmb_zeroExtVec L]]
  have hbound := histMass_recordFirstHit_lateDisagree_le (avoids_progEmb L WZ)
    (jointRec rec) (jointRec_missesDB hrec) (jointRec_ne_progEmb rec) recEnc Ref
    (pre_coupled L addr Z hq) (fun t c => post_coupled L addr t c.val ∅)
    (dbLocal_twoStage_erased L addr Z hq hq)
    (fun p => if p.2.card ≤ r then p.2 else ∅)
    (fun b => by
      split_ifs with hc
      · exact hc
      · exact Nat.zero_le r)
    (fun t c T h x hx => by
      split_ifs at hx
      · exact postTable_hits_sound addr t c.val ∅ T (fun _ hmem => nomatch hmem) h x hx
      · exact absurd hx (Finset.notMem_empty x))
    ψ₀
  rw [h₀, one_pow, mul_one] at hbound
  exact hbound.trans_eq (by ring)

end PureBounds

end Internal

/-! ### Public headline theorems -/

public section

/-- For any `queryReadCost`-bounded adaptive caller `Z` on `HiddenPort`, any mixed initial device
state `ρ`, and any `[0, 1]`-valued score `f`, the expected score under `layoutExtractRO` differs
from `tableHiddenRO` by at most `8 * q * √(2 / 2 ^ n)`. -/
theorem abs_expect_layoutExtractRO_sub_tableHiddenRO_le
    {X : Type} [Fintype X] [DecidableEq X] [LinearOrder X] {a n m q : ℕ}
    (addr : (Fin a → Bool) → Option X) {O : Type} [Wires O]
    (L : OracleLayout.DBLayout O X n) (rec : Fin m ↪ O) (hrec : L.MissesDB rec)
    (recEnc : Option X ↪ (Fin m → Bool)) {WZ β : Type} [Wires WZ] [Fintype β]
    (Z : ProbOracleComp (QPorts WZ (HiddenPort.Lend (X := X) a n) HiddenPort.Reply) β)
    (hZ : OracleComp.IsCostBounded (portCost HiddenPort.queryReadCost) Z q)
    {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (f : β → ℝ) (hf0 : ∀ b, 0 ≤ f b) (hf1 : ∀ b, f b ≤ 1) :
    |∑ b, f b * (((layoutExtractRO addr L rec hrec recEnc).run Z ρ) b).toReal -
      ∑ b, f b * (((tableHiddenRO addr).run Z ρ) b).toReal| ≤
      8 * (q : ℝ) * √(2 / (2 : ℝ) ^ n) := by
  obtain rfl : ‹DecidableEq X› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  obtain ⟨p, φ, hφ, hrun⟩ := QMachine.run_eq_bind_pure ρ
  rw [hrun (layoutExtractRO addr L rec hrec recEnc) Z, hrun (tableHiddenRO addr) Z]
  simp_rw [mul_comm (f _), Cslib.Probability.PMF.sum_bind_mul]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact Cslib.Probability.PMF.sum_mul_le p _ _ fun i => by
    simpa only [mul_comm _ (f _)] using
      abs_expect_extract_pure_le addr L rec hrec recEnc Z hZ (φ i) (hφ i) f hf0 hf1

/-- For any `queryReadCost`-bounded Boolean caller `Z` on `HiddenPort` and any mixed initial state
`ρ`, the distinguishing advantage between `extractRO` and `tableHiddenRO` is at most
`8 * q * √(2 / 2 ^ n)`. -/
theorem abs_extractRO_sub_tableHiddenRO_le
    {X : Type} [Fintype X] [DecidableEq X] [LinearOrder X] {a n q : ℕ}
    (addr : (Fin a → Bool) → Option X) {WZ : Type} [Wires WZ]
    (Z : ProbOracleComp (QPorts WZ (HiddenPort.Lend (X := X) a n) HiddenPort.Reply) Bool)
    (hZ : OracleComp.IsCostBounded (portCost HiddenPort.queryReadCost) Z q)
    {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    |(((extractRO addr).run Z ρ) true).toReal -
      (((tableHiddenRO addr).run Z ρ) true).toReal| ≤
      8 * (q : ℝ) * √(2 / (2 : ℝ) ^ n) := by
  simpa only [Fintype.sum_bool, ↓reduceIte, one_mul, Bool.false_eq_true, zero_mul, add_zero] using
    abs_expect_layoutExtractRO_sub_tableHiddenRO_le addr (extractLayout X n) (extractRec X n)
      (extractRec_missesDB X n) (extractRecEnc X) Z hZ ρ (fun b => if b then 1 else 0)
      (fun b => by cases b <;> norm_num) (fun b => by cases b <;> norm_num)

/-- For any adaptive caller `Z` on `HiddenPort` with at most `q` oracle queries/reads and at most
`r` classical reads, and any mixed initial state `ρ`, the probability that `layoutExtractRO`
flags a late classical read disagreement is at most
`8 * q * √(2 / 2 ^ n) + 2 * r / 2 ^ n + (32 / 9) * q ^ 3 / 2 ^ n`. -/
theorem prob_layoutExtractRO_lateDisagree_le
    {X : Type} [Fintype X] [LinearOrder X] {a n m q r : ℕ}
    (addr : (Fin a → Bool) → Option X) {O : Type} [Wires O]
    (L : OracleLayout.DBLayout O X n) (rec : Fin m ↪ O) (hrec : L.MissesDB rec)
    (recEnc : Option X ↪ (Fin m → Bool)) {WZ β : Type} [Wires WZ]
    (Z : ProbOracleComp (QPorts WZ (HiddenPort.Lend (X := X) a n) HiddenPort.Reply) β)
    (hq : OracleComp.IsCostBounded (portCost HiddenPort.queryReadCost) Z q)
    (hr : OracleComp.IsCostBounded (portCost HiddenPort.readCost) Z r)
    {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (((runLayoutExtractRO addr L rec hrec recEnc Z ρ).map
      (fun p => p.2.lateDisagree)) true).toReal ≤
      8 * (q : ℝ) * √(2 / (2 : ℝ) ^ n) + 2 * (r : ℝ) / (2 : ℝ) ^ n +
        (32 / 9 : ℝ) * (q : ℝ) ^ 3 / (2 : ℝ) ^ n := by
  obtain ⟨p, φ, hφ, hρ⟩ := exists_density_eq_sum_pureDeviceState ρ
  have hmix : runLayoutExtractRO addr L rec hrec recEnc Z ρ =
      p.bind fun i => runLayoutExtractRO addr L rec hrec recEnc Z (pureDeviceState (φ i) (hφ i)) :=
    map_fst_runWith_closedHandler_mixture _ p _ _ (by
      change densityConj _ ρ.density =
        ∑ i, (p i).toReal • densityConj _ (pureDeviceState (φ i) (hφ i)).density
      rw [hρ, map_sum]
      simp only [LinearMap.map_smul_of_tower])
  rw [hmix, PMF.map_bind, Cslib.Probability.PMF.bind_apply_toReal]
  exact Cslib.Probability.PMF.sum_mul_le p _ _ fun i =>
    prob_lateDisagree_pure_le addr L rec hrec recEnc Z hq hr (φ i) (hφ i)

/-- Specialization of `prob_layoutExtractRO_lateDisagree_le` to the default layout `extractRO`. -/
theorem prob_extractRO_lateDisagree_le
    {X : Type} [Fintype X] [LinearOrder X] {a n q r : ℕ}
    (addr : (Fin a → Bool) → Option X) {WZ β : Type} [Wires WZ]
    (Z : ProbOracleComp (QPorts WZ (HiddenPort.Lend (X := X) a n) HiddenPort.Reply) β)
    (hq : OracleComp.IsCostBounded (portCost HiddenPort.queryReadCost) Z q)
    (hr : OracleComp.IsCostBounded (portCost HiddenPort.readCost) Z r)
    {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (((runExtractRO addr Z ρ).map (fun p => p.2.lateDisagree)) true).toReal ≤
      8 * (q : ℝ) * √(2 / (2 : ℝ) ^ n) + 2 * (r : ℝ) / (2 : ℝ) ^ n +
        (32 / 9 : ℝ) * (q : ℝ) ^ 3 / (2 : ℝ) ^ n :=
  prob_layoutExtractRO_lateDisagree_le addr (extractLayout X n) (extractRec X n)
    (extractRec_missesDB X n) (extractRecEnc X) Z hq hr ρ

end

end Cslib.Crypto.Protocols.UC.Quantum.Extraction
