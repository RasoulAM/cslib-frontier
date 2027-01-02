/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm

/-!
# HAIFA Indifferentiability Foundations

This module defines the HAIFA (HAsh Iterative FrAmework) salted, block-counter-indexed
Merkle-Damgard construction (background: Biham and Dunkelman 2007), its explicit tree-tracking
simulator (`simHAIFA`), domain-separation lemmas, compression-call cost models, and the simulator
per-call ideal-query bound (`simHAIFA_queryBounded`).

Unlike plain Merkle-Damgard, every compression query carries an explicit salt `salt : S` and a
domain-separated counter `ctr : HAIFACtr K` distinguishing non-final message-block steps
(`HAIFACtr.block i` for `i : Fin K`) from finalization steps (`HAIFACtr.final len` for
`len : Fin (K + 1)`). Consequently, HAIFA supports arbitrary messages of length at most `K`,
including the empty message `[]` and prefixes of other messages, without requiring a prefix-free
message encoding.

## Scope

* **Information-theoretic / query-bounded model:** Distinguishers and simulators are arbitrary
  probabilistic oracle programs (`ProbOracleComp`) with no computational runtime bounds.
* **Bounded message length `K`:** The counter carrier `HAIFACtr K` is finite (`2 * K + 1` values),
  modeling a fixed-width block counter capping payload length at `K` blocks (`HAIFAMsg B K`).
  The compression query space `HAIFAQuery H B S K` is therefore finite whenever `H`, `B`, and `S`
  are finite.
* **Simulator query bound:** `simHAIFA` is `noncomputable` and carries no computational runtime
  bound; `simHAIFA_queryBounded` certifies `(simHAIFA iv finalBlock).QueryBounded 1` (at most `1`
  ideal-functionality `F`-query per primitive call, ignoring private uniform draws).
* **Citation status:** Biham and Dunkelman (2007) is referenced as historical background only; no
  primary-source PDF was audited here, and no section, theorem, or page locators are claimed.

## Main definitions

* `Cslib.Crypto.HAIFACtr`, `Cslib.Crypto.HAIFAQuery`, `Cslib.Crypto.HAIFAMsg`: counter,
  compression-query, and bounded-length message carriers.
* `Cslib.Crypto.haifaEncodeBlocks`, `Cslib.Crypto.haifaEncode`, `Cslib.Crypto.haifaIter`,
  `Cslib.Crypto.haifaFold`, `Cslib.Crypto.haifaConstruction`, `Cslib.Crypto.haifaEval`: HAIFA
  schedule encoding, oracle iteration, deterministic fold, and construction.
* `Cslib.Crypto.HAIFASimState`, `Cslib.Crypto.simHAIFA`: salt- and counter-indexed tree-tracking
  simulator.
* `Cslib.Crypto.haifaIndiffCost`, `Cslib.Crypto.haifaSaltCost`,
  `Cslib.Crypto.haifaIndiffPayloadLenLe`: cost models and query predicates.

## Main results

* `Cslib.Crypto.interpret_haifaIter_pure`, `Cslib.Crypto.interpret_haifaConstruction_pure`:
  interpreting HAIFA against a deterministic compression function `f` yields `PMF.pure`.
* `Cslib.Crypto.length_haifaEncodeBlocks`, `Cslib.Crypto.length_haifaEncode`: step counts.
* `Cslib.Crypto.haifaCtr_block_ne_final`, `Cslib.Crypto.haifaCtr_block_injective`: counter
  domain separation.
* `Cslib.Crypto.simHAIFA_queryBounded`: `simHAIFA` makes at most `1` `F`-query per `P`-call.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability

/-! ### HAIFA counters, queries, and bounded messages -/

/-- Domain-separated HAIFA step counter for messages of at most `K` blocks: `block i` labels the
`i`-th non-final message block (`i < K`), and `final len` labels the finalization step after
`len <= K` message blocks. -/
inductive HAIFACtr (K : ℕ) where
  /-- Non-final message-block step at 0-based index `i`. -/
  | block (i : Fin K)
  /-- Finalization step after `len` compressed message blocks. -/
  | final (len : Fin (K + 1))
  deriving DecidableEq

/-- Numeric block count carried by a `HAIFACtr`. -/
@[expose] def HAIFACtr.val {K : ℕ} : HAIFACtr K → ℕ
  | .block i => i.val
  | .final len => len.val

/-- Equivalence between `HAIFACtr K` and `Fin K` sum `Fin (K + 1)`. -/
@[expose] def HAIFACtr.equivSum (K : ℕ) : HAIFACtr K ≃ Fin K ⊕ Fin (K + 1) where
  toFun
    | .block i => Sum.inl i
    | .final len => Sum.inr len
  invFun
    | Sum.inl i => .block i
    | Sum.inr len => .final len
  left_inv c := by cases c <;> rfl
  right_inv x := by cases x <;> rfl

instance {K : ℕ} : Fintype (HAIFACtr K) :=
  Fintype.ofEquiv _ (HAIFACtr.equivSum K).symm

/-- Non-final block counters and finalization counters are always disjoint. -/
theorem haifaCtr_block_ne_final {K : ℕ} (i : Fin K) (len : Fin (K + 1)) :
    HAIFACtr.block i ≠ HAIFACtr.final len := by
  intro h
  cases h

/-- Distinct block indices produce distinct non-final HAIFA counters. -/
theorem haifaCtr_block_injective {K : ℕ} :
    Function.Injective (HAIFACtr.block (K := K)) := by
  intro i j h
  cases h
  rfl

/-- Input to a HAIFA compression function: chaining value, message block, salt, and counter. -/
structure HAIFAQuery (H B S : Type) (K : ℕ) where
  /-- Current chaining value. -/
  cv : H
  /-- Current message or finalization block. -/
  block : B
  /-- Hash salt separating independent instances. -/
  salt : S
  /-- Domain-separated block or finalization counter. -/
  ctr : HAIFACtr K
  deriving DecidableEq

/-- Equivalence between `HAIFAQuery H B S K` and the flat product `H x B x S x HAIFACtr K`. -/
@[expose] def HAIFAQuery.equivProd (H B S : Type) (K : ℕ) :
    HAIFAQuery H B S K ≃ H × B × S × HAIFACtr K where
  toFun q := (q.cv, q.block, q.salt, q.ctr)
  invFun
    | (cv, block, salt, ctr) => ⟨cv, block, salt, ctr⟩
  left_inv q := by cases q; rfl
  right_inv t := by rcases t with ⟨_, _, _, _⟩; rfl

instance {H B S : Type} {K : ℕ} [Fintype H] [Fintype B] [Fintype S] :
    Fintype (HAIFAQuery H B S K) :=
  Fintype.ofEquiv _ (HAIFAQuery.equivProd H B S K).symm

/-- Payload messages accepted by a `K`-block-bounded HAIFA instance (including `[]`). -/
abbrev HAIFAMsg (B : Type) (K : ℕ) := { m : List B // m.length ≤ K }

/-! ### HAIFA schedule encoding, iteration, and construction -/

/-- Pair each block in `bs` with its consecutive non-final counter starting at `i`. -/
@[expose] def haifaEncodeBlocks {B : Type} {K : ℕ} :
    (i : ℕ) → (bs : List B) → i + bs.length ≤ K → List (B × HAIFACtr K)
  | _, [], _ => []
  | i, b :: bs, hle =>
    (b, .block ⟨i, by simp only [List.length_cons] at hle; omega⟩) ::
      haifaEncodeBlocks (i + 1) bs (by simp only [List.length_cons] at hle; omega)

/-- `haifaEncodeBlocks` produces one step per message block. -/
@[simp]
theorem length_haifaEncodeBlocks {B : Type} {K : ℕ} :
    ∀ (i : ℕ) (bs : List B) (hle : i + bs.length ≤ K),
      (haifaEncodeBlocks i bs hle).length = bs.length
  | _, [], _ => rfl
  | i, _ :: bs, hle => by
    simp only [haifaEncodeBlocks, List.length_cons]
    exact congrArg Nat.succ (length_haifaEncodeBlocks (i + 1) bs _)

/-- Full HAIFA step schedule for payload `m`: non-final block steps `0, ..., m.length - 1`
followed by a finalization step `(finalBlock, final m.length)`. -/
@[expose] def haifaEncode {B : Type} {K : ℕ} (finalBlock : B) (m : HAIFAMsg B K) :
    List (B × HAIFACtr K) :=
  haifaEncodeBlocks 0 m.val (by simpa using m.property) ++
    [(finalBlock, .final ⟨m.val.length, Nat.lt_succ_of_le m.property⟩)]

/-- `haifaEncode` produces `m.val.length + 1` compression steps. -/
@[simp]
theorem length_haifaEncode {B : Type} {K : ℕ} (finalBlock : B) (m : HAIFAMsg B K) :
    (haifaEncode finalBlock m).length = m.val.length + 1 := by
  simp [haifaEncode]

/-- Oracle-level HAIFA iteration over a list of `(block, counter)` steps under salt `s`. -/
@[expose] def haifaIter {H B S : Type} {K : ℕ} (s : S) (h : H) :
    List (B × HAIFACtr K) → OracleComp (fun _ : HAIFAQuery H B S K => H) H
  | [] => pure h
  | (b, c) :: rest => do
    let h' ← OracleComp.query (HAIFAQuery.mk h b s c)
    haifaIter s h' rest

/-- Deterministic HAIFA fold for a fixed compression function `f`. -/
@[expose] def haifaFold {H B S : Type} {K : ℕ}
    (f : HAIFAQuery H B S K → H) (s : S) (h : H) (steps : List (B × HAIFACtr K)) : H :=
  steps.foldl (fun cv bc => f ⟨cv, bc.1, s, bc.2⟩) h

@[simp]
theorem haifaFold_nil {H B S : Type} {K : ℕ}
    (f : HAIFAQuery H B S K → H) (s : S) (h : H) :
    haifaFold f s h [] = h := rfl

@[simp]
theorem haifaFold_cons {H B S : Type} {K : ℕ}
    (f : HAIFAQuery H B S K → H) (s : S) (h : H)
    (bc : B × HAIFACtr K) (rest : List (B × HAIFACtr K)) :
    haifaFold f s h (bc :: rest) = haifaFold f s (f ⟨h, bc.1, s, bc.2⟩) rest := rfl

/-- Appending one step to `haifaFold` applies `f` once more at the end. -/
theorem haifaFold_concat {H B S : Type} {K : ℕ}
    (f : HAIFAQuery H B S K → H) (s : S) (h : H)
    (steps : List (B × HAIFACtr K)) (bc : B × HAIFACtr K) :
    haifaFold f s h (steps ++ [bc]) = f ⟨haifaFold f s h steps, bc.1, s, bc.2⟩ :=
  List.foldl_concat _ _ _ _

/-- Interpreting `haifaIter` against a deterministic compression function `f` yields
`PMF.pure (haifaFold f s h steps)`. -/
theorem interpret_haifaIter_pure {H B S : Type} {K : ℕ}
    (f : HAIFAQuery H B S K → H) (s : S) (h : H) (steps : List (B × HAIFACtr K)) :
    interpret (fun q => PMF.pure (f q)) (haifaIter s h steps) =
      PMF.pure (haifaFold f s h steps) := by
  induction steps generalizing h with
  | nil => rfl
  | cons bc rest ih =>
    simp only [haifaIter, haifaFold_cons, interp_norm, pmf_norm, ih]

/-- Salted, counter-indexed HAIFA oracle construction over `S x HAIFAMsg B K`. -/
@[expose] def haifaConstruction {H B S : Type} {K : ℕ} (iv : H) (finalBlock : B) :
    IndiffConstruction (S × HAIFAMsg B K) H (HAIFAQuery H B S K) H :=
  fun (s, m) => haifaIter s iv (haifaEncode finalBlock m)

/-- Deterministic evaluation of HAIFA on `(s, m)` for a fixed compression function `f`. -/
@[expose] def haifaEval {H B S : Type} {K : ℕ}
    (f : HAIFAQuery H B S K → H) (iv : H) (finalBlock : B) (s : S) (m : HAIFAMsg B K) : H :=
  haifaFold f s iv (haifaEncode finalBlock m)

/-- Interpreting `haifaConstruction` against a deterministic compression function `f` yields
`PMF.pure (haifaEval f iv finalBlock s m)`. -/
theorem interpret_haifaConstruction_pure {H B S : Type} {K : ℕ}
    (f : HAIFAQuery H B S K → H) (iv : H) (finalBlock : B) (sm : S × HAIFAMsg B K) :
    interpret (fun q => PMF.pure (f q)) (haifaConstruction iv finalBlock sm) =
      PMF.pure (haifaEval f iv finalBlock sm.1 sm.2) :=
  interpret_haifaIter_pure f sm.1 iv (haifaEncode finalBlock sm.2)

/-! ### Explicit HAIFA simulator and query budget -/

/-- State of the HAIFA simulator `simHAIFA`: recorded compression table `table` and partial path
map `tree` assigning block prefixes to reachable `(salt, chainingValue, blockCount)` nodes. -/
structure HAIFASimState (H B S : Type) (K : ℕ) where
  /-- Recorded compression input-output pairs. -/
  table : List (HAIFAQuery H B S K × H)
  /-- Path label for each reachable non-final node indexed by `(salt, cv, count)`. -/
  tree : S × H × Fin (K + 1) → Option (List B)

/-- Explicit tree-tracking simulator (`noncomputable`, no runtime bound) for HAIFA:
- on a repeated query `p`, replay `st.table.lookup p`;
- on a fresh `block i` query from a reachable node `(p.salt, p.cv, i)` with prefix `pref`, sample
  a uniform output `y` and record `(p.salt, y, i + 1) -> pref ++ [p.block]` if unoccupied;
- on a fresh `final len` query with `p.block = finalBlock` from a reachable node `(p.salt, p.cv,
  len)` with prefix `pref` of length `<= K`, query `F (p.salt, pref)`;
- on all other fresh queries (off-path or wrong counter/final block), sample a uniform `y` without
  modifying `tree`. -/
@[expose] noncomputable def simHAIFA {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    (iv : H) (finalBlock : B) :
    IndiffSimulator (S × HAIFAMsg B K) H (HAIFAQuery H B S K) H where
  State := HAIFASimState H B S K
  init := ⟨[], fun (_, h, j) => if h = iv ∧ j.val = 0 then some [] else none⟩
  sim p st :=
    match st.table.lookup p with
    | some y => pure (y, st)
    | none =>
      match p.ctr with
      | .block i =>
        match st.tree (p.salt, p.cv, ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
        | some pref => do
          let y ← ProbOracleComp.sample (ProbComp.uniform H)
          let nxt : S × H × Fin (K + 1) := (p.salt, y, ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
          let tree' := match st.tree nxt with
            | some _ => st.tree
            | none => Function.update st.tree nxt (some (pref ++ [p.block]))
          pure (y, ⟨(p, y) :: st.table, tree'⟩)
        | none => do
          let y ← ProbOracleComp.sample (ProbComp.uniform H)
          pure (y, ⟨(p, y) :: st.table, st.tree⟩)
      | .final len =>
        if p.block = finalBlock then
          match st.tree (p.salt, p.cv, len) with
          | some pref =>
            if hlen : pref.length ≤ K then do
              let y ← ProbOracleComp.query
                (spec := fun _ : S × HAIFAMsg B K => H) (p.salt, ⟨pref, hlen⟩)
              pure (y, ⟨(p, y) :: st.table, st.tree⟩)
            else do
              let y ← ProbOracleComp.sample (ProbComp.uniform H)
              pure (y, ⟨(p, y) :: st.table, st.tree⟩)
          | none => do
            let y ← ProbOracleComp.sample (ProbComp.uniform H)
            pure (y, ⟨(p, y) :: st.table, st.tree⟩)
        else do
          let y ← ProbOracleComp.sample (ProbComp.uniform H)
          pure (y, ⟨(p, y) :: st.table, st.tree⟩)

/-- `simHAIFA iv finalBlock` makes at most `1` ideal-functionality `F`-query per compression
call, ignoring private coin draws (with no computational runtime bound). -/
theorem simHAIFA_queryBounded {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    (iv : H) (finalBlock : B) :
    (simHAIFA (H := H) (B := B) (S := S) (K := K) iv finalBlock).QueryBounded 1 := by
  intro p st
  dsimp only [simHAIFA]
  have hsample (f : H → H × HAIFASimState H B S K) :
      ProbOracleComp.IsQueryBounded
        (ProbOracleComp.sample (spec := fun _ : S × HAIFAMsg B K => H) (ProbComp.uniform H) >>=
          fun y => pure (f y)) 1 :=
    ((ProbOracleComp.IsQueryBounded.sample (spec := fun _ : S × HAIFAMsg B K => H)
      (ProbComp.uniform H)).bind fun y => .pure (f y) 0).mono (by decide)
  split
  · exact .pure _ 1
  · split
    · split
      · exact hsample _
      · exact hsample _
    · split_ifs
      · split
        · split_ifs
          · exact (ProbOracleComp.IsQueryBounded.query
              (spec := fun _ : S × HAIFAMsg B K => H) _).bind fun y => .pure (y, _) 0
          · exact hsample _
        · exact hsample _
      · exact hsample _

/-! ### Cost models and query predicates -/

/-- Total compression-call cost of each distinguisher query in HAIFA: each `H(s, m)` call costs
`m.val.length + 1` compression calls, and each `P(q)` call costs `1`. -/
@[expose] def haifaIndiffCost {H B S : Type} {K : ℕ} :
    (S × HAIFAMsg B K) ⊕ HAIFAQuery H B S K → ℕ
  | .inl (_, m) => m.val.length + 1
  | .inr _ => 1

/-- Per-salt compression-call cost counting only queries under salt `s`. -/
@[expose] def haifaSaltCost {H B S : Type} [DecidableEq S] {K : ℕ} (s : S) :
    (S × HAIFAMsg B K) ⊕ HAIFAQuery H B S K → ℕ
  | .inl (s', m) => if s' = s then m.val.length + 1 else 0
  | .inr q => if q.salt = s then 1 else 0

/-- Query predicate bounding the payload block length of every `H(s, m)` query by `L`. -/
@[expose] def haifaIndiffPayloadLenLe {B S : Type} {K : ℕ} {PQuery : Type} (L : ℕ) :
    (S × HAIFAMsg B K) ⊕ PQuery → Prop
  | .inl (_, m) => m.val.length ≤ L
  | .inr _ => True

end Cslib.Crypto
