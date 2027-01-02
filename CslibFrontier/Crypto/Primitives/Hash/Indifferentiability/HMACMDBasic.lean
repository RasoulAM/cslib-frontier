/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PlainMD

import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm

/-!
# HMAC-Style Single-Compression Merkle-Damgard Foundations

This module defines the single-compression HMAC-style hash construction (`hmacMDConstruction`)
that separates the inner Merkle-Damgard iteration from the outer finalization using a single base
`iv : H`, distinct domain-separation pad blocks `ipad, opad : B`, and an injective digest
embedding `embed : H -> B`.

For message blocks `ms : List B` and compression oracle `f : H x B -> H`, the construction
computes:
1. `ivIn <- f (iv, ipad)`
2. `ivOut <- f (iv, opad)`
3. `h <- mdIter ivIn ms`
4. `f (ivOut, embed h)`

This differs from plain Merkle-Damgard (`PlainMD.lean`) by wrapping an unpadded inner iteration
in a domain-separated outer compression call, preventing length extension without requiring a
prefix-free encoding of message blocks (background: [CoronDodisMalinaudPuniya2005] and work of
Dodis, Ristenpart, Steinberger, and Tessaro on domain-separated Merkle-Damgard variants).

## Scope

* **Information-theoretic / query-bounded model:** Distinguishers and simulators are arbitrary
  probabilistic oracle programs with no computational runtime bounds.
* **Simulator query bound (no runtime bound):** `simHMACMD` is `noncomputable` and carries no
  computational runtime bound; `simHMACMD_queryBounded` certifies only
  `(simHMACMD iv ipad opad embedInv).QueryBounded 1` (at most `1` ideal-functionality `F`-query
  **per `P`-call**, ignoring private uniform draws).
* **Citation status:** `[CoronDodisMalinaudPuniya2005]` is cited as background from bibliographic
  metadata only; no internal theorem, section, or page locators are claimed.

## Main definitions

* `Cslib.Crypto.hmacMDConstruction`: oracle single-compression HMAC-style construction.
* `Cslib.Crypto.hmacMDEval`: deterministic evaluator for a fixed compression function.
* `Cslib.Crypto.simHMACMD`: explicit tree-tracking simulator (reusing `MDIndiffSimState`).
* `Cslib.Crypto.hmacMDCost`: compression-call cost model (`H(ms) |-> ms.length + 3`, `P |-> 1`).
* `Cslib.Crypto.hmacMDPayloadLenLe`: message block-length predicate.

## Main results

* `Cslib.Crypto.interpret_hmacMDConstruction_pure`: deterministic evaluation lemma.
* `Cslib.Crypto.simHMACMD_queryBounded`: `simHMACMD` makes at most `1` `F`-query per `P`-call.

## References

* [J.-S. Coron, Y. Dodis, C. Malinaud, and P. Puniya, *Merkle-Damgard Revisited: How to Construct
  a Hash Function*][CoronDodisMalinaudPuniya2005].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability

namespace Internal

/-- Initialize the inner path tree at a fresh `ivIn` if not already mapped. -/
@[expose] def hmacMDInitTree {H B : Type} [DecidableEq H]
    (tree : H → Option (List B)) (y : H) : H → Option (List B) :=
  match tree y with
  | some _ => tree
  | none => Function.update tree y (some [])

end Internal

/-! ### Construction, evaluator, simulator, and cost model -/

/-- Single-compression HMAC-style Merkle-Damgard construction over arbitrary block lists `List B`:
derive `ivIn = f(iv, ipad)` and `ivOut = f(iv, opad)`, iterate `mdIter ivIn ms`, and finalize with
`f(ivOut, embed h)`. -/
@[expose] def hmacMDConstruction {H B : Type} (iv : H) (ipad opad : B) (embed : H → B) :
    IndiffConstruction (List B) H (H × B) H :=
  fun ms => do
    let ivIn ← OracleComp.query (iv, ipad)
    let ivOut ← OracleComp.query (iv, opad)
    let h ← mdIter ivIn ms
    OracleComp.query (ivOut, embed h)

/-- Deterministic evaluation of `hmacMDConstruction` for a fixed compression function `f`. -/
@[expose] def hmacMDEval {H B : Type} (f : H × B → H) (iv : H) (ipad opad : B) (embed : H → B)
    (ms : List B) : H :=
  f (f (iv, opad), embed (mdEval f (f (iv, ipad)) ms))

/-- Interpreting `hmacMDConstruction` against a deterministic compression function `f` yields
`PMF.pure (hmacMDEval f iv ipad opad embed ms)`. -/
theorem interpret_hmacMDConstruction_pure {H B : Type} (f : H × B → H) (iv : H)
    (ipad opad : B) (embed : H → B) (ms : List B) :
    interpret (fun p => PMF.pure (f p)) (hmacMDConstruction iv ipad opad embed ms) =
      PMF.pure (hmacMDEval f iv ipad opad embed ms) := by
  simp only [hmacMDConstruction, hmacMDEval, interp_norm, pmf_norm, interpret_mdIter_pure]

/-- Explicit tree-tracking simulator (`noncomputable`, with no computational runtime bound) for
single-compression HMAC-style Merkle-Damgard:
* `(iv, ipad)` roots the inner tree at a fresh uniform value;
* `(iv, opad)` samples a fresh uniform outer chaining value without inserting it into `tree`;
* `(ivOut, b)` with `embedInv b = some h` and `tree h = some ms` queries `F(ms)`;
* all other fresh queries sample uniformly and extend `tree` if their source lies in `tree`. -/
@[expose] noncomputable def simHMACMD {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embedInv : B → Option H) :
    IndiffSimulator (List B) H (H × B) H where
  State := MDIndiffSimState H B
  init := ⟨[], fun _ => none⟩
  sim p st :=
    match st.table.lookup p with
    | some y => pure (y, st)
    | none =>
      if p = (iv, ipad) then do
        let y ← ProbOracleComp.sample (ProbComp.uniform H)
        pure (y, ⟨(p, y) :: st.table, Internal.hmacMDInitTree st.tree y⟩)
      else if p = (iv, opad) then do
        let y ← ProbOracleComp.sample (ProbComp.uniform H)
        pure (y, ⟨(p, y) :: st.table, st.tree⟩)
      else if st.table.lookup (iv, opad) = some p.1 then
        match embedInv p.2 with
        | some h =>
          match st.tree h with
          | some ms => do
            let y ← ProbOracleComp.query (spec := fun _ : List B => H) ms
            pure (y, ⟨(p, y) :: st.table, st.tree⟩)
          | none => do
            let y ← ProbOracleComp.sample (ProbComp.uniform H)
            pure (y, ⟨(p, y) :: st.table, st.tree⟩)
        | none => do
          let y ← ProbOracleComp.sample (ProbComp.uniform H)
          pure (y, ⟨(p, y) :: st.table, st.tree⟩)
      else do
        let y ← ProbOracleComp.sample (ProbComp.uniform H)
        pure (y, ⟨(p, y) :: st.table, mdIndiffUpdateTree st.tree p y⟩)

/-- `simHMACMD` makes at most `1` ideal-functionality `F`-query per `P`-call, ignoring private
coin draws (with no computational runtime bound). -/
theorem simHMACMD_queryBounded {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embedInv : B → Option H) :
    (simHMACMD iv ipad opad embedInv).QueryBounded 1 := by
  have hsample (s : H → MDIndiffSimState H B) :
      ProbOracleComp.IsQueryBounded (spec := fun _ : List B => H)
        (ProbOracleComp.sample (ProbComp.uniform H) >>= fun y => pure (y, s y)) 1 :=
    ((ProbOracleComp.IsQueryBounded.sample (spec := fun _ : List B => H)
      (ProbComp.uniform H)).bind fun y => .pure (y, s y) 0).mono (by decide)
  intro p (st : MDIndiffSimState H B)
  dsimp only [simHMACMD]
  split
  · exact .pure _ 1
  · split_ifs
    · exact hsample _
    · exact hsample _
    · split
      · split
        · exact (ProbOracleComp.IsQueryBounded.query (spec := fun _ : List B => H) _).bind
            fun y => .pure (y, _) 0
        · exact hsample _
      · exact hsample _
    · exact hsample _

/-- Compression-call cost of each distinguisher query in `hmacMDConstruction`: each `H(ms)` call
costs `ms.length + 3` compression calls (`(iv, ipad)`, `(iv, opad)`, `ms`, and `(ivOut, embed h)`),
and each `P(h, b)` call costs `1`. -/
@[expose] def hmacMDCost {H B : Type} : List B ⊕ (H × B) → ℕ
  | .inl ms => ms.length + 3
  | .inr _ => 1

/-- Query predicate bounding the block length of every hash query `ms : List B` by `L`. -/
@[expose] def hmacMDPayloadLenLe {B PQuery : Type} (L : ℕ) : List B ⊕ PQuery → Prop
  | .inl ms => ms.length ≤ L
  | .inr _ => True

end Cslib.Crypto
