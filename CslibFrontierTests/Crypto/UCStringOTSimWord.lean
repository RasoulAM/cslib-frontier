/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimWord.Equiv

/-!
# External Tests for `stringOTSimWord`

Exercises the computable word-state straight-line simulator `stringOTSimWord`, its total binary
decoder `stringOTSimWordStateDecoder`, its `𝔽₂` row-reduction helpers, its call-budget bound
`stringOTSimWord_polyBounded`, and its exact UC execution equivalence `eval_exec_stringOTSimWord_eq`
from an external `module`.
-/

namespace CslibFrontierTests.Crypto.UCStringOTSimWord

open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal

-- Codec round-trip and executability on representative word states.
example :
    let ot : OTState Bool :=
      { senderMsgs := some ⟨true, false⟩, receiverChoice := some true,
        delivered := true, aborted := false }
    let c : StringOTCipher :=
      { seed0 := [true, false], seed1 := [false, true], ct0 := [true], ct1 := [false] }
    let s : StringOTSimWordState :=
      { sub := [(2, ot)], sentCipher := some c, recvFromSent := true,
        outerAborted := false, idealDelivered := true, idealAborted := false,
        rev0 := [(0, true), (3, false)], rev1 := [(1, true)],
        extracted := some (true, [false, true, true, false]) }
    stringOTSimWordStateDecoder.decode (encStringOTSimWordState s) = s := by
  intro ot c s
  set d := stringOTSimWordStateDecoder.decode (encStringOTSimWordState s)
  have hcheck :
      (d.sub.map (fun p => (p.1, p.2.senderMsgs.map (fun m => (m.m₀, m.m₁)),
          p.2.receiverChoice, p.2.delivered, p.2.aborted)) ==
        [(2, some (true, false), some true, true, false)]) &&
      (d.sentCipher.map (fun x => (x.seed0, x.seed1, x.ct0, x.ct1)) ==
        some ([true, false], [false, true], [true], [false])) &&
      d.recvCipher.isNone && d.recvFromSent && !d.outerAborted &&
      d.idealDelivered && !d.idealAborted &&
      (d.rev0 == [(0, true), (3, false)]) && (d.rev1 == [(1, true)]) &&
      (d.extracted == some (true, [false, true, true, false])) = true := by
    decide +kernel
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isNone_iff_eq_none,
    Bool.not_eq_true'] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, hsc⟩, hrc⟩, hrfs⟩, hoa⟩, hid⟩, hia⟩, hr0⟩, hr1⟩, hext⟩
  rcases d with ⟨sub, sc, rc, rfs, oa, id, ia, r0, r1, ext⟩
  dsimp only at hsub hsc hrc hrfs hoa hid hia hr0 hr1 hext
  rcases sub with _ | ⟨⟨sid, ⟨sm, rc', del, ab⟩⟩, _ | _⟩ <;>
    simp only [List.map_nil, List.map_cons, List.cons.injEq, and_false, reduceCtorEq] at hsub
  rcases sm with _ | ⟨m0, m1⟩ <;>
    simp only [Option.map_none, Option.map_some, Option.some.injEq, Prod.mk.injEq,
      and_false, false_and, reduceCtorEq] at hsub
  rcases sc with _ | ⟨s0, s1, c0, c1⟩ <;>
    simp only [Option.map_none, Option.map_some, Option.some.injEq, Prod.mk.injEq,
      reduceCtorEq] at hsc
  rcases hsub with ⟨⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩, _⟩
  rcases hsc with ⟨rfl, rfl, rfl, rfl⟩
  subst hrc hrfs hoa hid hia hr0 hr1 hext
  rfl

-- Executable `isSurjWord` boundary checks (l = 0, full-rank on empty rev, rank-deficient when
-- branch-0 systematic and middle bits are all revealed).
example : isSurjWord false 0 3 [] [] = true := by decide
example : isSurjWord false 1 2 [true, false] [] = true := by decide
example : isSurjWord true 1 2 [true, false] [] = true := by decide
example : isSurjWord false 1 2 [true, false] [(0, false), (1, true), (2, false)] = false := by
  decide
example : isSurjWord false 1 2 [true, false] [(1, true), (2, false)] = true := by decide

-- Executable RREF consistency and fiber completion checks for `l = 1, M = 2, N = 4`.
example :
    (rref (branchEqs false 1 2 [true, false] [true] [false] [(0, true), (1, false)])).consistent =
      true := by decide

example :
    (rref (branchEqs false 1 2 [true, false] [true] [false] [(0, false), (1, false)])).consistent =
      false := by decide

example :
    let rev := [(0, false), (2, true)]
    let st := rref (branchEqs false 1 2 [true, false] [true] [false] rev)
    let r := completeFib 4 rev st.pivots [false, false, false, false]
    st.consistent = true ∧ r.length = 4 ∧ r.getD 0 false = false ∧ r.getD 1 false = true := by
  decide

-- Computable `stringOTSimWord` handle produces deterministic output on `readCipher` when `0 ∈ C`.
example (len : ℕ → ℕ) (κ : ℕ) :
    (stringOTSimWord len).PolyBounded 8 ∧
      (∀ s, ((stringOTSimWord len κ {0}).handle (.inr (.outer .readCipher)) s) =
        pure (.inr (.inl (.cipher none)), s)) :=
  ⟨stringOTSimWord_polyBounded len, fun _ => rfl⟩

-- External `module`-mode instantiation of `eval_exec_stringOTSimWord_eq` across all four static
-- corruption patterns and degenerate/nontrivial length schedules.
example (len : ℕ → ℕ)
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    (∀ C, (exec (fotFixedLen len).toProtocol (stringOTSimWord len) C Z κ z).eval =
        (exec (fotFixedLen len).toProtocol (stringOTSim len) C Z κ z).eval) ∧
      (exec (fotFixedLen (fun _ => 0)).toProtocol (stringOTSimWord (fun _ => 0)) {1} Z 0 []).eval =
        (exec (fotFixedLen (fun _ => 0)).toProtocol (stringOTSim (fun _ => 0)) {1} Z 0 []).eval :=
  ⟨fun C => eval_exec_stringOTSimWord_eq len C Z κ z,
    eval_exec_stringOTSimWord_eq (fun _ => 0) {1} Z 0 []⟩

-- Executable `setSentCipher` preserves `effectiveRecvCipher = none` on off-trace aliased states,
-- and `completeAff` preserves revealed coordinates while extending to width `N`.
example :
    let c : StringOTCipher := { seed0 := [true], seed1 := [false], ct0 := [true], ct1 := [false] }
    let s : StringOTSimWordState := { recvCipher := some c, recvFromSent := true }
    s.effectiveRecvCipher = none ∧ (s.setSentCipher c).effectiveRecvCipher = none ∧
      completeAff 3 [(1, true)] [false, false, true] = [false, true, true] := by
  decide

end CslibFrontierTests.Crypto.UCStringOTSimWord
