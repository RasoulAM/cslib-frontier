/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.CeqP
public import CslibFrontier.Computability.Complexity.Classes.Oracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.Aggregation
import CslibFrontier.Computability.Complexity.Classes.SharpP.OracleReplay
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Removing adaptive oracles from nonzero gap tests

For a fixed oracle in both `C=P` and `coC=P`, there is an ordinary GapP test for each of its two
replies. Replay accepts these tests with either sign, squaring them to give positive weights for
correct replies and zero weights for wrong ones. A guessed transcript determines each query
from the preceding guessed replies.
The verifier clock is polynomial in the encoded input and certificate length, so the transcript
and its unary indices are polynomially bounded in the original input length. Prefix replay
computes query words in polynomial time even on incorrect transcripts.

## Main results

* `NPWithOracle_subset_coCeqP_of_mem_CeqP_inter_coCeqP`: sum the nonnegative accepting weights
  over all certificates to test whether any certificate accepts.

## References

The reply factors in the proof of [Spakowski, Thakur and Tripathi, Theorem
5.6(a)][SpakowskiThakurTripathi2005] inspire the construction. The adaptive NP result here
is a direct argument, not their UP-oracle containment in Theorem 5.6(b).
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool} {B : Set (List Bool)}

open Classical in
/-- Adaptive access to a fixed oracle with a zero and a nonzero GapP membership test gives
an ordinary nonzero-gap language. Squared reply factors prevent cancellation across accepting
certificates, so the verifier need not be unambiguous. -/
theorem NPWithOracle_subset_coCeqP_of_mem_CeqP_inter_coCeqP
    (hB : B ∈ CeqP encBits ∩ coCeqP encBits) : NPWithOracle B enc ⊆ coCeqP enc := by
  rintro L hL
  obtain ⟨p, V, hV, hL⟩ := mem_NPWithOracle.mp hL
  obtain ⟨yes, hy, hyes⟩ := mem_coCeqP_iff_exists_GapP.mp hB.2
  obtain ⟨no, hn, hno⟩ := mem_CeqP.mp hB.1
  obtain ⟨G, hG, hG_nonneg, hG_pos⟩ :=
    hV.exists_nonneg_GapP_of_answer_gaps hy hn hyes (fun w => not_congr (hno w))
  let r (a : α) := p.eval (enc a).length
  refine mem_coCeqP_iff_exists_GapP.mpr
    ⟨_, GapP.sum_bits_mem (r := r) hG (by polytime [r]), fun a => ?_⟩
  let F := ∑ w : Fin (r a) → Bool, G (a, List.ofFn w)
  change a ∈ L ↔ F ≠ 0
  have hFnonneg : 0 ≤ F := Finset.sum_nonneg fun w _ => hG_nonneg (a, List.ofFn w)
  have hFpos : 0 < F ↔ ∃ w : Fin (r a) → Bool, V (a, List.ofFn w) = true := by
    dsimp only [F]
    rw [Finset.sum_pos_iff_of_nonneg fun w _ => hG_nonneg (a, List.ofFn w)]
    simp only [Finset.mem_univ, true_and, hG_pos]
  rw [← hFnonneg.lt_iff_ne', hFpos, hL a, ← acceptCount_pos_iff,
    acceptCount, Finset.card_pos, Finset.filter_nonempty_iff]
  simp only [r, Finset.mem_univ, true_and]

end Cslib.Complexity
