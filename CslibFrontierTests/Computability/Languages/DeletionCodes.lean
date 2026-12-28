/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (executable decide tests for deletion-correcting codes)

import CslibFrontier.Computability.Languages.Code.VarshamovTenengolts

/-!
# Executable checks and boundary witnesses for Varshamov-Tenengolts codes

Exercises the computable single-deletion decoder `Cslib.Language.vtDecodeDeletion` and one-block
decoder `Cslib.Language.vtDecode` via `decide` on boundary and run-invariance instances:

* `n = 1` for both residue classes (`a = 0`, `a = 1`) and both deletion and unchanged paths;
* all-equal codewords (`0^4`, `1^4`) across all deletion indices;
* distinct deletion positions in the same `0`-run (`1001`) and `1`-run (`0110`) producing the
  same received word;
* both endpoints (`i = 0` and `i = n - 1`) with nonzero residue `a`, including a trailing-run
  reinsertion index distinct from the deleted index;
* exhaustive single-deletion recovery on all codewords of `VT_0(4)`;
* sharpness of `∃ a` in `exists_mul_ncard_vtCode_ge` at `n = 4, a = 1` (`5 * |VT_1(4)| = 15 < 16`);
* negative witness `¬ (Channel.deletion 1 2).IsCorrecting (vtCode 2 0)` showing why arbitrary
  concatenations are outside the one-block claim.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DeletionCodes

open Cslib.Language

/-! ### Length `n = 1` boundary (both residues and both paths) -/

example : [false] ∈ vtCode 1 0 := by decide
example : vtDecodeDeletion 1 0 ([false].eraseIdx 0) = [false] := by decide
example : vtDecode 1 0 [] = [false] := by decide
example : vtDecode 1 0 [false] = [false] := by decide

example : [true] ∈ vtCode 1 1 := by decide
example : vtDecodeDeletion 1 1 ([true].eraseIdx 0) = [true] := by decide
example : vtDecode 1 1 [] = [true] := by decide
example : vtDecode 1 1 [true] = [true] := by decide

/-! ### All-equal codewords (`0^4` and `1^4`) across all deletion indices -/

example : [false, false, false, false] ∈ vtCode 4 0 := by decide
example : [true, true, true, true] ∈ vtCode 4 0 := by decide

example :
    ∀ x ∈ [[false, false, false, false], [true, true, true, true]],
      ∀ i ∈ [0, 1, 2, 3], vtDecode 4 0 (x.eraseIdx i) = x := by
  decide

/-! ### Distinct deletions in the same `0`-run (`1001`) and `1`-run (`0110`) -/

example : [true, false, false, true] ∈ vtCode 4 0 := by decide
example :
    [true, false, false, true].eraseIdx 1 = [true, false, false, true].eraseIdx 2 ∧
    vtDecode 4 0 ([true, false, false, true].eraseIdx 1) = [true, false, false, true] ∧
    vtDecode 4 0 ([true, false, false, true].eraseIdx 2) = [true, false, false, true] := by
  decide
example :
    let y := [true, false, false, true].eraseIdx 2
    vtInsertPos true 1 y = 1 ∧
      y.insertIdx (vtInsertPos true 1 y) false = y.insertIdx 2 false := by
  decide

example : [false, true, true, false] ∈ vtCode 4 0 := by decide
example :
    [false, true, true, false].eraseIdx 1 = [false, true, true, false].eraseIdx 2 ∧
    vtDecode 4 0 ([false, true, true, false].eraseIdx 1) = [false, true, true, false] ∧
    vtDecode 4 0 ([false, true, true, false].eraseIdx 2) = [false, true, true, false] := by
  decide
example :
    let y := [false, true, true, false].eraseIdx 2
    vtInsertPos false 1 y = 1 ∧
      y.insertIdx (vtInsertPos false 1 y) true = y.insertIdx 2 true := by
  decide

/-! ### Both endpoints (`i = 0` and `i = n - 1`) with nonzero residue `a` -/

example : [false, true, false, false, true] ∈ vtCode 5 1 := by decide
example : vtDecode 5 1 ([false, true, false, false, true].eraseIdx 0) =
    [false, true, false, false, true] := by decide
example : vtDecode 5 1 ([false, true, false, false, true].eraseIdx 4) =
    [false, true, false, false, true] := by decide

example : [true, false, true, false, false] ∈ vtCode 5 4 := by decide
example : vtDecode 5 4 ([true, false, true, false, false].eraseIdx 0) =
    [true, false, true, false, false] := by decide
example : vtDecode 5 4 ([true, false, true, false, false].eraseIdx 4) =
    [true, false, true, false, false] := by decide
example : vtInsertPos true 2 ([true, false, true, false, false].eraseIdx 4) = 3 := by decide

/-! ### Unchanged input and exhaustive `VT_0(4)` check -/

example : vtDecode 4 0 [true, false, false, true] = [true, false, false, true] := by decide

private def allWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)

example :
    ((allWords 4).filter fun x => decide (x ∈ vtCode 4 0)).length = 4 := by decide

example :
    ∀ x ∈ (allWords 4).filter (fun x => decide (x ∈ vtCode 4 0)),
      vtDecode 4 0 x = x ∧ ∀ i ∈ [0, 1, 2, 3, 4], vtDecode 4 0 (x.eraseIdx i) = x := by
  decide

/-! ### Sharpness: `∃ a` does not strengthen to `∀ a` (`n = 4, a = 1`) -/

example : (4 + 1) * (vtCode 4 1).ncard < 2 ^ 4 := by
  let S : Finset (List Bool) :=
    {[true, false, false, false], [false, true, false, true], [true, true, true, false]}
  have hS : (S : Set (List Bool)) = vtCode 4 1 := by
    ext w
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, mem_vtCode]
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩
    · simp
    · simp
    · simp
    · simp
    · cases a <;> cases b <;> cases c <;> cases d <;> decide
    · simp
  rw [← hS, Set.ncard_coe_finset]
  decide

/-! ### Boundary witness: arbitrary concatenations are not `(δ(1, n), *)`-correcting -/

example : ¬ (Channel.deletion 1 2 : Channel Bool).IsCorrecting (vtCode 2 0) := by
  intro h
  have hu : WordSchema.fin [false, false] ∈ finMessages (vtCode 2 0) :=
    ⟨[[false, false]], by simp, rfl⟩
  have hv : WordSchema.fin [false, false, false, false] ∈ finMessages (vtCode 2 0) :=
    ⟨[[false, false], [false, false]], by simp, rfl⟩
  have hdel : WordSchema.fin [false, false] ∈
      (Channel.deletion 1 2).outputs (.fin [false, false, false, false]) :=
    Channel.mem_outputs_deletion.mpr
      ⟨{0, 2}, isWindowed_one_iff.mpr (by simp), by simp [IsDeletion, eraseFrom]⟩
  exact Set.disjoint_left.mp (h.2 _ hu _ hv (by simp))
    (Channel.mem_outputs_deletion_self 1 2 _) hdel

end CslibFrontierTests.DeletionCodes
