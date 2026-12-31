/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.WPP
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Lowness
import CslibFrontier.Computability.Complexity.Classes.CeqP.Oracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Tactic.PolyTime

/-!
# Adaptive WPP oracles and nonzero gaps

A fixed WPP oracle lies in both `C=P` and `coC=P`. The nonzero-gap replay theorem handles
oracles in this intersection and does not require unambiguity. This gives the sourced containment
for `UP`, without claiming WPP closure under adaptive queries.

## Main results

* `UPWithOracle_subset_coCeqP_of_mem_WPP`: the encoded fixed-oracle containment of
  [Spakowski, Thakur and Tripathi, Theorem 5.6(b)][SpakowskiThakurTripathi2005].

## References

* [H. Spakowski, M. Thakur and R. Tripathi, *Quantum and Classical Complexity Classes:
  Separations, Collapses, and Closure Properties*][SpakowskiThakurTripathi2005],
  Rochester TR 801, October 2004 revision, Definition 5.2 (p. 22) and Theorem 5.6(b) (p. 24).
-/

public section

namespace Cslib.Complexity

open Probability Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool} {B : Set (List Bool)}

/-- **[Spakowski, Thakur and Tripathi, Theorem 5.6(b)][SpakowskiThakurTripathi2005].**
In the encoded verifier model, `UP` relative to a fixed `B ∈ WPP` is contained in ordinary
`coC=P`. Unambiguity is measured with that oracle, as in Definition 5.2 of the October 2004
Rochester report, not over all possible reply transcripts. -/
theorem UPWithOracle_subset_coCeqP_of_mem_WPP (hB : B ∈ WPP encBits) :
    UPWithOracle B enc ⊆ coCeqP enc :=
  (UPWithOracle_subset_NPWithOracle B enc).trans
    (NPWithOracle_subset_coCeqP_of_mem_CeqP_inter_coCeqP ⟨WPP_subset_CeqP hB, WPP_subset_coCeqP hB⟩)

-- This verifier really changes its second request when the first reply changes.
private example :
    ∃ B ∈ WPP encBits, ∃ program : List Bool × List Bool → WordQueryComp Unit Bool,
      IsOraclePolyTimeOn (encProd encBits encBits) encBool program ∧
      OracleComp.queriesWith (languageOracle B) (program ([false], [false])) =
        [((), [false]), ((), [true, false])] ∧
      OracleComp.queriesWith (languageOracle ∅) (program ([false], [false])) =
        [((), [false]), ((), [false, false])] ∧
      (∀ x, OracleComp.interpret (m := Id) (languageOracle B) (program x) =
        !(x.1.headD false)) ∧
      acceptCount (fun x => OracleComp.interpret (m := Id) (languageOracle B) (program x))
        [false] 1 = 2 ∧
      {w : List Bool | w.headD false = false} ∈ coCeqP encBits := by
  let B : Set (List Bool) := {w | w = [false] ∨ w = [true, false]}
  let test (w : List Bool) := decide (w = [false] ∨ w = [true, false])
  let target (w : List Bool) : ℤ := if w.headD false then -2 else 1
  have htarget : ComputableInPolyTime target encBits encIntBin := by polytime [target]
  have htarget_ne (w) : target w ≠ 0 := by
    dsimp only [target]
    split <;> decide
  have hB : B ∈ WPP encBits := by
    have ht : ComputableInPolyTime test encBits encBool := by polytime [test]
    refine ⟨_, GapP.ite_mem ht (mem_GapP_of_polyTime htarget) GapP.zero_mem,
      target, htarget, htarget_ne, ?_, ?_⟩
    · intro w
      cases test w <;> simp
    · intro w
      rw [show w ∈ B ↔ test w = true from decide_eq_true_iff.symm]
      cases test w
      · simp [Ne.symm (htarget_ne w)]
      · simp
  let first (x : List Bool × List Bool) : List Bool := [x.1.headD false]
  let next (b : Bool) : List Bool := [b, false]
  let program (x : List Bool × List Bool) : WordQueryComp Unit Bool := do
    let b ← queryBit (first x)
    queryBit (next b)
  have hfirst : ComputableInPolyTime first (encProd encBits encBits) encBits :=
    (ComputableInPolyTime.of_finite (encIn := encBool) (fun b : Bool => [b])).comp
      (g := fun x : List Bool × List Bool => x.1.headD false) (by fun_prop)
  have hnext := (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits) next).comp
    (ComputableInPolyTime.snd (encProd encBits encBits) encBool)
  have hprog : IsOraclePolyTimeOn (encProd encBits encBits) encBool program :=
    (isOraclePPTOn_queryBit hfirst).isOraclePolyTimeOn.bind_with
      (isOraclePPTOn_queryBit hnext).isOraclePolyTimeOn
  have heval (x) : OracleComp.interpret (m := Id) (languageOracle B) (program x) =
      !(x.1.headD false) := by
    have ha : OracleComp.interpret (m := Id) (languageOracle B) (queryBit (first x)) =
        !(x.1.headD false) := by
      rw [interpret_queryBit, Bool.eq_iff_iff]
      simp [first, B]
    have hb (b : Bool) :
        OracleComp.interpret (m := Id) (languageOracle B) (queryBit (next b)) = b := by
      rw [interpret_queryBit]
      cases b <;> simp [next, B]
    simp only [program, OracleComp.interpret_bind, ha, hb]
    rfl
  let V (x : List Bool × List Bool) := !(x.1.headD false)
  have hcount (a : List Bool) : acceptCount V a 1 = if a.headD false then 0 else 2 := by
    cases h : a.headD false
    · rw [acceptCount_congr (W := fun _ => true) (fun _ => by simp only [V, h, Bool.not_false]) 1]
      simp
    · rw [acceptCount_congr (W := fun _ => false) (fun _ => by simp only [V, h, Bool.not_true]) 1]
      simp
  refine ⟨B, hB, program, hprog, ?_, ?_, heval, ?_,
    NPWithOracle_subset_coCeqP_of_mem_CeqP_inter_coCeqP
      ⟨WPP_subset_CeqP hB, WPP_subset_coCeqP hB⟩ ?_⟩
  · simp [program, OracleComp.queriesWith_bind, interpret_queryBit, first, next, B]
  · simp [program, OracleComp.queriesWith_bind, interpret_queryBit, first, next]
  · rw [acceptCount_congr (W := V) (fun w => heval ([false], w)) 1, hcount]
    rfl
  · refine mem_NPWithOracle.mpr ⟨1, V, .of_program hprog heval, fun a => ?_⟩
    rw [← acceptCount_pos_iff, Polynomial.eval_one, hcount]
    change a.headD false = false ↔ 0 < (if a.headD false then 0 else 2)
    cases a.headD false <;> decide

end Cslib.Complexity
