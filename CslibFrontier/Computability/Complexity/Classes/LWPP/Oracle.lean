/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle
public import CslibFrontier.Computability.Complexity.Classes.WPP.Lowness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.Oracle.Loop
import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle.Products
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Tactic.PolyTime

/-!
# `LWPP` with oracle-dependent targets

Relative to a fixed language oracle, both the gap and the target may consult that oracle.
The target takes *only* the unary encoded input length and returns a nonzero signed binary
integer. [Hemaspaandra et al., Definition 2.5 and full-version proof of Theorem 5.6]
[HemaspaandraEtAl2018] give the ordinary convention and use oracle access for both witnesses
when relativizing it. This is not the fixed-target class, where the target cannot query the oracle.

An ordinary polynomial-time reduction can send inputs of the same length to outputs of different
lengths. A common target is the product over all possible output lengths up to a polynomial
bound. The new gap multiplies the old gap by the product with the actual output-length factor
omitted. A certified oracle loop collects the factors before ordinary polynomial-time arithmetic
multiplies them. This is a direct argument in the relativized verifier model.

## Main definitions

* `Cslib.Complexity.LWPPWithOracle`: length-only signed targets and gaps relative to one oracle.

## Main results

* `Cslib.Complexity.LWPPWithFixedTarget_subset_LWPPWithOracle` and
  `Cslib.Complexity.LWPP_subset_LWPPWithOracle`: ordinary length targets can ignore the oracle.
* `Cslib.Complexity.PolyTimeReducible.mem_LWPPWithOracle`: closure under ordinary polynomial-time
  many-one reductions, with no restriction on the fixed oracle.

## References

* [E. Hemaspaandra et al., *The Robustness of LWPP and WPP, with an Application to Graph
  Reconstruction*][HemaspaandraEtAl2018].
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α β : Type} {A : Set (List Bool)} {enc : α ↪ List Bool}

/-- `LWPP` relative to `A`: the gap is zero on nonmembers and agrees on members with a
nowhere-zero signed binary `FP^A` target evaluated at the unary input length. -/
def LWPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ g ∈ GapPWithOracle A enc, ∃ f : ℕ → ℤ,
    ComputableInPolyTimeWithOracle A f encUnary encIntBin ∧
      (∀ n, f n ≠ 0) ∧
      ∀ a, (a ∈ L → g a = f (enc a).length) ∧ (a ∉ L → g a = 0)}

/-- Membership in `LWPPWithOracle` is witnessed by a single gap and a single length target. -/
theorem mem_LWPPWithOracle {L : Set α} : L ∈ LWPPWithOracle A enc ↔
    ∃ g ∈ GapPWithOracle A enc, ∃ f : ℕ → ℤ,
      ComputableInPolyTimeWithOracle A f encUnary encIntBin ∧
        (∀ n, f n ≠ 0) ∧
        ∀ a, (a ∈ L → g a = f (enc a).length) ∧ (a ∉ L → g a = 0) :=
  Iff.rfl

/-- The ordinary length target can ignore `A` while the gap keeps its oracle access. -/
theorem LWPPWithFixedTarget_subset_LWPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    LWPPWithFixedTarget A enc ⊆ LWPPWithOracle A enc := fun _ ⟨g, hg, f, hf, hn, hr, hL⟩ =>
  mem_LWPPWithOracle.mpr ⟨g, hg, f, hf.computableInPolyTimeWithOracle A, hn,
    fun a => ⟨(hL a).mp, fun ha => (hr a).resolve_right (mt (hL a).mpr ha)⟩⟩

/-- Both witnesses for ordinary `LWPP` can ignore the same arbitrary oracle. -/
theorem LWPP_subset_LWPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    LWPP enc ⊆ LWPPWithOracle A enc :=
  (LWPP_subset_LWPPWithFixedTarget A enc).trans (LWPPWithFixedTarget_subset_LWPPWithOracle A enc)

/-- A unary range of oracle targets can be stored in a polynomially long framed list. -/
private theorem oracleRangeTargets {f : ℕ → ℤ} {count : ℕ → ℕ}
    (hf : ComputableInPolyTimeWithOracle A f encUnary encIntBin)
    (hc : ComputableInPolyTime count encUnary encUnary) :
    ComputableInPolyTimeWithOracle A (fun n => (List.range (count n)).map f)
      encUnary (encList encIntBin) := by
  obtain ⟨p, hp⟩ := hf.polyBounded_length.exists_polynomial
  let cap (n : ℕ) := p.eval (count n)
  let req (x : ℕ × List ℤ) := x.2.length
  -- The guard bounds the list even for answers other than those supplied by `A`.
  let upd (x : (ℕ × List ℤ) × ℤ) :=
    if (encIntBin x.2).length ≤ cap x.1.1 then x.1.2 ++ [x.2] else []
  have hsize : ComputableInPolyTime (fun n => count n * (2 * cap n + 1)) encUnary encUnary := by
    polytime [cap]
  have hloop := ComputableInPolyTimeWithOracle.iterate (encσ := encList encIntBin)
    (req := req) (upd := upd) (init := fun _ => []) hf (by polytime [req])
    (by polytime [upd, cap]) (ComputableInPolyTime.const []) hc
    (fun n i xs => xs.length ≤ i ∧ ∀ z ∈ xs, (encIntBin z).length ≤ cap n)
    (fun _ => by simp)
    (fun n i xs z _ h => by
      dsimp only [upd]
      split
      · rename_i hz
        refine ⟨by simpa only [List.length_append, List.length_singleton]
          using Nat.succ_le_succ h.1, ?_⟩
        simpa only [List.forall_mem_append, List.mem_singleton, forall_eq] using And.intro h.2 hz
      · simp)
    hsize.polyBounded (fun _ _ _ hi h => length_encList_le_mul _ (h.1.trans hi) h.2)
  have hrun (n i : ℕ) (hi : i ≤ count n) :
      (fun xs => upd ((n, xs), f (req (n, xs))))^[i] [] = (List.range i).map f := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hlen : (encIntBin (f i)).length ≤ cap n := by
        refine (hp i).trans (p.eval_mono ?_)
        simpa only [encUnary_apply, List.length_replicate] using Nat.le_of_succ_le hi
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hi)]
      simp only [req, upd, List.length_map, List.length_range, ite_eq_left hlen,
        List.range_succ, List.map_append, List.map_singleton]
  simpa only [fun n => hrun n (count n) le_rfl] using hloop

/-- Ordinary polynomial-time many-one reductions preserve `LWPP` relative to any fixed oracle.
The new length target is the product of the old targets over a unary-computable range. -/
theorem PolyTimeReducible.mem_LWPPWithOracle {encB : β ↪ List Bool} {L : Set α} {K : Set β}
    (h : PolyTimeReducible enc encB L K) (hK : K ∈ LWPPWithOracle A encB) :
    L ∈ LWPPWithOracle A enc := by
  obtain ⟨r, hr, hLK⟩ := h
  obtain ⟨g, hg, f, hf, hn, hgap⟩ := Cslib.Complexity.mem_LWPPWithOracle.mp hK
  let index (a : α) := (encB (r a)).length
  have hi : ComputableInPolyTime index enc encUnary :=
    (ComputableInPolyTime.encoding_length encB).comp hr
  obtain ⟨p, hp⟩ := hi.polyBounded.exists_polynomial
  let count (n : ℕ) := p.eval n + 1
  let targets (n : ℕ) := (List.range (count n)).map f
  have ht : ComputableInPolyTimeWithOracle A targets encUnary (encList encIntBin) :=
    oracleRangeTargets hf (by polytime [count])
  let scale (a : α) := ((targets (enc a).length).eraseIdx (index a)).prod
  have hs : ComputableInPolyTimeWithOracle A scale enc encIntBin :=
    (ht.preprocess (ComputableInPolyTime.encoding_length enc)).map_with
      (g := fun a xs => (xs.eraseIdx (index a)).prod) (by
        simp only [List.eraseIdx_eq_take_drop_succ]
        polytime)
  refine Cslib.Complexity.mem_LWPPWithOracle.mpr ⟨(g ∘ r) * scale,
    GapPWithOracle.mul_mem (GapPWithOracle.comp_mem hg hr) (mem_GapPWithOracle_of_polyTime hs),
    fun n => (targets n).prod, ht.map ComputableInPolyTime.intBin_prod,
    fun n => List.prod_ne_zero (by simp [targets, hn]), fun a => ⟨?_, ?_⟩⟩
  · intro ha
    have hlt : index a < (targets (enc a).length).length := by
      simpa only [targets, count, List.length_map, List.length_range] using
        Nat.lt_succ_of_le (hp a)
    change g (r a) * scale a = _
    rw [(hgap (r a)).1 ((hLK a).mp ha)]
    simpa only [scale, targets, List.getElem_map, List.getElem_range] using
      List.CommMonoid.mul_prod_eraseIdx (l := targets (enc a).length) hlt
  · intro ha
    simp [Function.comp_def, (hgap (r a)).2 (fun hk => ha ((hLK a).mpr hk))]

open Classical in
-- The two accepting inputs have equal encoded length but reduce to lengths zero and one.
private example :
    let A : Set (List Bool) := {[true]}
    let f (n : ℕ) : ℤ := if @decide (encUnary n ∈ A) (propDecidable _) then -1 else -3
    let r (p : Bool × Bool) : List Bool := if p.1 then [] else [p.2]
    ComputableInPolyTimeWithOracle A f encUnary encIntBin ∧
      (encProd encBool encBool (true, false)).length =
        (encProd encBool encBool (false, true)).length ∧
      f (r (true, false)).length = -3 ∧ f (r (false, true)).length = -1 ∧
      {p : Bool × Bool | p.1 = true ∨ p.2 = true} ∈
        LWPPWithOracle A (encProd encBool encBool) := by
  intro A f r
  have hquery : ComputableInPolyTime (fun n => encUnary n) encUnary encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hf : ComputableInPolyTimeWithOracle A f encUnary encIntBin :=
    ((computableInPolyTimeWithOracle_mem A).preprocess hquery).map
      (ComputableInPolyTime.of_finite (fun b : Bool => if b then (-1 : ℤ) else -3))
  let K : Set (List Bool) := {w | w = [] ∨ w = [true]}
  let g (w : List Bool) : ℤ := if w ∈ K then f w.length else 0
  have hg : ComputableInPolyTimeWithOracle A g encBits encIntBin :=
    (hf.preprocess (ComputableInPolyTime.encoding_length encBits)).map_with
      (g := fun w z => if w ∈ K then z else 0) (by
        simp only [K, Set.mem_ofPred_eq]
        polytime)
  have hK : K ∈ LWPPWithOracle A encBits :=
    mem_LWPPWithOracle.mpr ⟨g, mem_GapPWithOracle_of_polyTime hg, f, hf,
      fun n => by unfold f; split <;> decide,
      fun w => ⟨fun hw => by simp [g, hw], fun hw => by simp [g, hw]⟩⟩
  have hred : PolyTimeReducible (encProd encBool encBool) encBits
      {p : Bool × Bool | p.1 = true ∨ p.2 = true} K := by
    refine ⟨r, ComputableInPolyTime.of_finite r, ?_⟩
    rintro ⟨a, b⟩
    cases a <;> cases b <;> simp [K, r]
  exact ⟨hf, rfl, by simp [f, A, r, encUnary_apply], by simp [f, A, r, encUnary_apply],
    hred.mem_LWPPWithOracle hK⟩

end Cslib.Complexity
