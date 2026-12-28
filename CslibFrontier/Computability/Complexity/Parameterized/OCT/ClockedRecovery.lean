/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.ClockedSAT
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.RegionSearch
public import CslibFrontier.Computability.Complexity.Problems.SAT.Declared
import CslibFrontier.Computability.Complexity.Problems.SAT.Units
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OptionBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime

/-!
# Clocked recovery of SAT witnesses

For each tagged input, try the formula itself and then one unit per declared index.
The first timeout or witness determines the result. The encoded list is input to
this machine. Constructing it from a graph and decoding the winning assignment
are separate computations.

## Main results

* `Cslib.Complexity.OCT.SatSearch.exists_clocked_scan` gives a deterministic polynomial-time
  scan for every tag encoding, with a common clocked SAT procedure.
* `Cslib.Complexity.OCT.Fuel.run_eq_scan` identifies the decoded result with the region
  evaluator, including early termination and the order of assignment bits.

## References

Adapted from SiliconRaven's [OCT formalization][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapeSAT.lean
-/

public section

namespace Cslib.Complexity.OCT.SatSearch

open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Counter SubexponentialSAT

/-- The optional partial formula and assignment are encoded together. -/
private abbrev encState := encSilentOption (encProd encCNF encBits)

private theorem compute {check : CNF ℕ × ℕ → Option Bool}
    (hc : ComputableInPolyTime check (encProd encCNF encUnary) (encSilentOption encBool)) :
    ComputableInPolyTime (fun p : DeclaredCNF × ℕ =>
      recover (fun G => check (G, p.2)) p.1.numVars p.1.formula)
      (encProd encDeclaredCNF encUnary) (encSilentOption (encSilentOption encBits)) := by
  have hn : ComputableInPolyTime (fun p : DeclaredCNF × ℕ => p.1.numVars)
      (encProd encDeclaredCNF encUnary) encUnary := by polytime
  have step : ComputableInPolyTime
      (fun p : (ℕ × Option (CNF ℕ × List Bool)) × ℕ =>
        recover.step (fun G => check (G, p.1.1)) p.1.2 p.2)
      (encProd (encProd encUnary encState) encNat) encState := by
    polytime [recover.step]
  have run := foldlWith_of_bounded_growth
    (step := fun t => recover.step (fun G => check (G, t)))
    (init := fun p : DeclaredCNF × ℕ => some (p.1.formula, []))
    (snd encDeclaredCNF encUnary) (range_binary' hn) (by polytime) step
    (growth := fun p => 16 * p.1.numVars + 23)
    (by growth_poly)
    (by
      rintro p (_ | ⟨F, bits⟩) i hi
      · simp [recover.step, encState]
      have := (length_encNat_le_self i).trans (List.mem_range.mp hi).le
      cases he : check (F ++ [[(i, true)]], p.2) with
      | none => simp [recover.step, encState, he]
      | some v =>
        simp only [recover.step, Option.bind_some, he, Option.map_some, encState,
          encSilentOption_some, List.length_cons, Encoding.length_encProd,
          Cslib.Complexity.SAT.length_encCNF_append, Cslib.Complexity.SAT.length_encCNF_unit,
          encBits_apply, List.length_append, List.length_nil]
        omega)
  polytime [recover]

/-- Search a list of tagged declared formulas at a common fuel. Return the first
successful tag and its bits, or a timeout if an earlier formula cannot be decided.
Only a definite negative answer allows moving to the next formula. -/
def scan {α : Type*} (check : CNF ℕ × ℕ → Option Bool) (t : ℕ)
    (jobs : List (α × DeclaredCNF)) : Option (Option (α × List Bool)) :=
  let test := fun x : α × DeclaredCNF => recover (fun G => check (G, t)) x.2.numVars x.2.formula
  (jobs.find? fun x => (test x).elim true Option.isSome).elim (some none)
    fun x => (test x).map (Option.map (Prod.mk x.1))

/-- Changing the tags on the same ordered formulas changes only the winning tag.
No injectivity is required. -/
theorem scan_map {α β : Type*} (f : α → β) (check : CNF ℕ × ℕ → Option Bool)
    (t : ℕ) (xs : List (α × DeclaredCNF)) :
    scan check t (xs.map (Prod.map f id)) =
      (scan check t xs).map (Option.map (Prod.map f id)) := by
  simp only [scan, List.find?_map, Function.comp_def, Prod.map, id_eq]
  generalize List.find? _ xs = hit
  cases hit with
  | none => rfl
  | some p => simp [Function.comp_def, Prod.map]

-- At arity zero, distinguish timeout, a completed negative and the empty assignment.
private example :
    let jobs := [(true, DeclaredCNF.mk 0 [])]
    scan (fun _ => none) 0 jobs = none ∧
      scan (fun _ => some false) 0 jobs = some none ∧
      scan (fun _ => some true) 0 jobs = some (some (true, [])) :=
  ⟨rfl, rfl, rfl⟩

/-- A single clocked decider works for all arities. For any tag encoding, scanning a list
of declared formulas takes polynomial time in the encoded list and unary fuel. The
threshold is the first halt of the simulated decider for one query. -/
theorem exists_clocked_scan :
    ∃ (check : CNF ℕ × ℕ → Option Bool) (dec : SAT) (e : ℕ) (A : ℝ),
      (∀ {α : Type} (enc : α ↪ List Bool),
        ComputableInPolyTime (fun p : List (α × DeclaredCNF) × ℕ => scan check p.2 p.1)
          (encProd (encList (encProd enc encDeclaredCNF)) encUnary)
          (encSilentOption (encSilentOption (encProd enc encBits)))) ∧
      Spec dec ∧ 0 ≤ A ∧
      ∀ n (F : Formula n), Width3 F →
        ∃ u ≤ (n + F.length + 2) ^ e * ⌈Real.exp (A * interpolationScale n)⌉₊,
          ∀ t, check (F.relabel Fin.val, t) = if u ≤ t then some (dec n F) else none := by
  obtain ⟨check, dec, e, A, hc, h⟩ := exists_clocked
  refine ⟨check, dec, e, A, ?_, h⟩
  intro α enc
  have ht := compute hc
  polytime [scan]

end Cslib.Complexity.OCT.SatSearch

namespace Cslib.Complexity.OCT.Fuel

open Cslib.Logic SatSearch

/-- On the ordered, padded region queries, the tagged scan gives precisely the fuel
evaluator after decoding the winning region and assignment bits. No correctness or
time assumption on the backend is needed for this identity. -/
theorem run_eq_scan {W H : Type*} [DecidableEq W] [DecidableEq H]
    (G : Instance W H) (hw : ∀ u, u ∈ G.w) (hh : ∀ v, v ∈ G.h)
    [DecidableRel G.inside] [DecidableRel G.cross] [DecidableRel G.outside]
    (check : PL.CNF ℕ × ℕ → Option Bool) (t k n : ℕ) (rs : List (Finset H)) :
    let extra := fun J => n - (CNF.labels (CNF.region G J)).length
    let job := fun J =>
      let Q := RegionSearch.query G hw hh k J (extra J)
      (J, DeclaredCNF.mk ((CNF.labels (CNF.region G J)).length + extra J) (Q.relabel Fin.val))
    let decode := fun p : Finset H × List Bool =>
      let idx := index _ (CNF.labels_all _ (CNF.region_all G p.1 hw hh).1) (extra p.1)
      CNF.recover G p.1 (fun x => p.2[(idx x).val]?.getD false)
    run (fun u _ F => check (F.relabel Fin.val, u)) t G hw hh k n rs =
      (scan check t (rs.map job)).map (Option.map decode) := by
  intro extra job decode
  induction rs with
  | nil => simp [scan]
  | cons J rs ih =>
    rw [run_cons t G hw hh k n rs check J]
    rw [ih]
    simp only [scan, List.map_cons, List.find?_cons]
    cases he : recover (fun F => check (F, t)) (job J).2.numVars (job J).2.formula with
    | none =>
      dsimp only [job, extra] at he
      simp [job, extra, he]
    | some v =>
      dsimp only [job, extra] at he
      cases v <;> simp [job, extra, he, decode]

end Cslib.Complexity.OCT.Fuel
