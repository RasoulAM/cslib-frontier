/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Tseitin
public import CslibFrontier.Computability.Complexity.NatCodec
public import CslibFrontier.Computability.Complexity.Problems.CircuitSAT
public import CslibFrontier.Computability.Complexity.Problems.Coloring
public import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Logics.Propositional.CNF.ExactThreeSplit
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Tseitin.PolyTime
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Tactic.PolyTime

/-!
# Direct Tseitin reduction from Circuit-SAT to 3SAT and exact distinct 3SAT

Formalizes [O'Donnell, Exercise 7.13][ODonnell2014] together with the binary-encoded
polynomial-time version of [O'Donnell, Exercise 7.11(b)][ODonnell2014]:

1. **Exercise 7.11(b) on `CNF ℕ` (`toExactThreeDistinctNat`):** Composes
   `Cslib.Logic.PL.CNF.toExactThreeDistinct` with an injective polynomial-time `NatCodec`
   numbering `exactThreeVarToNat`, reducing `SAT` (and `ThreeSAT`) in polynomial time to
   `EUThreeSAT` (exact width `3`, three pairwise distinct variables per clause) with clause count
   at most `(w - 2) * φ.length + 7 * φ.length` for width `w ≥ 3`.
2. **Exercise 7.13(a) (`circuitToThreeSAT`, `polyTimeReducible_CircuitSAT_ThreeSAT`):**
   Certifies `ComputableInPolyTime` for the Tseitin encoding
   `Cslib.Circuits.Boolean.tseitinSatCNF [] c.1 c.2.code.1 (c.2.outputs 0).toNat`
   from `encCircuit 1` to `encCNF`, giving a direct polynomial-time reduction from `CircuitSAT`
   to `ThreeSAT` of size `1 + 3 * c.2.size`.
3. **Exercise 7.13(b) (`CircuitSAT_mem_P_of_threeSAT_mem_P`, `ThreeSAT_mem_P_of_search`,
   `CircuitSAT_mem_P_of_threeSAT_search`):** Formalizes that a polynomial-time
   `(1, 1)`-distinguisher (`ThreeSAT ∈ P encCNF`) or `(1, 1)`-approximation (search) algorithm for
   Max-3-Sat—returning a certificate bitstring decoded by `SAT.assignment`—puts `CircuitSAT` in `P`.
   Combined with `CircuitSAT_npHard`, `polyTimeReducible_CircuitSAT_ThreeSAT` directly proves
   NP-hardness of `ThreeSAT` (already named `ThreeSAT_npHard`).
4. **Exercise 7.13(c) / Theorem 7.33 (`circuitToEUThreeSAT`,
   `polyTimeReducible_CircuitSAT_EUThreeSAT`, `EUThreeSAT_mem_P_of_search`,
   `CircuitSAT_mem_P_of_EUThreeSAT_search`, `polyTimeReducible_CircuitSAT_ThreeColoring`):**
   Composes Tseitin (`Exercise 7.13(a)`) with exact-width-3 distinct-variable splitting
   (`Exercise 7.11(b)`) to reduce `CircuitSAT` in polynomial time to `EUThreeSAT` (both
   `(1, 1)`-distinguishing and `(1, 1)`-approximating Max-E3-Sat, recovering `EUThreeSAT_npHard`)
   and to `ThreeColoring` (recovering `ThreeColoring_npHard`).

## Main definitions

* `Cslib.Complexity.exactThreeVarToNat`, `Cslib.Complexity.toExactThreeDistinctNat`:
  polynomial-time exact-3 distinct-variable CNF splitter on `CNF ℕ`.
* `Cslib.Complexity.circuitToThreeSAT`: Tseitin reduction from single-output De Morgan circuits
  to width-3 CNF.
* `Cslib.Complexity.circuitToEUThreeSAT`: composed reduction from `CircuitSAT` to `EUThreeSAT`.

## Main results

* `Cslib.Complexity.computableInPolyTime_toExactThreeDistinctNat`,
  `Cslib.Complexity.polyTimeReducible_SAT_EUThreeSAT_of_exactThreeSplit`: Exercise 7.11(b).
* `Cslib.Complexity.computableInPolyTime_circuitToThreeSAT`,
  `Cslib.Complexity.polyTimeReducible_CircuitSAT_ThreeSAT`: Exercise 7.13(a).
* `Cslib.Complexity.CircuitSAT_mem_P_of_threeSAT_mem_P`,
  `Cslib.Complexity.ThreeSAT_mem_P_of_search`,
  `Cslib.Complexity.CircuitSAT_mem_P_of_threeSAT_search`: Exercise 7.13(b).
* `Cslib.Complexity.polyTimeReducible_CircuitSAT_EUThreeSAT`,
  `Cslib.Complexity.EUThreeSAT_mem_P_of_search`,
  `Cslib.Complexity.CircuitSAT_mem_P_of_EUThreeSAT_search`,
  `Cslib.Complexity.polyTimeReducible_CircuitSAT_ThreeColoring`: Exercise 7.13(c) / Theorem 7.33.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §7.3 Theorem 7.33 (p. 189) and
  §7.5 Exercises 7.11 and 7.13 (pp. 196–197).
-/

@[expose] public section

namespace Cslib.Complexity

open Cslib.Logic.PL Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Exercise 7.11(b) on `CNF ℕ`: binary-encoded exact distinct 3-CNF splitting -/

/-- Codec numbering the variables of `CNF.toExactThreeDistinct`: original variables at even
numbers, the three padding variables at `1, 3, 5`, and clause-splitting pairs at odd numbers
`2 * (Nat.pair i j + 3) + 1`. -/
def exactThreeVarCodec : NatCodec (ℕ ⊕ (Fin 3 ⊕ (ℕ × ℕ))) :=
  NatCodec.nat.sum ((NatCodec.nat.pair .nat).finSum 3)

/-- Pure computational numbering matching `exactThreeVarCodec`. -/
def exactThreeVarToNat : ℕ ⊕ (Fin 3 ⊕ (ℕ × ℕ)) → ℕ :=
  Sum.elim (2 * ·) (Sum.elim (fun k => 2 * k.val + 1) fun p => 2 * (Nat.pair p.1 p.2 + 3) + 1)

@[simp]
theorem exactThreeVarCodec_apply (x : ℕ ⊕ (Fin 3 ⊕ (ℕ × ℕ))) :
    exactThreeVarCodec x = exactThreeVarToNat x := by
  rcases x with v | k | p <;> rfl

theorem exactThreeVarToNat_injective : Function.Injective exactThreeVarToNat := by
  simpa [Function.Injective] using exactThreeVarCodec.injective

/-- Polynomial-time exact-width-3 distinct-variable CNF splitting on `CNF ℕ`. -/
def toExactThreeDistinctNat (φ : CNF ℕ) : CNF ℕ :=
  φ.toExactThreeDistinct.relabel exactThreeVarToNat

/-- Every clause of `toExactThreeDistinctNat φ` has exact width `3` and three distinct variables. -/
theorem isExactThreeDistinct_toExactThreeDistinctNat (φ : CNF ℕ) :
    (toExactThreeDistinctNat φ).IsExactThreeDistinct := by
  intro cl hcl
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hcl
  obtain ⟨h3, hnd⟩ := CNF.isExactThreeDistinct_toExactThreeDistinct φ c hc
  refine ⟨by simpa [Clause.length_relabel] using h3, ?_⟩
  have hmap : (c.relabel exactThreeVarToNat).map Prod.fst =
      (c.map Prod.fst).map exactThreeVarToNat := by
    simp [Clause.relabel, List.map_map, Function.comp_def]
  rw [hmap]
  exact hnd.map exactThreeVarToNat_injective

/-- `toExactThreeDistinctNat` preserves satisfiability. -/
theorem satisfiable_toExactThreeDistinctNat_iff (φ : CNF ℕ) :
    (toExactThreeDistinctNat φ).Satisfiable ↔ φ.Satisfiable := by
  rw [toExactThreeDistinctNat, CNF.satisfiable_relabel exactThreeVarToNat_injective,
    CNF.satisfiable_toExactThreeDistinct]

/-- `toExactThreeDistinctNat` maps `SAT` onto `EUThreeSAT`. -/
theorem mem_EUThreeSAT_toExactThreeDistinctNat_iff (φ : CNF ℕ) :
    toExactThreeDistinctNat φ ∈ EUThreeSAT ↔ φ ∈ SAT :=
  ⟨fun h => (satisfiable_toExactThreeDistinctNat_iff φ).1 h.2,
    fun h => ⟨isExactThreeDistinct_toExactThreeDistinctNat φ,
      (satisfiable_toExactThreeDistinctNat_iff φ).2 h⟩⟩

/-- Clause count bound for `toExactThreeDistinctNat`: at most `(w - 2) * s + 7 * s` clauses for
width `w ≥ 3`. -/
theorem length_toExactThreeDistinctNat_le {φ : CNF ℕ} {w : ℕ} (hw : 3 ≤ w)
    (hwidth : ∀ c ∈ φ, c.length ≤ w) :
    (toExactThreeDistinctNat φ).length ≤ (w - 2) * φ.length + 7 * φ.length := by
  simpa [toExactThreeDistinctNat, CNF.relabel] using CNF.length_toExactThreeDistinct_le hw hwidth

private theorem computableInPolyTime_exactThreeVarToNat :
    ComputableInPolyTime exactThreeVarToNat
      (encSum encNat (encSum (encFinEnum (Fin 3)) (encProd encUnary encUnary))) encNat := by
  have heq : exactThreeVarToNat = fun x => exactThreeVarCodec x := by
    funext x
    exact (exactThreeVarCodec_apply x).symm
  rw [heq]
  unfold exactThreeVarCodec
  fun_prop

/-- **Exercise 7.11(b), polynomial-time certificate:** `toExactThreeDistinctNat` is computable in
polynomial time under `encCNF`. -/
@[fun_prop]
theorem computableInPolyTime_toExactThreeDistinctNat :
    ComputableInPolyTime toExactThreeDistinctNat encCNF encCNF :=
  (CNF.computableInPolyTime_relabel computableInPolyTime_exactThreeVarToNat).comp
    (CNF.isPolyTime_toExactThreeDistinct encNat (encFinEnum (Fin 3)))

/-- `SAT` reduces to `EUThreeSAT` in polynomial time via exact-width-3 splitting. -/
theorem polyTimeReducible_SAT_EUThreeSAT_of_exactThreeSplit :
    PolyTimeReducible encCNF encCNF SAT EUThreeSAT :=
  ⟨toExactThreeDistinctNat, computableInPolyTime_toExactThreeDistinctNat,
    fun φ => (mem_EUThreeSAT_toExactThreeDistinctNat_iff φ).symm⟩

/-- `ThreeSAT` reduces to `EUThreeSAT` in polynomial time via exact-width-3 splitting. -/
theorem polyTimeReducible_ThreeSAT_EUThreeSAT_of_exactThreeSplit :
    PolyTimeReducible encCNF encCNF ThreeSAT EUThreeSAT := by
  refine ⟨fun φ => if φ.all (fun c => decide (c.length ≤ 3)) then toExactThreeDistinctNat φ
      else [[]], by fun_prop, fun φ => ?_⟩
  by_cases h3 : ∀ c ∈ φ, c.length ≤ 3
  · have hall : (φ.all fun c => decide (c.length ≤ 3)) = true := by simpa using h3
    simp only [hall, ↓reduceIte, mem_EUThreeSAT_toExactThreeDistinctNat_iff, ThreeSAT,
      Set.mem_ofPred_eq, mem_SAT]
    exact and_iff_right h3
  · have hall : (φ.all fun c => decide (c.length ≤ 3)) = false := by
      simpa [List.all_eq_false] using h3
    simp only [hall, Bool.false_eq_true, ↓reduceIte, ThreeSAT, h3, false_and, false_iff,
      EUThreeSAT, Set.mem_ofPred_eq, not_and]
    intro hne _
    have h0 := hne [] List.mem_cons_self
    simp [Clause.IsExactThreeDistinct] at h0

/-! ### Exercise 7.13(a): Direct Tseitin Circuit-SAT to 3CNF reduction -/

/-- **Tseitin circuit-to-3CNF reduction** [O'Donnell, Exercise 7.13(a)][ODonnell2014].
Turns a single-output De Morgan circuit `c` into the width-3 Tseitin formula asserting that every
gate wire computes its gate operation and the output wire evaluates to `true`. -/
def circuitToThreeSAT (c : Σ n, Circuit signature n 1) : CNF ℕ :=
  tseitinSatCNF [] c.1 c.2.code.1 (c.2.outputs 0).toNat

/-- `circuitToThreeSAT` emits `1 + 3 * c.2.size` clauses. -/
theorem length_circuitToThreeSAT (c : Σ n, Circuit signature n 1) :
    (circuitToThreeSAT c).length = 1 + 3 * c.2.size := by
  rw [circuitToThreeSAT, length_tseitinSatCNF, Circuit.length_code_fst]
  simp

/-- `circuitToThreeSAT c` is satisfiable iff `c ∈ CircuitSAT`. -/
theorem satisfiable_circuitToThreeSAT_iff (c : Σ n, Circuit signature n 1) :
    (circuitToThreeSAT c).Satisfiable ↔ c ∈ CircuitSAT := by
  rw [circuitToThreeSAT, satisfiable_tseitinSatCNF_circuit_iff c.2 (Nat.zero_le _)]
  simp [CircuitSAT]

/-- `circuitToThreeSAT` maps `CircuitSAT` onto `ThreeSAT`. -/
theorem mem_ThreeSAT_circuitToThreeSAT_iff (c : Σ n, Circuit signature n 1) :
    circuitToThreeSAT c ∈ ThreeSAT ↔ c ∈ CircuitSAT :=
  ⟨fun h => (satisfiable_circuitToThreeSAT_iff c).1 h.2,
    fun h => ⟨fun _ hcl => (length_of_mem_tseitinSatCNF hcl).le,
      (satisfiable_circuitToThreeSAT_iff c).2 h⟩⟩

/-- **Exercise 7.13(a), polynomial-time certificate:** `circuitToThreeSAT` is computable in
polynomial time from `encCircuit 1` to `encCNF`. -/
@[fun_prop]
theorem computableInPolyTime_circuitToThreeSAT :
    ComputableInPolyTime circuitToThreeSAT (encCircuit 1) encCNF := by
  have heq : circuitToThreeSAT = fun c : Σ n, Circuit signature n 1 =>
      let pair := (c.1, c.2.code)
      let o := pair.2.2.getD 0 0
      unitClause (o, true) ::
        pair.2.1.zipIdx.flatMap fun p => gateClauses (pair.1 + p.2) p.1 := by
    funext ⟨n, c⟩
    have ho : c.code.2.getD 0 0 = (c.outputs 0).toNat := by
      simp [Circuit.code]
    simp only [circuitToThreeSAT, tseitinSatCNF, List.mapIdx_nil, List.cons_append,
      List.nil_append, tseitinCNF_eq_zipIdx, ho]
  rw [heq]
  suffices h : ComputableInPolyTime
      (fun pair : ℕ × (List (Op × List ℕ) × List ℕ) =>
        unitClause (pair.2.2.getD 0 0, true) ::
          pair.2.1.zipIdx.flatMap fun p => gateClauses (pair.1 + p.2) p.1)
      (encProd encUnary encCode) encCNF from
    h.comp (computableInPolyTime_arity_code 1)
  simp_rw [List.getD_eq_getElem?_getD, unitClause]
  polytime

/-- **Exercise 7.13(a):** `CircuitSAT` reduces to `ThreeSAT` in polynomial time via Tseitin. -/
theorem polyTimeReducible_CircuitSAT_ThreeSAT :
    PolyTimeReducible (encCircuit 1) encCNF CircuitSAT ThreeSAT :=
  ⟨circuitToThreeSAT, computableInPolyTime_circuitToThreeSAT,
    fun c => (mem_ThreeSAT_circuitToThreeSAT_iff c).symm⟩

/-! ### Exercise 7.13(b): `(1, 1)`-distinguishing and `(1, 1)`-approximating Max-3-Sat -/

/-- **Exercise 7.13(b), distinguishing:** if `(1, 1)`-distinguishing Max-3-Sat (`ThreeSAT`) is in
polynomial time, then so is `CircuitSAT`. -/
theorem CircuitSAT_mem_P_of_threeSAT_mem_P (h : ThreeSAT ∈ P encCNF) :
    CircuitSAT ∈ P (encCircuit 1) :=
  polyTimeReducible_CircuitSAT_ThreeSAT.mem_P h

/-- If a polynomial-time `(1, 1)`-approximation (search) algorithm finds a satisfying certificate
bitstring (decoded via `SAT.assignment`, assigning variables in first-occurrence order) for every
`φ ∈ ThreeSAT`, then `(1, 1)`-distinguishing `ThreeSAT` is in polynomial time. -/
theorem ThreeSAT_mem_P_of_search (alg : CNF ℕ → List Bool)
    (halg : ComputableInPolyTime alg encCNF encBits)
    (hspec : ∀ φ ∈ ThreeSAT, φ.eval (SAT.assignment φ (alg φ)) = true) :
    ThreeSAT ∈ P encCNF := by
  refine mem_P.2 ⟨fun φ => ThreeSAT.verifier (φ, alg φ), ?_, fun φ => ?_⟩
  · exact ThreeSAT.computableInPolyTime_verifier.comp ((id' (encIn := encCNF)).prod halg)
  · constructor
    · intro h
      simp only [ThreeSAT.verifier, SAT.verifier, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq]
      exact ⟨h.1, hspec φ h⟩
    · intro h
      simp only [ThreeSAT.verifier, SAT.verifier, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at h
      exact ⟨h.1, SAT.assignment φ (alg φ), h.2⟩

/-- **Exercise 7.13(b), approximating:** if `(1, 1)`-approximating Max-3-Sat is in polynomial
time (returning a `SAT.assignment`-decoded certificate bitstring), then `CircuitSAT` is in
polynomial time. -/
theorem CircuitSAT_mem_P_of_threeSAT_search (alg : CNF ℕ → List Bool)
    (halg : ComputableInPolyTime alg encCNF encBits)
    (hspec : ∀ φ ∈ ThreeSAT, φ.eval (SAT.assignment φ (alg φ)) = true) :
    CircuitSAT ∈ P (encCircuit 1) :=
  CircuitSAT_mem_P_of_threeSAT_mem_P (ThreeSAT_mem_P_of_search alg halg hspec)

/-! ### Exercise 7.13(c) / Theorem 7.33: Max-E3-Sat and Max-3-Coloring from `CircuitSAT` -/

/-- Composed Tseitin + exact-width-3 distinct-variable reduction from `CircuitSAT` to
`EUThreeSAT` [O'Donnell, Exercise 7.13(c)][ODonnell2014]. -/
def circuitToEUThreeSAT (c : Σ n, Circuit signature n 1) : CNF ℕ :=
  toExactThreeDistinctNat (circuitToThreeSAT c)

/-- `circuitToEUThreeSAT` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_circuitToEUThreeSAT :
    ComputableInPolyTime circuitToEUThreeSAT (encCircuit 1) encCNF :=
  computableInPolyTime_toExactThreeDistinctNat.comp computableInPolyTime_circuitToThreeSAT

/-- `circuitToEUThreeSAT` maps `CircuitSAT` onto `EUThreeSAT`. -/
theorem mem_EUThreeSAT_circuitToEUThreeSAT_iff (c : Σ n, Circuit signature n 1) :
    circuitToEUThreeSAT c ∈ EUThreeSAT ↔ c ∈ CircuitSAT := by
  rw [circuitToEUThreeSAT, mem_EUThreeSAT_toExactThreeDistinctNat_iff, mem_SAT,
    satisfiable_circuitToThreeSAT_iff]

/-- **Exercise 7.13(c):** `CircuitSAT` reduces to `EUThreeSAT` (exact width `3` with distinct
variables per clause) in polynomial time via Tseitin and Exercise 7.11(b). -/
theorem polyTimeReducible_CircuitSAT_EUThreeSAT :
    PolyTimeReducible (encCircuit 1) encCNF CircuitSAT EUThreeSAT :=
  ⟨circuitToEUThreeSAT, computableInPolyTime_circuitToEUThreeSAT,
    fun c => (mem_EUThreeSAT_circuitToEUThreeSAT_iff c).symm⟩

/-- If a polynomial-time `(1, 1)`-approximation (search) algorithm finds a satisfying certificate
bitstring (decoded via `SAT.assignment`) for every `φ ∈ EUThreeSAT`, then `(1, 1)`-distinguishing
`EUThreeSAT` is in polynomial time. -/
theorem EUThreeSAT_mem_P_of_search (alg : CNF ℕ → List Bool)
    (halg : ComputableInPolyTime alg encCNF encBits)
    (hspec : ∀ φ ∈ EUThreeSAT, φ.eval (SAT.assignment φ (alg φ)) = true) :
    EUThreeSAT ∈ P encCNF := by
  refine mem_P.2 ⟨fun φ => EUThreeSAT.verifier (φ, alg φ), ?_, fun φ => ?_⟩
  · have hv : ComputableInPolyTime EUThreeSAT.verifier (encProd encCNF encBits) encBool := by
      fun_prop [EUThreeSAT.verifier]
    exact hv.comp ((id' (encIn := encCNF)).prod halg)
  · constructor
    · intro h
      simp only [EUThreeSAT.verifier, SAT.verifier, Bool.and_eq_true, EUThreeSAT.syntaxCheck_iff]
      exact ⟨h.1, hspec φ h⟩
    · intro h
      simp only [EUThreeSAT.verifier, SAT.verifier, Bool.and_eq_true,
        EUThreeSAT.syntaxCheck_iff] at h
      exact ⟨h.1, SAT.assignment φ (alg φ), h.2⟩

/-- **Exercise 7.13(c) / Theorem 7.33 (Max-E3-Sat):** if `(1, 1)`-approximating Max-E3-Sat is in
polynomial time (returning a `SAT.assignment`-decoded certificate bitstring), then `CircuitSAT` is
in polynomial time. -/
theorem CircuitSAT_mem_P_of_EUThreeSAT_search (alg : CNF ℕ → List Bool)
    (halg : ComputableInPolyTime alg encCNF encBits)
    (hspec : ∀ φ ∈ EUThreeSAT, φ.eval (SAT.assignment φ (alg φ)) = true) :
    CircuitSAT ∈ P (encCircuit 1) :=
  polyTimeReducible_CircuitSAT_EUThreeSAT.mem_P (EUThreeSAT_mem_P_of_search alg halg hspec)

/-- **Exercise 7.13(c) / Theorem 7.33 (Max-3-Coloring):** `CircuitSAT` reduces to `ThreeColoring`
in polynomial time via Tseitin and `polyTimeReducible_ThreeSAT_ThreeColoring`. -/
theorem polyTimeReducible_CircuitSAT_ThreeColoring :
    PolyTimeReducible (encCircuit 1) encGraph CircuitSAT ThreeColoring :=
  polyTimeReducible_CircuitSAT_ThreeSAT.trans polyTimeReducible_ThreeSAT_ThreeColoring

end Cslib.Complexity
