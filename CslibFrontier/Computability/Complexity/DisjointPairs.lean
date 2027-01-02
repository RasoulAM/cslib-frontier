/-
Copyright (c) 2026 Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Cherepanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.ProofSystem
public import CslibFrontier.Computability.Complexity.Reduction.BitHard
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.P.Complement
import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Tactic.PolyTime

/-!
# Disjoint NP and coNP pairs

Disjoint `NP` and `coNP` pairs are `Cslib.Complexity.PromiseProblem`s whose `yes` and `no` sets
both belong to `NP` (`Cslib.Complexity.DisjointNP`) or both belong to `coNP`
(`Cslib.Complexity.DisjointCoNP`) [Razborov][Razborov1994], [Pudlák][Pudlak2017],
[Goldreich][Goldreich2006]. Every disjoint `NP` pair is in particular a `PromiseNP` problem
(`Cslib.Complexity.DisjointNP_subset_PromiseNP`). Polynomial-time separability is membership in
`Cslib.Complexity.PromiseP`, and pairs are compared by
`Cslib.Complexity.PromiseProblem.PolyTimeReducible`.

Because disjointness `Disjoint Q.yes Q.no` is a semantic condition on the instance type `α`,
quantifying hardness over arbitrary subtype encodings `enc : α ↪ List Bool` would include
`α = (A ∩ B)ᶜ` for overlapping `NP` languages `A, B` and collapse completeness to the stricter `NP`
reduction property (matching why `PromiseProblem.NPHard` quantifies over decision `NP` rather than
`PromiseNP`, and matching `TFNP` / `UP` completeness). Accordingly,
`Cslib.Complexity.DisjointNPHard`, `Cslib.Complexity.DisjointNPComplete`,
`Cslib.Complexity.DisjointCoNPHard`, and `Cslib.Complexity.DisjointCoNPComplete` specialize
`Cslib.Complexity.BitPromiseHard` and `Cslib.Complexity.BitPromiseComplete` to bit-string pairs
(`DisjointNP encBits`, `DisjointCoNP encBits`) while requiring `Set.range encB ∈ P encBits` on the
target encoding (ruling out uncheckable promise-subtype targets; satisfied by `encBits` and by any
`Decoder`-equipped encoding via `Decoder.range_mem_P`). Meanwhile,
`Cslib.Complexity.DisjointNPHard.polyTimeReducible_of_decoder` and
`Cslib.Complexity.DisjointCoNPHard.polyTimeReducible_of_decoder` transfer hardness automatically to
every instance type equipped with a polynomial-time `Decoder`.

Whether complete disjoint `NP` or `coNP` pairs exist is open
(`Cslib.Complexity.NoCompleteDisjointNPPair`, `Cslib.Complexity.NoCompleteDisjointCoNPPair`,
[Razborov][Razborov1994], [Pudlák][Pudlak2017]). If `P encBits = NP encBits`, every bit-string
disjoint `NP` pair lies in `PromiseP encBits` and the two-point pair `Cslib.Complexity.twoPoint`
(`({[false]}, {[true]})`) is complete for both `DisjointNP` and `DisjointCoNP`; hence either
nonexistence conjecture implies `P ≠ NP`.

Every Cook–Reckhow proof system `S` for `UNSAT` induces **Razborov's canonical disjoint `NP` pair**
(`Cslib.Complexity.ProofSystem.canonicalPair`) over `Cslib.Complexity.CanonicalPairInstance`
(encoded via `Cslib.Complexity.encCanonicalPairUnary` with `formula : encCNF` and
`bound : encUnary`) [Razborov][Razborov1994]. Simulation between proof systems induces a
polynomial-time promise reduction between their canonical pairs
(`Cslib.Complexity.ProofSystem.Simulates.canonicalPair_reducible`), and if a polynomially bounded
proof system has its canonical pair in `PromiseP`, then `SAT ∈ P`
(`Cslib.Complexity.ProofSystem.PolynomiallyBounded.SAT_mem_P_of_canonicalPair_mem_PromiseP`).

## Main definitions

* `Cslib.Complexity.DisjointNP`, `Cslib.Complexity.DisjointCoNP`: disjoint `NP` and `coNP` promise
  problems.
* `Cslib.Complexity.DisjointNPHard`, `Cslib.Complexity.DisjointNPComplete`,
  `Cslib.Complexity.DisjointCoNPHard`, `Cslib.Complexity.DisjointCoNPComplete`: hardness and
  completeness under `PromiseProblem.PolyTimeReducible`.
* `Cslib.Complexity.twoPoint`: the two-point bit-string promise problem `({[false]}, {[true]})`.
* `Cslib.Complexity.NoCompleteDisjointNPPair`, `Cslib.Complexity.NoCompleteDisjointCoNPPair`:
  the conjectures that no complete disjoint `NP` or `coNP` pair exists [Razborov1994],
  [Pudlak2017].
* `Cslib.Complexity.CanonicalPairInstance`, `Cslib.Complexity.encCanonicalPairUnary`,
  `Cslib.Complexity.ProofSystem.canonicalPair`: Razborov's canonical disjoint `NP` pair of an
  `UNSAT` proof system [Razborov1994].

## Main results

* `Cslib.Complexity.DisjointNP_subset_PromiseNP`,
  `Cslib.Complexity.DisjointNP.mem_PromiseP_of_P_eq_NP`: inclusion in `PromiseNP` and separability
  under `P = NP`.
* `Cslib.Complexity.DisjointNPHard.polyTimeReducible_of_decoder`,
  `Cslib.Complexity.DisjointCoNPHard.polyTimeReducible_of_decoder`: transfer of `DisjointNP`- and
  `DisjointCoNP`-hardness to any `Decoder`-equipped instance type.
* `Cslib.Complexity.twoPoint_disjointNPComplete_of_P_eq_NP`,
  `Cslib.Complexity.twoPoint_disjointCoNPComplete_of_P_eq_NP`,
  `Cslib.Complexity.NoCompleteDisjointNPPair.P_ne_NP`,
  `Cslib.Complexity.NoCompleteDisjointCoNPPair.P_ne_NP`: completeness under `P = NP` and `P ≠ NP`
  implications.
* `Cslib.Complexity.ProofSystem.canonicalPair_mem_DisjointNP`,
  `Cslib.Complexity.ProofSystem.Simulates.canonicalPair_reducible`,
  `Cslib.Complexity.ProofSystem.PolynomiallyBounded.SAT_mem_P_of_canonicalPair_mem_PromiseP`:
  properties of Razborov's canonical pair.

## References

* [O. Goldreich, *On promise problems: a survey*][Goldreich2006]
* [P. Pudlák, *Incompleteness in the finite domain*][Pudlak2017]
* [A. A. Razborov, *On provably disjoint NP-pairs*][Razborov1994]
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {α β : Type}

/-! ### Disjoint NP and coNP classes on `PromiseProblem` -/

/-- **Disjoint `NP` pairs** (`DisjNP`) with respect to encoding `enc`: promise problems whose
yes-instances and no-instances both belong to `NP enc` [Razborov1994],
[Goldreich2006]. -/
@[expose] def DisjointNP (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | Q.yes ∈ NP enc ∧ Q.no ∈ NP enc}

/-- **Disjoint `coNP` pairs** (`DisjCoNP`) with respect to encoding `enc`: promise problems whose
yes-instances and no-instances both belong to `coNP enc` [Pudlak2017]. -/
@[expose] def DisjointCoNP (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | Q.yes ∈ coNP enc ∧ Q.no ∈ coNP enc}

/-- Every disjoint `NP` pair belongs to `PromiseNP` (separated from `Q.no` by `Q.yes` itself). -/
theorem DisjointNP_subset_PromiseNP {enc : α ↪ List Bool} : DisjointNP enc ⊆ PromiseNP enc :=
  fun Q hQ => ⟨Q.yes, hQ.1, Set.Subset.rfl, Q.disjoint⟩

/-- Complementing a promise problem swaps `yes` and `no` while preserving `DisjointNP`. -/
theorem compl_mem_DisjointNP {enc : α ↪ List Bool} {Q : PromiseProblem α}
    (hQ : Q ∈ DisjointNP enc) : Qᶜ ∈ DisjointNP enc :=
  ⟨hQ.2, hQ.1⟩

/-- If `P = NP`, every disjoint `NP` pair belongs to `PromiseP`. -/
theorem DisjointNP.mem_PromiseP_of_P_eq_NP {enc : α ↪ List Bool} {Q : PromiseProblem α}
    (hQ : Q ∈ DisjointNP enc) (heq : P enc = NP enc) : Q ∈ PromiseP enc :=
  ⟨Q.yes, heq ▸ hQ.1, Set.Subset.rfl, Q.disjoint⟩

/-- Hardness of `Y` for bit-string disjoint `NP` pairs under `PromiseProblem.PolyTimeReducible`. -/
@[expose] def DisjointNPHard (encB : β ↪ List Bool) (Y : PromiseProblem β) : Prop :=
  BitPromiseHard @DisjointNP encB Y

/-- Completeness of `Y` for disjoint `NP` pairs [Razborov1994], [Pudlak2017]: `Y ∈ DisjointNP
encB`, every bit-string disjoint `NP` pair reduces to `Y`, and `Set.range encB ∈ P encBits` (ruling
out uncheckable promise-subtype targets). -/
@[expose] def DisjointNPComplete (encB : β ↪ List Bool) (Y : PromiseProblem β) : Prop :=
  BitPromiseComplete @DisjointNP encB Y

/-- Hardness of `Y` for bit-string disjoint `coNP` pairs under
`PromiseProblem.PolyTimeReducible`. -/
@[expose] def DisjointCoNPHard (encB : β ↪ List Bool) (Y : PromiseProblem β) : Prop :=
  BitPromiseHard @DisjointCoNP encB Y

/-- Completeness of `Y` for disjoint `coNP` pairs [Pudlak2017]: `Y ∈ DisjointCoNP encB`, every
bit-string disjoint `coNP` pair reduces to `Y`, and `Set.range encB ∈ P encBits` (ruling out
uncheckable promise-subtype targets). -/
@[expose] def DisjointCoNPComplete (encB : β ↪ List Bool) (Y : PromiseProblem β) : Prop :=
  BitPromiseComplete @DisjointCoNP encB Y

/-- Any `DisjointNP` pair on an instance type with a polynomial-time `Decoder` reduces to every
`DisjointNPHard` problem (pulling back along `D.decode` produces a bit-string `DisjointNP` pair). -/
theorem DisjointNPHard.polyTimeReducible_of_decoder {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {X : PromiseProblem α} {Y : PromiseProblem β} (hY : DisjointNPHard encB Y)
    (D : Decoder encA) (hX : X ∈ DisjointNP encA) :
    PromiseProblem.PolyTimeReducible encA encB X Y :=
  BitPromiseHard.polyTimeReducible_of_decoder hY D
    ⟨(polyTimeReducible_preimage_decode D X.yes).mem_NP hX.1,
      (polyTimeReducible_preimage_decode D X.no).mem_NP hX.2⟩

/-- Any `DisjointCoNP` pair on an instance type with a polynomial-time `Decoder` reduces to every
`DisjointCoNPHard` problem (pulling back along `D.decode` produces a bit-string `DisjointCoNP`
pair). -/
theorem DisjointCoNPHard.polyTimeReducible_of_decoder {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {X : PromiseProblem α} {Y : PromiseProblem β}
    (hY : DisjointCoNPHard encB Y) (D : Decoder encA) (hX : X ∈ DisjointCoNP encA) :
    PromiseProblem.PolyTimeReducible encA encB X Y :=
  BitPromiseHard.polyTimeReducible_of_decoder hY D
    ⟨(polyTimeReducible_preimage_decode D X.yes).mem_coNP hX.1,
      (polyTimeReducible_preimage_decode D X.no).mem_coNP hX.2⟩

/-! ### The two-point bit-string pair -/

private theorem twoPoint_disjoint : Disjoint ({[false]} : Set (List Bool)) {[true]} :=
  Set.disjoint_singleton.2 (by decide)

/-- The two-point bit-string promise problem `({[false]}, {[true]})`. -/
def twoPoint : PromiseProblem (List Bool) where
  yes := {[false]}
  no := {[true]}
  disjoint := twoPoint_disjoint

@[simp] theorem yes_twoPoint : twoPoint.yes = {[false]} := by rw [twoPoint]

@[simp] theorem no_twoPoint : twoPoint.no = {[true]} := by rw [twoPoint]

/-- `twoPoint` lies in `PromiseP encBits`. -/
theorem twoPoint_mem_PromiseP : twoPoint ∈ PromiseP encBits :=
  ⟨{[false]}, (Set.finite_singleton [false]).mem_P, Set.Subset.rfl, twoPoint.disjoint⟩

/-- Every promise problem in `PromiseP enc` reduces in polynomial time to `twoPoint`. -/
theorem polyTimeReducible_twoPoint_of_mem_PromiseP {enc : α ↪ List Bool} {Q : PromiseProblem α}
    (hQ : Q ∈ PromiseP enc) : PromiseProblem.PolyTimeReducible enc encBits Q twoPoint := by
  obtain ⟨f, hf, hfy, hfn⟩ := mem_PromiseP_iff.1 hQ
  refine ⟨fun x => if f x then [false] else [true], hf.ite' (const [false]) (const [true]),
    fun x hx => ?_, fun x hx => ?_⟩
  · simp only [hfy x hx, ↓reduceIte, yes_twoPoint, Set.mem_singleton_iff]
  · simp only [hfn x hx, Bool.false_eq_true, ↓reduceIte, no_twoPoint, Set.mem_singleton_iff]

/-- If `P encBits = NP encBits`, then `twoPoint` is complete for disjoint `NP` pairs. -/
theorem twoPoint_disjointNPComplete_of_P_eq_NP (hPNP : P encBits = NP encBits) :
    DisjointNPComplete encBits twoPoint :=
  ⟨⟨P_subset_NP (Set.finite_singleton [false]).mem_P,
      P_subset_NP (Set.finite_singleton [true]).mem_P⟩,
    fun _ hX =>
      polyTimeReducible_twoPoint_of_mem_PromiseP (DisjointNP.mem_PromiseP_of_P_eq_NP hX hPNP),
    Decoder.bits.range_mem_P⟩

/-- If `P encBits = NP encBits`, then `twoPoint` is complete for disjoint `coNP` pairs. -/
theorem twoPoint_disjointCoNPComplete_of_P_eq_NP (hPNP : P encBits = NP encBits) :
    DisjointCoNPComplete encBits twoPoint := by
  refine ⟨⟨P_subset_coNP (Set.finite_singleton [false]).mem_P,
      P_subset_coNP (Set.finite_singleton [true]).mem_P⟩, fun X hX => ?_, Decoder.bits.range_mem_P⟩
  have hXyes : X.yes ∈ P encBits := by
    have hcompl : X.yesᶜ ∈ P encBits := hPNP ▸ hX.1
    simpa only [compl_compl] using compl_mem_P hcompl
  exact polyTimeReducible_twoPoint_of_mem_PromiseP ⟨X.yes, hXyes, Set.Subset.rfl, X.disjoint⟩

/-! ### Open conjectures -/

/-- **No complete disjoint `NP` pair**, as a hypothesis [Razborov1994], [Pudlak2017]. -/
@[expose] def NoCompleteDisjointNPPair : Prop :=
  ¬∃ Q : PromiseProblem (List Bool), DisjointNPComplete encBits Q

/-- **No complete disjoint `coNP` pair**, as a hypothesis [Pudlak2017]. -/
@[expose] def NoCompleteDisjointCoNPPair : Prop :=
  ¬∃ Q : PromiseProblem (List Bool), DisjointCoNPComplete encBits Q

private theorem P_ne_NP_of_bits (hbits : P encBits ≠ NP encBits) :
    P encCNF ≠ NP encCNF ∧ P encBits ≠ NP encBits :=
  ⟨fun hCNF => hbits
      (CookLevin.SAT_npComplete.P_eq_NP_of_mem_P (hCNF ▸ CookLevin.SAT_npComplete.1) encBits),
    hbits⟩

/-- **No complete disjoint `NP` pair implies `P ≠ NP`**, for CNF formulas and for bit strings. -/
theorem NoCompleteDisjointNPPair.P_ne_NP (h : NoCompleteDisjointNPPair) :
    P encCNF ≠ NP encCNF ∧ P encBits ≠ NP encBits :=
  P_ne_NP_of_bits fun hPNP => h ⟨twoPoint, twoPoint_disjointNPComplete_of_P_eq_NP hPNP⟩

/-- **No complete disjoint `coNP` pair implies `P ≠ NP`**, for CNF formulas and for bit strings. -/
theorem NoCompleteDisjointCoNPPair.P_ne_NP (h : NoCompleteDisjointCoNPPair) :
    P encCNF ≠ NP encCNF ∧ P encBits ≠ NP encBits :=
  P_ne_NP_of_bits fun hPNP => h ⟨twoPoint, twoPoint_disjointCoNPComplete_of_P_eq_NP hPNP⟩

/-! ### Razborov's canonical disjoint `NP` pair of a proof system -/

/-- An instance `(formula, bound)` of Razborov's canonical disjoint `NP` pair: a CNF formula
together with a proof-length bound (encoded in unary by `encCanonicalPairUnary`). -/
@[ext]
structure CanonicalPairInstance where
  /-- The propositional CNF formula. -/
  formula : CNF ℕ
  /-- The upper bound on proof bit-length. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed `encCNF` followed by unary `encUnary`, encoding `CanonicalPairInstance`. -/
enc_structure encCanonicalPairUnary : CanonicalPairInstance where
  formula : encCNF,
  bound : encUnary

attribute [fun_prop] encCanonicalPairUnary_formula_polyTime
  encCanonicalPairUnary_bound_polyTime encCanonicalPairUnary_mk_polyTime

namespace ProofSystem

private theorem canonicalPair_disjoint (S : ProofSystem encCNF UNSAT) :
    Disjoint {x : CanonicalPairInstance | ∃ π : List Bool, S π = x.formula ∧ π.length ≤ x.bound}
      {x : CanonicalPairInstance | x.formula ∈ SAT} :=
  Set.disjoint_left.2 fun _ ⟨π, hπ, _⟩ hsat => (hπ ▸ S.mem π) hsat

/-- **Razborov's canonical disjoint `NP` pair** of a Cook–Reckhow proof system `S` for `UNSAT`
[Razborov1994]: yes-instances have an `S`-proof of length at most `bound`, while no-instances have
`formula ∈ SAT`. -/
def canonicalPair (S : ProofSystem encCNF UNSAT) : PromiseProblem CanonicalPairInstance where
  yes := {x | ∃ π : List Bool, S π = x.formula ∧ π.length ≤ x.bound}
  no := {x | x.formula ∈ SAT}
  disjoint := canonicalPair_disjoint S

@[simp]
theorem yes_canonicalPair (S : ProofSystem encCNF UNSAT) :
    S.canonicalPair.yes = {x | ∃ π : List Bool, S π = x.formula ∧ π.length ≤ x.bound} := by
  rw [canonicalPair]

@[simp]
theorem no_canonicalPair (S : ProofSystem encCNF UNSAT) :
    S.canonicalPair.no = {x | x.formula ∈ SAT} := by
  rw [canonicalPair]

/-- The canonical pair of any Cook–Reckhow proof system for `UNSAT` belongs to
`DisjointNP encCanonicalPairUnary`. -/
theorem canonicalPair_mem_DisjointNP (S : ProofSystem encCNF UNSAT) :
    S.canonicalPair ∈ DisjointNP encCanonicalPairUnary := by
  constructor
  · let check : CanonicalPairInstance × List Bool → Bool :=
      fun p => decide (S p.2 = p.1.formula) && decide (p.2.length ≤ p.1.bound)
    have hcheck : ComputableInPolyTime check
        (encProd encCanonicalPairUnary encBits) encBool := by polytime [check]
    refine mem_NP_of_check (p := .X) Decoder.bits hcheck (fun x π h => ?_) (fun x hx => ?_)
    · simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨π, h.1, h.2⟩
    · obtain ⟨π, hπ, hlen⟩ := hx
      refine ⟨π, ?_, ?_⟩
      · simp only [check, hπ, hlen, decide_true, Bool.and_self]
      · have hbnd := encCanonicalPairUnary_bound_length_le x
        simp only [encUnary_apply, List.length_replicate] at hbnd
        simp only [Polynomial.eval_X, encBits_apply]
        exact hlen.trans hbnd
  · exact PolyTimeReducible.mem_NP
      ⟨CanonicalPairInstance.formula, encCanonicalPairUnary_formula_polyTime id', fun _ => Iff.rfl⟩
      CookLevin.SAT_npComplete.1

/-- **Proof-system simulation reduces canonical disjoint `NP` pairs** [Razborov1994]: if `T`
simulates `S`, then `S.canonicalPair` polynomial-time reduces to `T.canonicalPair`. -/
theorem Simulates.canonicalPair_reducible {S T : ProofSystem encCNF UNSAT} (hTS : T.Simulates S) :
    PromiseProblem.PolyTimeReducible encCanonicalPairUnary encCanonicalPairUnary
      S.canonicalPair T.canonicalPair := by
  obtain ⟨p, hp⟩ := hTS
  refine ⟨fun x => ⟨x.formula, p.eval x.bound⟩, by polytime,
    fun x ⟨π, hπ, hlen⟩ => ?_, fun _ hsat => hsat⟩
  obtain ⟨π', hπ', hlen'⟩ := hp π
  exact ⟨π', hπ'.trans hπ, hlen'.trans (p.eval_mono hlen)⟩

/-- If `S` is polynomially bounded and its canonical pair lies in `PromiseP`, then `SAT ∈ P`. -/
theorem PolynomiallyBounded.SAT_mem_P_of_canonicalPair_mem_PromiseP
    {S : ProofSystem encCNF UNSAT} (hS : S.PolynomiallyBounded)
    (hsep : S.canonicalPair ∈ PromiseP encCanonicalPairUnary) :
    SAT ∈ Cslib.Complexity.P encCNF := by
  obtain ⟨p, hp⟩ := hS
  obtain ⟨A, hAP, hAy, hAn⟩ := hsep
  have hf : ComputableInPolyTime
      (fun φ : CNF ℕ => CanonicalPairInstance.mk φ (p.eval (encCNF φ).length))
      encCNF encCanonicalPairUnary :=
    encCanonicalPairUnary_mk_polyTime id' ((unary_eval p).comp (encoding_length encCNF))
  have hUNSAT : UNSAT ∈ Cslib.Complexity.P encCNF := by
    refine PolyTimeReducible.mem_P
      ⟨fun φ => ⟨φ, p.eval (encCNF φ).length⟩, hf, fun φ => ?_⟩ hAP
    constructor
    · intro hφ
      obtain ⟨π, hπ, hlen⟩ := hp φ hφ
      exact hAy ⟨π, hπ, hlen⟩
    · intro hmem
      by_contra hnot
      have hsat : φ ∈ SAT := by simpa only [← compl_SAT, Set.mem_compl_iff, not_not] using hnot
      exact Set.disjoint_left.1 hAn hmem hsat
  exact UNSAT_mem_P_iff_SAT_mem_P.1 hUNSAT

end ProofSystem

end Cslib.Complexity
