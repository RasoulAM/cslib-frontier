/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.FieldOps.AffineCoset
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Affine.MultiPrime
public import CslibFrontier.Computability.Complexity.Problems.CSP.ExactArity
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.PolyTime.CSP.DistinctVars
import CslibFrontier.Foundations.Data.List.FlatMapRange
import CslibFrontier.Tactic.PolyTime

/-!
# Native `P` tractability for affine-Maltsev CSPs over finite products of prime fields

For any finite index type `ι` (including empty `ι`), prime moduli `p : ι → ℕ` (allowing repeated
primes), and fixed finite constraint language `(arity, sem)` over `∀ i : ι, ZMod (p i)` preserved
by the ternary affine Maltsev polymorphism `(x, y, z) ↦ x 0 - x 1 + x 2`, this module proves
native `P (encCSP encRel encNat)` membership of `ExactCSPSAT (∀ i, ZMod (p i)) arity sem`.

The construction has three modular layers:
1. `CslibFrontier.Computability.PolyTime.FieldOps.AffineCoset`: field-generic executable
   affine-coset solving and intersection reusing `FieldOps.kernelStep` and
   `FieldOps.kernelBasisWord`.
2. `CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Affine.NormalForm`:
   prime-isotypic coprime splitting and finite single-prime linear-equation normal form for
   affine-Maltsev-closed relations on `∀ k, ZMod (m k)`.
3. `CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Affine.MultiPrime`:
   uniform polynomial-time `MultiPrimeCoset.solveLinear` over heterogeneous prime products with
   binary-encoded prime moduli (`encNat`) and witness extraction.

Here `exactCSPSAT_mem_P_of_affineMaltsev` extracts fixed local templates for each `r : Rel`,
densely relabels the input CSP via `CSP.denseRelabel`, expands each variable into the fixed
`Fintype.card ι` prime coordinates, instantiates the templates into a `MultiPrimeInstance`, and
reduces via `ExactCSPSAT.polyTimeReducible_of_guard` (sending malformed-arity instances to
`⟨[], [⟨2, [], 1⟩], []⟩`) directly to `(MultiPrimeCoset.solveLinear inst).isSome = true`.

## Scope and limitations

Covers field-generic affine-coset intersection, heterogeneous prime-product lifting with repeated
primes, and native `P` tractability of fixed-template `ExactCSPSAT` over `∀ i, ZMod (p i)`
preserved by `x - y + z` (including empty `ι`, empty `Rel`, empty relations, nullary relations,
and duplicate variables in constraint scopes). Does not cover cycle-consistency, Zhuk's four-type
structure theorem, bridges, general non-affine Maltsev relations, prime-power rings `ZMod (p ^ k)`
for `k ≥ 2`, or the full finite-domain CSP dichotomy solver.

## Main results

* `Cslib.Complexity.FinCSP.exactCSPSAT_mem_P_of_affineMaltsev`: native `P` membership for fixed
  finite affine-Maltsev constraint languages over finite products of prime fields.

## References

* [L. Barto, A. Krokhin, R. Willard, *Polymorphisms, and How to Use Them*]
  [BartoKrokhinWillard2017] (background survey on algebraic CSPs).
* [M. Bodirsky, *Graph Homomorphisms and Universal Algebra*][Bodirsky2026] (background reference on
  affine characterizations).
* [H. Chen, *A Rendezvous of Logic, Complexity, and Algebra*][Chen2006CSP], Theorem 4.3 (arXiv v1,
  pp. 15–16; affine normal form and Gaussian elimination in the Boolean case).
-/

/-! ### Internal fixed-template compilation -/

namespace Cslib.Complexity.FinCSP

open Cslib.Logic.PL Turing.MultiTapeTM

/-- Local coordinate selecting constraint scope position `pos` and domain prime coordinate
`coord`. -/
structure LocalCoord where
  pos : ℕ
  coord : ℕ
deriving DecidableEq, Repr

/-- Modulus of a `LocalCoord` against arity `r` and domain moduli `p ∘ eι`, defaulting to `0` out
of range (so `PrimeEquation.WellFormed` rules out out-of-range indices since `0` is not prime). -/
def localMod {ι : Type*} {d : ℕ} (eι : Fin d ≃ ι) (p : ι → ℕ) (r : ℕ) (c : LocalCoord) : ℕ :=
  if c.pos < r then if hc : c.coord < d then p (eι ⟨c.coord, hc⟩) else 0 else 0

/-- Extend a relation tuple `a : Fin r → ∀ i, ZMod (p i)` to all `LocalCoord`, defaulting to `0`
out of range, so `PrimeEquation LocalCoord` evaluates directly via `PrimeEquation.Holds`. -/
def localAssign {ι : Type*} {d : ℕ} (eι : Fin d ≃ ι) {p : ι → ℕ} {r : ℕ}
    (a : Fin r → ∀ i, ZMod (p i)) (c : LocalCoord) : ZMod (localMod eι p r c) :=
  if hp : c.pos < r then
    if hc : c.coord < d then ((a ⟨c.pos, hp⟩ (eι ⟨c.coord, hc⟩)).val : ZMod (localMod eι p r c))
    else 0
  else 0

/-- Compile a `CSP Rel ℕ` via `CSP.denseRelabel` into a `MultiPrimeInstance` using fixed local
templates and domain modulus list `modList` of length `d`. -/
def compileAffineCSP {Rel : Type} (d : ℕ) (modList : List ℕ)
    (template : Rel → List (PrimeEquation LocalCoord)) (F : CSP Rel ℕ) : MultiPrimeInstance :=
  let n := F.distinctVars.length
  let fd := F.denseRelabel
  let moduli := (List.range n).flatMap fun _ => modList
  let equations := fd.flatMap fun c =>
    (template c.rel).map (PrimeEquation.relabel fun lc => c.scope.getD lc.pos 0 * d + lc.coord)
  ⟨moduli, equations, []⟩

theorem exists_localTemplates_of_affineMaltsev {ι : Type*} {d : ℕ} (eι : Fin d ≃ ι)
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] {Rel : Type} (arity : Rel → ℕ)
    (sem : Rel → List (∀ i, ZMod (p i)) → Bool)
    (haff : CSP.HasPolymorphism arity sem
      (fun x : Fin 3 → (∀ i, ZMod (p i)) ↦ x 0 - x 1 + x 2)) :
    ∃ template : Rel → List (PrimeEquation LocalCoord),
      (∀ r, ∀ e ∈ template r, e.WellFormed (localMod eι p (arity r))) ∧
      (∀ (r : Rel) (a : Fin (arity r) → ∀ i, ZMod (p i)),
        sem r (List.ofFn a) = true ↔ ∀ e ∈ template r, e.Holds (localAssign eι a)) := by
  classical
  have hcast_sub_add : ∀ {n₁ n₂ : ℕ} [NeZero n₁], n₁ = n₂ →
      ∀ u v w : ZMod n₁,
        (((u - v + w).val : ℕ) : ZMod n₂) =
          (u.val : ZMod n₂) - (v.val : ZMod n₂) + (w.val : ZMod n₂) := by
    rintro n _ _ rfl u v w
    simp only [ZMod.natCast_zmod_val]
  have hrel (r : Rel) :
      ∃ eqs : List (PrimeEquation LocalCoord),
        (∀ e ∈ eqs, e.WellFormed (localMod eι p (arity r))) ∧
        (∀ a : Fin (arity r) → ∀ i, ZMod (p i),
          sem r (List.ofFn a) = true ↔ ∀ e ∈ eqs, e.Holds (localAssign eι a)) := by
    let f : Fin (arity r) × Fin d → LocalCoord := fun ⟨j, t⟩ => ⟨j.val, t.val⟩
    let m : Fin (arity r) × Fin d → ℕ := localMod eι p (arity r) ∘ f
    have hm (j : Fin (arity r)) (t : Fin d) : m ⟨j, t⟩ = p (eι t) := by
      simp [m, f, localMod, j.isLt, t.isLt]
    have : ∀ k, Fact (m k).Prime := fun ⟨j, t⟩ =>
      ⟨hm j t ▸ (Fact.out : (p (eι t)).Prime)⟩
    have : ∀ k, NeZero (m k) := fun k => ⟨(Fact.out : (m k).Prime).ne_zero⟩
    have : ∀ i, NeZero (p i) := fun i => ⟨(Fact.out : (p i).Prime).ne_zero⟩
    let decode (x : ∀ k : Fin (arity r) × Fin d, ZMod (m k)) :
        Fin (arity r) → ∀ i, ZMod (p i) :=
      fun j i => ((x ⟨j, eι.symm i⟩).val : ZMod (p i))
    let R : Set (∀ k : Fin (arity r) × Fin d, ZMod (m k)) :=
      {x | sem r (List.ofFn (decode x)) = true}
    have hR : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, x - y + z ∈ R := by
      intro x hx y hy z hz
      have hpoly := haff r
        (fun s => match s.val with | 0 => decode x | 1 => decode y | _ => decode z)
        (fun s => match s with | ⟨0, _⟩ => hx | ⟨1, _⟩ => hy | ⟨2, _⟩ => hz)
      have hdec : decode (x - y + z) = fun pos => decode x pos - decode y pos + decode z pos := by
        ext pos i
        exact hcast_sub_add (by simpa [eι.apply_symm_apply] using hm pos (eι.symm i)) _ _ _
      simpa [R, hdec] using hpoly
    obtain ⟨eqs, hwf, hiff⟩ := exists_primeEquations_of_affineMaltsev m R hR
    refine ⟨eqs.map (PrimeEquation.relabel f), fun e he => ?_, fun a => ?_⟩
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      exact (PrimeEquation.wellFormed_relabel f _ e₀).mpr (hwf e₀ he₀)
    · have ha : decode (fun k => localAssign eι a (f k)) = a := by
        ext j i
        have aux : ∀ {n : ℕ} {i₁ i₂ : ι} (_ : n = p i₁) (_ : i₁ = i₂),
            (((a j i₁).val : ZMod n).val : ZMod (p i₂)) = a j i₂ := by
          rintro _ i₁ _ rfl rfl
          simp only [ZMod.natCast_zmod_val]
        simp only [decode, localAssign, f, dite_eq_left j.isLt, dite_eq_left (eι.symm i).isLt]
        exact aux (hm j (eι.symm i)) (eι.apply_symm_apply i)
      simpa [R, ha, List.mem_map, PrimeEquation.holds_relabel] using
        hiff (fun k => localAssign eι a (f k))
  choose template htwf htsem using hrel
  exact ⟨template, htwf, htsem⟩

theorem compileAffineCSP_wellFormed {ι : Type*} {d : ℕ} (eι : Fin d ≃ ι)
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] {Rel : Type} {arity : Rel → ℕ}
    {template : Rel → List (PrimeEquation LocalCoord)}
    (htwf : ∀ r, ∀ e ∈ template r, e.WellFormed (localMod eι p (arity r)))
    {F : CSP Rel ℕ} (hF : F.WellFormed arity) :
    (compileAffineCSP d (List.ofFn fun t => p (eι t)) template F).WellFormed := by
  let modList : List ℕ := List.ofFn fun t => p (eι t)
  refine ⟨?_, ?_, by simp [compileAffineCSP]⟩
  · intro q hq
    simp only [compileAffineCSP, List.mem_flatMap, List.mem_range, List.mem_ofFn] at hq
    rcases hq with ⟨_, _, t, rfl⟩
    exact Fact.out
  · intro e he
    simp only [compileAffineCSP, List.mem_flatMap, List.mem_map] at he
    rcases he with ⟨c, hc, e₀, he₀, rfl⟩
    rw [PrimeEquation.wellFormed_relabel]
    obtain ⟨hp, hterms⟩ := htwf c.rel e₀ he₀
    refine ⟨hp, fun t ht => ?_⟩
    have hlm := hterms t ht
    unfold localMod at hlm
    split_ifs at hlm with hpos hcoord
    · rcases List.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
      have hc₀Pos : t.var.pos < c₀.scope.length := (hF c₀ hc₀).symm ▸ hpos
      have hv : c₀.scope[t.var.pos]'hc₀Pos ∈ F.distinctVars :=
        CSP.mem_distinctVars.mpr (List.mem_flatMap.mpr ⟨c₀, hc₀, List.getElem_mem _⟩)
      have hk := List.idxOf_lt_length_of_mem hv
      have hlt : F.distinctVars.idxOf (c₀.scope[t.var.pos]'hc₀Pos) * d + t.var.coord <
          ((List.range F.distinctVars.length).flatMap fun _ => modList).length := by
        have h1 := Nat.mul_le_mul_right d hk
        rw [Nat.succ_mul] at h1
        simpa [List.flatMap_def, modList] using Nat.lt_of_lt_of_le (Nat.add_lt_add_left hcoord _) h1
      have hscope : (c₀.relabel F.distinctVars.idxOf).scope.getD t.var.pos 0 =
          F.distinctVars.idxOf (c₀.scope[t.var.pos]'hc₀Pos) := by
        simp [Constraint.relabel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc₀Pos]
      dsimp only [modList] at hlt
      rw [Function.comp_apply, hscope]
      simp only [compileAffineCSP, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
        Option.getD_some, Cslib.ForMathlib.List.getElem_flatMap_range_const _ hlt]
      simpa [modList, Nat.mul_add_mod_of_lt hcoord] using hlm
    · exact absurd hlm.symm hp.ne_zero
    · exact absurd hlm.symm hp.ne_zero

theorem compileAffineCSP_sat_iff {ι : Type*} {d : ℕ} (eι : Fin d ≃ ι)
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] {Rel : Type} {arity : Rel → ℕ}
    {sem : Rel → List (∀ i, ZMod (p i)) → Bool}
    {template : Rel → List (PrimeEquation LocalCoord)}
    (htwf : ∀ r, ∀ e ∈ template r, e.WellFormed (localMod eι p (arity r)))
    (htsem : ∀ (r : Rel) (a : Fin (arity r) → ∀ i, ZMod (p i)),
      sem r (List.ofFn a) = true ↔ ∀ e ∈ template r, e.Holds (localAssign eι a))
    {F : CSP Rel ℕ} (hF : F.WellFormed arity) :
    F.Satisfiable sem ↔
      (compileAffineCSP d (List.ofFn fun t => p (eι t)) template F).solutionSet.Nonempty := by
  let modList := List.ofFn fun t => p (eι t)
  let inst := compileAffineCSP d modList template F
  have hmoduli_len : inst.moduli.length = F.distinctVars.length * d := by
    simp [inst, compileAffineCSP, List.flatMap_def, modList]
  have hidx_lt {v : ℕ} (hv : v ∈ F.distinctVars) (t : Fin d) :
      F.distinctVars.idxOf v * d + t.val < inst.moduli.length := by
    have h1 := Nat.mul_le_mul_right d (List.idxOf_lt_length_of_mem hv)
    rw [Nat.succ_mul] at h1
    omega
  have hmod_slot {v : ℕ} (hv : v ∈ F.distinctVars) (t : Fin d) :
      inst.moduli[F.distinctVars.idxOf v * d + t.val]'(hidx_lt hv t) = p (eι t) :=
    (Cslib.ForMathlib.List.getElem_flatMap_range_const modList (hidx_lt hv t)).trans
      (by simp [modList, Nat.mul_add_mod_of_lt t.isLt])
  have hequiv (σ : ℕ → ∀ i, ZMod (p i)) (x : MultiPrimeAssignment inst.moduli)
      (hagree : ∀ v ∈ F.distinctVars, ∀ t : Fin d,
        (σ v (eι t)).val =
          (MultiPrimeAssignment.extend x (F.distinctVars.idxOf v * d + t.val)).val) :
      F.eval sem σ = true ↔ x ∈ inst.solutionSet := by
    let a (c : Constraint Rel ℕ) (hc : c ∈ F) : Fin (arity c.rel) → ∀ i, ZMod (p i) :=
      fun j => σ (c.scope[j.val]'(Nat.lt_of_lt_of_eq j.isLt (hF c hc).symm))
    have hof (c : Constraint Rel ℕ) (hc : c ∈ F) : c.scope.map σ = List.ofFn (a c hc) :=
      List.ext_getElem (by simp [hF c hc]) fun j hj _ => by simp [a]
    have hholds (c : Constraint Rel ℕ) (hc : c ∈ F) (e : PrimeEquation LocalCoord)
        (he : e ∈ template c.rel) :
        e.Holds (localAssign eι (a c hc)) ↔
          (e.relabel fun lc =>
            (c.scope.map F.distinctVars.idxOf).getD lc.pos 0 * d + lc.coord).Holds x.extend := by
      rw [PrimeEquation.holds_relabel]
      have hval_eq : ∀ t ∈ e.terms, (localAssign eι (a c hc) t.var).val =
          (x.extend ((c.scope.map F.distinctVars.idxOf).getD t.var.pos 0 * d +
            t.var.coord)).val := by
        intro t ht
        have hp0 : localMod eι p (arity c.rel) t.var ≠ 0 :=
          ((htwf c.rel e he).2 t ht ▸ (htwf c.rel e he).1).ne_zero
        have hp : t.var.pos < arity c.rel := by_contra fun h => hp0 (by simp [localMod, h])
        have hc' : t.var.coord < d := by_contra fun h => hp0 (by simp [localMod, hp, h])
        have hv : c.scope[t.var.pos]'(hF c hc ▸ hp) ∈ F.distinctVars :=
          CSP.mem_distinctVars.mpr (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem _⟩)
        have hget : (c.scope.map F.distinctVars.idxOf).getD t.var.pos 0 =
            F.distinctVars.idxOf (c.scope[t.var.pos]'(hF c hc ▸ hp)) := by
          simp [List.getD_eq_getElem?_getD, hF c hc, hp]
        simp only [localAssign, hp, hc', ↓reduceDIte, a]
        rw [ZMod.val_natCast_of_lt (by simpa [localMod, hp, hc'] using ZMod.val_lt _),
          hagree _ hv ⟨t.var.coord, hc'⟩, hget]
      simp only [PrimeEquation.Holds]
      rw [List.map_congr_left fun t ht => by rw [hval_eq t ht]]
    simp only [CSP.eval, List.all_eq_true, Constraint.eval, MultiPrimeInstance.solutionSet, inst,
      compileAffineCSP, CSP.denseRelabel, CSP.relabel, Constraint.relabel, List.not_mem_nil,
      false_implies, implies_true, and_true, List.mem_flatMap, List.mem_map, forall_exists_index,
      and_imp]
    refine ⟨fun hsat => ?_, fun hsol c hc => ?_⟩
    · rintro _ _ c hc rfl e he rfl
      exact (hholds c hc e he).mp ((htsem c.rel _).mp (hof c hc ▸ hsat c hc) e he)
    · rw [hof c hc, htsem]
      exact fun e he => (hholds c hc e he).mpr (hsol _ _ c hc rfl e he rfl)
  constructor
  · rintro ⟨σ, hσ⟩
    let x : MultiPrimeAssignment inst.moduli := fun k =>
      let hd : 0 < d := Nat.pos_of_ne_zero fun h0 => by simpa [h0, hmoduli_len] using k.isLt
      have hdiv : k.val / d < F.distinctVars.length :=
        Nat.div_lt_of_lt_mul (mul_comm _ d ▸ hmoduli_len ▸ k.isLt)
      ((σ (F.distinctVars[k.val / d]) (eι ⟨k.val % d, Nat.mod_lt k.val hd⟩)).val :
        ZMod inst.moduli[k])
    refine ⟨x, (hequiv σ x fun v hv t => ?_).mp hσ⟩
    have hdiv : (F.distinctVars.idxOf v * d + t.val) / d = F.distinctVars.idxOf v := by
      rw [add_comm, Nat.add_mul_div_right _ _ t.pos, Nat.div_eq_of_lt t.isLt, zero_add]
    rw [MultiPrimeAssignment.val_extend x (hidx_lt hv t)]
    dsimp only [x]
    simp only [hdiv, List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)]
    rw [show (⟨(F.distinctVars.idxOf v * d + t.val) % d, _⟩ : Fin d) = t from
      Fin.ext (Nat.mul_add_mod_of_lt t.isLt)]
    exact (ZMod.val_natCast_of_lt (lt_of_lt_of_eq (ZMod.val_lt _) (hmod_slot hv t).symm)).symm
  · rintro ⟨x, hx⟩
    let σ : ℕ → ∀ i, ZMod (p i) := fun v i =>
      ((MultiPrimeAssignment.extend x (F.distinctVars.idxOf v * d + (eι.symm i).val)).val :
        ZMod (p i))
    refine ⟨σ, (hequiv σ x fun v hv t => ?_).mpr hx⟩
    have : NeZero (inst.moduli[F.distinctVars.idxOf v * d + t.val]'(hidx_lt hv t)) :=
      ⟨hmod_slot hv t ▸ (Fact.out : (p _).Prime).ne_zero⟩
    simp only [σ]
    rw [Equiv.symm_apply_apply, MultiPrimeAssignment.val_extend x (hidx_lt hv t)]
    exact ZMod.val_natCast_of_lt (lt_of_lt_of_eq
      (ZMod.val_lt (x ⟨F.distinctVars.idxOf v * d + t.val, hidx_lt hv t⟩)) (hmod_slot hv t))

theorem computableInPolyTime_compileAffineCSP {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (d : ℕ) (modList : List ℕ)
    (template : Rel → List (PrimeEquation LocalCoord)) :
    ComputableInPolyTime (compileAffineCSP d modList template)
      (encCSP encRel encNat) encMultiPrimeInstance := by
  have hfd : ComputableInPolyTime (CSP.denseRelabel (Rel := Rel) (V := ℕ))
      (encCSP encRel encNat) (encCSP encRel encUnary) := by
    unfold CSP.denseRelabel CSP.relabel Constraint.relabel
    polytime
  have hc : ComputableInPolyTime
      (fun c : Constraint Rel ℕ =>
        (template c.rel).map
          (PrimeEquation.relabel fun lc => c.scope.getD lc.pos 0 * d + lc.coord))
      (encConstraint encRel encUnary) (encList encPrimeEquation) := by
    refine ComputableInPolyTime.finite_cases (tag := fun c : Constraint Rel ℕ => c.rel)
      (tagEncoding := encRel) (input := encConstraint encRel encUnary)
      (branch := fun r c =>
        (template r).map (PrimeEquation.relabel fun lc => c.scope.getD lc.pos 0 * d + lc.coord))
      (by polytime) fun r => ComputableInPolyTime.mapConst (template r) fun e _ => ?_
    unfold PrimeEquation.relabel
    polytime
  unfold compileAffineCSP
  polytime

end Cslib.Complexity.FinCSP

/-! ### Public headline theorem -/

public section

namespace Cslib.Complexity.FinCSP

open Cslib.Logic.PL Turing.MultiTapeTM

/-- **Native `P` tractability for affine-Maltsev CSPs over finite products of prime fields.**
Every fixed finite constraint language over `∀ i : ι, ZMod (p i)` (`ι` finite, `p i` prime,
allowing repeated primes, empty `ι`, empty `Rel`, empty relations, nullary relations, and repeated
variables in constraint scopes) preserved by `(x, y, z) ↦ x 0 - x 1 + x 2` lies in native
`P (encCSP encRel encNat)`. Compiles densely relabeled instances via `CSP.denseRelabel` and
`ExactCSPSAT.polyTimeReducible_of_guard` directly into `MultiPrimeCoset.solveLinear`. -/
theorem exactCSPSAT_mem_P_of_affineMaltsev
    {ι : Type*} [Finite ι] (p : ι → ℕ) [∀ i, Fact (p i).Prime]
    {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List (∀ i, ZMod (p i)) → Bool)
    (haff : CSP.HasPolymorphism arity sem
      (fun x : Fin 3 → (∀ i, ZMod (p i)) ↦ x 0 - x 1 + x 2)) :
    ExactCSPSAT (∀ i, ZMod (p i)) arity sem ∈ P (encCSP encRel encNat) := by
  obtain ⟨d, ⟨eι'⟩⟩ := Finite.exists_equiv_fin ι
  let eι : Fin d ≃ ι := eι'.symm
  obtain ⟨template, htwf, htsem⟩ := exists_localTemplates_of_affineMaltsev eι p arity sem haff
  refine (ExactCSPSAT.polyTimeReducible_of_guard encRel arity sem
    (compile := compileAffineCSP d (List.ofFn fun t => p (eι t)) template)
    (reject := (⟨[], [⟨2, [], 1⟩], []⟩ : MultiPrimeInstance))
    (computableInPolyTime_compileAffineCSP encRel d _ template) ?_ ?_).mem_P
      (⟨fun inst => (MultiPrimeCoset.solveLinear inst).isSome,
        ComputableInPolyTime.optionIsSome MultiPrimeCoset.computableInPolyTime_solveLinear,
        fun _ => Iff.rfl⟩ :
        {inst : MultiPrimeInstance | (MultiPrimeCoset.solveLinear inst).isSome = true} ∈
          P encMultiPrimeInstance)
  · intro F hF
    rw [compileAffineCSP_sat_iff eι p htwf htsem hF]
    set inst := compileAffineCSP d (List.ofFn fun t => p (eι t)) template F
    have hspec := MultiPrimeCoset.solveLinear_spec inst
      (compileAffineCSP_wellFormed eι p htwf hF)
    simp only [Set.mem_ofPred_eq]
    cases hsol : MultiPrimeCoset.solveLinear inst with
    | none =>
      rw [hsol, MultiPrimeCoset.optToSet] at hspec
      simp [← hspec]
    | some C =>
      rw [hsol, MultiPrimeCoset.optToSet] at hspec
      have hmem := MultiPrimeCoset.witnessAssignment_mem
        (MultiPrimeCoset.wellFormed_solveLinear inst hsol)
      exact ⟨fun _ => rfl, fun _ => ⟨C.witnessAssignment inst.moduli, hspec ▸ hmem⟩⟩
  · simp [MultiPrimeCoset.solveLinear, FieldOps.zmodBinOps, FieldOps.zmodOps]

end Cslib.Complexity.FinCSP

end
