/-
Copyright (c) 2026 pjscruggs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pjscruggs
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.QueryComplexity.AlgebraicOr
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Foundations.Data.MvPolynomial.DisjointVars
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.Data.Polynomial.RingLagrange
import Mathlib.Tactic.LinearCombination

/-!
# Deciding OR without querying any Boolean point

A table on the Boolean cube is given by an arbitrary polynomial extension. How many
values suffice to decide whether the table contains a one if we can only query points
outside the cube? With individual degree at most `d ≥ 2` we need exactly `d` queries
per pair of corners over any field with at least `d + 3` elements.

## Main results

* `Cslib.BitString.isLeast_offCube_or` gives both bounds for adaptive deterministic
  programs. Only oracle calls are charged. The upper bound uses a fixed list.

## Proof

On the zero transcript, multiply a polynomial by a corner indicator as in
[AaronsonWigderson2009, Lemma 4.3]. Thus the probes determine the cube values of all
polynomials of individual degree below the limit. At each degree, reserve coordinates
for independent values on one parity class. Multiplication by indicators of the other
class moves this dimension into the next degree's space of traces vanishing on the cube.

Conversely, pair corners along one axis. Choose the interpolation nodes so the monic
polynomial vanishing on them takes distinct nonzero values at the endpoints. The remaining
ambiguity cannot change a pair of zeros into a different Boolean pair.

## References

* [AaronsonWigderson2009], Theorem 4.4, allows queries on the cube at degree two.
  The restriction on probes and the matching bounds here are a separate derivation.
-/

namespace Cslib.BitString
namespace OffCube

open Finset Module

section Dimension

open LinearMap

variable {F I : Type} [Field F] [Finite I]

/-- Intersect the trace space with the hyperplane where coordinate i vanishes. -/
def cut (U : Submodule F (I → F)) (i : I) : Submodule F (I → F) :=
  U ⊓ ker (proj i)

theorem cost (U : Submodule F (I → F)) (i : I) :
    finrank F U ≤ 1 + finrank F (cut U i) := by
  let L := (proj i : (I → F) →ₗ[F] F).comp U.subtype
  rw [← L.finrank_range_add_finrank_ker]
  apply Nat.add_le_add
  · exact L.range.finrank_le.trans_eq (finrank_self F)
  rw [← Submodule.finrank_map_subtype_eq U L.ker]
  apply Submodule.finrank_mono
  rintro _ ⟨x, h, rfl⟩
  exact ⟨x.property, h⟩

/-- One can transfer each surviving coordinate separately if previously zero coordinates
stay zero. Induct by intersecting both spaces with a coordinate hyperplane. -/
theorem compareTraces (U V : Submodule F (I → F))
    (lift : ∀ u ∈ U, ∀ i, u i ≠ 0 → ∃ v ∈ V, v i ≠ 0 ∧ ∀ j, u j = 0 → v j = 0) :
    finrank F U ≤ finrank F V := by
  by_cases h : ∃ u ∈ U, ∃ i, u i ≠ 0
  · obtain ⟨u, hu, i, ne⟩ := h
    obtain ⟨v, hv, nz, _⟩ := lift u hu i ne
    have lt : cut V i < V := lt_of_le_not_ge inf_le_left (fun sub => nz (sub hv).2)
    have small := Submodule.finrank_lt_finrank_of_lt lt
    have lower := compareTraces (cut U i) (cut V i) (by
      intro x hx j hj
      obtain ⟨y, hy, on, off⟩ := lift x hx.1 j hj
      exact ⟨y, ⟨hy, off i hx.2⟩, on, off⟩)
    have c := cost U i
    omega
  push Not at h
  have bot : U = ⊥ := bot_unique (fun x hx => show x = 0 from funext (h x hx))
  subst U
  simp
termination_by finrank F V

end Dimension

section Corners

open Function

variable {m : ℕ}

def flip (b : BitString m) (i : Fin m) : BitString m := update b i (!b i)
def Separated (A : Finset (BitString m)) := ∀ b ∈ A, ∀ i, flip b i ∉ A

/-- A point outside the cube has a nonzero indicator outside any independent
set of corners. Flip one non-Boolean coordinate if the first choice belongs to the set. -/
theorem outside_indicator {F : Type} [Field F] (r : Fin m → F) (A : Finset (BitString m))
    (off : ∀ b : BitString m, r ≠ bitPoint b) (ind : Separated A) :
    ∃ b ∉ A, MvPolynomial.eval r (indicatorPoly b) ≠ 0 := by
  classical
  let b : BitString m := fun i => decide (r i ≠ 0)
  have good (i : Fin m) : (if b i then r i else 1 - r i) ≠ 0 := by
    by_cases hi : r i = 0 <;> simp [b, hi]
  by_cases hb : b ∈ A
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp (off b)
    refine ⟨flip b j, ind _ hb j, ?_⟩
    rw [eval_indicatorPoly_apply]
    apply prod_ne_zero_iff.mpr
    intro i _
    by_cases e : i = j
    · subst i
      simp only [flip, update_self]
      change r j ≠ bitVal F (b j) at hj
      cases h : b j
      · simpa [h] using hj
      rw [h] at hj
      exact sub_ne_zero.mpr (Ne.symm hj)
    simpa [flip, e] using good i
  refine ⟨b, hb, ?_⟩
  rw [eval_indicatorPoly_apply]
  exact prod_ne_zero_iff.mpr fun i _ => good i

end Corners

section Lower

open MvPolynomial
variable {F I : Type} [Field F] {m d : ℕ}

abbrev Poly (n : ℕ) (K : Type) [Field K] := MvPolynomial (Fin n) K
abbrev Prog (n : ℕ) (K : Type) := OracleComp (fun _ : Fin n → K => K) Bool
open scoped Classical in
noncomputable def anyOne (f : BitString m → Bool) := decide (∃ a, f a = true)

def Determines (R : I → Fin m → F) (d : ℕ) :=
  ∀ p : Poly m F, p ∈ restrictDegree _ _ d → (∀ i, eval (R i) p = 0) →
    ∀ b : BitString m, eval (bitPoint b) p = 0

omit [Field F] in
def zeroPath {F : Type} [Zero F] (P : Prog m F) :=
  OracleComp.queriesWith (fun _ => (0 : F)) P

theorem zero_test (P : Prog m F) {t : ℕ}
    (ok : ComputesFromExtensions (d + 1) anyOne P t) :
    Determines (fun i : Fin (zeroPath P).length => (zeroPath P).get i) d := by
  classical
  intro p hp vanish a
  by_contra ne
  let c := (eval (bitPoint a) p)⁻¹
  let q := C c * (p * indicatorPoly a)
  have small : q ∈ restrictDegree _ _ (d + 1) := by
    unfold q
    rw [C_mul']
    exact Submodule.smul_mem _ c
      (Cslib.ForMathlib.MvPolynomial.mul_mem_restrictDegree hp (indicatorPoly_mem_restrictDegree a))
  have eq := (OracleComp.interpret_id_congr (fun _ => (0 : F)) (fun y => eval y q) P (by
    intro y hy
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (show y ∈ zeroPath P from hy)
    rw [← hi]
    simp only [q, map_mul, vanish i, zero_mul, mul_zero])).1
  have off : OracleComp.interpret (m := Id) (fun _ => (0 : F)) P = false := by
    simpa [anyOne] using (ok (fun _ => false) 0 (zero_mem _) fun _ => by simp).1
  have one := (ok (fun b => decide (a = b)) q small (by
    intro b
    simp only [q, map_mul, eval_C, eval_indicatorPoly]
    by_cases h : a = b
    · subst b
      simpa [c, bitPoint] using inv_mul_cancel₀ ne
    simp [h, bitVal])).1
  have yes : anyOne (fun b => decide (a = b)) = true :=
    decide_eq_true ⟨a, by simp⟩
  exact Bool.noConfusion ((one.trans yes).symm.trans (eq.trans off))

/-- Probe values of polynomials that vanish on the prescribed corners. -/
def traces (R : I → Fin m → F) (d : ℕ) (Z : Finset (BitString m)) : Submodule F (I → F) where
  carrier := {u | ∃ p : Poly m F, p ∈ restrictDegree _ _ d ∧
    (∀ i, eval (R i) p = u i) ∧ ∀ b ∈ Z, eval (bitPoint b) p = 0}
  zero_mem' := ⟨0, zero_mem _, by simp, by simp⟩
  add_mem' := by
    rintro u v ⟨p, hp, pe, pz⟩ ⟨q, hq, qe, qz⟩
    exact ⟨p + q, add_mem hp hq, by simp [pe, qe], fun b hb => by simp [pz b hb, qz b hb]⟩
  smul_mem' := by
    rintro c u ⟨p, hp, pe, pz⟩
    exact ⟨c • p, Submodule.smul_mem _ _ hp, by simp [← C_mul', pe],
      fun b hb => by simp [← C_mul', pz b hb]⟩

variable [Finite I]

theorem increase (R : I → Fin m → F) (A : Finset (BitString m))
    (h : ∀ i, ∃ b ∉ A, eval (R i) (indicatorPoly b) ≠ 0) (j : ℕ) :
    finrank F (traces R j Aᶜ) ≤
      finrank F (traces R (j + 1) (univ : Finset (BitString m))) := by
  classical
  apply compareTraces
  rintro u ⟨p, hp, pe, pz⟩ i hi
  obtain ⟨b, hb, hv⟩ := h i
  refine ⟨fun k => eval (R k) (p * indicatorPoly b),
    ⟨_, Cslib.ForMathlib.MvPolynomial.mul_mem_restrictDegree hp
        (indicatorPoly_mem_restrictDegree b),
      fun _ => rfl, ?_⟩, ?_, ?_⟩
  · intro a _
    rw [map_mul]
    by_cases eq : b = a
    · subst a
      rw [pz _ (mem_compl.mpr hb), zero_mul]
    simp [eval_indicatorPoly, eq]
  · dsimp only
    rw [map_mul, pe]
    exact mul_ne_zero hi hv
  intro k hk
  dsimp only
  rw [map_mul, pe, hk, zero_mul]

end Lower

section Cost

open MvPolynomial Function
variable {F I : Type} [Field F] [Finite I] {m k : ℕ}

/-- Interpolation on the complement of Z gives independent extra traces. -/
theorem reserve (R : I → Fin m → F) (Z : Finset (BitString m))
    (det : Determines R (k + 1)) {d : ℕ} (lo : 1 ≤ d) (le : d ≤ k + 1) :
    finrank F (traces R d (univ : Finset (BitString m))) + Zᶜ.card ≤ finrank F (traces R d Z) := by
  classical
  let U := traces R d (univ : Finset (BitString m))
  let V := traces R d Z
  let B := Zᶜ
  let t := fun (g : B → F) (b : BitString m) => if h : b ∈ B then g ⟨b, h⟩ else 0
  -- Extend the free corner values by zero on Z, then interpolate them at the probes.
  let L : (B → F) →ₗ[F] (I → F) := {
    toFun := fun g i => eval (R i) (multilinearExtension (t g))
    map_add' := by
      intro g h
      have e : t (g + h) = t g + t h := by
        funext b
        by_cases hb : b ∈ B <;> simp [t, hb]
      funext i
      simp [e, eval_multilinearExtension_eq_sum, add_mul, Finset.sum_add_distrib]
    map_smul' := by
      intro c g
      have e : t (c • g) = c • t g := by
        funext b
        by_cases hb : b ∈ B <;> simp [t, hb]
      funext i
      simp [e, eval_multilinearExtension_eq_sum, mul_assoc, Finset.mul_sum] }
  have md (g : B → F) : multilinearExtension (t g) ∈ restrictDegree _ _ d := by
    have h := multilinearExtension_mem_restrictDegree (t g)
    rw [mem_restrictDegree] at h ⊢
    exact fun s hs i => (h s hs i).trans lo
  let enc : U × (B → F) →ₗ[F] V := (U.subtype.coprod L).codRestrict V (by
    rintro ⟨u, g⟩
    obtain ⟨p, hp, pe, pz⟩ := u.property
    refine ⟨p + multilinearExtension (t g), add_mem hp (md g), ?_, ?_⟩
    · intro i
      rw [map_add, pe]
      rfl
    intro b hb
    rw [map_add, pz b (mem_univ _), eval_multilinearExtension]
    simp [t, B, hb])
  -- Zero probes force zero free values by determination, hence the original trace is zero.
  have inj : Injective enc := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨u, g⟩ h
    obtain ⟨p, hp, pe, pz⟩ := u.property
    have hd := add_mem hp (md g)
    have bd : p + multilinearExtension (t g) ∈ restrictDegree _ _ (k + 1) := by
      rw [mem_restrictDegree] at hd ⊢
      exact fun s hs i => (hd s hs i).trans le
    have eq := det _ bd (fun i => by
      rw [map_add, pe]
      exact congrFun (congrArg Subtype.val h) i)
    have ez : g = 0 := by
      funext b
      specialize eq b.val
      rw [map_add, pz _ (mem_univ _), eval_multilinearExtension, zero_add] at eq
      simpa [t, b.property] using eq
    subst g
    have h' : u.val + L 0 = 0 := congrArg Subtype.val h
    exact Prod.ext (Subtype.ext (by simpa using h')) rfl
  simpa only [finrank_prod, finrank_fintype_fun_eq_card, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective inj

omit [Finite I] in
theorem required [Fintype I] (R : I → Fin m → F) (A : Finset (BitString m))
    (h : ∀ i, ∃ b ∉ A, eval (R i) (indicatorPoly b) ≠ 0)
    (det : Determines R (k + 1)) :
    2 ^ m + k * A.card ≤ Fintype.card I := by
  have iter (j : ℕ) (le : j ≤ k) :
      j * A.card ≤ finrank F (traces R (j + 1) (univ : Finset (BitString m))) := by
    induction j with
    | zero => simp
    | succ j ih =>
      specialize ih (by omega)
      have bd := (reserve R Aᶜ det (Nat.succ_pos j) (by omega)).trans
        (increase R A h (j + 1))
      rw [compl_compl] at bd
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right ih _).trans bd
  have le := (reserve R (∅ : Finset (BitString m)) det (Nat.succ_pos k) le_rfl).trans
    ((traces R _ _).finrank_le.trans_eq (finrank_fintype_fun_eq_card F))
  simp only [compl_empty, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at le
  rw [Nat.add_comm]
  exact (Nat.add_le_add_right (iter k le_rfl) _).trans le

def Away (x : Fin m → F) := ∀ a : BitString m, x ≠ bitPoint a

/-- Only the all-zero transcript has to avoid Boolean points for the lower bound. -/
theorem lower {t : ℕ} (P : Prog (m + 1) F)
    (ok : ComputesFromExtensions (k + 2) anyOne P t)
    (outside : ∀ y ∈ zeroPath P, Away y) :
    (k + 2) * 2 ^ m ≤ (zeroPath P).length := by
  classical
  let R := fun i : Fin (zeroPath P).length => (zeroPath P).get i
  let A : Finset (BitString (m + 1)) := {b : BitString (m + 1) | parity (m + 1) b = false}
  have ind : Separated A := by
    intro b hb i h
    have e := (mem_filter.mp h).2
    rw [flip, parity_update_not, (mem_filter.mp hb).2] at e
    contradiction
  have bd := required R A
    (fun i => outside_indicator (R i) A (outside (R i) (List.get_mem ..)) ind) (zero_test P ok)
  have size : A.card = 2 ^ m := card_filter_parity_eq_false (Nat.succ_pos m)
  rw [Fintype.card_fin, pow_succ, size] at bd
  rw [Nat.add_mul]
  omega

end Cost

section Nodes

open Polynomial Lagrange
variable {F : Type} [Field F] {m d : ℕ}

def Good (S : Finset F) : Prop :=
  0 ∉ S ∧ 1 ∉ S ∧ (nodal S id).eval 0 ≠ (nodal S id).eval 1

/-- Choose the last node to separate the two endpoint values. At most one choice fails. -/
theorem nodes (d : ℕ) (room : ↑(d + 4) ≤ ENat.card F) :
    ∃ S : Finset F, S.card = d + 1 ∧ Good S := by
  classical
  rw [← Set.encard_univ] at room
  obtain ⟨f, _, inj⟩ := (Set.le_encard_iff_exists_fin_injective _ _).mp room
  let E := univ.image f \ {0, 1}
  have size : d + 2 ≤ E.card := by
    apply le_trans _ (le_card_sdiff _ _)
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin,
      card_pair_eq_two_iff.mpr (zero_ne_one : (0 : F) ≠ 1)]
    omega
  obtain ⟨T, sub, ct⟩ := exists_subset_card_eq (show d ≤ E.card by omega)
  have large : 1 < (E \ T).card := by rw [card_sdiff_of_subset sub]; omega
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp large
  have nt (x : F) (h : x ∈ E \ T) : x ∉ T := (mem_sdiff.mp h).2
  have outside (x : F) (h : x ∈ E) : x ≠ 0 ∧ x ≠ 1 := by simpa using (mem_sdiff.mp h).2
  have z : 0 ∉ T := fun h => (outside _ (sub h)).1 rfl
  have o : 1 ∉ T := fun h => (outside _ (sub h)).2 rfl
  have pick (x : F) (h : x ∈ E \ T)
      (diff : (0 - x) * (nodal T id).eval 0 ≠ (1 - x) * (nodal T id).eval 1) :
      ∃ S : Finset F, S.card = d + 1 ∧ Good S := by
    obtain ⟨hx, ho⟩ := outside x (mem_sdiff.mp h).1
    refine ⟨insert x T, by rw [card_insert_of_notMem (nt x h), ct], by simp [z, Ne.symm hx],
      by simp [o, Ne.symm ho], ?_⟩
    rw [nodal_insert_eq_nodal (nt x h), eval_mul, eval_mul, eval_sub, eval_sub,
      eval_X, eval_X, eval_C, eval_C]
    exact diff
  by_cases h : (0 - a) * (nodal T id).eval 0 = (1 - a) * (nodal T id).eval 1
  · apply pick b hb
    intro k
    have eq : (b - a) * ((nodal T id).eval 0 - (nodal T id).eval 1) = 0 := by
      linear_combination h - k
    have same := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr ne.symm))
    rw [same] at h
    apply eval_nodal_not_at_node (v := id) (s := T) (x := 1) (by simpa using o)
    linear_combination -h
  exact pick a ha h

theorem endpoints_zero {S : Finset F} (good : Good S) (p : F[X])
    (deg : p.natDegree ≤ S.card) (van : ∀ z ∈ S, p.eval z = 0)
    (h0 : p.eval 0 = 0 ∨ p.eval 0 = 1) (h1 : p.eval 1 = 0 ∨ p.eval 1 = 1) :
    p.eval 0 = 0 ∧ p.eval 1 = 0 := by
  by_cases hp : p = 0
  · simp [hp]
  have dvd : nodal S id ∣ p :=
    (ForMathlib.Lagrange.nodal_dvd_iff_of_injOn Function.injective_id.injOn).mpr van
  have eq := eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le nodal_monic dvd
    (by rwa [natDegree_nodal])
  obtain ⟨z, o, diff⟩ := good
  rw [eq, eval_mul, eval_C] at h0 h1
  have a := h0.resolve_left (mul_ne_zero (eval_nodal_not_at_node (by simpa using z))
    (leadingCoeff_ne_zero.mpr hp))
  have b := h1.resolve_left (mul_ne_zero (eval_nodal_not_at_node (by simpa using o))
    (leadingCoeff_ne_zero.mpr hp))
  exact (diff (mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hp) (a.trans b.symm))).elim

def loc (a : BitString m) (z : F) : Fin (m + 1) → F := Fin.cons z (bitPoint a)

theorem line (p : Poly (m + 1) F) (hp : p ∈ MvPolynomial.restrictDegree _ _ d)
    (a : BitString m) :
    ∃ q : F[X], q.natDegree ≤ d ∧ ∀ z : F, q.eval z = MvPolynomial.eval (loc a z) p := by
  let g : Fin (m + 1) → F[X] := Fin.cons X (fun i => C (bitVal F (a i)))
  let w : Fin (m + 1) → ℕ := Fin.cons 1 (fun _ => 0)
  refine ⟨MvPolynomial.aeval g p, ?_, ?_⟩
  · have bd (i) : (g i).natDegree ≤ w i := by
      cases i using Fin.cases <;> simp [w, g]
    apply (MvPolynomial.natDegree_aeval_le_sum_degreeOf_mul bd p).trans
    rw [Fin.sum_univ_succ]
    simp only [w, Fin.cons_zero, Fin.cons_succ, mul_one, mul_zero, sum_const_zero, add_zero]
    rw [MvPolynomial.mem_restrictDegree] at hp
    exact MvPolynomial.degreeOf_le_iff.mpr fun s hs => hp s hs _
  intro z
  rw [Cslib.ForMathlib.MvPolynomial.eval_polynomial_aeval]
  have eq : (fun i => Polynomial.eval z (g i)) = loc a z := by
    funext i
    cases i using Fin.cases <;> simp [g, loc, bitPoint]
  rw [eq]

end Nodes

open MvPolynomial

variable {F : Type} [Field F] {m d : ℕ}

theorem distinguish (S : Finset F) (good : Good S)
    (p q : Poly (m + 1) F) (hp : p ∈ restrictDegree _ _ S.card) (hq : q ∈ restrictDegree _ _ S.card)
    (f : BitString (m + 1) → Bool) (hf : ∀ b, eval (bitPoint b) p = bitVal F (f b))
    (hz : ∀ b : BitString (m + 1), eval (bitPoint b) q = 0)
    (same : ∀ a : BitString m, ∀ z ∈ S, eval (loc a z) p = eval (loc a z) q) :
    ∀ b, f b = false := by
  intro b
  let a := Fin.tail b
  obtain ⟨g, hd, eg⟩ := line (p - q) (sub_mem hp hq) a
  have ends (c : Bool) : g.eval (bitVal F c) =
      bitVal F (f (Fin.cons c a)) := by
    have point : loc a (bitVal F c) = bitPoint (Fin.cons c a) := by
      funext i
      cases i using Fin.cases <;> simp [loc, bitPoint]
    rw [eg, point, map_sub, hz, sub_zero, hf]
  have binary (c : Bool) : g.eval (bitVal F c) = 0 ∨ g.eval (bitVal F c) = 1 := by
    rw [ends]
    cases f (Fin.cons c a) <;> simp
  have van (z) (h : z ∈ S) : g.eval z = 0 := by rw [eg, map_sub, same a z h, sub_self]
  obtain ⟨h₀, h₁⟩ := endpoints_zero good g hd van (binary false) (binary true)
  have z : bitVal F (f b) = 0 := by
    have e := ends (b 0)
    rw [show Fin.cons (b 0) a = b from Fin.cons_self_tail b] at e
    rw [← e]
    cases b 0
    · exact h₀
    exact h₁
  cases h : f b <;> simp [h] at z ⊢

omit [Field F] in
def readAll {F : Type} : List (Fin m → F) → OracleComp (fun _ : Fin m → F => F) (List F)
  | [] => pure []
  | x :: xs => do
    let y ← OracleComp.query x
    return y :: (← readAll xs)

omit [Field F] in
theorem scan {F : Type} (L : List (Fin m → F)) (v : (Fin m → F) → F) :
    OracleComp.interpret (m := Id) v (readAll L) = L.map v ∧
    OracleComp.queriesWith v (readAll L) = L := by
  induction L with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    simp only [readAll, OracleComp.interpret_bind, OracleComp.queriesWith_bind,
      OracleComp.queriesWith_pure, OracleComp.interpret_pure, ih.1, ih.2, List.append_nil]
    exact ⟨rfl, rfl⟩

def compatibleWithZero (d : ℕ) (L : List (Fin m → F)) (v : List F) :=
  ∃ q : Poly m F, q ∈ restrictDegree _ _ d ∧
    (∀ b : BitString m, eval (bitPoint b) q = 0) ∧ L.map (fun x => eval x q) = v

open scoped Classical in
noncomputable def ask (d : ℕ) (L : List (Fin m → F)) : OracleComp (fun _ : Fin m → F => F) Bool :=
  (fun v => decide (¬compatibleWithZero d L v)) <$> readAll L

def Outside (P : Prog m F) := ∀ v : (Fin m → F) → F, ∀ y ∈ OracleComp.queriesWith v P, Away y

theorem upper (S : Finset F) (good : Good S) (m : ℕ) :
    ∃ P : Prog (m + 1) F, ComputesFromExtensions S.card anyOne P (S.card * 2 ^ m) ∧ Outside P := by
  classical
  let L := ((univ : Finset (BitString m)) ×ˢ S).toList.map (fun p => loc p.1 p.2)
  have asks (v : (Fin (m + 1) → F) → F) :
      OracleComp.queriesWith v (ask S.card L) = L := by
    rw [ask, OracleComp.queriesWith_map, (scan ..).2]
  refine ⟨ask S.card L, ?_, ?_⟩
  · intro f p hp hf
    constructor
    · let v := fun x => eval x p
      have iff : (¬compatibleWithZero S.card L (L.map v)) ↔ ∃ b, f b = true := by
        constructor
        · intro h
          by_contra! no
          exact h ⟨p, hp, fun b => by simp [hf, no b], rfl⟩
        rintro ⟨b, hb⟩ ⟨q, hq, hz, he⟩
        have agree : ∀ a : BitString m, ∀ z ∈ S, eval (loc a z) p = eval (loc a z) q := by
          intro a z h
          have mem : loc a z ∈ L := List.mem_map.mpr ⟨(a, z),
            mem_toList.mpr (mem_product.mpr ⟨mem_univ _, h⟩), rfl⟩
          exact (List.map_eq_map_iff.mp he _ mem).symm
        exact Bool.noConfusion (hb.symm.trans (distinguish S good p q hp hq f hf hz agree b))
      rw [ask, OracleComp.interpret_map, (scan ..).1]
      exact decide_eq_decide.mpr iff
    rw [asks]
    simp [L, mul_comm]
  intro v y hy b eq
  rw [asks] at hy
  obtain ⟨⟨a, z⟩, mem, rfl⟩ := List.mem_map.mp hy
  have hz := (mem_product.mp (mem_toList.mp mem)).2
  have diff : z = bitVal F (b 0) := congrFun eq 0
  rw [diff] at hz
  cases h : b 0 <;> rw [h] at hz
  · exact good.1 hz
  exact good.2.1 hz

end OffCube

open OffCube

/-- For a table of `2 ^ (m + 1)` bits, deciding OR using only off-cube queries to an
arbitrary extension of individual degree at most `k + 2` costs exactly `(k + 2) * 2 ^ m`
queries over a field with at least `k + 5` elements. The cost counts deterministic adaptive
queries with no bound on local computation. -/
public theorem isLeast_offCube_or (F : Type) [Field F] (m k : ℕ)
    (size : ↑(k + 5) ≤ ENat.card F) :
    IsLeast {t | ∃ P : OracleComp (fun _ : Fin (m + 1) → F => F) Bool,
      ComputesFromExtensions (k + 2) (fun f => decide (∃ x, f x = true)) P t ∧
      ∀ v : (Fin (m + 1) → F) → F, ∀ y ∈ OracleComp.queriesWith v P,
        ∀ x : BitString (m + 1), y ≠ bitPoint x} ((k + 2) * 2 ^ m) := by
  obtain ⟨S, card, good⟩ := nodes (F := F) (k + 1) size
  have up := upper S good m
  rw [card] at up
  refine ⟨up, ?_⟩
  rintro t ⟨P, ok, away⟩
  apply (lower P ok (away (fun _ => 0))).trans
  simpa only [map_zero, zeroPath] using
    (ok (fun _ => false) 0 (zero_mem _) fun _ => by simp).2

end Cslib.BitString
