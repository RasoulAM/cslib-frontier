/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.DagLifting.Defs
public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import CslibFrontier.Logics.Propositional.Resolution.ExistentialPebble
public import CslibFrontier.Logics.Propositional.SemanticDerivation
import CslibFrontier.Computability.Communication.Lifting.DagLifting.CuttingPlanes
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Exchange
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.RangeInterpolation
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.BooleanQuotient
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Coordinate
import CslibFrontier.Foundations.Data.Nat.SubPow
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Separation
import CslibFrontier.Computability.Communication.Lifting.DagLifting.Lifting

/-!
# Switched index lifting and simultaneous block restriction

Lifts coupled-flow exact covers through a switched index gadget (a selector bit choosing between
two binary address/table pairs per block) and proves exponential lower bounds for mixed clause
exchange combining arbitrary-field PCR (including range interpolation) and binary triangle DAGs.

## Main definitions

* `Cslib.Logic.PL.CoupledFlow.SwitchedIndex.Bit`: variables of the switched index lift.
* `Cslib.Logic.PL.CoupledFlow.SwitchedIndex.Mixed`: mixed PCR / triangle-DAG clause exchange.
* `Cslib.Logic.PL.CoupledFlow.SwitchedIndex.RangeMixed`: range-interpolated mixed clause exchange.

## Main results

* `Cslib.Logic.PL.CoupledFlow.SwitchedIndex.mixed_iff_no_cover`: soundness and completeness.
* `Cslib.Logic.PL.CoupledFlow.SwitchedIndex.coupled_flow_mixed`: exponential lower bound on the
  coupled-flow family.
-/

/-! ## Switched index lifting and simultaneous block restriction -/

namespace Cslib.Logic.PL.CoupledFlow.SwitchedIndex
open Finset Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.Algebraic Cslib.Logic.PL.CoupledFlow MvPolynomial
open Cslib.Communication.Lifting
noncomputable section

variable {I J : Type} {b n d t s : ℕ} {H : I → Finset J} {F : Set (Pattern I d)}
  {a : Pattern I d} {K : Type} [Field K]

public theorem projected_of_local [Fintype I] {V : Type} {r : ℕ} {b : Pattern I d} (st : Stable H F)
    (hd : r + 1 ≤ d) {k : ℕ} (rk : (k + 1) * r ≤ d)
    {B₀ G ls : List (MvPolynomial (Literal V) K)}
    (proof : PC.RangeProof G B₀ k ls) (one : 1 ∈ ls) (z : (I → Bool) → V → Bool)
    (aux : ∀ f ∈ B₀, ∀ x, eval (Literal.toPolyAssignment K (z x)) f = 0)
    (low : ∀ f ∈ ls, (fun x => eval (Literal.toPolyAssignment K (z x)) f) ∈ lowDegree K I r)
    (symb : ∀ l, (fun x => eval (Literal.toPolyAssignment K (z x))
      (X l : MvPolynomial (Literal V) K)) ∈ lowDegree K I 1)
    (rep : ∀ f ∈ G, f ∈ ls → ∃ g : MvPolynomial I K, Input H F b g ∧ g.totalDegree ≤ d ∧
      ∀ A, evalCubeHom I K g ∈ A →
        (fun x => eval (Literal.toPolyAssignment K (z x)) f) ∈ PC.cubeDerivable A d) :
    b ∈ F := by
  let im (f : MvPolynomial (Literal V) K) (x : I → Bool) :=
    eval (Literal.toPolyAssignment K (z x)) f
  classical
  let L := ls.filter (· ∈ G)
  have pick (i : {f // f ∈ L}) := rep i.val
    (of_decide_eq_true (List.mem_filter.mp i.property).2) (List.mem_filter.mp i.property).1
  choose g h using pick
  let B := L.attach.map g
  let A := evalCubeHom I K '' {f | f ∈ B}
  have init (f) (hf : f ∈ G) (hl : f ∈ ls) : im f ∈ PC.cubeDerivable A d := by
    let i : {f // f ∈ L} := ⟨f, List.mem_filter.mpr ⟨hl, decide_eq_true hf⟩⟩
    exact (h i).2.2 A ⟨g i, List.mem_map.mpr ⟨i, List.mem_attach _ _, rfl⟩, rfl⟩
  have ref : (1 : (I → Bool) → K) ∈ PC.cubeDerivable A d := by
    apply (show PC.cubeDerivable (PC.cubeDerivable A d : Set _) d ≤ PC.cubeDerivable A d from
      PC.cubeDerivable_le (fun _ h _ => h) (fun _ _ hp hd => PC.bitVal_mul_mem_cubeDerivable hp hd))
    have sim := proof.project (A := (PC.cubeDerivable A d : Set _))
      (fun x => Literal.toPolyAssignment K (z x)) hd rk low symb
      init aux 1 one
    simpa only [map_one, Pi.one_def] using sim
  apply st
  refine Reject.pc K (B ++ Algebraic.boolAxioms I K) ?_
    ((PC.RefutableInDegree.of_one_mem_cubeDerivable ?_ ref).mono (List.Subset.refl _) (by omega))
  · intro f hf
    rcases List.mem_append.mp hf with hB | hax
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hB
      exact (h i).1
    · obtain ⟨i, rfl⟩ := Algebraic.mem_boolAxioms.mp hax
      exact boolean_input (by omega) i
  · intro f hf
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
    exact (h i).2.1.trans (by omega)


/-- A low-degree projected range proof rejects the base pattern. -/
private theorem projected_certificate [Fintype I] {V : Type} {r : ℕ} {b : Pattern I d}
    (st : Stable H F) (hd : r + 1 ≤ d) {k : ℕ} (rk : (k + 1) * r ≤ d)
    {B₀ G ls : List (MvPolynomial (Literal V) K)}
    (proof : PC.RangeProof G B₀ k ls) (one : 1 ∈ ls) (z : (I → Bool) → V → Bool)
    (aux : ∀ f ∈ B₀, ∀ x, eval (Literal.toPolyAssignment K (z x)) f = 0)
    (low : ∀ f ∈ ls, (fun x => eval (Literal.toPolyAssignment K (z x)) f) ∈ lowDegree K I r)
    (symb : ∀ l, (fun x => eval (Literal.toPolyAssignment K (z x))
      (X l : MvPolynomial (Literal V) K)) ∈ lowDegree K I 1)
    (rep : ∀ f ∈ G, f ∈ ls → ∃ g : MvPolynomial I K, Input H F b g ∧ g.totalDegree ≤ r ∧
      evalCubeHom I K g = fun x => eval (Literal.toPolyAssignment K (z x)) f) :
    b ∈ F := by
  apply projected_of_local st hd rk proof one z aux low symb
  intro f hf hl
  obtain ⟨g, hg, deg, eq⟩ := rep f hf hl
  exact ⟨g, hg, by omega, fun _ mem => PC.mem_cubeDerivable_of_mem (eq ▸ mem)
    (lowDegree_mono (by omega : r ≤ d) (low f hl))⟩



/-- Selector and the two binary addresses in each block. -/
public abbrev Address (I : Type) (b : ℕ) := I × Option (Bool × Fin b)

/-- Two data tables per block. -/
public abbrev Data (I : Type) (b : ℕ) := I × Bool × Fin (2 ^ b)

/-- Variables of the switched index lift. -/
public abbrev Bit (I : Type) (b : ℕ) := Address I b ⊕ Data I b

/-- A conjunction specifying a path or a falsified message. -/
public abbrev Term (I : Type) (b : ℕ) := Finset (Literal (Bit I b))

/-- The selected address looks up a bit in the matching table. -/
@[expose] public def read (z : Bit I b → Bool) (i : I) : Bool :=
  let c := z (.inl (i, none))
  z (.inr (i, c, BitString.equivFin b (fun j : Fin b => z (.inl (i, some (c, j))))))

/-- The full bit count on the lifted input, including both inactive and active tables. -/
public theorem card_bit (I : Type) [Fintype I] (b : ℕ) :
    Fintype.card (Bit I b) = Fintype.card I * (1 + 2 * b + 2 * 2 ^ b) := by
  simp only [Bit, Address, Data, Fintype.card_sum, Fintype.card_prod, Fintype.card_option,
    Fintype.card_fin, Fintype.card_bool]
  ring

/-- Column owning a lifted input bit. -/
@[expose] public def owner : Bit I b → I := Sum.elim Prod.fst Prod.fst

open scoped Classical in
/-- Columns touched by a literal conjunction. -/
@[expose] public def scope (P : Term I b) := P.image fun l => owner l.1

/-- An active address with its full data table. -/
public abbrev Block (b : ℕ) := Fin (2 ^ b) × (Fin (2 ^ b) → Bool)
/-- Selector setting and common fill for the inactive copy. -/
public abbrev Mode := Bool × Bool
/-- Read the active index in each block. -/
@[expose] public def bit (w : I → Block b) (i : I) := (w i).2 (w i).1

/-- Restricted assignment to selectors and addresses. -/
@[expose] public def left (ρ : I → Mode) (x : I → Fin (2 ^ b)) : Address I b → Bool
  | (i, none) => (ρ i).1
  | (i, some (c, j)) => if c = (ρ i).1 then (BitString.equivFin b).symm (x i) j else (ρ i).2

/-- Restricted assignment to data tables. -/
@[expose] public def right (ρ : I → Mode) (y : I → Fin (2 ^ b) → Bool) : Data I b → Bool
  | (i, c, j) => if c = (ρ i).1 then y i j else (ρ i).2

/-- Place one active word per block in the restricted lift. -/
@[expose] public def place (ρ : I → Mode) (w : I → Block b) :=
  Sum.elim (left ρ (fun i => (w i).1)) (right ρ (fun i => (w i).2))

/-- Reading the lift recovers the active bits. -/
public theorem lookup (ρ : I → Mode) (w : I → Block b) : read (place ρ w) = bit w := by
  ext i
  simp [read, place, left, right, bit]

/-- Each lifted input depends on its own block only. -/
public theorem local_bit (ρ : I → Mode) (w v : I → Block b) (l : Bit I b)
    (h : w (owner l) = v (owner l)) : place ρ w l = place ρ v l := by
  rcases l with ⟨i, _ | ⟨c, j⟩⟩ | ⟨i, c, j⟩ <;> change w i = v i at h <;>
    simp [place, left, right, h]

/-- The negative score of an inequality separates across the surviving blocks. -/
public theorem additive [Fintype I] (L : Ineq (Bit I b)) (ρ : I → Mode) :
    ∃ w : I → Block b → ℤ, ∀ v, -L.lhs (place ρ v) = ∑ i, w i (v i) := by
  classical
  refine ⟨fun i x => ∑ j : Bit I b with owner j = i,
    -(L.coeff j * (place ρ (fun _ => x) j).toInt), fun v => ?_⟩
  rw [Ineq.lhs_eq_sum, ← sum_neg_distrib, ← sum_fiberwise univ owner]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  have eq := local_bit ρ v (fun _ => v i) j (by rw [(mem_filter.mp hj).2])
  rw [eq]

/-- A literal read through assignments that are local in the blocks has degree at most one. -/
public theorem symb_low {z : (I → Bool) → Bit I b → Bool}
    (loc : ∀ x y l, x (owner l) = y (owner l) → z x l = z y l) (l : Literal (Bit I b)) :
    (fun x => eval (Literal.toPolyAssignment K (z x)) (X l : MvPolynomial (Literal (Bit I b)) K))
      ∈ lowDegree K I 1 := by
  refine mem_lowDegree_of_dependsOn (S := {owner l.1}) (fun x y h => ?_) (by simp)
  have e : z x l.1 = z y l.1 := loc x y l.1 (h _ (mem_singleton_self _))
  simp [Literal.toPolyAssignment, Literal.eval, e]

private theorem kill (l : Literal (Bit I b)) :
    ∃ m : Mode, ∀ ρ : I → Mode, ρ (owner l.1) = m →
      ∀ w : I → Block b, place ρ w l.1 ≠ l.2 := by
  rcases l with ⟨⟨i, _ | ⟨c, j⟩⟩ | ⟨i, c, j⟩, v⟩
  · exact ⟨(!v, false), fun ρ h w => by simp [place, left, show ρ i = _ from h]⟩
  · exact ⟨(!c, !v), fun ρ h w => by simp [place, left, show ρ i = _ from h]⟩
  · exact ⟨(!c, !v), fun ρ h w => by simp [place, right, show ρ i = _ from h]⟩

variable {ρ : I → Mode} {P C T : Term I b} {Γ : Set (Term I b)}

/-- A conjunction that is dead or has small block support. -/
@[expose] public def Short (ρ : I → Mode) (t : ℕ) (T : Term I b) :=
  ∀ w, Holds T (place ρ w) → #(scope T) ≤ t

variable [Fintype I]

open scoped Classical in
/-- Override the restriction on the blocks touched by a path. -/
@[expose] public def fixMode (P : Term I b) (m : Mode) (ρ : I → Mode) (i : I) :=
  if i ∈ scope P then m else ρ i

open scoped Classical in
private theorem count_bad (P : Term I b) (m : Mode) (hs : #(scope P) ≤ 1) (T : Term I b) (t : ℕ) :
    #{ρ : I → Mode | ¬ Short (fixMode P m ρ) t T} ≤ 3 ^ t * 4 ^ (Fintype.card I - t) := by
  by_cases ht : #(scope T) ≤ t
  · have h (ρ : I → Mode) : Short ρ t T := fun _ _ => ht
    simp [h]
  have enough : t ≤ #(scope T \ scope P) := by
    have := card_le_card_sdiff_add_card (s := scope T) (t := scope P)
    omega
  obtain ⟨U, sub, hu⟩ := exists_subset_card_eq enough
  have ex (i : I) : ∃ m : Mode, i ∈ U → ∀ ρ : I → Mode, ρ i = m →
      ∀ w, ¬ Holds T (place ρ w) := by
    by_cases h : i ∈ U
    · obtain ⟨l, hl, rfl⟩ := mem_image.mp (mem_sdiff.mp (sub h)).1
      obtain ⟨m, hm⟩ := kill l
      exact ⟨m, fun _ ρ he w hw => hm ρ he w (hw _ hl)⟩
    · exact ⟨(false, false), fun hi => (h hi).elim⟩
  choose bad avoid using ex
  let S (i : I) := if i ∈ U then univ.erase (bad i) else univ
  have sub' : ({ρ : I → Mode | ¬ Short (fixMode P m ρ) t T} : Finset _) ⊆ Fintype.piFinset S := by
    intro ρ hρ
    refine Fintype.mem_piFinset.mpr fun i => ?_
    unfold S
    split
    · rename_i h
      exact mem_erase.mpr ⟨fun he => (mem_filter.mp hρ).2
        (fun w hw => (avoid i h (fixMode P m ρ) (by
          simp [fixMode, (mem_sdiff.mp (sub h)).2, he]) w hw).elim), mem_univ _⟩
    · exact mem_univ _
  apply (card_le_card sub').trans
  rw [Fintype.card_piFinset, ← prod_sdiff (subset_univ U)]
  have he : (∏ i ∈ univ \ U, #(S i)) = ∏ _i ∈ univ \ U, 4 :=
    prod_congr rfl fun i hi => by simp [S, (mem_sdiff.mp hi).2, Mode]
  have hu' : (∏ i ∈ U, #(S i)) = ∏ _i ∈ U, 3 :=
    prod_congr rfl fun i hi => by simp [S, hi, card_erase_of_mem, Mode]
  rw [he, hu', prod_const, prod_const, card_sdiff_of_subset (subset_univ _), card_univ, hu,
    Nat.mul_comm]

omit [Fintype I] in
/-- Simultaneous restriction for a small collection of terms. -/
public theorem switches [Finite I] (P : Term I b) (m : Mode) (sp : #(scope P) ≤ 1)
    (M : Finset (Term I b)) (hs : #M * 3 ^ t < 4 ^ t)
    : ∃ ρ : I → Mode, ∀ T ∈ M, Short (fixMode P m ρ) t T := by
  classical
  let _ := Fintype.ofFinite I
  by_cases ht : t ≤ Fintype.card I
  case neg => exact ⟨fun _ => m, fun _ _ _ _ => (card_le_univ _).trans (by omega)⟩
  let B (T : Term I b) : Finset (I → Mode) := {ρ : I → Mode | ¬ Short (fixMode P m ρ) t T}
  by_contra! h
  have sub : univ ⊆ M.biUnion B := fun ρ _ => by
    obtain ⟨T, hT, bad⟩ := h ρ
    exact mem_biUnion.mpr ⟨T, hT, mem_filter.mpr ⟨mem_univ _, bad⟩⟩
  have le := (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_card_nsmul M _ _ (fun T _ => count_bad P m sp T t)))
  rw [smul_eq_mul, ← Nat.mul_assoc, card_univ, Fintype.card_fun] at le
  have eq : Fintype.card Mode = 4 := by simp [Mode]
  have small := Nat.mul_lt_mul_of_pos_right hs (show 0 < 4 ^ (Fintype.card I - t) by positivity)
  rw [← pow_add, Nat.add_sub_of_le ht] at small
  exact small.not_ge (eq ▸ le)

/-- A realizable path with safe base outputs on its scope. -/
@[expose] public def Live (F : Set (Pattern I d)) (ρ : I → Mode) (P : Term I b) :=
  ∃ w, Holds P (place ρ w) ∧ ∀ c ∈ F, c.vars ⊆ scope P → ¬ matchesOn c (bit w)

omit [Fintype I] in
open scoped Classical in
/-- Passing to a subterm preserves liveness. -/
public theorem Live.mono (h : Live F ρ P) (sub : T ⊆ P) : Live F ρ T := by
  obtain ⟨w, hw, good⟩ := h
  exact ⟨w, fun l hl => hw l (sub hl),
    fun c hc hsub => good c hc (hsub.trans (image_subset_image sub))⟩

omit [Fintype I] in
open scoped Classical in
/-- Agreement on the touched blocks preserves a conjunction. -/
public theorem transfer {w v : I → Block b} (hw : Holds P (place ρ w))
    (eq : ∀ i ∈ scope P, w i = v i) : Holds P (place ρ v) :=
  fun l hl => (local_bit ρ w v l.1 (eq _ (mem_image_of_mem _ hl))).symm.trans (hw l hl)

omit [Fintype I] in
/-- A live small term pins a safe pattern matching its scope. -/
public theorem pin (h : Live F ρ P) (size : #(scope P) ≤ d) :
    ∃ (a : Pattern I d) (w : I → Block b), a ∉ F ∧ a.vars = scope P ∧
      a.bits = bit w ∧ Holds P (place ρ w) := by
  obtain ⟨w, hw, good⟩ := h
  exact ⟨⟨scope P, size, bit w⟩, w, fun h => good _ h Subset.rfl (fun _ _ => rfl),
    rfl, rfl, hw⟩

open scoped Classical in
/-- Replace the pinned blocks by their witness words. -/
@[expose] public def patch (a : Pattern I d) (w v : I → Block b) (i : I) :=
  if i ∈ a.vars then w i else v i

/-- The zero address with constant data for each base bit. -/
@[expose] public def plain (b : ℕ) (x : I → Bool) (i : I) : Block b :=
  (⟨0, by positivity⟩, fun _ => x i)

/-- Below a pattern outside a stable family, the empty path is live. -/
public theorem live_empty (st : Stable H F) (ha : a ∉ F) (ρ : I → Mode) :
    Live F ρ (∅ : Term I b) := by
  classical
  obtain ⟨x, hx⟩ := realizePattern st ha ∅ (by simp)
  refine ⟨plain b x, by simp [Holds], ?_⟩
  rw [scope, image_empty]
  exact hx.2.2

omit [Fintype I] in
/-- A pinned section preserves every assignment extending its pins. -/
public theorem patch_bit {w : I → Block b} {x : I → Bool}
    (eq : a.bits = bit w) (hx : matchesOn a x) :
    bit (patch a w (plain b x)) = x := by
  classical
  funext i
  by_cases hi : i ∈ a.vars
  · rw [hx i hi, eq]
    simp [bit, patch, hi]
  · simp [bit, patch, plain, hi]

open scoped Classical in
/-- A live short path admits a live query answer. -/
public theorem branch (st : Stable H F) (hd : t ≤ d) (pos : 0 < d)
    (hp : Short ρ t P) (live : Live F ρ P) (i : Bit I b) :
    ∃ v, Live F ρ (insert (i, v) P) := by
  have sm : #(scope P) ≤ t := live.elim (fun w h => hp w h.1)
  obtain ⟨a, w, ha, av, eq, hit⟩ := pin live (sm.trans (by omega))
  let U := insert (owner i) (scope P)
  have size : #U ≤ 2 * d := (card_insert_le _ _).trans (by omega)
  obtain ⟨x, hx⟩ := realizePattern st ha U size
  let v := patch a w (plain b x)
  have he : Holds P (place ρ v) := transfer hit fun j hj => by simp [v, patch, av, hj]
  refine ⟨place ρ v i, v, ?_, ?_⟩
  · intro l hl
    rcases mem_insert.mp hl with rfl | hm
    · rfl
    · exact he l hm
  · rw [show scope (insert (i, place ρ v i) P) = U by simp [scope, U],
      show bit v = x from patch_bit eq hx.1]
    exact hx.2.2

open scoped Classical in
/-- An earlier message or a forbidden assignment supported by at most three
blocks that certifies a violation of one original row. -/
@[expose] public def Available (H : I → Finset J) (Γ : Set (Term I b)) (T : Term I b) :=
  T ∈ Γ ∨ (#(T.image (fun l => Sum.elim Prod.fst Prod.fst l.1)) ≤ 3 ∧
    ∃ j, (incidentAt H j).Nonempty ∧ ∀ z, Holds T z → tally (incidentAt H j) (read z) ≠ 1)

open scoped Classical in
/-- A local row violation or valid old clause cannot be live. -/
public theorem row_safe (st : Stable H F) (hc : Cubic H) (hr : 3 ≤ t) (hd : t + 3 ≤ d)
    (hp : Short ρ t P) (good : ∀ T ∈ Γ, Short ρ t T ∧ ¬ Live F ρ (P ∪ T))
    (h : Available H Γ T) : Short ρ t T ∧ ¬ Live F ρ (P ∪ T) := by
  rcases h with old | ⟨size, j, hj, bad⟩
  · exact good T old
  change #(scope T) ≤ 3 at size
  refine ⟨fun _ _ => size.trans hr, fun live => ?_⟩
  have sm : #(scope P) ≤ t := (live.mono subset_union_left).elim (fun w h => hp w h.1)
  have sp : #(scope (P ∪ T)) ≤ d := by
    rw [scope, image_union]
    exact (card_union_le (scope P) (scope T)).trans (by omega)
  obtain ⟨a, w, ha, av, eq, hit⟩ := pin live sp
  have hrow := hc.2.2 j hj
  obtain ⟨x, hx⟩ := realizePattern st ha (incidentAt H j) (by omega)
  let v := patch a w (plain b x)
  have hv : Holds (P ∪ T) (place ρ v) := transfer hit fun i hi => by simp [v, patch, av, hi]
  apply bad (place ρ v) (fun l hl => hv l (mem_union_right _ hl))
  rw [lookup, show bit v = x from patch_bit eq hx.1]
  exact hx.2.1 j hj Subset.rfl


/-! ## Projecting individual publications -/

open scoped Classical in
/-- On the path and the temporary pins, a PCR premise is a Boolean identity
or a scalar multiple of the indicator of one available forbidden term. -/
@[expose] public def Premise (H : I → Finset J) (Γ : Set (Term I b)) (P C : Term I b)
    (f : MvPolynomial (Literal (Bit I b)) K) :=
  (∀ z, Holds P z → Holds C z → eval (Literal.toPolyAssignment K z) f = 0) ∨
    ∃ T, Available H Γ T ∧ ∃ u : K, ∀ z, Holds P z → Holds C z →
      eval (Literal.toPolyAssignment K z) f = if Holds T z then u else 0

/-- Lift a base assignment with fixed witness words on pinned blocks. -/
@[expose] public def copy (a : Pattern I d) (ρ : I → Mode) (w : I → Block b) (x : I → Bool) :=
  place ρ (patch a w (plain b x))

omit [Fintype I] in
private theorem copy_hold {w : I → Block b} {x y : I → Bool}
    (h : Holds T (copy a ρ w x)) (e : ∀ i ∈ scope T, x i = y i) :
    Holds T (copy a ρ w y) :=
  transfer h fun i hi => by simp [patch, plain, e i hi]

omit [Fintype I] in
/-- Restrict each block to an arbitrary pair of words, independently. -/
public theorem low_on_pairs (v : I → Bool → Block b)
    {f : MvPolynomial (Literal (Bit I b)) K} (short : ∀ m ∈ f.support, Short ρ t m.support) :
    (fun x => eval (Literal.toPolyAssignment K (place ρ (fun i => v i (x i)))) f) ∈
      lowDegree K I t := by
  classical
  let im (p : MvPolynomial (Literal (Bit I b)) K) (x : I → Bool) :=
    eval (Literal.toPolyAssignment K (place ρ (fun i => v i (x i)))) p
  have he : im f = ∑ m ∈ f.support, im (MvPolynomial.monomial m (f.coeff m)) := by
    funext x
    rw [Finset.sum_apply]
    unfold im
    rw [← map_sum, ← f.as_sum]
  change im f ∈ _
  rw [he]
  refine sum_mem_lowDegree _ fun m hm => ?_
  simp only [im, monomial_value]
  by_cases hit : ∃ x : I → Bool, Holds m.support (place ρ (fun i => v i (x i)))
  · obtain ⟨x, hx⟩ := hit
    refine mem_lowDegree_of_dependsOn ?_ (short _ hm _ hx)
    intro u v eq
    exact if_congr ⟨fun h => transfer h (fun i hi => by rw [eq i hi]),
      fun h => transfer h (fun i hi => by rw [eq i hi])⟩ rfl rfl
  · push Not at hit
    simp only [hit, ↓reduceIte]
    exact zero_mem _

omit [Fintype I] in
/-- A short monomial footprint bounds degree on the pinned section. -/
public theorem low_line (a : Pattern I d) (w : I → Block b)
    {f : MvPolynomial (Literal (Bit I b)) K} (short : ∀ m ∈ f.support, Short ρ t m.support) :
    (fun x => eval (Literal.toPolyAssignment K (copy a ρ w x)) f) ∈ lowDegree K I t := by
  classical
  exact low_on_pairs (fun i a' => if i ∈ a.vars then w i else (⟨0, by positivity⟩, fun _ => a'))
    short

open scoped Classical in
/-- The private interpolation check may use only the ordinary Boolean and
complementarity equations, zero and the pin units from the path and publication. -/
@[expose] public def pinAxioms (P C : Term I b) (K : Type) [Field K] :=
  0 :: ((P ∪ C).toList.map (fun l => (X l.negate : MvPolynomial (Literal (Bit I b)) K)) ++
    PCR.axioms (Bit I b) K)

/-- The path and publication pins validate all interpolation side axioms. -/
public theorem pin_zero {z : Bit I b → Bool} (hp : Holds P z) (hc : Holds C z) :
    ∀ f ∈ pinAxioms P C K, eval (Literal.toPolyAssignment K z) f = 0 := by
  classical
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · simp
  rcases List.mem_append.mp hf with h | h
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
    have hv := (mem_union.mp (mem_toList.mp hl)).elim (hp l) (hc l)
    obtain ⟨i, a⟩ := l
    change z i = a at hv
    cases a <;> simp [Std.Internal.Sat.Literal.negate, hv]
  · exact PCR.eval_eq_zero_of_mem_axioms z h

variable {cap : ℕ}

open scoped Classical in
private theorem pin_interp {z : Literal (Bit I b) → Bool}
    (h : Algebraic.IsBoolSolution (pinAxioms P C K) z) :
    ∃ x, Literal.toPolyAssignment K x = bitPoint z ∧ Holds P x ∧ Holds C x := by
  classical
  obtain ⟨x, eq⟩ := PCR.exists_toPolyAssignment_eq_of_eval_axioms_eq_zero
    (bitPoint (R := K) z) (fun p hp => h p (List.mem_cons_of_mem _ (List.mem_append_right _ hp)))
  have hit : Holds (P ∪ C) x := by
    intro l hl
    have e := h (X l.negate) (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨l, mem_toList.mpr hl, rfl⟩)))
    rw [← eq, eval_X] at e
    by_contra bad
    simp [Literal.toPolyAssignment, bad] at e
  exact ⟨x, eq, fun l hl => hit l (mem_union_left _ hl), fun l hl => hit l (mem_union_right _ hl)⟩

/-- A nonzero value list only needs to cover assignments where the desired
conclusion fails under the pins. Such a cover always has a formal check.
This existence theorem does not bound the number of lines in the check. -/
public theorem interpolate_of_values {G ls : List (MvPolynomial (Literal (Bit I b)) K)}
    (pr : PC.RangeProof G (pinAxioms P C K) cap ls)
    {f : MvPolynomial (Literal (Bit I b)) K} (hf : f ∈ ls)
    (g : MvPolynomial (Literal (Bit I b)) K) (S : Finset K) (small : #S ≤ cap)
    (range : ∀ x, Holds P x → Holds C x → eval (Literal.toPolyAssignment K x) g ≠ 0 →
      eval (Literal.toPolyAssignment K x) f ∈ S ∧ eval (Literal.toPolyAssignment K x) f ≠ 0) :
    PC.RangeProof G (pinAxioms P C K) cap (g :: ls) := by
  let R := PC.residual g (S.toList.map fun c => (c⁻¹, f))
  have hz (z) (h : Algebraic.IsBoolSolution (pinAxioms P C K) z) : eval (bitPoint z) R = 0 := by
    obtain ⟨x, eq, hp, hc⟩ := pin_interp h
    rw [← eq]
    exact PC.eval_residual_inv _ _ _ _ (range x hp hc)
  obtain ⟨qs, ok, cert⟩ := PC.exists_isProof_of_vanishes
    (by simp [pinAxioms] : pinAxioms P C K ≠ [])
    (fun l => List.mem_cons_of_mem _ (List.mem_append_right _ (PCR.boolAxiom_mem_axioms l))) hz
  exact pr.interpolate hf g S small ok cert

open scoped Classical in
private theorem pcr_step (st : Stable H F) (hr : 3 ≤ t) (hd : 4 * t ≤ d)
    (room : (cap + 1) * t ≤ d)
    (prior : ∀ T, Available H Γ T → Short ρ t T ∧ ¬ Live F ρ (P ∪ T))
    {G ls : List (MvPolynomial (Literal (Bit I b)) K)}
    (input : ∀ f ∈ G, Premise H Γ P C f)
    (proof : PC.RangeProof G (pinAxioms P C K) cap ls) (one : 1 ∈ ls)
    (short : ∀ T ∈ footprint ls, Short ρ t T)
    (ha : a ∉ F) (sz : #a.vars ≤ 2 * t) (av : a.vars = scope (P ∪ C))
    {w : I → Block b} (eq : a.bits = bit w) (hit : Holds (P ∪ C) (place ρ w)) : False := by
  let z := copy a ρ w
  have all (x) : Holds (P ∪ C) (z x) := transfer hit fun i hi => by simp [patch, av, hi]
  have hp (x) : Holds P (z x) := fun l hl => all x l (mem_union_left _ hl)
  have hc (x) : Holds C (z x) := fun l hl => all x l (mem_union_right _ hl)
  have low (f) (hf : f ∈ ls) := low_line (t := t) (ρ := ρ) (f := f) a w fun m hm =>
    short _ (in_footprint hf hm)
  apply ha
  refine projected_certificate st (r := t) (by omega) room proof one z
    (fun f hf x => pin_zero (hp x) (hc x) f hf) low ?_ ?_
  · exact symb_low fun x y l h => local_bit _ _ _ _ (by simp [patch, plain, h])
  · intro f hf hl
    have lowf := low f hl
    rw [lowDegree_eq_map_restrictTotalDegree] at lowf
    obtain ⟨g, hg, he⟩ := lowf
    refine ⟨g, ?_, (mem_restrictTotalDegree _ _ _).mp hg, he⟩
    have ev (x : I → Bool) :
        eval (fieldBit K ∘ x) g = eval (Literal.toPolyAssignment K (z x)) f := by
        have h := congrFun (show evalCubeHom I K g = _ from he) x
        rw [evalCubeHom_apply] at h
        exact h
    rcases input f hf with hz | ⟨T, ht, u, hu⟩
    · have h (x) := (ev x).trans (hz _ (hp x) (hc x))
      exact ⟨∅, by simp, fun x y _ => (h x).trans (h y).symm, fun x _ => h x⟩
    have val (x) := (ev x).trans (hu _ (hp x) (hc x))
    by_cases h : ∃ x, Holds T (z x)
    · obtain ⟨x, hx⟩ := h
      have sm := (prior T ht).1 _ hx
      refine ⟨a.vars ∪ scope T, (card_union_le _ _).trans (by omega), ?_, ?_⟩
      · intro x y heq
        rw [val, val]
        exact if_congr ⟨(copy_hold · fun i hi => heq _ (mem_union_right _ hi)),
          (copy_hold · fun i hi => (heq _ (mem_union_right _ hi)).symm)⟩ rfl rfl
      · intro x hx'
        rw [val, ite_eq_right]
        intro bad
        apply (prior T ht).2
        refine ⟨patch a w (plain b x), fun l hl =>
          (mem_union.mp hl).elim (hp x l) (bad l), ?_⟩
        rw [patch_bit eq hx'.1]
        exact fun c hc' sub => hx'.2.2 c hc' (sub.trans (by
          rw [av]
          simp only [scope, image_union]
          exact union_subset_union (subset_union_left) Subset.rfl))
    · push Not at h
      exact ⟨∅, by simp, fun x y _ => by rw [val, val, ite_eq_right (h x), ite_eq_right (h y)],
        fun x _ => by rw [val, ite_eq_right (h x)]⟩
variable {k : ℕ}

/-- Projected clauses exclude patterns not realizable in a safe extension of a.
Only the values indexed by each clause need be in the witness's scope. -/
@[expose] public def Protected (F : Set (Pattern I d)) (a : Pattern I d) (e : Fin n → I)
    (φ : CNF (Fin n)) : Prop :=
  ∀ c ∈ φ, ∀ b : Pattern I d, b ∉ F → ExtendsP a b →
    ¬ ∀ l ∈ c, e l.1 ∈ b.vars ∧ b.bits (e l.1) ≠ l.2

/-- Duplicator realizes every retained partial assignment by a safe extension. -/
public theorem safe_strategy (st : Stable H F) (ha : a ∉ F) (e : Fin n → I)
    (room : #a.vars + k ≤ d) {φ : CNF (Fin n)} (ok : Protected F a e φ) :
    ∃ S : φ.DuplicatorStrategy k, ∀ σ U, S.Mem σ U →
      ∃ b : Pattern I d, b ∉ F ∧ ExtendsP a b ∧
        ∀ i ∈ U, e i ∈ b.vars ∧ σ i = b.bits (e i) := by
  classical
  let M (σ : Fin n → Bool) (U : Finset (Fin n)) :=
    #U ≤ k ∧ ∃ b : Pattern I d, b ∉ F ∧ ExtendsP a b ∧
      ∀ i ∈ U, e i ∈ b.vars ∧ σ i = b.bits (e i)
  refine ⟨{ Mem := M
            nonempty := ⟨fun _ => false, ∅, by simp only [card_empty, Nat.zero_le],
              a, ha, ⟨Subset.rfl, fun _ _ => rfl⟩, by simp⟩
            card_le := fun h => h.1
            restrict := ?_
            extend := ?_
            not_falsifies := ?_ }, fun _ _ h => h.2⟩
  · rintro σ U V ⟨small, b, hb, h, agree⟩ sub
    exact ⟨(card_le_card sub).trans small, b, hb, h, fun i hi => agree i (sub hi)⟩
  · rintro σ U ⟨_, b, hb, h, agree⟩ lt i
    let V := a.vars ∪ U.image e
    have old : V ⊆ b.vars := union_subset h.1 (image_subset_iff.mpr fun _ hj => (agree _ hj).1)
    have hV : #V < d := by
      have h₁ := card_union_le a.vars (U.image e)
      have h₂ : #(U.image e) ≤ #U := card_image_le
      unfold V
      omega
    let c : Pattern I d := ⟨V, hV.le, b.bits⟩
    have hc : c ∉ F := restrict_safe hb _ hV.le old st
    have small : #(insert (e i) V) ≤ d := (card_insert_le _ _).trans hV
    obtain ⟨x, allow⟩ := realizePattern st hc (insert (e i) V) (by omega)
    let b' : Pattern I d := ⟨insert (e i) V, small, x⟩
    have ec : ExtendsP a c := ⟨subset_union_left, h.2⟩
    refine ⟨x ∘ e, ?_, (card_insert_le _ _).trans lt, b',
      fun bad => allow.2.2 _ bad Subset.rfl (fun _ _ => rfl),
      ec.trans ⟨subset_insert _ _, allow.1⟩, ?_⟩
    · intro j hj
      exact (allow.1 (e j) (mem_union_right _ (mem_image_of_mem e hj))).trans (agree j hj).2.symm
    · intro j hj
      refine ⟨?_, rfl⟩
      rcases mem_insert.mp hj with rfl|hm
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem e hm))
  · rintro σ U ⟨_, b, hb, h, agree⟩ c hc bad
    exact ok c hc b hb h fun l hl => by
      obtain ⟨hj, ne⟩ := bad _ hl
      exact ⟨(agree _ hj).1, fun eq => ne ((agree _ hj).2.trans eq)⟩

/-- A triangle search must report one fixed violated premise at each leaf.
Outside the current path or the falsifying assignment it is unconstrained. -/
@[expose] public def Search (H : I → Finset J) (Γ : Set (Term I b)) (P C : Term I b)
    (x : Address I b → Bool) (y : Data I b → Bool) (T : Term I b) :=
  Holds P (Sum.elim x y) → Holds C (Sum.elim x y) → Available H Γ T ∧ Holds T (Sum.elim x y)

private def Ready (F : Set (Pattern I d)) (a : Pattern I d) (e : Fin n ≃ I)
    (t : ℕ) (c : Clause (Fin n)) :=
  c.width ≤ t ∧ Protected F a e [c]

open scoped Classical in
private theorem glue {w v : I → Block b} (av : a.vars = scope (P ∪ C))
    (hit : Holds (P ∪ C) (place ρ w)) (hv : Holds T (place ρ (patch a w v)))
    {U : Finset I} {x : I → Bool} (allow : Allowed H F a (a.vars ∪ scope T) x)
    (eq : a.bits = bit w)
    (fixed : ∀ i ∈ U, x i = bit v i)
    (free : ∀ i ∈ scope T, i ∉ a.vars → i ∉ U →
      ∃ u, Holds T (place ρ (patch a w u)) ∧ bit u i ≠ bit v i) :
    Live F ρ (P ∪ T) := by
  have pick (i : I) : ∃ u, Holds T (place ρ (patch a w u)) ∧
      (i ∈ scope T → i ∉ a.vars → bit u i = x i) := by
    by_cases h : i ∈ scope T ∧ i ∉ a.vars ∧ x i ≠ bit v i
    · obtain ⟨u, hu, ne⟩ := free i h.1 h.2.1 (fun hi => h.2.2 (fixed _ hi))
      exact ⟨u, hu, fun _ _ => by
        have := h.2.2
        cases e : bit v i <;> simp [e] at this ne <;> simp [ne, this]⟩
    · exact ⟨v, hv, fun hi hn => (not_ne_iff.mp fun hh => h ⟨hi, hn, hh⟩).symm⟩
  choose u hu val using pick
  let z := patch a w (fun i => u i i)
  have hz : Holds (P ∪ C) (place ρ z) := transfer hit fun i hi => by simp [z, patch, av, hi]
  have ht : Holds T (place ρ z) := by
    intro l hl
    exact (local_bit ρ z (patch a w (u (owner l.1))) l.1 rfl).trans (hu _ l hl)
  refine ⟨z, fun l hl => (mem_union.mp hl).elim (fun h => hz l (mem_union_left _ h)) (ht l),
    fun c hc sub match' => ?_⟩
  have sub' : c.vars ⊆ a.vars ∪ scope T := sub.trans (by
    rw [av]
    simp only [scope, image_union]
    exact union_subset_union subset_union_left Subset.rfl)
  apply allow.2.2 c hc sub'
  intro i hi
  rw [← match' i hi]
  by_cases h : i ∈ a.vars
  · rw [allow.1 i h, eq]
    simp [bit, z, patch, h]
  · have hin := (mem_union.mp (sub' hi)).resolve_left h
    simpa [bit, z, patch, h] using (val i hin h).symm
open scoped Classical in
private theorem project_clause (e : Fin n ≃ I) (st : Stable H F) (hd : 4 * t ≤ d)
    (prior : ∀ T, Available H Γ T → Short ρ t T ∧ ¬ Live F ρ (P ∪ T))
    (sz : #a.vars ≤ 2 * t) (av : a.vars = scope (P ∪ C))
    {w : I → Block b} (eq : a.bits = bit w) (hit : Holds (P ∪ C) (place ρ w)) (T : Term I b) :
    ∃ c : Clause (Fin n), ∀ v, Available H Γ T → Holds T (place ρ (patch a w v)) →
      Ready F a e t c ∧ c.eval (bit v ∘ e) = false := by
  by_cases h : ∃ v, Available H Γ T ∧ Holds T (place ρ (patch a w v))
  case neg => exact ⟨[], fun v ht hv => (h ⟨v, ht, hv⟩).elim⟩
  obtain ⟨v, ht, hv⟩ := h
  obtain ⟨short, bad⟩ := prior T ht
  have sm := short _ hv
  let U := (scope T).filter fun i => i ∉ a.vars ∧
    ∀ u, Holds T (place ρ (patch a w u)) → bit u i = bit v i
  let l (i : I) : Literal (Fin n) := (e.symm i, !(bit v i))
  let c := (U.image l).toList
  have mem (i : I) (hi : i ∈ U) : l i ∈ c := mem_toList.mpr (mem_image_of_mem l hi)
  have size : #U ≤ t := (card_filter_le _ _).trans sm
  refine ⟨c, fun u _ hu => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · simpa only [Clause.width, c, toList_toFinset] using
      (card_image_le.trans size : #(U.image l) ≤ t)
  · intro c' hc' b' hb' ext fals
    obtain rfl := List.mem_singleton.mp hc'
    have hU (i) (hi : i ∈ U) : i ∈ b'.vars ∧ b'.bits i = bit v i := by
      simpa [l] using fals _ (mem i hi)
    have hsize : #(a.vars ∪ U) ≤ d := (card_union_le _ _).trans (by omega)
    have sub : a.vars ∪ U ⊆ b'.vars := union_subset ext.1 (fun i hi => (hU i hi).1)
    have hsafe := restrict_safe hb' _ hsize sub st
    obtain ⟨x, allow⟩ := realizePattern st hsafe (a.vars ∪ scope T)
      ((card_union_le _ _).trans (by omega))
    apply bad
    apply glue (U := U) av hit hv (x := x) ⟨fun i hi =>
      (allow.1 i (mem_union_left _ hi)).trans (ext.2 i hi), allow.2⟩ eq
    · exact fun i hi => (allow.1 _ (mem_union_right _ hi)).trans (hU i hi).2
    · intro i hi hni hnu
      by_contra! h
      exact hnu (mem_filter.mpr ⟨hi, hni, h⟩)
  · simp only [Clause.eval, List.any_eq_false]
    intro l' hl'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_toList.mp hl')
    simp [Literal.eval, l, (mem_filter.mp hi).2.2 u hu]

open scoped Classical in
omit [Fintype I] in
/-- Patching witness blocks is local to the two parties. The induced
communication restriction leaves the index gadget intact elsewhere. -/
public theorem patch_players (e : Fin n ≃ I) (a : Pattern I d) (ρ : I → Mode)
    (w : I → Block b) :
    ∃ (A : (Fin n → Fin (2 ^ b)) → Address I b → Bool)
      (B : (Fin n → Fin (2 ^ b) → Bool) → Data I b → Bool), ∀ x y,
      Sum.elim (A x) (B y) =
        place ρ (patch a w (fun i => (x (e.symm i), y (e.symm i)))) := by
  let A (x : Fin n → Fin (2 ^ b)) := left ρ fun i =>
    if i ∈ a.vars then (w i).1 else x (e.symm i)
  let B (y : Fin n → Fin (2 ^ b) → Bool) := right ρ fun i =>
    if i ∈ a.vars then (w i).2 else y (e.symm i)
  refine ⟨A, B, fun x y => ?_⟩
  let v (i : I) : Block b := (x (e.symm i), y (e.symm i))
  have ha' (i : I) : (patch a w v i).1 = if i ∈ a.vars then (w i).1 else x (e.symm i) := by
    simp [patch, v, apply_ite Prod.fst]
  have hb' (i : I) : (patch a w v i).2 = if i ∈ a.vars then (w i).2 else y (e.symm i) := by
    simp [patch, v, apply_ite Prod.snd]
  change Sum.elim (A x) (B y) = place ρ (patch a w v)
  simp only [A, B, place, ha', hb']

open scoped Classical in
private theorem triangle_step (e : Fin n ≃ I) (st : Stable H F) (hd : 4 * t ≤ d)
    (hr : 3 ≤ t) (hn : t ≤ n) (hb : b = 1000 * Nat.clog 2 n)
    (prior : ∀ T, Available H Γ T → Short ρ t T ∧ ¬ Live F ρ (P ∪ T))
    (D : TriangleDag (Search H Γ P C) s)
    (ha : a ∉ F) (sz : #a.vars ≤ 2 * t) (av : a.vars = scope (P ∪ C))
    {w : I → Block b} (eq : a.bits = bit w) (hit : Holds (P ∪ C) (place ρ w)) :
    2 ^ (Nat.clog 2 n * t) < s := by
  choose c valid using project_clause e st hd prior sz av eq hit
  let φ := ((univ.image c).filter (Ready F a e t)).toList
  have ready (l) (hl : l ∈ φ) := (mem_filter.mp (mem_toList.mp hl)).2
  have good : Protected F a e φ :=
    fun l hl => (ready l hl).2 _ List.mem_cons_self
  obtain ⟨S, _⟩ := safe_strategy st ha e (k := t + t - 1 + 1) (by omega) good
  suffices Nonempty (TriangleDag (CnfSearch φ (2 ^ b)) s) by
    rw [hb] at this
    exact two_pow_lt_triangleDag_of_duplicatorStrategy S (by omega) (by omega) hn
      (by omega) (fun l hl => (ready l hl).1) this.some
  obtain ⟨A, B, patch_eq⟩ := patch_players e a ρ w
  refine ⟨D.comap A B c fun x y T rel => ?_⟩
  let v (i : I) : Block b := (x (e.symm i), y (e.symm i))
  have same : Sum.elim (A x) (B y) = place ρ (patch a w v) := patch_eq x y
  have hv : Holds (P ∪ C) (place ρ (patch a w v)) :=
    transfer hit fun i hi => by simp [patch, av, hi]
  unfold Search at rel
  rw [same] at rel
  obtain ⟨ht, ht'⟩ := rel (fun l hl => hv l (mem_union_left _ hl))
    (fun l hl => hv l (mem_union_right _ hl))
  obtain ⟨ok, fals⟩ := valid T v ht ht'
  have ev : bit v ∘ e = ind x y := by ext i; simp [v, bit, ind]
  exact ⟨mem_toList.mpr (mem_filter.mpr ⟨mem_image_of_mem c (mem_univ _), ok⟩), ev ▸ fals⟩

/-! ## Mixing the certificates -/

/-- A private derivation may use PCR over its own field or an arbitrary binary
triangle DAG. The cost counts expanded monomial occurrences or DAG vertices. -/
public inductive Ticket (H : I → Finset J) (Γ : Set (Term I b)) (P C : Term I b) : ℕ → Prop
  | pcr {K : Type} [Field K] {G ls : List (MvPolynomial (Literal (Bit I b)) K)}
      (input : ∀ f ∈ G, Premise H Γ P C f) (proof : PC.IsProof G ls) (one : 1 ∈ ls) :
      Ticket H Γ P C (PC.size ls)
  | dag {s : ℕ} (D : TriangleDag (Search H Γ P C) s) : Ticket H Γ P C s

open scoped Classical in
/-- Clause-only exchange on the switched lift. The two certificate languages
share only published clauses. Each query costs one and each publication costs
two plus its private derivation. A branch ends after publishing the empty clause. -/
public inductive Mixed (H : I → Finset J) :
    Term I b → Set (Term I b) → ℕ → Prop
  | stop {P : Term I b} {Γ : Set (Term I b)} (h : ∅ ∈ Γ) : Mixed H P Γ 0
  | query {P : Term I b} {Γ : Set (Term I b)} {s t : ℕ} (i : Bit I b)
      (left : Mixed H (insert (i, false) P) Γ s)
      (right : Mixed H (insert (i, true) P) Γ t) : Mixed H P Γ (s + t + 1)
  | publish {P C : Term I b} {Γ : Set (Term I b)} {k s : ℕ}
      (proof : Ticket H Γ P C k) (tail : Mixed H P (insert C Γ) s) :
      Mixed H P Γ (k + 2 + s)

/-- The two types of publication with at most `cap` interpolation factors
per algebraic step. Private checks are required but even their cost is
omitted in the lower bound. -/
public inductive RangeTicket (cap : ℕ) (H : I → Finset J) (Γ : Set (Term I b))
    (P C : Term I b) : ℕ → Prop
  | pcr {K : Type} [Field K] {G ls : List (MvPolynomial (Literal (Bit I b)) K)}
      (input : ∀ f ∈ G, Premise H Γ P C f)
      (proof : PC.RangeProof G (pinAxioms P C K) cap ls) (one : 1 ∈ ls) :
      RangeTicket cap H Γ P C (PC.size ls)
  | dag {s : ℕ} (D : TriangleDag (Search H Γ P C) s) : RangeTicket cap H Γ P C s

/-- Ordinary certificates, including semantic cutting planes, retain their cost. -/
public theorem Ticket.toRange (pr : Ticket H Γ P C s) (cap : ℕ) :
    RangeTicket cap H Γ P C s := by
  cases pr with
  | pcr input proof one => exact .pcr input (.start proof) one
  | dag D => exact .dag D

open scoped Classical in
/-- Mixed clause exchange permitting repeated checked interpolation within
each algebraic certificate. No bound on the number of steps or switches. -/
public inductive RangeMixed (cap : ℕ) (H : I → Finset J) :
    Term I b → Set (Term I b) → ℕ → Prop
  | stop {P : Term I b} {Γ : Set (Term I b)} (h : ∅ ∈ Γ) : RangeMixed cap H P Γ 0
  | query {P : Term I b} {Γ : Set (Term I b)} {s t : ℕ} (i : Bit I b)
      (left : RangeMixed cap H (insert (i, false) P) Γ s)
      (right : RangeMixed cap H (insert (i, true) P) Γ t) : RangeMixed cap H P Γ (s + t + 1)
  | publish {P C : Term I b} {Γ : Set (Term I b)} {k s : ℕ}
      (proof : RangeTicket cap H Γ P C k) (tail : RangeMixed cap H P (insert C Γ) s) :
      RangeMixed cap H P Γ (k + 2 + s)

/-- Cost-preserving inclusion of the original mixed proof trees. -/
public theorem Mixed.toRange (pr : Mixed H P Γ s) (cap : ℕ) : RangeMixed cap H P Γ s := by
  induction pr with
  | stop h => exact .stop h
  | query i _ _ l r => exact .query i l r
  | publish cert _ ih => exact .publish (cert.toRange cap) ih

open scoped Classical in
/-- Bank validity invariant along a switched path. -/
@[expose] public def Valid (F : Set (Pattern I d)) (ρ : I → Mode) (t : ℕ)
    (P : Term I b) (Γ : Set (Term I b)) :=
  ∀ T ∈ Γ, Short ρ t T ∧ ¬ Live F ρ (P ∪ T)

open scoped Classical in
/-- Lifting step bound for a range-ticket certificate. -/
private theorem step_bound (st : Stable H F) (hc : Cubic H) (hd : 4 * t ≤ d)
    (hr : 3 ≤ t) (hn : t ≤ Fintype.card I) (hb : b = 1000 * Nat.clog 2 (Fintype.card I))
    (room : (cap + 1) * t ≤ d) (ticket : RangeTicket cap H Γ P C s) (cost : s < 2 ^ t) :
    ∃ M : Finset (Term I b), #M ≤ s ∧ ∀ ρ : I → Mode, (∀ T ∈ M, Short ρ t T) →
      ∀ a : Pattern I d, a ∉ F → #a.vars ≤ 2 * t → a.vars = scope (P ∪ C) →
      ∀ w : I → Block b, a.bits = bit w → Holds (P ∪ C) (place ρ w) →
      Short ρ t P → Valid F ρ t P Γ → False := by
  cases ticket with
  | @pcr K _ G ls input pr one =>
    exact ⟨footprint ls, footprint_bound ls, fun ρ short a ha sz av w eq hit hp valid =>
      pcr_step st hr hd room (fun _ => row_safe st hc hr (by omega) hp valid)
        input pr one short
        ha sz av eq hit⟩
  | dag D =>
    refine ⟨∅, by simp, fun ρ _ a ha sz av w eq hit hp valid => ?_⟩
    have large := triangle_step (Fintype.equivFin I).symm st hd hr hn hb
      (fun _ => row_safe st hc hr (by omega) hp valid) D ha sz av eq hit
    have pos : 1 ≤ Nat.clog 2 (Fintype.card I) := Nat.clog_pos (by decide) (by omega)
    exact large.not_ge (cost.le.trans (Nat.pow_le_pow_right (by decide) (by
      simpa using Nat.mul_le_mul_right t pos)))

omit [Fintype I] in
open scoped Classical in
/-- Extending a path preserves bank validity. -/
public theorem Valid.extend (valid : Valid F ρ t P Γ) (l : Literal (Bit I b)) :
    Valid F ρ t (insert l P) Γ := fun T ht =>
  ⟨(valid T ht).1, fun h => (valid T ht).2
    (h.mono (union_subset_union (subset_insert _ _) Subset.rfl))⟩

private theorem tree (st : Stable H F) (hc : Cubic H) (hd : 4 * t ≤ d)
    (hr : 3 ≤ t) (hn : t ≤ Fintype.card I) (hb : b = 1000 * Nat.clog 2 (Fintype.card I))
    (room : (cap + 1) * t ≤ d) (pr : RangeMixed cap H P Γ s) (cost : s < 2 ^ t) :
    ∃ M : Finset (Term I b), #M ≤ s ∧ ∀ ρ : I → Mode, (∀ T ∈ M, Short ρ t T) →
      Valid F ρ t P Γ → ¬ Live F ρ P := by
  classical
  induction pr with
  | stop h =>
    exact ⟨∅, by simp, fun _ _ val live => (val ∅ h).2 (by simpa using live)⟩
  | @query P Γ s u i _ _ il ir =>
    obtain ⟨L, hl, left⟩ := il (by omega)
    obtain ⟨R, hr', right⟩ := ir (by omega)
    refine ⟨insert P (L ∪ R), (card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add hl hr')) _),
      fun ρ sm v live => ?_⟩
    obtain ⟨z, hit⟩ := branch st (by omega) (by omega) (sm _ (mem_insert_self _ _)) live i
    cases z
    · exact left ρ (fun T h => sm _ (mem_insert_of_mem (mem_union_left _ h))) (v.extend _) hit
    · exact right ρ (fun T h => sm _ (mem_insert_of_mem (mem_union_right _ h))) (v.extend _) hit
  | @publish P C Γ k s ticket _ ih =>
    obtain ⟨L, hl, first⟩ := step_bound st hc hd hr hn hb room ticket (by omega)
    obtain ⟨R, hr', next⟩ := ih (by omega)
    refine ⟨insert P (insert C (L ∪ R)), ?_, fun ρ sm valid => ?_⟩
    · have h₁ := card_insert_le P (insert C (L ∪ R))
      have h₂ := card_insert_le C (L ∪ R)
      have h₃ := card_union_le L R
      omega
    · have small (T) (h : T ∈ L ∪ R) := sm T (mem_insert_of_mem (mem_insert_of_mem h))
      have hp := sm P (mem_insert_self _ _)
      have hC := sm C (mem_insert_of_mem (mem_insert_self _ _))
      refine next ρ (fun _ h => small _ (mem_union_right _ h))
        (Set.forall_mem_insert.mpr ⟨⟨hC, fun h => ?_⟩, valid⟩)
      have sp : #(scope P) ≤ t := (h.mono subset_union_left).elim (fun w hw => hp w hw.1)
      have sc : #(scope C) ≤ t := (h.mono subset_union_right).elim (fun w hw => hC w hw.1)
      have sz : #(scope (P ∪ C)) ≤ 2 * t := by
        rw [scope, image_union]
        exact (card_union_le (scope P) (scope C)).trans (by omega)
      obtain ⟨a, w, ha, av, eq, hit⟩ := pin h (sz.trans (by omega))
      exact first ρ (fun _ h => small _ (mem_union_left _ h)) a ha (av.symm ▸ sz)
        av w eq hit hp valid

/-! ## Inclusion of semantic cutting planes and non-vacuity -/

/-- A local CNF under the path and the falsifying assignment. A false clause
must either be impossible under the pins or witness one fixed available term.
This allows path-restricted clauses as well as the pinning units themselves. -/
@[expose] public def LocalCNF (H : I → Finset J) (Γ : Set (Term I b)) (P C : Term I b)
    (φ : CNF (Bit I b)) :=
  ∀ c ∈ φ, ∃ T, ∀ z, c.eval z = false → Holds P z → Holds C z →
    Available H Γ T ∧ Holds T z

open scoped Classical in
/-- Semantic cutting planes with arbitrary integer coefficients, binary fan-in
and temporary units is admitted at the same line count. -/
public theorem Ticket.of_semantic {φ : CNF (Bit I b)} (ok : LocalCNF H Γ P C φ)
    {D : Fin s → Set (Bit I b → Bool)} {L : Fin s → Ineq (Bit I b)}
    (ref : IsSemanticRefutation ((fun J : Ineq (Bit I b) => {σ | J.Holds σ}) '' φ.toIneqs) D)
    (lines : ∀ j, D j = {σ | (L j).Holds σ}) : Ticket H Γ P C s := by
  obtain ⟨A⟩ := exists_triangleDag_search_of_isSemanticRefutation_ineq ref lines
  refine Ticket.dag ⟨A.aliceWeight, A.bobWeight, A.root, A.rootUniv, fun j => ?_⟩
  rcases A.step j with ⟨c, leaf⟩ | step
  · by_cases h : c ∈ φ
    · obtain ⟨T, ht⟩ := ok c h
      exact .inl ⟨T, fun x y g => ht _ (leaf x y g).2⟩
    · exact .inl ⟨∅, fun x y g => (h (leaf x y g).1).elim⟩
  · exact .inr step

/-- Every ticket hits an available source term. -/
private theorem ticket_hit (pr : RangeTicket cap H Γ P C s) {z : Bit I b → Bool}
    (hp : Holds P z) (hc : Holds C z) : ∃ T, Available H Γ T ∧ Holds T z := by
  classical
  cases pr with
  | @pcr K _ G ls input proof one =>
    have bad : ∃ f ∈ G, eval (Literal.toPolyAssignment K z) f ≠ 0 := by
      by_contra! h
      simpa using proof.eval_eq_zero h (pin_zero hp hc) 1 one
    obtain ⟨f, hf, ne⟩ := bad
    rcases input f hf with hz | ⟨T, ht, u, hu⟩
    · exact (ne (hz z hp hc)).elim
    · exact ⟨T, ht, by
        by_contra hn
        exact ne ((hu z hp hc).trans (ite_eq_right hn))⟩
  | dag D =>
    let x := z ∘ Sum.inl
    let y := z ∘ Sum.inr
    have eq : Sum.elim x y = z := by ext i; cases i <;> rfl
    obtain ⟨T, h⟩ := D.answer x y
    unfold Search at h
    rw [eq] at h
    exact ⟨T, h hp hc⟩

private theorem sound (pr : RangeMixed cap H P Γ s) {z : Bit I b → Bool}
    (cover : Cover H (read z)) (hp : Holds P z) (good : ∀ T ∈ Γ, ¬ Holds T z) : False := by
  classical
  induction pr with
  | stop h => exact good ∅ h (by simp [Holds])
  | @query P Γ s t i _ _ il ir =>
    have step : Holds (insert (i, z i) P) z := by
      intro l hl
      rcases mem_insert.mp hl with rfl | hm
      · rfl
      · exact hp l hm
    cases h : z i
    · exact il (h ▸ step) good
    · exact ir (h ▸ step) good
  | publish ticket _ ih =>
    refine ih hp (Set.forall_mem_insert.mpr ⟨fun hit => ?_, good⟩)
    obtain ⟨T, old | ⟨_, j, hj, bad⟩, ht⟩ := ticket_hit ticket hp hit
    · exact good T old ht
    · exact bad z ht (cover j hj)

private theorem row_term (hc : Cubic H) (z : Bit I b → Bool) (bad : ¬ Cover H (read z)) :
    ∃ T, Available H ∅ T ∧ Holds T z := by
  classical
  unfold Cover at bad
  push Not at bad
  obtain ⟨j, hj, ne⟩ := bad
  let U := incidentAt H j
  let S := univ.filter (fun i : Bit I b => owner i ∈ U)
  let T := S.image (fun i => (i, z i))
  refine ⟨T, .inr ⟨?_, j, hj, ?_⟩, ?_⟩
  · apply le_trans _ (hc.2.2 j hj).le
    apply card_le_card
    intro i hi
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hi
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hl
    exact (mem_filter.mp hk).2
  · intro y hy
    have same (i : Bit I b) (hi : owner i ∈ U) : y i = z i :=
      hy _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hi⟩))
    have ev (i : I) (hi : i ∈ U) : read y i = read z i := by
      unfold read
      rw [same (.inl (i, none)) hi]
      simp only [same (.inl (i, some (_, _))) hi, same (.inr (i, _, _)) hi]
    have eq : tally U (read y) = tally U (read z) :=
      congrArg Finset.card (filter_congr fun i hi => by rw [ev i hi])
    exact fun h => ne (eq.symm.trans h)
  · intro l hl
    obtain ⟨i, _, rfl⟩ := mem_image.mp hl
    rfl
open scoped Classical in
private theorem complete (hc : Cubic H) (hn : ¬ ∃ x, Cover H x) (P : Term I b)
    (S : Finset (Bit I b)) (fixed : ∀ i ∉ S, ∃ v, (i, v) ∈ P) :
    ∃ s, Mixed H P ∅ s := by
  induction S using Finset.induction_on generalizing P with
  | empty =>
    have ex : ∀ i, ∃ v, (i, v) ∈ P := fun i => fixed i (notMem_empty _)
    choose z hz using ex
    obtain ⟨T, ht, hit⟩ := row_term hc z (fun h => hn ⟨_, h⟩)
    refine ⟨_, .publish (C := ∅) (.pcr (K := ℚ) (G := [1]) (ls := [1]) ?_
      (.mem .nil List.mem_cons_self) List.mem_cons_self) (.stop (Set.mem_insert_self _ _))⟩
    intro f hf
    obtain rfl := List.mem_singleton.mp hf
    refine .inr ⟨T, ht, 1, fun y path _ => ?_⟩
    have eq : y = z := funext fun i => path _ (hz i)
    simp [eq, hit]
  | @insert i S _ ih =>
    have step (v : Bool) : ∃ s, Mixed H (insert (i, v) P) ∅ s := by
      apply ih
      intro j hj
      by_cases eq : j = i
      · exact ⟨v, by simp [eq]⟩
      obtain ⟨z, hz⟩ := fixed j (by simp [hj, eq])
      exact ⟨z, mem_insert_of_mem hz⟩
    obtain ⟨_, h0⟩ := step false
    obtain ⟨_, h1⟩ := step true
    exact ⟨_, .query i h0 h1⟩

/-- For every address length the switched lift admits a mixed refutation
exactly when the underlying cubic system has no cover. -/
public theorem mixed_iff_no_cover (hc : Cubic H) (b : ℕ) :
    (∃ s, Mixed (b := b) H ∅ ∅ s) ↔ ¬ ∃ x, Cover H x := by
  constructor
  · rintro ⟨_, pr⟩ ⟨x, hx⟩
    let ρ : I → Mode := fun _ => (false, false)
    apply sound (pr.toRange 0) (z := place ρ (plain b x)) _ (by simp [Holds]) (by simp)
    rw [lookup]
    exact hx
  · exact fun hn => complete hc hn ∅ univ (by simp)

private theorem path_size (h : Survives H d) (hc : Cubic H) (hd : 4 * t ≤ d)
    (hr : 3 ≤ t) (m : Mode) (sp : #(scope P) ≤ 1)
    (forced : ∀ ρ w, Holds P (place (fixMode P m ρ) w))
    (hb : b = 1000 * Nat.clog 2 (Fintype.card I))
    (room : (cap + 1) * t ≤ d) (pr : RangeMixed cap H P ∅ s) : 4 ^ t ≤ s * 3 ^ t := by
  obtain ⟨F, st, he⟩ := saturated h
  have hn : t ≤ Fintype.card I := by
    by_contra! lt
    obtain ⟨x, hx⟩ := realizePattern st he univ (by rw [card_univ]; omega)
    apply sound pr _ (forced (fun _ => m) (plain b x)) (by simp)
    rw [lookup]
    exact fun j hj => hx.2.1 j hj (subset_univ _)
  by_contra! small
  have cost : s < 2 ^ t := Cslib.ForMathlib.Nat.lt_pow_of_mul_pow_lt small (by decide)
  obtain ⟨M, hM, fail⟩ := tree st hc hd hr hn hb room pr cost
  obtain ⟨ρ, sm⟩ := switches P m sp M ((Nat.mul_le_mul_right _ hM).trans_lt small)
  obtain ⟨x, hx⟩ := realizePattern st he (scope P) (by omega)
  exact fail _ sm (by simp [Valid]) ⟨plain b x, forced _ _, hx.2.2⟩

/-- The simultaneous lower bound with checked interpolation. With at most
three factors per step the original width budget already suffices. -/
public theorem range_mixed_size (h : Survives H d) (hc : Cubic H) (hd : 4 * t ≤ d)
    (hr : 3 ≤ t) (room : (cap + 1) * t ≤ d)
    (pr : RangeMixed (b := 1000 * Nat.clog 2 (Fintype.card I)) cap H ∅ ∅ s) :
    4 ^ t ≤ s * 3 ^ t := by
  apply path_size h hc hd hr (false, false) _ _ rfl room pr
  · simp [scope]
  · simp [Holds]

/-- Survival at width `4t` implies cost at least `(4/3)^t` in the mixed model,
where the number of blocks is the number of original columns. -/
public theorem mixed_size (h : Survives H d) (hc : Cubic H) (hd : 4 * t ≤ d)
    (hr : 3 ≤ t)
    (pr : Mixed (b := 1000 * Nat.clog 2 (Fintype.card I)) H ∅ ∅ s) : 4 ^ t ≤ s * 3 ^ t := by
  exact range_mixed_size h hc hd hr (by omega) (pr.toRange 0)

/-- Fixing one selector preserves the lower bound. A term with more than
`t` blocks still has at least `t` independently restricted blocks. -/
public theorem selector_size (h : Survives H d) (hc : Cubic H) (hd : 4 * t ≤ d)
    (hr : 3 ≤ t) (i : I) (a : Bool)
    (pr : Mixed (b := 1000 * Nat.clog 2 (Fintype.card I)) H {(.inl (i, none), a)} ∅ s) :
    4 ^ t ≤ s * 3 ^ t := by
  apply path_size h hc hd hr (a, false) _ _ rfl (by omega) (pr.toRange 0)
  · simp [scope]
  · intro ρ w l hl
    obtain rfl := mem_singleton.mp hl
    simp [place, left, fixMode, scope, owner]

/-- The arithmetic common to the clause and inequality lifts. At scale
`3r` the width accommodates both pinning and the interpolation budget. -/
public theorem coupled_flow_lift_family (cap r : ℕ) (hr : 0 < r) :
    ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J),
      r ≤ Fintype.card I ∧
      Fintype.card I ≤ (r * (cap + 1)) * (10 ^ 10 * (Nat.log 2 (Fintype.card I) + 2)) ∧
      Cubic H ∧ (¬ ∃ x, Cover H x) ∧ roundCG (roundCG (relaxation H)) = ∅ ∧
      (∃ s, Mixed (b := 1000 * Nat.clog 2 (Fintype.card I)) H ∅ ∅ s) ∧
      ∃ d, Survives H d ∧ 2 * (3 * r) + 2 * ((cap+1)*(3*r)) ≤ d := by
  let u := r * (cap + 1)
  have leu : r ≤ u := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨I, J, fi, H, card, cub, nc, cg, surv, _⟩ :=
    coupled_flow_barrier (4 * (3 * u)) (by omega)
  refine ⟨I, J, fi, H, by omega, ?_, cub, nc, cg, (mixed_iff_no_cover cub _).mpr nc,
    _, surv.survives, ?_⟩
  · have logle := Nat.log_mono_right (b := 2)
      (show 2 * (48 * (4 * (3 * u)) + 1) ≤ Fintype.card I by omega)
    have step := Nat.mul_le_mul_left (6000000 * (4 * (3 * u))) (Nat.add_le_add_right logle 2)
    change Fintype.card I ≤ u * (10 ^ 10 * (Nat.log 2 (Fintype.card I) + 2))
    simp only [Nat.mul_assoc, Nat.mul_add] at step card ⊢
    rw [Nat.mul_left_comm u (10 ^ 10)]
    omega
  · rw [Nat.mul_left_comm (cap + 1), Nat.mul_comm (cap + 1) r]
    change 2 * (3 * r) + 2 * (3 * u) ≤ _
    omega

/-- For every fixed interpolation budget the switched lifts require
exponential cost in the base column count divided by its logarithm.
The same lifts admit ordinary mixed proofs. -/
public theorem coupled_flow_range (cap r : ℕ) (hr : 0 < r) :
    ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J),
      r ≤ Fintype.card I ∧
      Fintype.card I ≤ (r * (cap + 1)) * (10 ^ 10 * (Nat.log 2 (Fintype.card I) + 2)) ∧
      Cubic H ∧ (¬ ∃ x, Cover H x) ∧ roundCG (roundCG (relaxation H)) = ∅ ∧
      (∃ s, Mixed (b := 1000 * Nat.clog 2 (Fintype.card I)) H ∅ ∅ s) ∧
      ∀ s, RangeMixed (b := 1000 * Nat.clog 2 (Fintype.card I)) cap H ∅ ∅ s → 2 ^ r ≤ s := by
  obtain ⟨I, J, fi, H, hn, size, cub, nc, cg, ex, d, surv, room⟩ :=
    coupled_flow_lift_family cap r hr
  refine ⟨I, J, fi, H, hn, size, cub, nc, cg, ex, fun s pr => ?_⟩
  have big : 3*r ≤ (cap+1)*(3*r) := Nat.le_mul_of_pos_left _ (by omega)
  have lower := range_mixed_size (t := 3*r) surv cub (by omega) (by omega) (by omega) pr
  have le : 2 ^ r * 3 ^ (3 * r) ≤ 4 ^ (3 * r) := by
    rw [pow_mul, ← mul_pow, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  exact Nat.le_of_mul_le_mul_right (le.trans lower) (by positivity)

/-- Original mixed proof-size lower bound. For every positive `r` we obtain
an unsatisfiable base instance with `N ≥ r` columns and
`N ≤ 10^10 r (log₂ N + 2)`. Its switched lift admits mixed refutations but all
cost at least `2^r`. The bound measures the original columns, not lifted bits.
The rank-two CG upper bound concerns only the base instance. -/
public theorem coupled_flow_mixed (r : ℕ) (hr : 0 < r) :
    ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J),
      r ≤ Fintype.card I ∧
      Fintype.card I ≤ r * (10 ^ 10 * (Nat.log 2 (Fintype.card I) + 2)) ∧
      Cubic H ∧ (¬ ∃ x, Cover H x) ∧ roundCG (roundCG (relaxation H)) = ∅ ∧
      (∃ s, Mixed (b := 1000 * Nat.clog 2 (Fintype.card I)) H ∅ ∅ s) ∧
      ∀ s, Mixed (b := 1000 * Nat.clog 2 (Fintype.card I)) H ∅ ∅ s → 2 ^ r ≤ s := by
  obtain ⟨I, J, fi, H, hn, size, cub, nc, cg, ex, lower⟩ := coupled_flow_range 0 r hr
  exact ⟨I, J, fi, H, hn, by simpa using size, cub, nc, cg, ex,
    fun s pr => lower s (pr.toRange 0)⟩

end
end Cslib.Logic.PL.CoupledFlow.SwitchedIndex
