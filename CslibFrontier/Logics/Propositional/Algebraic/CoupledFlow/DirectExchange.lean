/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.DagLifting.Conditional
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.DirectSections
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.CutCertificate
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Composition
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.SubPow
import CslibFrontier.Computability.Communication.Lifting.DagLifting.CuttingPlanes
public import CslibFrontier.Logics.Propositional.CuttingPlanes.Partition
import CslibFrontier.Logics.Propositional.LineProof.SemanticDerivation

/-!
# Repeated direct and conditional exchange on switched index lifts

Each branch keeps a bank of typed polynomial equations and an ordered
list of shared communication triangles. A polynomial may read a consequence
of a cut, while a triangle leaf may cite a violation of a bank equation.
The table player can send a different logarithmic message per citation.
Each address and message pair specifies at most k possible cited values.
Both the sets of values and the violations cited may differ between leaves.
Alternatively an integer inequality can be proved by a charged PCR
refutation under its negation. This rule allows equations of arbitrary
range. At k = 0 it remains available while free polynomial citations
cannot cover any input on the path. There is no bound on alternations.
Equations need no threshold representation and inequalities need no
polynomial companion.
The input implication for a cut is semantic. Algebraic lines can be
reused only over their original field. In the conditional mode a new
comparison can also be proved by a private DAG. Every private inference
may assume the path and the failure of the new comparison. Only the
resulting comparison is available after discharge.

## Main definitions

* `Derivation` records chronological proofs and their cost.
* `Proof` is the direct-only specialization.
* `Under` describes a private refutation under the failed target.
* `ConditionalRefutes` permits such a refutation at each publication.

## Main results

* `Link.cut` gives direct binary semantic inference of integer inequalities.
* `Derivation.of_conditional_cp` and `Derivation.of_syntactic_cp` admit
  semantic and syntactic cutting planes at the private line count.
* `Derivation.of_cutCertificate` publishes a checked PCR conversion, with
  the resulting cut available to later conditional proofs and algebraic steps.
* `closes_iff` proves soundness and completeness of both modes.
* `size_bound` and `conditional_size_bound` bound cost using survival width.
* `coupled_flow_direct` and `coupled_flow_conditional` give exponential
  cost in the base column count divided by its logarithm for fixed list
  and interpolation budgets. Each list may depend on the address and a
  logarithmic table message. The lift has more variables.

## Proof

Freezing a safe pattern gives a full public root. The conditional lifting
theorem uses a separate error estimate for each of a finite family of
rectangles in the failed comparison. Re-entering any older public node
resets the budget. The larger private budget multiplies the required base
width by six independently of proof depth.

If an integer inequality fails on the entire final rectangle, every
logical bit vector respecting the pins has some failing realization.
Minimizing the left side independently on each block and bit gives a
single section on which the cut always fails. The temporary assumptions
of the charged PCR refutation then vanish throughout that section.

## References

This is an original application of the descent of [GargGoosKamathSokolov2020]
to the systems of [Artsemyeu2026CoupledFlow].
-/

namespace Cslib.Logic.PL.CoupledFlow.SwitchedIndex.Direct

open Finset MvPolynomial Cslib.BitString Cslib.Communication.Lifting
noncomputable section

/-- A line retains the field in which it was proved. -/
public structure Entry (I : Type) (b : ℕ) where
  /-- Coefficient type. -/
  field : Type
  /-- Field operations used in this derivation. -/
  [inst : Field field]
  /-- Polynomial equated to zero. -/
  line : Poly I b field

attribute [local instance] Entry.inst

/-- A communication node represented by two integer scores. -/
public abbrev Node (I : Type) (b : ℕ) :=
  Conditional.Scores (Address I b → Bool) (Data I b → Bool)

/-- Chronological slots. Only indices strictly below the current counter are readable. -/
public abbrev Network (I : Type) (b : ℕ) := ℕ → Node I b

variable {I J K : Type} [Fintype I] [Field K] {b n d t s k q : ℕ}
    {H : I → Finset J} {F : Set (Pattern I d)} {a : Pattern I d}
    {P : Term I b} {ρ : I → Mode} {w : I → Block b}
    {N : Network I b} {B : Set (Entry I b)}

/-- Insert the field without changing the equation. -/
@[expose] public def pack (p : Poly I b K) : Entry I b := ⟨K, p⟩

/-- A point is active if it belongs to the strict comparison triangle. -/
@[expose] public def Node.active (u : Node I b) (z : Bit I b → Bool) :=
  u.test (z ∘ Sum.inl) (z ∘ Sum.inr)

/-- Integer linear inequalities are direct comparison nodes. -/
@[expose] public def Node.cut (L : Ineq (Bit I b)) : Node I b :=
  ⟨Ineq.leftSumOn id L.coeff, fun y => L.bound - Ineq.rightSumOn id L.coeff y⟩

omit [Fintype I] in
/-- The active set of a cut is exactly its falsity set. -/
public theorem active_cut (L : Ineq (Bit I b)) (z : Bit I b → Bool) :
    (Node.cut L).active z ↔ ¬ L.Holds z := by
  have h := L.leftSum_lt_sub_rightSum_iff (z ∘ Sum.inl) (z ∘ Sum.inr)
  rwa [show Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z by ext i; cases i <;> rfl] at h

/-- A cut can be read if its failure implies membership in an earlier node.
The node may itself have been justified by an algebraic export. -/
@[expose] public def Readable (P : Term I b) (N : Network I b) (n : ℕ)
    (L : Ineq (Bit I b)) :=
  ∃ i < n, ∀ z, Holds P z → ¬ L.Holds z → (N i).active z

/-- An answer is a row failure or a violation of one previously proved line.
A leaf can cite any subset of violations on the path. For each fixed address
and message from the table player there are at most k cited values. -/
public inductive Reason (k : ℕ) (H : I → Finset J) (P : Term I b)
    (B : Set (Entry I b)) : Set (Bit I b → Bool) → Prop
  | row (j : J) (hj : (incidentAt H j).Nonempty) :
      Reason k H P B {z | tally (incidentAt H j) (read z) ≠ 1}
  | exportLine {K : Type} [Field K] (p : Poly I b K) (hp : pack p ∈ B)
      (msg : (Data I b → Bool) → Fin (2 ^ Nat.clog 2 (Fintype.card I)))
      (A : Fin (2 ^ Nat.clog 2 (Fintype.card I)) → (Address I b → Bool) → Finset K)
      (size : ∀ c x, #(A c x) ≤ k)
      {R : Set (Bit I b → Bool)}
      (values : ∀ z, Holds P z → z ∈ R →
        value p z ∈ A (msg (z ∘ Sum.inr)) (z ∘ Sum.inl))
      (bad : ∀ z ∈ R, value p z ≠ 0) : Reason k H P B R

/-- A common set of nonzero values on the entire path suffices. -/
public theorem Reason.poly (p : Poly I b K) (hp : pack p ∈ B)
    (A : Finset K) (size : #A ≤ k)
    (values : ∀ z, Holds P z → value p z ≠ 0 → value p z ∈ A) :
    Reason k H P B {z | value p z ≠ 0} :=
  .exportLine p hp (fun _ => ⟨0, by positivity⟩) (fun _ _ => A) (fun _ _ => size)
    values (fun _ h => h)

/-- With zero free list budget every answer used on the path is a row failure. -/
public theorem Reason.row_of_zero {R} (why : Reason 0 H P B R)
    {z} (path : Holds P z) (hz : z ∈ R) :
    ∃ j, (incidentAt H j).Nonempty ∧ tally (incidentAt H j) (read z) ≠ 1 := by
  cases why with
  | row j hj => exact ⟨j, hj, hz⟩
  | exportLine p hp msg A size values bad =>
    exact False.elim ((Nat.not_lt_of_ge (size _ _)) (card_pos.mpr ⟨_, values z path hz⟩))

/-- A leaf has a fixed answer on its triangle. Internal nodes may refer to
any two earlier nodes, including the same node twice. -/
@[expose] public def Link (k : ℕ) (H : I → Finset J) (P : Term I b)
    (B : Set (Entry I b)) (N : Network I b) (n : ℕ) (u : Node I b) :=
  (∃ R, Reason k H P B R ∧ ∀ z, Holds P z → u.active z → z ∈ R) ∨
    ∃ i < n, ∃ j < n, ∀ z, Holds P z → u.active z → (N i).active z ∨ (N j).active z

/-- Even internal steps of a private refutation only have to hold on
the path where the target fails. Each leaf cites a fixed row or polynomial
violation, or one earlier comparison. -/
public abbrev Under (k : ℕ) (H : I → Finset J) (P : Term I b)
    (B : Set (Entry I b)) (N : Network I b) (j : ℕ) (u : Node I b) :=
  Conditional.Program
    (fun x y => Holds P (Sum.elim x y) ∧ u.active (Sum.elim x y))
    (fun x y (o : Set (Bit I b → Bool) ⊕ ℕ) =>
      Sum.elim (fun R => Reason k H P B R ∧ Sum.elim x y ∈ R)
        (fun i => i < j ∧ (N i).active (Sum.elim x y)) o)

open scoped Classical in
/-- Adaptive proof from a prefix of a network and an equation bank. A query
charges both branches plus one. Each new public triangle costs one,
plus the number of private nodes when justified conditionally. An algebraic
publication charges one plus the monomials in its new main lines.
The conversion rule charges all monomials in a PCR refutation and one
slot for the cut. In addition to ordinary inputs the ambient rule allows
any equations vanishing under the path and the negated cut. Only the cut
survives discharge. The cut certificate specialization tests restrictions
numerically and needs no semantic test on the range of bank equations.
The suffix `prior` can contain any number of same-field bank lines for
free. The private proofs of interpolation identities are also uncharged.
Stopping by citing an earlier line or node has no additional cost. -/
public inductive Derivation (conditional : Bool) (k : ℕ) (H : I → Finset J) :
    Term I b → Set (Entry I b) → Network I b → ℕ → ℕ → Prop
  | stop {P : Term I b} {B : Set (Entry I b)} {N : Network I b} {n : ℕ}
      (root : ∃ i < n, ∀ z, Holds P z → (N i).active z) :
      Derivation conditional k H P B N n 0
  | one {P : Term I b} {B : Set (Entry I b)} {N : Network I b} {n : ℕ}
      {K : Type} [Field K] (h : pack (1 : Poly I b K) ∈ B) :
      Derivation conditional k H P B N n 0
  | query {P : Term I b} {B : Set (Entry I b)} {N : Network I b} {n s t : ℕ} (i : Bit I b)
      (left : Derivation conditional k H (insert (i, false) P) B N n s)
      (right : Derivation conditional k H (insert (i, true) P) B N n t) :
      Derivation conditional k H P B N n (s + t + 1)
  | node {P : Term I b} {B : Set (Entry I b)} {N : Network I b} {n s : ℕ}
      (u : Node I b) (step : Link k H P B N n u)
      (tail : Derivation conditional k H P B (Function.update N n u) (n + 1) s) :
      Derivation conditional k H P B N n (s + 1)
  | refute {P : Term I b} {B : Set (Entry I b)} {N : Network I b} {n s r : ℕ}
      (allowed : conditional = true) (u : Node I b)
      (cert : Under k H P B N n u r)
      (tail : Derivation conditional k H P B (Function.update N n u) (n + 1) s) :
      Derivation conditional k H P B N n (s + r + 1)
  | convert {P : Term I b} {B : Set (Entry I b)} {N : Network I b} {n s : ℕ}
      {K : Type} [Field K] (L : Ineq (Bit I b)) {G ls : List (Poly I b K)}
      (input : ∀ p ∈ G, InputLine H P {f | pack f ∈ B} {C | Readable P N n C} p ∨
        ∀ z, Holds P z → ¬ L.Holds z → value p z = 0)
      (pr : PC.IsProof G ls) (one : 1 ∈ ls)
      (tail : Derivation conditional k H P B (Function.update N n (Node.cut L)) (n + 1) s) :
      Derivation conditional k H P B N n (PC.size ls + 1 + s)
  | derive {P : Term I b} {B : Set (Entry I b)} {N : Network I b} {n s : ℕ}
      {K : Type} [Field K] {G D ls prior : List (Poly I b K)}
      (input : ∀ p ∈ G, InputLine H P {f | pack f ∈ B} {L | Readable P N n L} p)
      (aux : ∀ p ∈ D, ∀ z, Holds P z → value p z = 0)
      (saved : ∀ f ∈ prior, pack f ∈ B)
      (pr : PC.RangeProof G D k (ls ++ prior))
      (tail : Derivation conditional k H P (B ∪ pack '' {p | p ∈ ls}) N n s) :
      Derivation conditional k H P B N n (PC.size ls + 1 + s)

/-- A proof from an empty bank and no readable nodes. -/
@[expose] public def Closes (conditional : Bool) (k : ℕ) (H : I → Finset J) (b s : ℕ) :=
  ∃ N : Network I b, Derivation conditional k H ∅ ∅ N 0 s

/-- Direct refutability at cost s. -/
public abbrev Refutes (k : ℕ) (H : I → Finset J) (b s : ℕ) := Closes false k H b s

/-- Refutability allowing private conditional refutations at every publication. -/
public abbrev ConditionalRefutes (k : ℕ) (H : I → Finset J) (b s : ℕ) := Closes true k H b s

variable {conditional : Bool}

/-- A concrete conversion from same-field bank equations, with no restriction
on their values. The proof uses only PCR axioms, cited bank lines and
indicator monomials whose restrictions pass the numerical degree test. -/
public theorem Derivation.of_cutCertificate [DecidableEq (Bit I b)]
    {G : List (Poly I b K)} {L : Ineq (Bit I b)}
    (saved : ∀ p ∈ G, pack p ∈ B) (c : PCR.CutCertificate G L)
    (tail : Derivation conditional k H P B (Function.update N n (Node.cut L)) (n + 1) s) :
    Derivation conditional k H P B N n (PC.size c.lines + 1 + s) := by
  refine .convert L ?_ c.proof c.one tail
  intro p hp
  rcases c.inputs p hp with h | h
  · exact .inl (.inr (.inl (saved p h)))
  · exact .inr (fun z _ => h z)

private def limit (conditional : Bool) (t : ℕ) := if conditional then 2 ^ t else 0
private def factor (conditional : Bool) : ℕ := if conditional then 6 else 1

private def Bank (H : I → Finset J) (F : Set (Pattern I d)) (ρ : I → Mode) (t : ℕ)
    (P : Term I b) (B : Set (Entry I b)) :=
  ∀ u ∈ B, Projects H F ρ t P u.line ∧ #u.line.support ≤ 2 ^ t ∧
    ∀ m ∈ u.line.support, Short ρ t m.support

/-- The invariant for a cut whose conversion has already been checked. -/
private def Tested (F : Set (Pattern I d)) (ρ : I → Mode) (t : ℕ) (P : Term I b)
    (L : Ineq (Bit I b)) :=
  ∀ c : Pattern I d, c ∉ F → #c.vars ≤ 4 * t →
    ∀ v : Section c b, Fixed ρ P c v → ∃ z, L.Holds (place ρ (v.atBits z))

private def Witness (F : Set (Pattern I d)) (ρ : I → Mode) (t k : ℕ)
    (H : I → Finset J) (P : Term I b) (B : Set (Entry I b)) (R : Set (Bit I b → Bool)) :=
  Reason k H P B R ∨ ∃ C : Ineq (Bit I b), R = {z | ¬ C.Holds z} ∧ Tested F ρ t P C

private def Ready (F : Set (Pattern I d)) (ρ : I → Mode) (t L k : ℕ)
    (H : I → Finset J) (P : Term I b) (B : Set (Entry I b)) (N : Network I b)
    (n : ℕ) (u : Node I b) :=
  Link k H P B N n u ∨ (∃ r ≤ L, Nonempty (Under k H P B N n u r)) ∨
    ∃ C, u = Node.cut C ∧ Tested F ρ t P C

private def Ordered (F : Set (Pattern I d)) (ρ : I → Mode) (t L k : ℕ)
    (H : I → Finset J) (P : Term I b) (B : Set (Entry I b)) (N : Network I b) (n : ℕ) :=
  ∀ j < n, Ready F ρ t L k H P B N j (N j)

variable {r : ℕ} {S : Finset (Fin r)} {e : Fin r ≃ I} {D : ℕ}

/-! ## Passing from a triangle to a dense rectangle -/

private theorem avoid_row (st : Stable H F) (hc : Cubic H) (e : Fin r ≃ I)
    (box : DenseBox (2 ^ b) Sᶜ D) (ha : a ∉ F) (eq : a.bits = bit w)
    (outside : ∀ j ∈ S, e j ∈ a.vars) (hd : 3 ≤ d) (j : J) (hj : (incidentAt H j).Nonempty) :
    ∃ x ∈ box.X, ∃ y ∈ box.Y, tally (incidentAt H j)
      (read (place ρ (patch a w (pair e x y)))) = 1 := by
  classical
  have hrow := hc.2.2 _ hj
  obtain ⟨z, hz⟩ := realizePattern st ha (incidentAt H j) (by omega)
  obtain ⟨x, hx, y, hy, same⟩ := realize_bits e box eq outside z hz.1
  refine ⟨x, hx, y, hy, ?_⟩
  rw [lookup, same]
  exact hz.2.1 j hj Subset.rfl

private theorem avoid {σ : Fin r → Bool} (st : Stable H F) (hc : Cubic H) (e : Fin r ≃ I)
    (box : DenseBox (2 ^ b) Sᶜ D) (hr : 3 ≤ t) (hd : 4 * t ≤ d)
    (reserve : 16 * (Sᶜ.card : ℝ) * (2 * D + 1 + 1) ≤ box.rate)
    (len : Nat.clog 2 (Fintype.card I) ≤ D)
    (budget : k * (t + 3 * (t + (D + Nat.clog 2 (Fintype.card I) + 1 + t))) ≤ d)
    (ha : #a.vars ≤ 3 * t) (size : #S ≤ t) (eq : a.bits = bit w)
    (sub : scope P ⊆ a.vars) (hit : Holds P (place ρ w))
    (pins : ∀ x ∈ box.X, ∀ y ∈ box.Y, ∀ i ∈ S, ind x y i = σ i)
    (safe : ∃ c : Pattern I d, c ∉ F ∧ ExtendsP a c ∧
      ∀ i ∈ S, e i ∈ c.vars ∧ σ i = c.bits (e i))
    (bank : Bank H F ρ t P B) {R : Set (Bit I b → Bool)} (reason : Witness F ρ t k H P B R) :
    ∃ x ∈ box.X, ∃ y ∈ box.Y, place ρ (patch a w (pair e x y)) ∉ R := by
  obtain ⟨c, u, h, sz, val, incl, out, fixed, match'⟩ :=
    choose_pins st e box σ ha size hd eq pins safe
  have hu : Holds P (place ρ u) := transfer hit (fun i hi => (fixed i (sub hi)).symm)
  rcases reason with reason | ⟨C, rfl, tested⟩
  case inr =>
    by_contra! hall
    obtain ⟨v, fr, fail⟩ := failing_section e box val out (sub.trans incl) hu C
      (fun x hx y hy => match' x hx y hy ▸ hall x hx y hy)
    obtain ⟨z, good⟩ := tested c h sz v fr
    exact fail z good
  cases reason with
  | row j hj =>
    obtain ⟨x, hx, y, hy, holds⟩ := avoid_row (ρ := ρ) st hc e box h val out (by omega) j hj
    exact ⟨x, hx, y, hy, fun bad => bad (match' x hx y hy ▸ holds)⟩
  | exportLine p hp msg A small values bad =>
    obtain ⟨der, bound, short⟩ := bank (pack p) hp
    obtain ⟨left, right, glued⟩ := patch_players e c ρ u
    obtain ⟨B', same, subY, tag, fixed⟩ := box.fix_message (msg ∘ right) (by
      apply le_trans _ reserve
      push_cast
      have le : (Nat.clog 2 (Fintype.card I) : ℝ) ≤ D := by exact_mod_cast len
      gcongr
      linarith)
    let T := {z | z ∈ R ∧ msg (z ∘ Sum.inr) = tag}
    have range (z) (hz : Holds P z) (ht : z ∈ T) : value p z ∈ A tag (z ∘ Sum.inl) :=
      ht.2 ▸ values z hz ht.1
    obtain ⟨x, hx, y, hy, miss⟩ := escape e B' st h sz (by omega) (by omega) val
      (fun j hj => out j (by simpa using hj)) (sub.trans incl) hu (p := p) short der bound
      (A tag) (fun x => (Nat.mul_le_mul_right _ (small tag x)).trans budget)
      range (fun z hz => bad z hz.1)
    rw [same] at hx
    refine ⟨x, hx, y, subY hy, fun hR => miss ⟨?_, ?_⟩⟩
    · rwa [match' x hx y (subY hy)]
    · unfold pair
      rw [← glued x y]
      exact fixed y hy

private theorem patched {L : ℕ} (e : Fin r ≃ I) (net : Ordered F ρ t L k H P B N n)
    (sub : scope P ⊆ a.vars) (hit : Holds P (place ρ w)) :
    ∃ M : ℕ → Conditional.Scores (Fin r → Fin (2 ^ b)) (Fin r → Fin (2 ^ b) → Bool),
      (∀ j x y, (M j).test x y ↔ (N j).active (place ρ (patch a w (pair e x y)))) ∧
      ∀ j < n, Conditional.Justified (fun x y (R : Set (Bit I b → Bool)) =>
        Witness F ρ t k H P B R ∧
        place ρ (patch a w (pair e x y)) ∈ R) M L j := by
  classical
  obtain ⟨A, C, patch_eq⟩ := patch_players e a ρ w
  let z x y := place ρ (patch a w (pair e x y))
  have hz x y : Holds P (z x y) :=
    transfer hit (fun i hi => by simp [patch, sub hi])
  let M (i : ℕ) : Conditional.Scores (Fin r → Fin (2 ^ b)) (Fin r → Fin (2 ^ b) → Bool) :=
    ⟨fun x => (N i).alice (A x), fun y => (N i).bob (C y)⟩
  have active (i : ℕ) (x y) : (M i).test x y ↔ (N i).active (z x y) := by
    unfold z pair
    rw [← patch_eq x y]
    rfl
  refine ⟨M, active, fun i hi => ?_⟩
  rcases net i hi with (⟨R, valid, leaf⟩ | ⟨l, hl, m, hm, prev⟩) | ⟨s, hs, ⟨D⟩⟩ | ⟨cut, eq, tested⟩
  · exact .inl ⟨R, fun x y h => ⟨.inl valid, leaf _ (hz x y) ((active _ x y).mp h)⟩⟩
  · refine .inr (.inl ⟨l, hl, m, hm, fun x y h => ?_⟩)
    exact (prev _ (hz x y) ((active _ x y).mp h)).imp (active l x y).mpr (active m x y).mpr
  · refine .inr (.inr ⟨s, hs, ⟨D.restrict A C ?_ ?_⟩⟩)
    · intro x y g
      rw [patch_eq]
      exact ⟨hz x y, (active i x y).mp g⟩
    · intro x y _ o val
      rw [patch_eq] at val
      cases o with
      | inl R => exact ⟨.inl val.1, val.2⟩
      | inr l => exact ⟨val.1, (active l x y).mpr val.2⟩
  · refine .inl ⟨{v | ¬ cut.Holds v}, fun x y h => ⟨.inr ⟨cut, rfl, tested⟩, ?_⟩⟩
    exact (active_cut _ _).mp (eq ▸ (active i x y).mp h)

/-- Frozen blocks give a full root. The descent selects at most
`q / 46` further rows in direct mode and `6q / 46` in conditional mode.
The resulting section still has at most `4t` pins,
so every candidate answer has an escape on this rectangle. -/
private theorem no_root (st : Stable H F) (hc : Cubic H) (hr : 3 ≤ t)
    (hd : 10 * t ≤ d) (hn : 6 * t ≤ Fintype.card I)
    (hb : b = 1000 * Nat.clog 2 (Fintype.card I))
    (budget : k * (t + 3 * (t + (80 * factor conditional * t + t + 1 + t))) ≤ d)
    (scale : Nat.clog 2 (Fintype.card I) ≤ t) (count : n < 2 ^ t)
    (net : Ordered F ρ t (limit conditional t) k H P B N n) (bank : Bank H F ρ t P B)
    (ha : a ∉ F) (size : #a.vars ≤ 3 * t)
    (eq : a.bits = bit w) (sub : scope P ⊆ a.vars) (hit : Holds P (place ρ w))
    (root : ∃ j < n, ∀ v, (N j).active (place ρ (patch a w v))) : False := by
  let e := (Fintype.equivFin I).symm
  -- Round up so that a DAG costing less than 2 ^ t is small for the descent.
  let l := Nat.clog 2 (Fintype.card I)
  have hl : 0 < l := Nat.clog_pos (by decide) (by omega)
  let q := t ⌈/⌉ l
  have lo : t ≤ l * q := by rw [Nat.mul_comm]; exact Nat.le_ceilDiv_mul hl
  have hi : l * q ≤ 2 * t := by nlinarith [(Nat.ceilDiv_mul_lt hl : q * l < t + l), (scale : l ≤ t)]
  have hq : q ≤ t := (Nat.ceilDiv_le_iff hl).mpr (Nat.le_mul_of_pos_right _ hl)
  have pos : 1 ≤ q := by nlinarith
  let a' := factor conditional
  have fa : 1 ≤ a' ∧ a' ≤ 6 := by cases conditional <;> decide
  have big : a' * q ≤ 6 * t := Nat.mul_le_mul fa.2 hq
  have leq : q ≤ a' * q := Nat.le_mul_of_pos_left _ fa.1
  obtain ⟨S, safe⟩ := safe_strategy st ha e (k := a' * q - 1 + 1) (by omega)
    (φ := []) (by simp [Protected])
  obtain ⟨M, active, steps⟩ := patched e net sub hit
  have lim : limit conditional t ≤ 2 ^ (l * q) := by
    cases conditional <;> simp [limit, Nat.pow_le_pow_right (by decide : 0 < 2) lo]
  have on : 0 < limit conditional t → a' * q = 6 * q := by
    cases conditional <;> simp [a', factor, limit]
  refine Conditional.no_small_network S (Nat.le_pow_clog (by decide) _) hl
    (show 2 ^ b = _ by rw [hb]) pos leq (by omega) (by omega) ?_
    M lim on (count.le.trans (Nat.pow_le_pow_right (by decide) lo)) steps
    (root.imp fun i ⟨hi', top⟩ => ⟨hi', fun x y => (active i x y).mpr (top _)⟩)
  intro R σ T mem card box reserve pins
  by_contra! hall
  have reason := (hall _ box.nonempty.choose_spec _ box.tables_nonempty.choose_spec).1
  have le : 40 * l * (a' * q) ≤ 80 * factor conditional * t := by
    change _ ≤ 80 * a' * t
    nlinarith [Nat.mul_le_mul_left (40 * a') hi]
  have bud : k * (t + 3 * (t + (40 * l * (a' * q) + l + 1 + t))) ≤ d :=
    (Nat.mul_le_mul_left k (by omega)).trans budget
  have len : l ≤ 40 * l * (a' * q) := by nlinarith
  obtain ⟨x, hx, y, hy, bad⟩ := avoid st hc e box hr (by omega) reserve len bud size
    (by omega) eq sub hit
    pins (safe σ T mem) bank reason
  exact bad (hall x hx y hy).2

/-! ## Persistence under queries and publications -/

private theorem Reason.mono {P' : Term I b} {B' : Set (Entry I b)} {R}
    (why : Reason k H P B R) (hp : P ⊆ P') (hb : B ⊆ B') : Reason k H P' B' R := by
  cases why with
  | row r hr => exact .row r hr
  | exportLine p h msg A bound val bad =>
    exact .exportLine p (hb h) msg A bound (fun z hz => val z (fun l hl => hz l (hp hl))) bad

private theorem forward {P' : Term I b} {B' : Set (Entry I b)} {N' : Network I b}
    {L : ℕ} {u : Node I b}
    (hp : P ⊆ P') (hb : B ⊆ B') (hn : ∀ i < n, N' i = N i)
    (proof : Ready F ρ t L k H P B N n u) :
    Ready F ρ t L k H P' B' N' n u := by
  classical
  have old {z} (h : Holds P' z) : Holds P z := fun l hl => h l (hp hl)
  rcases proof with (⟨R, why, leaf⟩ | ⟨i, hi, l, hl, prev⟩) | ⟨r, hr, ⟨D⟩⟩ | ⟨C, rfl, tested⟩
  · exact .inl (.inl ⟨R, why.mono hp hb, fun z h => leaf _ (old h)⟩)
  · refine .inl (.inr ⟨i, hi, l, hl, fun z h => ?_⟩)
    rw [hn _ hi, hn _ hl]
    exact prev _ (old h)
  · refine .inr (.inl ⟨r, hr, ⟨D.restrict id id ?_ ?_⟩⟩)
    · exact fun _ _ h => ⟨old h.1, h.2⟩
    · intro x y _ o ans
      cases o with
      | inl R => exact ⟨ans.1.mono hp hb, ans.2⟩
      | inr i => exact ⟨ans.1, by rw [hn i ans.1]; exact ans.2⟩
  · refine .inr (.inr ⟨C, rfl, fun c hc sz v fr => tested c hc sz v ?_⟩)
    exact ⟨(image_subset_image hp).trans fr.1, fun z => old (fr.2 z)⟩

private theorem Ordered.mono {L : ℕ} {P' : Term I b} {B' : Set (Entry I b)}
    (net : Ordered F ρ t L k H P B N n) (hp : P ⊆ P') (hb : B ⊆ B') :
    Ordered F ρ t L k H P' B' N n :=
  fun i hi => forward hp hb (fun _ _ => rfl) (net i hi)

private theorem Ordered.next {L : ℕ} (net : Ordered F ρ t L k H P B N n)
    (u : Node I b) (h : Ready F ρ t L k H P B N n u) :
    Ordered F ρ t L k H P B (Function.update N n u) (n + 1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
  · rw [Function.update_of_ne lt.ne]
    exact forward Subset.rfl Set.Subset.rfl (fun l hl => Function.update_of_ne (by omega) _ _)
      (net _ lt)
  · rw [Function.update_self]
    exact forward Subset.rfl Set.Subset.rfl (fun l hl => Function.update_of_ne hl.ne _ _) h

private theorem Bank.mono {P' : Term I b} (bank : Bank H F ρ t P B) (hp : P ⊆ P') :
    Bank H F ρ t P' B := by
  classical
  intro p h
  obtain ⟨der, size, short⟩ := bank _ h
  refine ⟨?_, size, short⟩
  intro a ha sz v fr
  refine der a ha sz v ⟨?_, fun x l hl => fr.2 x l (hp hl)⟩
  exact (image_subset_image hp).trans fr.1

private structure Budget (conditional : Bool) (I : Type) [Fintype I] (b d k t : ℕ) : Prop where
  lower : 3 ≤ t
  upper : 6 * t ≤ Fintype.card I
  bits : b = 1000 * Nat.clog 2 (Fintype.card I)
  scale : Nat.clog 2 (Fintype.card I) ≤ t
  base : 10 * t ≤ d
  interp : (k + 1) * t ≤ d
  sparse : k * (t + 3 * (t + (80 * factor conditional * t + t + 1 + t))) ≤ d

private theorem safe_cut (st : Stable H F) (hc : Cubic H) (bd : Budget conditional I b d k t)
    (net : Ordered F ρ t (limit conditional t) k H P B N n) (bank : Bank H F ρ t P B)
    (small : n < 2 ^ t) (L) (hl : Readable P N n L) : Unforced F ρ t P L := by
  classical
  intro a ha sz sub w eq hit
  by_contra! h
  obtain ⟨j, hj, imp⟩ := hl
  have := bd.base
  refine no_root st hc bd.lower (by omega) bd.upper bd.bits bd.sparse bd.scale small net bank
    ha sz eq sub hit ⟨j, hj, ?_⟩
  intro v
  exact imp _ (transfer hit (fun i hi => by simp [patch, sub hi])) (h v)

private theorem next_bank (st : Stable H F) (hc : Cubic H) (bd : Budget conditional I b d k t)
    (net : Ordered F ρ t (limit conditional t) k H P B N n) (bank : Bank H F ρ t P B)
    {G D ls prior : List (Poly I b K)} (input : ∀ p ∈ G,
      InputLine H P {f | pack f ∈ B} {L | Readable P N n L} p)
    (aux : ∀ p ∈ D, ∀ z, Holds P z → value p z = 0)
    (saved : ∀ f ∈ prior, pack f ∈ B)
    (pr : PC.RangeProof G D k (ls ++ prior)) (small : n + PC.size ls < 2 ^ t)
    (hp : Short ρ t P) (sm : ∀ T ∈ footprint ls, Short ρ t T) :
    Bank H F ρ t P (B ∪ pack '' {p | p ∈ ls}) := by
  classical
  intro u hu
  rcases hu with old | ⟨p, hp', rfl⟩
  · exact bank u old
  have cost : #p.support ≤ PC.size ls := by
    simpa using PC.sum_support_card_le_size (ls := ls) {p} (by simpa using hp')
  have short (f) (hf : f ∈ ls ++ prior) (m) (hm : m ∈ f.support) : Short ρ t m.support := by
    rcases List.mem_append.mp hf with h | h
    · exact sm _ (in_footprint h hm)
    · exact (bank _ (saved f h)).2.2 _ hm
  have room : 5 * t ≤ d := (Nat.mul_le_mul_right t (by decide : 5 ≤ 10)).trans bd.base
  exact ⟨fun a ha sz v fr => projects_of_proof hc bd.lower room bd.interp hp
    (fun g hg => (bank (pack g) hg).1)
    (safe_cut st hc bd net bank (by omega)) ha sz fr (fun g hg => .inl (input g hg))
    aux pr short p (List.mem_append_left _ hp'), by
      change #p.support ≤ 2 ^ t
      omega, fun m hm => sm _ (in_footprint hp' hm)⟩

private theorem close_one (st : Stable H F) (bank : Bank H F ρ t P B)
    (hd : 0 < d) (room : 3 * t ≤ d) (size : #(scope P) ≤ 3 * t) (h : pack (1 : Poly I b K) ∈ B) :
    ¬ Live F ρ P := by
  classical
  rintro ⟨w, hw, safe⟩
  have enough : #(scope P) ≤ d := by omega
  let a : Pattern I d := ⟨scope P, enough, bit w⟩
  have ha : a ∉ F := fun bad => safe _ bad Subset.rfl (fun _ _ => rfl)
  let v : Section a b :=
    { word := fun i x => if i ∈ a.vars then w i else (⟨0, by positivity⟩, fun _ => x)
      fixed := fun i hi _ _ => by simp [hi]
      decode := fun x hx => patch_bit (a := a) (w := w) rfl hx }
  have fr : Fixed ρ P a v := ⟨Subset.rfl, fun x => transfer hw fun i hi => by
    simp [Section.atBits, v, show i ∈ a.vars from hi]⟩
  have h1 := (bank _ h).1 a ha (size.trans (by omega)) v fr
  change (fun x => value (1 : Poly I b K) (place ρ (v.atBits x))) ∈
    PC.cubeDerivable (Axioms H F a K) d at h1
  apply base_hard K st ha hd
  simpa only [value, map_one, Pi.one_def] using h1

private theorem tested_of_proof (st : Stable H F) (hc : Cubic H) (bd : Budget conditional I b d k t)
    (net : Ordered F ρ t (limit conditional t) k H P B N n) (bank : Bank H F ρ t P B)
    {G ls : List (Poly I b K)} {L : Ineq (Bit I b)}
    (input : ∀ p ∈ G, InputLine H P {f | pack f ∈ B} {C | Readable P N n C} p ∨
      ∀ z, Holds P z → ¬ L.Holds z → value p z = 0)
    (pr : PC.IsProof G ls) (one : 1 ∈ ls) (small : n < 2 ^ t)
    (hp : Short ρ t P) (sm : ∀ T ∈ footprint ls, Short ρ t T) : Tested F ρ t P L := by
  have := bd.base
  have := bd.lower
  intro a ha sz v fr
  by_contra! fail
  apply base_hard K st ha (by omega)
  have h := projects_of_proof hc bd.lower (by omega) bd.interp hp
    (fun g hg => (bank (pack g) hg).1)
    (safe_cut st hc bd net bank small) ha sz fr (G := G) (B := [])
    (fun f hf => (input f hf).imp_right fun on x => on _ (fr.2 x) (fail x))
    (by simp) (.start pr) (fun g hg m hm => sm _ (in_footprint hg hm)) 1 one
  simpa only [value, map_one, Pi.one_def] using h

open scoped Classical in
omit [Fintype I] in
private theorem charge (P : Term I b) (ls : List (Poly I b K)) {A : Finset (Term I b)}
    (hA : #A ≤ s) : #(insert P (footprint ls ∪ A)) ≤ PC.size ls + 1 + s := by
  have := card_insert_le P (footprint ls ∪ A)
  have := card_union_le (footprint ls) A
  have := footprint_bound ls
  omega

private theorem tree (st : Stable H F) (hc : Cubic H) (bd : Budget conditional I b d k t)
    (pr : Derivation conditional k H P B N n s) (cost : n + s < 2 ^ t) :
    ∃ M : Finset (Term I b), #M ≤ s ∧ ∀ ρ : I → Mode, (∀ T ∈ M, Short ρ t T) →
      Ordered F ρ t (limit conditional t) k H P B N n → Bank H F ρ t P B →
      #(scope P) ≤ 3 * t → ¬ Live F ρ P := by
  classical
  have := bd.base
  have := bd.lower
  induction pr with
  | @stop P B N n root =>
    refine ⟨∅, by simp, ?_⟩
    rintro ρ _ net bank size ⟨w, hit, safe⟩
    let a : Pattern I d := ⟨scope P, by omega, bit w⟩
    have ha : a ∉ F := fun bad => safe _ bad Subset.rfl (fun _ _ => rfl)
    obtain ⟨j, hj, top⟩ := root
    exact no_root st hc bd.lower (by omega) bd.upper bd.bits bd.sparse bd.scale
      (by omega) net bank ha size rfl Subset.rfl hit
      ⟨j, hj, fun v => top _ (transfer hit (fun i hi => by simp [patch, show i ∈ a.vars from hi]))⟩
  | one h =>
    exact ⟨∅, by simp, fun _ _ _ bank size => close_one st bank (by omega) (by omega) size h⟩
  | @query P B N n s u i _ _ il ir =>
    obtain ⟨A, hA, left⟩ := il (by omega)
    obtain ⟨C, hC, right⟩ := ir (by omega)
    refine ⟨insert P (A ∪ C), (card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add hA hC)) _),
      fun ρ short net bank _ live => ?_⟩
    have hp := short P (mem_insert_self _ _)
    obtain ⟨j, hit⟩ := branch st (by omega) (by omega) hp live i
    have bound (z : Bool) : #(scope (insert (i, z) P)) ≤ 3 * t := by
      have le : #(scope P) ≤ t := live.elim (fun w h => hp w h.1)
      rw [scope, image_insert]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right le _ |>.trans (by omega))
    cases j
    · exact left ρ (fun _ h => short _ (mem_insert_of_mem (mem_union_left _ h)))
        (net.mono (subset_insert _ _) Set.Subset.rfl) (bank.mono (subset_insert _ _)) (bound _) hit
    · exact right ρ (fun _ h => short _ (mem_insert_of_mem (mem_union_right _ h)))
        (net.mono (subset_insert _ _) Set.Subset.rfl) (bank.mono (subset_insert _ _)) (bound _) hit
  | node u step _ ih =>
    obtain ⟨A, hA, next⟩ := ih (by omega)
    exact ⟨A, by omega, fun ρ sm net => next ρ sm (net.next u (.inl step))⟩
  | @refute P B N n s r enabled u cert _ ih =>
    obtain ⟨A, hA, next⟩ := ih (by omega)
    have le : r ≤ limit conditional t := by
      rw [limit, ite_eq_left enabled]
      omega
    exact ⟨A, by omega, fun ρ sm net => next ρ sm (net.next u (.inr (.inl ⟨r, le, ⟨cert⟩⟩)))⟩
  | @convert P B N n s K _ L G ls input pr one _ ih =>
    obtain ⟨A, hA, next⟩ := ih (by omega)
    refine ⟨insert P (footprint ls ∪ A), charge P ls hA, fun ρ sm net bank => ?_⟩
    apply next ρ (fun _ h => sm _ (mem_insert_of_mem (mem_union_right _ h))) _ bank
    exact net.next _ (.inr (.inr ⟨L, rfl, tested_of_proof st hc bd net bank input pr one
      (by omega) (sm _ (mem_insert_self _ _))
      (fun _ h => sm _ (mem_insert_of_mem (mem_union_left _ h)))⟩))
  | @derive P B N n s K _ G D ls prior input aux saved pr _ ih =>
    obtain ⟨A, hA, next⟩ := ih (by omega)
    refine ⟨insert P (footprint ls ∪ A), charge P ls hA, fun ρ sm net bank => ?_⟩
    exact next ρ (fun _ h => sm _ (mem_insert_of_mem (mem_union_right _ h)))
        (net.mono Subset.rfl Set.subset_union_left)
        (next_bank st hc bd net bank input aux saved pr (by omega) (sm _ (mem_insert_self _ _))
          (fun _ h => sm _ (mem_insert_of_mem (mem_union_left _ h))))

/-! ## Soundness and completeness -/

private theorem Reason.sound {R : Set (Bit I b → Bool)}
    (why : Reason k H P B R) (z : Bit I b → Bool) (cov : Cover H (read z))
    (zero : ∀ p ∈ B, value p.line z = 0) : z ∉ R := by
  intro bad
  cases why with
  | row j hj => exact bad (cov j hj)
  | exportLine p hp _ _ _ _ fail => exact fail z bad (zero _ hp)

omit [Fintype I] in
private theorem preserve_clean {z : Bit I b → Bool} {u : Node I b}
    (clean : ∀ i < n, ¬ (N i).active z) (hu : ¬ u.active z) :
    ∀ i < n + 1, ¬ (Function.update N n u i).active z := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
  · rw [Function.update_of_ne lt.ne]
    exact clean i lt
  · rwa [Function.update_self]

private theorem input_zero {z : Bit I b → Bool} (cov : Cover H (read z))
    (hit : Holds P z) (clean : ∀ i < n, ¬ (N i).active z)
    (zero : ∀ p ∈ B, value p.line z = 0) {p : Poly I b K}
    (h : InputLine H P {f | pack f ∈ B} {L | Readable P N n L} p) : value p z = 0 := by
  rcases h with good | old | ⟨j, hj, impl⟩ | ⟨L, ⟨j, hj, imp⟩, impl⟩
  · exact good _ hit
  · exact zero _ old
  · exact not_ne_iff.mp fun h => impl _ hit h (cov j hj)
  · exact not_ne_iff.mp fun h => clean _ hj (imp _ hit (impl _ hit h))

private theorem checked (pr : Derivation conditional k H P B N n s)
    (z : Bit I b → Bool) (cov : Cover H (read z))
    (hit : Holds P z) (clean : ∀ i < n, ¬ (N i).active z)
    (zero : ∀ p ∈ B, value p.line z = 0) : False := by
  classical
  induction pr with
  | stop root =>
    obtain ⟨i, hi, top⟩ := root
    exact clean _ hi (top _ hit)
  | @one _ _ _ _ K _ h =>
    have h1 : value (1 : Poly I b K) z = 0 := zero _ h
    simp [value] at h1
  | @query P B N n s t i _ _ il ir =>
    have step : Holds (insert (i, z i) P) z := by
      intro l hl
      rcases mem_insert.mp hl with rfl | hm
      · rfl
      · exact hit l hm
    cases h : z i
    · exact il (h ▸ step) clean zero
    · exact ir (h ▸ step) clean zero
  | @node P B N n s u step _ ih =>
    refine ih hit (preserve_clean clean ?_) zero
    intro act
    rcases step with ⟨R, why, leaf⟩ | ⟨l, hl, j, hj, next⟩
    · exact why.sound z cov zero (leaf _ hit act)
    · exact (next _ hit act).elim (clean l hl) (clean j hj)
  | @refute P B N n s r _ u cert _ ih =>
    refine ih hit (preserve_clean clean ?_) zero
    intro act
    have e : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
      ext i
      cases i <;> rfl
    obtain ⟨o, result⟩ := cert.answer (z ∘ Sum.inl) (z ∘ Sum.inr) (by rwa [e, and_iff_right hit])
    rw [e] at result
    cases o with
    | inr i => exact clean i result.1 result.2
    | inl R => exact (show Reason k H P B R from result.1).sound z cov zero result.2
  | @convert P B N n s K _ L G ls input pr one _ ih =>
    refine ih hit (preserve_clean clean ?_) zero
    intro act
    have fail := (active_cut L z).mp act
    have h := pr.eval_eq_zero (x := Literal.toPolyAssignment K z)
      (fun p hp => (input p hp).elim (input_zero cov hit clean zero) (fun on => on _ hit fail))
      1 one
    exact one_ne_zero ((map_one _).symm.trans h)
  | @derive P B N n s K _ G D ls prior input aux _ proof _ ih =>
    have hy (p) (hp : p ∈ G) : value p z = 0 := input_zero cov hit clean zero (input p hp)
    refine ih hit clean ?_
    rintro p (hp | ⟨q, hq, rfl⟩)
    · exact zero p hp
    · exact proof.eval_eq_zero hy (fun f hf => aux f hf z hit) q (List.mem_append_left _ hq)

private theorem complete (hn : ¬ ∃ x, Cover H x) (P : Term I b) (N : Network I b)
    (S : Finset (Bit I b)) (fixed : ∀ i ∉ S, ∃ v, (i, v) ∈ P) :
    ∃ s, Derivation conditional k H P ∅ N 0 s := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty =>
    have ex : ∀ i, ∃ v, (i, v) ∈ P := fun i => fixed i (notMem_empty _)
    choose z hz using ex
    have bad : ¬ Cover H (read z) := fun h => hn ⟨_, h⟩
    unfold Cover at bad
    push Not at bad
    obtain ⟨j, hj, fail⟩ := bad
    let u : Node I b := ⟨fun _ => 0, fun _ => 1⟩
    refine ⟨_, .node u (.inl ⟨_, .row j hj, ?_⟩) (.stop ⟨0, by decide, ?_⟩)⟩
    · intro y path _
      have eq : y = z := funext fun i => path _ (hz i)
      exact eq.symm ▸ fail
    · intro y _
      rw [Function.update_self]
      exact zero_lt_one
  | @insert i S _ ih =>
    have step (v : Bool) : ∃ s, Derivation conditional k H (insert (i, v) P) ∅ N 0 s := by
      apply ih
      intro j hj
      by_cases eq : j = i
      · exact ⟨v, by simp [eq]⟩
      obtain ⟨z, hz⟩ := fixed j (by simp [hj, eq])
      exact ⟨z, mem_insert_of_mem hz⟩
    obtain ⟨_, h0⟩ := step false
    obtain ⟨_, h1⟩ := step true
    exact ⟨_, .query i h0 h1⟩

/-- At every budget and address length an unrestricted-cost proof exists
exactly when no base cover exists. -/
public theorem closes_iff (conditional : Bool) (H : I → Finset J) (k b : ℕ) :
    (∃ s, Closes conditional k H b s) ↔ ¬ ∃ x, Cover H x := by
  constructor
  · rintro ⟨s, N, pr⟩ ⟨x, hx⟩
    apply checked pr (place (fun _ => (false, false)) (plain b x)) _ (by simp [Holds])
      (by simp) (by simp)
    rw [lookup]
    exact hx
  · intro hn
    let N : Network I b := fun _ => ⟨fun _ => 0, fun _ => 0⟩
    obtain ⟨s, pr⟩ := complete (conditional := conditional) (k := k) hn ∅ N univ (by simp)
    exact ⟨s, N, pr⟩

/-- Permitted initial sets for a private semantic CP refutation. A set
may follow from the path and the negated target alone, or may cite a
single earlier comparison or an available row or polynomial on that domain.
In particular the set where the target is false is an allowed assumption. -/
@[expose] public def Initial (k : ℕ) (H : I → Finset J) (P : Term I b)
    (B : Set (Entry I b)) (N : Network I b) (n : ℕ) (L : Ineq (Bit I b))
    (A : Set (Bit I b → Bool)) :=
  (∀ z, Holds P z → ¬ L.Holds z → z ∈ A) ∨
    (∃ i < n, ∀ z, Holds P z → ¬ L.Holds z → z ∉ A → (N i).active z) ∨
    ∃ R, Reason k H P B R ∧ ∀ z, Holds P z → ¬ L.Holds z → z ∉ A → z ∈ R

/-- Publish an inequality by refuting its negation. Any binary semantic CP
refutation on the original variables with arbitrary integer coefficients
is allowed. The private root is universal, even for a nonconstant target.
Charge each private line and one public slot. -/
public theorem Derivation.of_conditional_cp {init : Set (Set (Bit I b → Bool))}
    (L : Ineq (Bit I b)) {D : Fin r → Set (Bit I b → Bool)}
    {A : Fin r → Ineq (Bit I b)} (ok : ∀ a ∈ init, Initial k H P B N n L a)
    (ref : IsSemanticRefutation init D) (lines : ∀ i, D i = {z | (A i).Holds z})
    (tail : Derivation true k H P B (Function.update N n (Node.cut L)) (n + 1) s) :
    Derivation true k H P B N n (s + r + 1) := by
  refine .refute rfl (Node.cut L)
    (Conditional.Program.ofTotal (exists_triangleDag_of_tagged_inequalities ref lines ?_).some) tail
  intro a ha
  rcases ok a ha with fixed | ⟨i, hi, prev⟩ | ⟨R, why, leaf⟩
  · exact ⟨.inr 0, fun x y h ⟨p, bad⟩ => (h (fixed _ p ((active_cut _ _).mp bad))).elim⟩
  · exact ⟨.inr i, fun x y h ⟨p, bad⟩ => ⟨hi, prev _ p ((active_cut _ _).mp bad) h⟩⟩
  · exact ⟨.inl R, fun x y h ⟨p, bad⟩ => ⟨why, leaf _ p ((active_cut _ _).mp bad) h⟩⟩

/-- The syntactic CP rules also suffice for the private proof, with
no coefficient bound, no depth bound, and one charge per written line. -/
public theorem Derivation.of_syntactic_cp {Γ : Set (Ineq (Bit I b))}
    (L : Ineq (Bit I b)) {ls : List (Ineq (Bit I b))}
    (ok : ∀ A ∈ Γ, Initial k H P B N n L {z | A.Holds z})
    (pr : CuttingPlanes.IsProof Γ ls) (last : Ineq.contra ∈ ls)
    (tail : Derivation true k H P B (Function.update N n (Node.cut L)) (n + 1) s) :
    Derivation true k H P B N n (s + ls.length + 1) := by
  let init := {a | Initial k H P B N n L a}
  have sem : IsSemanticRefutation init
      (fun i : Fin ls.reverse.length => {z | ls.reverse[i].Holds z}) :=
    (CuttingPlanes.isProof_iff_lineProof.mp pr).toSemanticRefutation
      (models := fun A => {z | A.Holds z}) ok
      (fun _ h => CuttingPlanes.rules_premises_length_le h)
      (fun _ h _ hp => CuttingPlanes.rules_sound h hp)
      last Ineq.not_holds_contra
  simpa only [List.length_reverse] using of_conditional_cp L (fun _ h => h) sem
    (A := fun i => ls.reverse[i]) (fun _ => rfl) tail

/-- An inequality available via its failure triangle can serve as an
initial inequality in a later conditional proof. -/
public theorem Readable.initial {L : Ineq (Bit I b)} (h : Readable P N n L)
    (target : Ineq (Bit I b)) : Initial k H P B N n target {z | L.Holds z} := by
  obtain ⟨i, hi, imp⟩ := h
  exact .inr (.inl ⟨i, hi, fun z hp _ => imp z hp⟩)

-- A three-line syntactic refutation that actually reads the negated
-- target, even when the target is a nonconstant comparison.
example {L : Ineq (Bit I b)} (prev : Readable P N n L)
    (tail : Derivation true k H P B (Function.update N n (Node.cut L)) (n + 1) s) :
    Derivation true k H P B N n (s + 3 + 1) := by
  classical
  let M := Ineq.contra - L
  have neg (z) : ¬ L.Holds z → M.Holds z := by
    have eq : M.lhs z + L.lhs z = 0 := by
      rw [← Ineq.lhs_add, show M + L = Ineq.contra by simp [M], Ineq.lhs_contra]
    unfold Ineq.Holds
    have b : M.bound = 1 - L.bound := by simp [M]
    omega
  have pr : CuttingPlanes.IsProof ({L, M} : Set _) [M + L, M, L] :=
    .add (.hyp (.hyp .nil (by simp)) (by simp)) (by simp) (by simp)
  have last : Ineq.contra ∈ [M + L, M, L] := by simp [M]
  refine Derivation.of_syntactic_cp L ?_ pr last tail
  intro A h
  rcases Set.mem_insert_iff.mp h with rfl | h
  · exact prev.initial _
  · obtain rfl := Set.mem_singleton_iff.mp h
    exact .inl fun z _ => neg z

/-- Direct binary semantic inference of an integer inequality from two
readable inequalities, without introducing a guarded refutation. -/
public theorem Link.cut {L₁ L₂ : Ineq (Bit I b)} (L : Ineq (Bit I b))
    (l : Readable P N n L₁) (r : Readable P N n L₂)
    (step : ∀ z, Holds P z → L₁.Holds z → L₂.Holds z → L.Holds z) :
    Link k H P B N n (Node.cut L) := by
  classical
  obtain ⟨i, hi, left⟩ := l
  obtain ⟨j, hj, right⟩ := r
  refine .inr ⟨i, hi, j, hj, fun z hp active => ?_⟩
  by_cases h : L₁.Holds z
  · exact .inr (right _ hp (fun h₂ => (active_cut _ _).mp active (step _ hp h h₂)))
  · exact .inl (left _ hp h)

/-- The finite repeated-exchange bound. Width is measured in base columns.
The bound on cited values is per address and table message. -/
private theorem size_common (surv : Survives H d) (hc : Cubic H)
    (scale : Nat.clog 2 (Fintype.card I) ≤ t) (room : 256 * factor conditional * (k + 1) * t ≤ d)
    (h : Closes conditional k H (1000 * Nat.clog 2 (Fintype.card I)) s) : 4 ^ t ≤ s * 3 ^ t := by
  classical
  obtain ⟨F, st, he⟩ := saturated surv
  have fa : 1 ≤ factor conditional := by cases conditional <;> decide
  have fk := Nat.mul_le_mul_right ((k + 1) * t) fa
  have big' : 256 * t ≤ d := le_trans (by nlinarith [Nat.zero_le (k * t)]) room
  have hn : 6 * t ≤ Fintype.card I := by
    by_contra! lt
    obtain ⟨x, hx⟩ := realizePattern st he univ (by rw [card_univ]; omega)
    exact (closes_iff conditional H k _).mp ⟨_, h⟩ ⟨x, fun j hj => hx.2.1 j hj (subset_univ _)⟩
  have hr : 3 ≤ t := by
    have le := (Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card I)).trans
      (Nat.pow_le_pow_right (by decide) scale)
    by_contra! hsmall
    have h3 := le.trans (Nat.pow_le_pow_right (by decide) (by omega : t ≤ 2))
    have ht : t = 0 := by omega
    rw [ht, pow_zero] at le
    refine (closes_iff conditional H k _).mp ⟨_, h⟩ ⟨fun _ => false, fun j hj => ?_⟩
    have := (hc.2.2 _ hj).symm.trans_le (card_le_univ _)
    omega
  have bd : Budget conditional I (1000 * Nat.clog 2 (Fintype.card I)) d k t := by
    refine ⟨hr, hn, rfl, scale, by omega, le_trans (by nlinarith) room, le_trans ?_ room⟩
    nlinarith [Nat.mul_le_mul_right (k * t) fa, Nat.mul_le_mul_left k hr, Nat.mul_le_mul_right t fa]
  obtain ⟨N, pr⟩ := h
  by_contra! small
  have cost : s < 2 ^ t := Cslib.ForMathlib.Nat.lt_pow_of_mul_pow_lt small (by decide)
  obtain ⟨M, hM, fail⟩ := tree st hc bd pr (by omega)
  obtain ⟨ρ, sm⟩ := switches ∅ (false, false) (by simp [scope]) M
    ((Nat.mul_le_mul_right _ hM).trans_lt small)
  exact fail _ sm (by simp [Ordered]) (by simp [Bank]) (by simp [scope]) (live_empty st he ρ)

/-- The finite repeated-exchange bound. Width is measured in base columns.
The bound on cited values is per address and table message. -/
public theorem size_bound (surv : Survives H d) (hc : Cubic H)
    (scale : Nat.clog 2 (Fintype.card I) ≤ t) (room : 256 * (k + 1) * t ≤ d)
    (h : Refutes k H (1000 * Nat.clog 2 (Fintype.card I)) s) : 4 ^ t ≤ s * 3 ^ t := by
  exact size_common (conditional := false) surv hc scale (by simpa [factor] using room) h

/-- Finite lower bound with arbitrary conditional certificates. -/
public theorem conditional_size_bound (surv : Survives H d) (hc : Cubic H)
    (scale : Nat.clog 2 (Fintype.card I) ≤ t) (room : 1536 * (k + 1) * t ≤ d)
    (h : ConditionalRefutes k H (1000 * Nat.clog 2 (Fintype.card I)) s) :
    4 ^ t ≤ s * 3 ^ t :=
  size_common (conditional := true) surv hc scale (by simpa [factor] using room) h

/-- Compare the address length with the exponential lower bound parameter
when the number of columns is at most a logarithmic factor larger. -/
public theorem scale_of_size {N c r a : ℕ} (hn : 2 ≤ N) (hc : 0 < c)
    (lower : a * c * (Nat.clog 2 N) ^ 2 ≤ N)
    (upper : N ≤ r * c * (Nat.log 2 N + 2)) : a * Nat.clog 2 N ≤ 3 * r := by
  let l := Nat.clog 2 N
  have pos : 0 < l := Nat.clog_pos (by decide) hn
  have bound : Nat.log 2 N + 2 ≤ 3 * l := by
    have := Nat.log_le_clog 2 N
    unfold l at *
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hc pos)
  calc
    c * l * (a * l) = a * c * l ^ 2 := by ring
    _ ≤ N := lower
    _ ≤ r * c * (Nat.log 2 N + 2) := upper
    _ ≤ r * c * (3 * l) := Nat.mul_le_mul_left _ bound
    _ = c * l * (3 * r) := by ring

open Filter

private theorem family (conditional : Bool) (k : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J),
      r ≤ Fintype.card I ∧
      Fintype.card I ≤ r * ((128 * factor conditional * (k + 1) + 1) * 10 ^ 10) *
        (Nat.log 2 (Fintype.card I) + 2) ∧
      Cubic H ∧ (¬ ∃ x, Cover H x) ∧ roundCG (roundCG (relaxation H)) = ∅ ∧
      (∃ s, Closes conditional k H (1000 * Nat.clog 2 (Fintype.card I)) s) ∧
      ∀ s, Closes conditional k H (1000 * Nat.clog 2 (Fintype.card I)) s → 2 ^ r ≤ s := by
  let c := (128 * factor conditional * (k + 1) + 1) * 10 ^ 10
  obtain ⟨m, hm⟩ := eventually_atTop.1
    (Nat.eventually_mul_pow_clog_le c 2 (by decide : 1 < 2))
  filter_upwards [eventually_ge_atTop (max 2 m)] with r hr
  obtain ⟨I, J, fi, H, hn, size, hc, nc, cg, _, d, surv, width⟩ :=
    coupled_flow_lift_family (128 * factor conditional * (k + 1)) r (by omega)
  have upper : Fintype.card I ≤ r * c * (Nat.log 2 (Fintype.card I) + 2) := by
    simpa only [c, Nat.mul_assoc] using size
  have scale : Nat.clog 2 (Fintype.card I) ≤ 3 * r := by
    simpa using scale_of_size (a := 1) (by omega) (by unfold c; positivity)
      (by simpa using hm (Fintype.card I) (by omega)) upper
  refine ⟨I, J, fi, H, hn, upper, hc, nc, cg, (closes_iff conditional H _ _).mpr nc, fun s pr => ?_⟩
  have room : 256 * factor conditional * (k + 1) * (3 * r) ≤ d := by
    apply le_trans _ width
    simp only [Nat.add_mul, Nat.mul_assoc]
    omega
  have lower := size_common surv hc scale room pr
  have le : 2 ^ r * 3 ^ (3 * r) ≤ 4 ^ (3 * r) := by
    rw [pow_mul, ← mul_pow, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  exact Nat.le_of_mul_le_mul_right (le.trans lower) (by positivity)

/-- For every fixed list budget there are arbitrarily large unsatisfiable
cubic systems whose switched lifts require direct exchange cost exponential
in the base column count divided by its logarithm. The CG upper bound
refers only to the base. Both directions of exchange may repeat without
a bound on the number of alternations. -/
public theorem coupled_flow_direct (k : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J),
      r ≤ Fintype.card I ∧
      Fintype.card I ≤ r * ((128 * (k + 1) + 1) * 10 ^ 10) *
        (Nat.log 2 (Fintype.card I) + 2) ∧
      Cubic H ∧ (¬ ∃ x, Cover H x) ∧ roundCG (roundCG (relaxation H)) = ∅ ∧
      (∃ s, Refutes k H (1000 * Nat.clog 2 (Fintype.card I)) s) ∧
      ∀ s, Refutes k H (1000 * Nat.clog 2 (Fintype.card I)) s → 2 ^ r ≤ s := by
  exact family false k

/-- Arbitrarily many uses of refutations under the negated target preserve
the exponential order at every fixed free list budget. Charged PCR
conversions allow any number of nonzero values, including at budget zero. The lift
admits refutations. Its costs are measured against the base column count,
and the two-round CG statement concerns the base alone. -/
public theorem coupled_flow_conditional (k : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J),
      r ≤ Fintype.card I ∧
      Fintype.card I ≤ r * ((768 * (k + 1) + 1) * 10 ^ 10) *
        (Nat.log 2 (Fintype.card I) + 2) ∧
      Cubic H ∧ (¬ ∃ x, Cover H x) ∧ roundCG (roundCG (relaxation H)) = ∅ ∧
      (∃ s, ConditionalRefutes k H (1000 * Nat.clog 2 (Fintype.card I)) s) ∧
      ∀ s, ConditionalRefutes k H (1000 * Nat.clog 2 (Fintype.card I)) s → 2 ^ r ≤ s := by
  exact family true k

end
end Cslib.Logic.PL.CoupledFlow.SwitchedIndex.Direct
