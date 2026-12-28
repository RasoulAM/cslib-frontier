/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.FieldOps.Algebra
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.PolyTime

/-!
# Executable represented-ring and represented-field arithmetic and Lagrange interpolation

Executable arithmetic operations (`Cslib.FieldOps`) on a raw carrier `α` representing a commutative
ring or finite field, shared across represented-field sum-check, Galois-ring interpolation, and
modular polynomial interpolation. Pure ring and Lagrange algebra lives in
`CslibFrontier/Computability/PolyTime/FieldOps/Algebra.lean`; this umbrella re-exports it and adds:

* **Polynomial-time certificates** (`FieldOps.IsPolyTime`) for all operations and for pointwise and
  coefficient-list Lagrange interpolation.
* **Totalized `ZMod p` instantiation** (`FieldOps.zmodOps`): executable operations on `ℕ` modulo
  `max p 1` (`p - 1 + 1`), lawful for `[NeZero p]` / `[Fact p.Prime]` and polynomial-time in unary.

## Main definitions

* `Cslib.FieldOps.encBinOpArgs`, `Cslib.FieldOps.IsPolyTime`.
* `Cslib.FieldOps.zmodOps`.

## Main results

* `Cslib.FieldOps.IsPolyTime.decide_ne_norm_zero`, `Cslib.FieldOps.IsPolyTime.lagrangeEval`,
  `Cslib.FieldOps.IsPolyTime.interp`.
* `Cslib.FieldOps.zmodOps_ringLawful`, `Cslib.FieldOps.zmodOps_lawful`,
  `Cslib.FieldOps.zmodOps_isPolyTime`.
-/

public section

namespace Cslib

open Finset Turing.MultiTapeTM

namespace FieldOps

/-! ### Polynomial-time certificates for `FieldOps` -/

/-- Encoding of a parameterized binary-operation input `(s, a, b)` as
`encProd encπ (encProd encα encα)`: framed parameter, framed first operand, and unframed second
operand. -/
abbrev encBinOpArgs {π α : Type} (encπ : π ↪ List Bool) (encα : α ↪ List Bool) :
    π × α × α ↪ List Bool :=
  encProd encπ (encProd encα encα)

/-- Polynomial-time certificate for a parameterized family `ops : π → FieldOps α`, together with
a parameter-only polynomial bound on the encoded lengths of `norm`, `add`, `sub`, and `mul` outputs
(the operations feeding fold accumulators and verifier step outputs; `zero` and `one` are already
bounded in `(encπ s).length` by `zero_pt` and `one_pt`). -/
structure IsPolyTime {π α : Type} (ops : π → FieldOps α)
    (encπ : π ↪ List Bool) (encα : α ↪ List Bool) : Prop where
  /-- `zero` is polynomial-time computable from the parameter. -/
  zero_pt : ComputableInPolyTime (fun s => (ops s).zero) encπ encα
  /-- `one` is polynomial-time computable from the parameter. -/
  one_pt : ComputableInPolyTime (fun s => (ops s).one) encπ encα
  /-- `norm` is polynomial-time computable. -/
  norm_pt : ComputableInPolyTime (fun t : π × α => (ops t.1).norm t.2) (encProd encπ encα) encα
  /-- `inv` is polynomial-time computable. -/
  inv_pt : ComputableInPolyTime (fun t : π × α => (ops t.1).inv t.2) (encProd encπ encα) encα
  /-- `add` is polynomial-time computable. -/
  add_pt : ComputableInPolyTime (fun t : π × α × α => (ops t.1).add t.2.1 t.2.2)
    (encBinOpArgs encπ encα) encα
  /-- `sub` is polynomial-time computable. -/
  sub_pt : ComputableInPolyTime (fun t : π × α × α => (ops t.1).sub t.2.1 t.2.2)
    (encBinOpArgs encπ encα) encα
  /-- `mul` is polynomial-time computable. -/
  mul_pt : ComputableInPolyTime (fun t : π × α × α => (ops t.1).mul t.2.1 t.2.2)
    (encBinOpArgs encπ encα) encα
  /-- `node` is polynomial-time computable from the parameter and a unary index. -/
  node_pt : ComputableInPolyTime (fun t : π × ℕ => (ops t.1).node t.2) (encProd encπ encUnary) encα
  /-- Uniform polynomial bound in `(encπ s).length` on encoded outputs of `norm`, `add`, `sub`,
  and `mul`. -/
  elemBound : ∃ B : π → ℕ, PolyBounded (fun s => (encπ s).length) B ∧
    (∀ s a, (encα ((ops s).norm a)).length ≤ B s) ∧
    (∀ s a b, (encα ((ops s).add a b)).length ≤ B s) ∧
    (∀ s a b, (encα ((ops s).sub a b)).length ≤ B s) ∧
    (∀ s a b, (encα ((ops s).mul a b)).length ≤ B s)

namespace IsPolyTime

open ComputableInPolyTime

private lemma foldlOp {π α γ : Type} {encπ : π ↪ List Bool} {encα : α ↪ List Bool}
    {encIn : γ ↪ List Bool} {s : γ → π} {init : γ → α} {ls : γ → List α}
    {op : π → α → α → α} {B : π → ℕ}
    (hs : ComputableInPolyTime s encIn encπ)
    (hinit : ComputableInPolyTime init encIn encα)
    (hls : ComputableInPolyTime ls encIn (encList encα))
    (hop : ComputableInPolyTime (fun t : π × α × α => op t.1 t.2.1 t.2.2)
      (encBinOpArgs encπ encα) encα)
    (hB : PolyBounded (fun p => (encπ p).length) B)
    (hle : ∀ p a b, (encα (op p a b)).length ≤ B p) :
    ComputableInPolyTime (fun x => (ls x).foldl (op (s x)) (init x)) encIn encα :=
  foldlWithInput_of_bounded_growth (encA := encα) (encL := encList encα)
    hinit ⟨hls, by polytime, inferInstance, inferInstance⟩
    (growth := fun x => B (s x))
    ⟨hB.comp hs.polyBounded_length, fun x _ a _ => (hle (s x) _ a).trans (Nat.le_add_left _ _)⟩

variable {π α γ : Type} {ops : π → FieldOps α} {encπ : π ↪ List Bool} {encα : α ↪ List Bool}
  {encIn : γ ↪ List Bool}

/-- Compositional polynomial-time certificate for `FieldOps.listProd`. -/
theorem listProd (h : IsPolyTime ops encπ encα) {s : γ → π} {ls : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hls : ComputableInPolyTime ls encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).listProd (ls x)) encIn encα := by
  obtain ⟨_, hB, _, _, _, hmul_le⟩ := h.elemBound
  exact foldlOp (op := fun p => (ops p).mul) hs (h.one_pt.comp hs) hls h.mul_pt hB hmul_le

private lemma foldlAdd (h : IsPolyTime ops encπ encα) {s : γ → π} {ls : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hls : ComputableInPolyTime ls encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ls x).foldl (ops (s x)).add (ops (s x)).zero) encIn encα := by
  obtain ⟨_, hB, _, hadd_le, _, _⟩ := h.elemBound
  exact foldlOp (op := fun p => (ops p).add) hs (h.zero_pt.comp hs) hls h.add_pt hB hadd_le

/-- Compositional polynomial-time certificate for `FieldOps.zero`. -/
theorem zero (h : IsPolyTime ops encπ encα) {s : γ → π}
    (hs : ComputableInPolyTime s encIn encπ) :
    ComputableInPolyTime (fun x => (ops (s x)).zero) encIn encα := h.zero_pt.comp hs

/-- Compositional polynomial-time certificate for `FieldOps.one`. -/
theorem one (h : IsPolyTime ops encπ encα) {s : γ → π}
    (hs : ComputableInPolyTime s encIn encπ) :
    ComputableInPolyTime (fun x => (ops (s x)).one) encIn encα := h.one_pt.comp hs

/-- Compositional polynomial-time certificate for `FieldOps.norm`. -/
theorem norm (h : IsPolyTime ops encπ encα) {s : γ → π} {a : γ → α}
    (hs : ComputableInPolyTime s encIn encπ) (ha : ComputableInPolyTime a encIn encα) :
    ComputableInPolyTime (fun x => (ops (s x)).norm (a x)) encIn encα := h.norm_pt.comp (hs.prod ha)

/-- Compositional polynomial-time certificate for `FieldOps.inv`. -/
theorem inv (h : IsPolyTime ops encπ encα) {s : γ → π} {a : γ → α}
    (hs : ComputableInPolyTime s encIn encπ) (ha : ComputableInPolyTime a encIn encα) :
    ComputableInPolyTime (fun x => (ops (s x)).inv (a x)) encIn encα := h.inv_pt.comp (hs.prod ha)

/-- Compositional polynomial-time certificate for `FieldOps.add`. -/
theorem add (h : IsPolyTime ops encπ encα) {s : γ → π} {a b : γ → α}
    (hs : ComputableInPolyTime s encIn encπ) (ha : ComputableInPolyTime a encIn encα)
    (hb : ComputableInPolyTime b encIn encα) :
    ComputableInPolyTime (fun x => (ops (s x)).add (a x) (b x)) encIn encα :=
  h.add_pt.comp (g := fun x => (s x, a x, b x)) (by polytime)

/-- Compositional polynomial-time certificate for `FieldOps.sub`. -/
theorem sub (h : IsPolyTime ops encπ encα) {s : γ → π} {a b : γ → α}
    (hs : ComputableInPolyTime s encIn encπ) (ha : ComputableInPolyTime a encIn encα)
    (hb : ComputableInPolyTime b encIn encα) :
    ComputableInPolyTime (fun x => (ops (s x)).sub (a x) (b x)) encIn encα :=
  h.sub_pt.comp (g := fun x => (s x, a x, b x)) (by polytime)

/-- Compositional polynomial-time certificate for `FieldOps.mul`. -/
theorem mul (h : IsPolyTime ops encπ encα) {s : γ → π} {a b : γ → α}
    (hs : ComputableInPolyTime s encIn encπ) (ha : ComputableInPolyTime a encIn encα)
    (hb : ComputableInPolyTime b encIn encα) :
    ComputableInPolyTime (fun x => (ops (s x)).mul (a x) (b x)) encIn encα :=
  h.mul_pt.comp (g := fun x => (s x, a x, b x)) (by polytime)

/-- Compositional polynomial-time certificate for `FieldOps.node`. -/
theorem node (h : IsPolyTime ops encπ encα) {s : γ → π} {u : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encπ) (hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun x => (ops (s x)).node (u x)) encIn encα := h.node_pt.comp (hs.prod hu)

attribute [local fun_prop] listGetD_dyn listProd foldlAdd
  zero one norm inv add sub mul node

/-- Compositional polynomial-time certificate for deciding whether a normalized `FieldOps`
element differs from the normalized zero element. -/
theorem decide_ne_norm_zero [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {a : γ → α} (hs : ComputableInPolyTime s encIn encπ)
    (ha : ComputableInPolyTime a encIn encα) :
    ComputableInPolyTime (fun x =>
      !decide ((ops (s x)).norm (a x) = (ops (s x)).norm (ops (s x)).zero)) encIn encBool := by
  have _ := decide_eq' (h.norm hs ha) (h.norm hs (h.zero hs))
  polytime

/-- Compositional polynomial-time certificate for `FieldOps.lagrangeEval`. -/
theorem lagrangeEval (h : IsPolyTime ops encπ encα)
    {s : γ → π} {D : γ → ℕ} {z : γ → α} {ys : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hD : ComputableInPolyTime D encIn encUnary)
    (hz : ComputableInPolyTime z encIn encα)
    (hys : ComputableInPolyTime ys encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).lagrangeEval (D x) (z x) (ys x)) encIn encα := by
  polytime [FieldOps.lagrangeEval]

/-- Compositional polynomial-time certificate for `FieldOps.padd`. -/
theorem padd (h : IsPolyTime ops encπ encα) {s : γ → π} {P Q : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hP : ComputableInPolyTime P encIn (encList encα))
    (hQ : ComputableInPolyTime Q encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).padd (P x) (Q x)) encIn (encList encα) := by
  have hmax : ComputableInPolyTime (fun x => max (P x).length (Q x).length) encIn encUnary :=
    (unary_add' hP.length_list' (unary_sub' hQ.length_list' hP.length_list')).of_enc_eq
      fun x => by
        congr 1
        omega
  exact listTabulate hmax (by polytime)

/-- Compositional polynomial-time certificate for `FieldOps.psmul`. -/
theorem psmul (h : IsPolyTime ops encπ encα) {s : γ → π} {c : γ → α} {P : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hc : ComputableInPolyTime c encIn encα)
    (hP : ComputableInPolyTime P encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).psmul (c x) (P x)) encIn (encList encα) := by
  polytime [FieldOps.psmul]

/-- Compositional polynomial-time certificate for `FieldOps.pmulLinear`. -/
theorem pmulLinear (h : IsPolyTime ops encπ encα) {s : γ → π} {v : γ → α} {P : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hv : ComputableInPolyTime v encIn encα)
    (hP : ComputableInPolyTime P encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).pmulLinear (v x) (P x)) encIn (encList encα) := by
  polytime [FieldOps.pmulLinear]

/-- Compositional polynomial-time certificate for `FieldOps.peval`. -/
theorem peval (h : IsPolyTime ops encπ encα) {s : γ → π} {P : γ → List α} {z : γ → α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hP : ComputableInPolyTime P encIn (encList encα))
    (hz : ComputableInPolyTime z encIn encα) :
    ComputableInPolyTime (fun x => (ops (s x)).peval (P x) (z x)) encIn encα := by
  obtain ⟨B, hB, _, hadd_le, _, _⟩ := h.elemBound
  simp only [FieldOps.peval, List.foldr_eq_foldl_reverse]
  exact foldlWithInput_of_bounded_growth (encA := encα) (encL := encList encα)
    (step := fun x acc a => (ops (s x)).add a ((ops (s x)).mul (z x) acc))
    (by polytime) ⟨listReverseWithInput hP, by polytime, inferInstance, inferInstance⟩
    ⟨hB.comp hs.polyBounded_length,
      fun x _ a _ => (hadd_le (s x) a _).trans (Nat.le_add_left _ _)⟩

/-- Compositional polynomial-time certificate for `FieldOps.basisDen`. -/
theorem basisDen (h : IsPolyTime ops encπ encα) {s : γ → π} {v : γ → List α} {i : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encπ)
    (hv : ComputableInPolyTime v encIn (encList encα))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (ops (s x)).basisDen (v x) (i x)) encIn encα := by
  obtain ⟨B, hB, _, _, _, hmul_le⟩ := h.elemBound
  unfold FieldOps.basisDen
  refine foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (step := fun x d j => if j = i x then d
      else (ops (s x)).mul d
        ((ops (s x)).sub ((v x).getD (i x) (ops (s x)).zero) ((v x).getD j (ops (s x)).zero)))
    (by polytime) ⟨range.comp hv.length_list', by polytime, inferInstance, inferInstance⟩
    ⟨hB.comp hs.polyBounded_length, fun x d j _ => ?_⟩
  split_ifs
  · exact Nat.le_add_right _ _
  · exact (hmul_le (s x) d _).trans (Nat.le_add_left _ _)

attribute [local fun_prop] padd psmul pmulLinear basisDen

/-- Compositional polynomial-time certificate for `FieldOps.basisNum`. -/
theorem basisNum (h : IsPolyTime ops encπ encα) {s : γ → π} {v : γ → List α} {i : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encπ)
    (hv : ComputableInPolyTime v encIn (encList encα))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (ops (s x)).basisNum (v x) (i x)) encIn (encList encα) := by
  obtain ⟨B, hB, _, _, hsub_le, _⟩ := h.elemBound
  let B' (x : γ) : ℕ := B (s x) + (encα (ops (s x)).one).length
  have hB' : PolyBounded (fun x => (encIn x).length) B' :=
    (hB.comp hs.polyBounded_length).add (h.one_pt.comp hs).polyBounded_length
  unfold FieldOps.basisNum
  refine (foldlWith_spec (encA := encUnary) (encL := encList encUnary) (par := fun x => x)
    (step := fun x P j => if j = i x then P
      else (ops (s x)).pmulLinear ((v x).getD j (ops (s x)).zero) P)
    id' (range.comp hv.length_list') (by polytime) (by polytime)
    (fun x consumed P => P.length ≤ consumed.length + 1 ∧ ∀ c ∈ P, (encα c).length ≤ B' x)
    (fun x => ⟨by simp, by simp [B']⟩)
    (fun x consumed P j _ hP => by
      refine ⟨?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]
        split_ifs
        · omega
        · rw [length_pmulLinear]
          omega
      · split_ifs
        · exact hP.2
        · intro c hc
          obtain ⟨_, _, rfl⟩ := List.mem_map.1 hc
          exact (hsub_le (s x) _ _).trans (Nat.le_add_right _ _))
    (size := fun x => ((v x).length + 1) * (2 * B' x + 1)) (by growth_poly)
    (fun x consumed P hpre hP => by
      have hlen : consumed.length ≤ (v x).length := by simpa using hpre.length_le
      exact (length_encList_le encα P hP.2).trans
        (Nat.mul_le_mul_right _ (by omega)))).1

attribute [local fun_prop] basisNum

/-- Compositional polynomial-time certificate for `FieldOps.interp`. -/
theorem interp (h : IsPolyTime ops encπ encα) {s : γ → π} {v y : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hv : ComputableInPolyTime v encIn (encList encα))
    (hy : ComputableInPolyTime y encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).interp (v x) (y x)) encIn (encList encα) := by
  obtain ⟨B, hB, _, hadd_le, _, _⟩ := h.elemBound
  have hB' : PolyBounded (fun x => (encIn x).length) (fun x => B (s x)) :=
    hB.comp hs.polyBounded_length
  unfold FieldOps.interp
  refine (foldlWith_spec (encA := encUnary) (encL := encList encUnary) (par := fun x => x)
    (step := fun x P i => (ops (s x)).padd P ((ops (s x)).psmul
      ((ops (s x)).mul ((y x).getD i (ops (s x)).zero)
        ((ops (s x)).inv ((ops (s x)).basisDen (v x) i)))
      ((ops (s x)).basisNum (v x) i)))
    id' (range.comp hv.length_list') (const []) (by polytime)
    (fun x _ P => P.length ≤ (v x).length + 1 ∧ ∀ c ∈ P, (encα c).length ≤ B (s x))
    (fun x => ⟨by simp, by simp⟩)
    (fun x _ P _ _ hP => ⟨by
      rw [length_padd, length_psmul]
      refine max_le hP.1 ?_
      rw [length_basisNum]
      split_ifs <;> omega,
      fun c hc => (ops (s x)).mem_padd_closed (P := fun a => (encα a).length ≤ B (s x))
        (hadd_le (s x)) _ _ hc⟩)
    (size := fun x => ((v x).length + 1) * (2 * B (s x) + 1)) (by growth_poly)
    (fun x _ P _ hP => (length_encList_le encα P hP.2).trans
      (Nat.mul_le_mul_right _ hP.1))).1

end IsPolyTime

/-! ### Totalized `ZMod p` instantiation -/

/-- Executable `FieldOps ℕ` for `ZMod p`, totalized modulo `max p 1` (`p - 1 + 1`) with `node = id`
and multiplicative inverse by unary search in `0, …, p - 1`. -/
@[expose] def zmodOps (p : ℕ) : FieldOps ℕ :=
  let m := p - 1 + 1
  { zero := 0
    one := 1 % m
    norm a := a % m
    inv a := ((List.range p).find? fun k => decide ((a * k) % p = 1 % p)).elim 0 id
    add a b := (a + b) % m
    sub a b := (a % m + (m - b % m)) % m
    mul a b := (a * b) % m
    node := id }

private theorem mod_posMod_le (p a : ℕ) : a % (p - 1 + 1) ≤ p := by
  have := Nat.mod_lt a (by omega : 0 < p - 1 + 1)
  omega

/-- Ring-homomorphism correctness of `zmodOps p` into `ZMod p` for every nonzero modulus `p`. -/
theorem zmodOps_ringLawful {p : ℕ} [NeZero p] :
    (zmodOps p).RingLawful (Nat.cast : ℕ → ZMod p) := by
  have hp : p - 1 + 1 = p := Nat.sub_add_cancel (NeZero.pos p)
  refine
    { toRing_zero := Nat.cast_zero
      toRing_one := by simp [zmodOps, hp]
      toRing_norm := fun a => by simp [zmodOps, hp]
      toRing_add := fun a b => by simp [zmodOps, hp]
      toRing_sub := fun a b => by
        simp only [zmodOps, hp, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_sub_mod_eq_neg]
        ring
      toRing_mul := fun a b => by simp [zmodOps, hp] }

/-- Field correctness of `zmodOps p` into `ZMod p` for every prime `p`. -/
theorem zmodOps_lawful {p : ℕ} [Fact p.Prime] :
    (zmodOps p).Lawful (Nat.cast : ℕ → ZMod p) p := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  refine
    { toRingLawful := zmodOps_ringLawful
      norm_eq_iff := fun a b => by
        simp only [zmodOps, hsub, ZMod.natCast_eq_natCast_iff']
      toField_inv := fun {a} ha => ?_
      toField_node_zero := Nat.cast_zero
      toField_node_one := Nat.cast_one
      node_injOn := fun u hu v hv huv => ?_ }
  · let pred (k : ℕ) : Bool := decide ((a * k) % p = 1 % p)
    have hk₀_ok : pred ((a : ZMod p)⁻¹).val = true := by
      rw [decide_eq_true_iff, ← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, Nat.cast_one,
        ZMod.natCast_zmod_val, mul_inv_cancel₀ ha]
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1
      (List.find?_isSome.2 ⟨_, List.mem_range.2 (ZMod.val_lt _), hk₀_ok⟩)
    have hmul : (a : ZMod p) * (k : ZMod p) = 1 := by
      rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
      exact of_decide_eq_true (List.find?_some (p := pred) hk)
    change ((((List.range p).find? pred).elim 0 id : ℕ) : ZMod p) = (a : ZMod p)⁻¹
    rw [hk, Option.elim_some, id_eq]
    exact mul_left_cancel₀ ha (hmul.trans (mul_inv_cancel₀ ha).symm)
  · simp only [Finset.coe_range, Set.mem_Iio] at hu hv
    simpa only [zmodOps, id_eq, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using
      (ZMod.natCast_eq_natCast_iff' u v p).1 huv

/-- Polynomial-time certificate for `zmodOps` in unary. -/
theorem zmodOps_isPolyTime : FieldOps.IsPolyTime zmodOps encUnary encUnary := by
  open ComputableInPolyTime in
  refine
    { zero_pt := const 0
      one_pt := by polytime [zmodOps]
      norm_pt := by polytime [zmodOps]
      inv_pt := by
        dsimp only [zmodOps]
        exact optionElimWithInput (findWithInput (range.comp (fst _ _)) (by fun_prop))
          (const 0) (by fun_prop)
      add_pt := by polytime [zmodOps, encBinOpArgs]
      sub_pt := by polytime [zmodOps, encBinOpArgs]
      mul_pt := by polytime [zmodOps, encBinOpArgs]
      node_pt := snd _ _
      elemBound := ⟨id, polyBounded id',
        fun p a => by simpa [zmodOps, encUnary_apply] using mod_posMod_le p a,
        fun p a b => by simpa [zmodOps, encUnary_apply] using mod_posMod_le p (a + b),
        fun p a b => by simpa [zmodOps, encUnary_apply] using mod_posMod_le p _,
        fun p a b => by simpa [zmodOps, encUnary_apply] using mod_posMod_le p (a * b)⟩ }

end FieldOps

end Cslib
