/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.GGM.Evaluation
public import CslibFrontier.Crypto.Computational.SubExp.Basic
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Simulator
public import CslibFrontier.Crypto.Primitives.PRG.NC0
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Crypto.Computational.GGM.Circuit
import CslibFrontier.Crypto.Computational.SubExp.Reduction
import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Reduction
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth

/-!
# Sub-exponential circuit privacy for point-and-permute Yao garbled circuits

Lifts the existing point-and-permute garbling scheme `PointPermute.scheme` and simulator
`PointPermute.simWord` (`CslibFrontier/Crypto/Primitives/Garbling/PointPermute.lean`,
`CslibFrontier/Crypto/Primitives/Garbling/PointPermute/Simulator.lean`) to concrete
and sub-exponential De Morgan circuit privacy (`CircuitIndistinguishableAt`,
`SubExpCircuitIndistinguishableWithExp`, `SubExpCircuitIndistinguishable`) from any
sub-exponential length-doubling PRG, and hence directly from `Cslib.Crypto.PRG.SubExpNC0PRG`.

Reusing `Garbling.advantage_realGame_simGame_le`, `PRF.advantage_label`,
`PointPermute.eval_prvView`, `PointPermute.eval_simWord`, `PointPermute.slotTweak_injective`, and
`GGM.ggm_multiQuery_advantage_le`:

1. **Bitwise affine-circuit wrapper**: because every gate of a valid conventional circuit has
   strictly distinct argument wires (`A g < B g`), at most one argument slot per gate targets wire
   `j` in `Garbling.hybridView`. Fixing all non-oracle coins, every bit of
   `toFixedBitString w (encPrvView (viewWord k _ (hybridView ...)))` is either a constant or a
   literal of one oracle reply bit, so wrapping a size-`S` distinguisher costs at most `2 * w + 1`
   De Morgan gates.
2. **Concrete and sub-exponential garbling privacy**: combining the `n + q` wire hybrids with
   `Q = 16 * q` non-adaptive GGM queries yields `circuitIndistinguishableAt_pointPermute_ggm` with
   explicit size loss `(2 * w + 1) + 16 * q * (k + 1) * ((k + 1) * C + 1)` and advantage loss
   `(n + q) * (k + 1) * (16 * q) * ε`, lifting to `SubExpCircuitIndistinguishableWithExp (d + 1)`
   and directly to `PRG.SubExpNC0PRG` alongside validity, scheme efficiency, and PPT simulation.

## Main definitions

* `Cslib.Crypto.Garbling.prvViewWidth`: exact encoded bit-length of `encPrvView (viewWord k _ V)`
  as a function of `(k, n, m, q)`.
* `Cslib.Crypto.Garbling.prvViewRealWordDist`, `Cslib.Crypto.Garbling.prvViewSimWordDist`:
  word-level real and simulated privacy view distributions for `PointPermute.scheme` encoded via
  `encPrvView`.

## Main results

* `Cslib.Crypto.Garbling.length_encPrvView_viewWord`: exact length formula `prvViewWidth` for
  encoded point-and-permute privacy views.
* `Cslib.Crypto.Garbling.circuitIndistinguishableAt_pointPermute_ggm`: concrete
  `CircuitIndistinguishableAt` simulation privacy of `PointPermute.scheme (GGM.eval gen)` with
  explicit De Morgan circuit-size and advantage loss.
* `Cslib.Crypto.Garbling.eventually_circuitIndistinguishableAt_pointPermute_ggm`,
  `Cslib.Crypto.Garbling.subExpCircuitIndistinguishableWithExp_pointPermute_ggm`,
  `Cslib.Crypto.Garbling.subExpCircuitIndistinguishable_pointPermute_ggm`: uniform-in-circuit and
  per-family sub-exponential circuit privacy from any `PRG.IsSubexponentiallySecure` length-doubling
  PRG of polynomial circuit complexity.
* `Cslib.Crypto.Garbling.pointPermute_nc0_isEfficient`,
  `Cslib.Crypto.Garbling.pointPermute_nc0_isPPTOn_simWord`,
  `Cslib.Crypto.Garbling.subExpCircuitIndistinguishable_pointPermute_of_subExpNC0PRG`:
  polynomial-time efficiency, PPT simulation, and sub-exponential circuit privacy of
  point-and-permute Yao garbled circuits from `PRG.SubExpNC0PRG`.

## References

* [A. C. Yao, *How to Generate and Exchange Secrets*][Yao1986]
* [O. Goldreich, S. Goldwasser, S. Micali, *How to construct random functions*][GGM1986]
* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021], Theorem 5.5 (p. 22, `arXiv:2008.09317v1`).

Built on `CslibFrontier/Crypto/Primitives/Garbling/Scheme.lean` (Karn Seth) and
`CslibFrontier/Foundations/Data/Nat/NthRootGrowth.lean` (Samuel Schlesinger, Olivia Daniels).
-/

public section

namespace Cslib.Crypto.Garbling

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto
open Cslib.Crypto.Garbling.PointPermute Cslib.Crypto.Garbling.ConventionalCircuit
open Cslib.Probability Turing.MultiTapeTM Filter Finset
open scoped BigOperators NNReal

/-! ### Bitwise constant-or-literal circuit wrapper -/

private def IsConstOrLit {N : ℕ} (φ : BitString N → Bool) : Prop :=
  (∃ b : Bool, ∀ z, φ z = b) ∨ (∃ (i : Fin N) (b : Bool), ∀ z, φ z = (b ^^ z i))

private theorem IsConstOrLit.complexity_le {N : ℕ} {φ : BitString N → Bool}
    (h : IsConstOrLit φ) : complexity interpretation (single φ) ≤ 1 := by
  rcases h with ⟨b, hb⟩ | ⟨i, b, hib⟩
  · rw [show φ = fun _ => b from funext hb]
    exact (Synthesis.const b).complexity_le
  · cases b
    · rw [show φ = fun z => z i from funext fun z => by simpa using hib z, complexity_single_proj]
      exact Nat.zero_le 1
    · rw [show φ = fun z => !z i from funext fun z => by simpa using hib z]
      exact (Synthesis.of_mem (s := inputs N) ⟨i, rfl⟩).not.complexity_le

private def IsBitwiseConstOrLit {N : ℕ} (L : BitString N → List Bool) (len : ℕ) : Prop :=
  (∀ z, (L z).length = len) ∧ ∀ idx < len, IsConstOrLit (fun z => (L z).getD idx false)

private theorem IsBitwiseConstOrLit.cast {N n m : ℕ} {L : BitString N → List Bool}
    (h : IsBitwiseConstOrLit L n) (heq : n = m) : IsBitwiseConstOrLit L m := heq ▸ h

private theorem isBitwiseConstOrLit_const {N : ℕ} (l : List Bool) :
    IsBitwiseConstOrLit (N := N) (fun _ => l) l.length :=
  ⟨fun _ => rfl, fun idx _ => Or.inl ⟨l.getD idx false, fun _ => rfl⟩⟩

private theorem isBitwiseConstOrLit_append {N n₁ n₂ : ℕ} {L₁ L₂ : BitString N → List Bool}
    (h₁ : IsBitwiseConstOrLit L₁ n₁) (h₂ : IsBitwiseConstOrLit L₂ n₂) :
    IsBitwiseConstOrLit (fun z => L₁ z ++ L₂ z) (n₁ + n₂) := by
  refine ⟨fun z => by simp [h₁.1 z, h₂.1 z], fun idx hidx => ?_⟩
  by_cases hlt : idx < n₁
  · have heq : (fun z => (L₁ z ++ L₂ z).getD idx false) = fun z => (L₁ z).getD idx false :=
      funext fun z => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [h₁.1 z]; exact hlt),
          ← List.getD_eq_getElem?_getD]
    rw [heq]
    exact h₁.2 idx hlt
  · have heq : (fun z => (L₁ z ++ L₂ z).getD idx false) = fun z => (L₂ z).getD (idx - n₁) false :=
      funext fun z => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [h₁.1 z]; omega),
          h₁.1 z, ← List.getD_eq_getElem?_getD]
    rw [heq]
    exact h₂.2 (idx - n₁) (by omega)

private theorem isBitwiseConstOrLit_flatten_ofFn {N c blk : ℕ}
    {L : Fin c → BitString N → List Bool} (h : ∀ i, IsBitwiseConstOrLit (L i) blk) :
    IsBitwiseConstOrLit (fun z => (List.ofFn fun i : Fin c => L i z).flatten) (c * blk) := by
  refine ⟨fun z => by simp [List.length_flatten, List.sum_ofFn, fun i => (h i).1 z],
    fun idx hidx => ?_⟩
  have hblk : 0 < blk := by
    by_contra h0
    simp only [not_lt, Nat.le_zero] at h0
    subst h0
    simp at hidx
  have hq : idx / blk < c := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hr : idx % blk < blk := Nat.mod_lt idx hblk
  have heq : (fun z => (List.ofFn fun i : Fin c => L i z).flatten.getD idx false) =
      fun z => (L ⟨idx / blk, hq⟩ z).getD (idx % blk) false := funext fun z => by
    have hrow := BitString.listRow_flatten_ofFn (fun i => L i z) (fun i => (h i).1 z)
      ⟨idx / blk, hq⟩
    have hbit := BitString.getD_listRow (width := blk) (row := idx / blk)
      (word := (List.ofFn fun i : Fin c => L i z).flatten) (i := idx % blk) hr
    rw [hrow] at hbit
    simpa only [Nat.mul_comm (idx / blk) blk, Nat.div_add_mod] using hbit.symm
  rw [heq]
  exact (h ⟨idx / blk, hq⟩).2 (idx % blk) hr

private theorem isBitwiseConstOrLit_delimit {N len : ℕ} {L : BitString N → List Bool}
    (h : IsBitwiseConstOrLit L len) :
    IsBitwiseConstOrLit (fun z => Cslib.Encoding.delimit (L z)) (2 * len + 1) := by
  refine ⟨fun z => by rw [Cslib.Encoding.length_delimit, h.1 z], fun idx hidx => ?_⟩
  by_cases hev : idx % 2 = 0
  · obtain ⟨q, rfl⟩ : ∃ q, idx = 2 * q := ⟨idx / 2, by omega⟩
    refine Or.inl ⟨decide (q < len), fun z => ?_⟩
    dsimp only
    rw [Turing.MultiTapeTM.getD_delimit_two_mul, h.1 z]
  · obtain ⟨q, rfl⟩ : ∃ q, idx = 2 * q + 1 := ⟨idx / 2, by omega⟩
    have hlt : q < len := by omega
    have heq : (fun z => (Cslib.Encoding.delimit (L z)).getD (2 * q + 1) false) =
        fun z => (L z).getD q false := funext fun z =>
      Turing.MultiTapeTM.getD_delimit_two_mul_add_one (L z) q
    rw [heq]
    exact h.2 q hlt

private theorem complexity_toFixedBitString_of_isBitwiseConstOrLit {N len w : ℕ}
    {L : BitString N → List Bool} (h : IsBitwiseConstOrLit L len) :
    complexity interpretation (fun z => toFixedBitString w (L z)) ≤ 2 * w + 1 := by
  have hdel := isBitwiseConstOrLit_delimit h
  refine (complexity_pi_le (I := interpretation) fun j z => toFixedBitString w (L z) j).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => 1) fun j _ => ?_).trans_eq (by simp)
  by_cases hj : j.val < 2 * len + 1
  · exact (hdel.2 j.val hj).complexity_le
  · have hconst : (fun z => toFixedBitString w (L z) j) = fun _ => false := funext fun z => by
      simp only [toFixedBitString, BitString.ofList, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by rw [hdel.1 z]; omega)]
      rfl
    rw [hconst]
    exact (Synthesis.const false).complexity_le

/-! ### Encoded view lengths and distributions -/

/-- Exact bit-length of `encPrvView (PointPermute.viewWord k (toCircuit f).topology V)` for a valid
circuit of shape `(n, m, q)` at security parameter `k`. -/
@[expose] def prvViewWidth (k n m q : ℕ) : ℕ :=
  let fnLen := 2 * (PointPermute.encHeader (k, n, m, q)).length + 1 +
    q * (2 * PointPermute.wireWidth n q + 4 * (k + 2))
  let inLen := n * (k + 2)
  (2 * fnLen + 1) + (2 * inLen + 1) + m

/-- Exact bit-length of an encoded point-and-permute privacy view `viewWord`. -/
theorem length_encPrvView_viewWord (k : ℕ) (f : ValidCircuit)
    (V : View (toCircuit f).topology (BitString (k + 1))) :
    (encPrvView (PointPermute.viewWord k (toCircuit f).topology V)).length =
      prvViewWidth k f.val.n f.val.m f.val.q := by
  have hgate (g : Fin (toCircuit f).size) :
      ((List.ofFn fun a => BitString.lowBits (wireWidth f.val.n (toCircuit f).size)
          (((toCircuit f).topology.wires g a).toNat + 1)).flatten ++
        (List.ofFn fun i : Fin (2 ^ (toCircuit f).topology.arity g) =>
          labelBits (V.table (rowOf _ g i))).flatten).length =
        2 * wireWidth f.val.n f.val.q + 4 * (k + 2) := by
    simp only [List.length_append, List.length_flatten, List.map_ofFn, List.sum_ofFn,
      Function.comp_def, BitString.length_lowBits, length_labelBits, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, arity_topology_toCircuit f g,
      size_toCircuit f]
    ring
  have hbody : (PointPermute.encodeBody k (toCircuit f).topology V.table).length =
      f.val.q * (2 * PointPermute.wireWidth f.val.n f.val.q + 4 * (k + 2)) := by
    rw [PointPermute.encodeBody, List.length_flatten, List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def, hgate]
    simp [size_toCircuit f]
  have hfn : (PointPermute.viewWord k (toCircuit f).topology V).fn.length =
      2 * (PointPermute.encHeader (k, f.val.n, f.val.m, f.val.q)).length + 1 +
        f.val.q * (2 * PointPermute.wireWidth f.val.n f.val.q + 4 * (k + 2)) := by
    simp only [PointPermute.viewWord, PointPermute.encodeFn, encFn,
      Turing.MultiTapeTM.encProd_apply, Turing.MultiTapeTM.encBits_apply, List.length_append,
      Cslib.Encoding.length_delimit, hbody, size_toCircuit f]
  have hin : (PointPermute.viewWord k (toCircuit f).topology V).input.length =
      f.val.n * (k + 2) := by
    simp [PointPermute.viewWord, List.length_flatten, List.sum_ofFn]
  have hout : (PointPermute.viewWord k (toCircuit f).topology V).decInfo.length = f.val.m := by
    simp [PointPermute.viewWord]
  simp only [encPrvView_apply, Turing.MultiTapeTM.encProd_apply, Turing.MultiTapeTM.encBits_apply,
    List.length_append, Cslib.Encoding.length_delimit, hfn, hin, hout, prvViewWidth]
  omega

/-- Word-level real privacy view distribution for `PointPermute.scheme family` encoded via
`encPrvView`. -/
@[expose] noncomputable def prvViewRealWordDist (family : List Bool → List Bool → List Bool)
    (k : ℕ) (f : ValidCircuit) (x : List Bool) : PMF (List Bool) :=
  (ProbComp.eval ((PointPermute.scheme family).prvView k ⟨f, x⟩)).map encPrvView

/-- Word-level simulated privacy view distribution for `PointPermute.simWord family` encoded via
`encPrvView`. -/
@[expose] noncomputable def prvViewSimWordDist (family : List Bool → List Bool → List Bool)
    (k : ℕ) (f : ValidCircuit) (x : List Bool) : PMF (List Bool) :=
  (ProbComp.eval (PointPermute.simWord family k (f.val.evalCirc x) (phiTopo.phi f))).map
    encPrvView

/-! ### Slot indexing and hybrid-view circuit bound -/

private noncomputable def slotBoolEquiv (f : ValidCircuit) :
    Slot (toCircuit f).topology × Bool ≃ Fin (16 * f.val.q) :=
  let eSlot : Slot (toCircuit f).topology ≃ Fin f.val.q × (Fin 4 × Fin 2) :=
    (Equiv.sigmaAssoc fun g : Fin (toCircuit f).size =>
      fun _ : Fin ((toCircuit f).topology.arity g) → Bool =>
        Fin ((toCircuit f).topology.arity g)).trans
    ((Equiv.sigmaCongr (finCongr (size_toCircuit f)) fun g =>
      (Equiv.sigmaEquivProdOfEquiv fun _ => finCongr (arity_topology_toCircuit f g)).trans
      ((PointPermute.rowIndexEquiv (arity_topology_toCircuit f g)).prodCongr (Equiv.refl _))).trans
    (Equiv.sigmaEquivProd _ _))
  let e8 : (Fin 4 × Fin 2) × Bool ≃ Fin 16 :=
    ((finProdFinEquiv (m := 4) (n := 2)).prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  ((eSlot.prodCongr (Equiv.refl Bool)).trans
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr e8))).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm f.val.q 16)))

private noncomputable def slotQueries (k : ℕ) (f : ValidCircuit) :
    Fin (16 * f.val.q) → BitString (k + 1) :=
  fun idx =>
    let p := (slotBoolEquiv f).symm idx
    Fin.cons p.2 (PointPermute.slotTweak (toCircuit f).topology k p.1)

private noncomputable def oracleOfVals (k : ℕ) (f : ValidCircuit)
    (vals : BitString (16 * f.val.q * (k + 1))) (p : Slot (toCircuit f).topology) :
    BitString (k + 1) × Bool :=
  (BitString.blocksEquiv vals (slotBoolEquiv f (p, false)),
   BitString.blocksEquiv vals (slotBoolEquiv f (p, true)) 0)

private theorem isBitwiseConstOrLit_labelBits_add_oracle (k : ℕ) (f : ValidCircuit)
    (c : BitString (k + 1) × Bool) (p : Slot (toCircuit f).topology) :
    IsBitwiseConstOrLit (fun vals : BitString (16 * f.val.q * (k + 1)) =>
      labelBits (c + oracleOfVals k f vals p)) (k + 2) := by
  refine ⟨fun _ => length_labelBits _, fun idx hidx => ?_⟩
  by_cases hlt : idx < k + 1
  · refine Or.inr ⟨finProdFinEquiv (slotBoolEquiv f (p, false), ⟨idx, hlt⟩), c.1 ⟨idx, hlt⟩,
      fun vals => ?_⟩
    dsimp only
    rw [labelBits_apply, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [hlt]), List.getElem?_ofFn, dite_eq_left hlt,
      Option.getD_some, Prod.fst_add, Pi.add_apply, Bool.add_eq_xor]
    rfl
  · obtain rfl : idx = k + 1 := by omega
    refine Or.inr ⟨finProdFinEquiv (slotBoolEquiv f (p, true), 0), c.2, fun vals => ?_⟩
    dsimp only
    rw [getD_labelBits, Prod.snd_add, Bool.add_eq_xor]
    rfl

private theorem isBitwiseConstOrLit_hybridRow (k : ℕ) (f : ValidCircuit)
    (F : BitString (k + 1) → BitString k → BitString (k + 1) × Bool)
    (x : Fin f.val.n → Bool) (j : ℕ)
    (key : Wire f.val.n (toCircuit f).size × Bool → BitString (k + 1))
    (perm : Wire f.val.n (toCircuit f).size → Bool)
    (R : Row (toCircuit f).topology → BitString (k + 1) × Bool)
    (r : Row (toCircuit f).topology) :
    IsBitwiseConstOrLit (fun vals : BitString (16 * f.val.q * (k + 1)) =>
      labelBits ((hybridView (toCircuit f) fullInterpretation F (slotTweak _ k) x j key perm R
        (oracleOfVals k f vals)).table r)) (k + 2) := by
  set a := activeColour (toCircuit f) fullInterpretation x perm
  let H vals := hybridView (toCircuit f) fullInterpretation F (slotTweak _ k) x j key perm R
    (oracleOfVals k f vals)
  change IsBitwiseConstOrLit (fun vals => labelBits ((H vals).table r)) (k + 2)
  by_cases hhid : IsHidden a j r
  · simpa only [H, hybridView, a, hhid, ↓reduceIte, length_labelBits] using
      isBitwiseConstOrLit_const (N := 16 * f.val.q * (k + 1)) (labelBits (R r))
  have harity := arity_topology_toCircuit f r.1
  let w0 := Fin.cast harity.symm 0
  let w1 := Fin.cast harity.symm 1
  let term w vals := if IsTarget a j r w then oracleOfVals k f vals ⟨r, w⟩
    else F (key ((toCircuit f).topology.wires r.1 w, r.2 w)) (slotTweak _ k ⟨r, w⟩)
  have hsum vals : (H vals).table r =
      plainRow (toCircuit f) fullInterpretation key perm r + (term w0 vals + term w1 vals) := by
    simpa only [H, hybridView, a, hhid, ↓reduceIte, term] using
      congrArg (plainRow (toCircuit f) fullInterpretation key perm r + ·)
        ((Fin.sum_congr' _ harity.symm).symm.trans (Fin.sum_univ_two _))
  have hneWire : ((toCircuit f).topology.wires r.1 w0).toNat ≠
      ((toCircuit f).topology.wires r.1 w1).toNat := by
    have hA := f.property.one_le_A (r.1.cast (size_toCircuit f))
    have hAB := f.property.A_lt_B (r.1.cast (size_toCircuit f))
    simp only [PointPermute.toNat_wires_toCircuit, w0, w1, Fin.val_cast, Fin.val_zero, Fin.val_one,
      List.getD_cons_zero, List.getD_cons_succ, topo] at hA hAB ⊢; omega
  have hsingle u v (hu : IsTarget a j r u) (hv : ¬ IsTarget a j r v)
      (huv : ∀ vals, term w0 vals + term w1 vals = term u vals + term v vals) :
      IsBitwiseConstOrLit (fun vals => labelBits ((H vals).table r)) (k + 2) := by
    simpa only [hsum, huv, term, ite_eq_left hu, ite_eq_right hv, add_assoc,
      add_comm (oracleOfVals k f _ ⟨r, u⟩)] using isBitwiseConstOrLit_labelBits_add_oracle k f
        (plainRow (toCircuit f) fullInterpretation key perm r +
          F (key ((toCircuit f).topology.wires r.1 v, r.2 v)) (slotTweak _ k ⟨r, v⟩)) ⟨r, u⟩
  by_cases ht0 : IsTarget a j r w0
  · exact hsingle w0 w1 ht0 (fun h => hneWire (ht0.2.trans h.2.symm)) fun _ => rfl
  · by_cases ht1 : IsTarget a j r w1
    · exact hsingle w1 w0 ht1 ht0 fun _ => add_comm _ _
    · simpa only [hsum, term, ite_eq_right ht0, ite_eq_right ht1, length_labelBits] using
        isBitwiseConstOrLit_const (N := 16 * f.val.q * (k + 1)) (labelBits _)

private theorem complexity_hybridView_le (k : ℕ) (f : ValidCircuit)
    (F : BitString (k + 1) → BitString k → BitString (k + 1) × Bool)
    (x : Fin f.val.n → Bool) (j : ℕ)
    (key : Wire f.val.n (toCircuit f).size × Bool → BitString (k + 1))
    (perm : Wire f.val.n (toCircuit f).size → Bool)
    (R : Row (toCircuit f).topology → BitString (k + 1) × Bool) :
    complexity interpretation (fun vals : BitString (16 * f.val.q * (k + 1)) =>
        toFixedBitString (prvViewWidth k f.val.n f.val.m f.val.q)
          (encPrvView (PointPermute.viewWord k (toCircuit f).topology
            (hybridView (toCircuit f) fullInterpretation F (slotTweak _ k) x j key perm R
              (oracleOfVals k f vals))))) ≤
      2 * prvViewWidth k f.val.n f.val.m f.val.q + 1 := by
  have hgate (g : Fin (toCircuit f).size) :=
    (isBitwiseConstOrLit_append (isBitwiseConstOrLit_const (N := 16 * f.val.q * (k + 1))
      (List.ofFn fun a => BitString.lowBits (wireWidth f.val.n (toCircuit f).size)
        (((toCircuit f).topology.wires g a).toNat + 1)).flatten)
      (isBitwiseConstOrLit_flatten_ofFn fun i : Fin (2 ^ (toCircuit f).topology.arity g) =>
        isBitwiseConstOrLit_hybridRow k f F x j key perm R (rowOf _ g i))).cast
      (show _ = 2 * wireWidth f.val.n f.val.q + 4 * (k + 2) by
        simp [arity_topology_toCircuit f g, size_toCircuit f]; omega)
  simpa only [encPrvView_apply, Turing.MultiTapeTM.encProd_apply, Turing.MultiTapeTM.encBits_apply,
    PointPermute.viewWord, PointPermute.encodeFn, PointPermute.encodeBody, encFn, hybridView] using
    complexity_toFixedBitString_of_isBitwiseConstOrLit (isBitwiseConstOrLit_append
      (isBitwiseConstOrLit_delimit (isBitwiseConstOrLit_append (isBitwiseConstOrLit_const _)
        (isBitwiseConstOrLit_flatten_ofFn hgate)))
      (isBitwiseConstOrLit_append (isBitwiseConstOrLit_const _) (isBitwiseConstOrLit_const _)))

/-! ### Concrete and sub-exponential garbling privacy -/

private theorem advantage_bind_swap_le {α β₁ β₂ : Type} (μ : PMF α) (ν₁ : PMF β₁) (ν₂ : PMF β₂)
    (p₁ : β₁ → α → PMF Bool) (p₂ : β₂ → α → PMF Bool) {b : ℝ≥0}
    (hb : ∀ a, Game.advantage (ν₁.bind (p₁ · a)) (ν₂.bind (p₂ · a)) ≤ b) :
    Game.advantage (ν₁.bind fun x => μ.bind (p₁ x)) (ν₂.bind fun x => μ.bind (p₂ x)) ≤ b := by
  rw [PMF.bind_comm ν₁, PMF.bind_comm ν₂]
  exact Game.advantage_bind_le_of_support _ _ _ fun a _ => hb a

private theorem prf_advantage_garbling_reduction_le {k sizeBound : ℕ}
    (G : PRG.Generator (BitString (k + 1)) (BitString (2 * (k + 1)))) {ε : ℝ≥0}
    (f : ValidCircuit) (x : Fin f.val.n → Bool)
    (D : Circuit signature (2 * prvViewWidth k f.val.n f.val.m f.val.q + 1) 1)
    (hD : D.size ≤ sizeBound)
    (hG : G.Secure (PRG.IsCircuitTest
      (sizeBound + (2 * prvViewWidth k f.val.n f.val.m f.val.q + 1) +
        16 * f.val.q * (k + 1) * ((k + 1) * complexity interpretation ⇑G + 1))) ε)
    (j : ℕ) :
    let F := PRF.label (GGM.evalBits G)
    let Dtyped : View (toCircuit f).topology (BitString (k + 1)) → ProbComp Bool := fun V =>
      pure (D.eval interpretation
        (toFixedBitString (prvViewWidth k f.val.n f.val.m f.val.q)
          (encPrvView (PointPermute.viewWord k (toCircuit f).topology V))) 0)
    PRF.advantage F
        (Garbling.reduction (toCircuit f) fullInterpretation F (slotTweak _ k) x Dtyped j) ≤
      ((k + 1 : ℕ) : ℝ≥0) * ((16 * f.val.q : ℕ) : ℝ≥0) * ε := by
  intro F Dtyped
  rw [PRF.advantage_label, PRF.advantage]
  have hq (g : BitString (k + 1) → BitString (k + 1)) (t : BitString k) :
      (PRF.labelQuery t).run (fun u => pure (g u)) = pure (PRF.label (fun _ : Unit => g) () t) := by
    simp [PRF.labelQuery, PRF.label]
  simp only [PRF.realExperiment, PRF.idealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbOracleComp.run_simulate, hq, Garbling.eval_run_reduction, Dtyped, ProbComp.eval_pure]
  refine advantage_bind_swap_le _ _ _ _ _ fun key => ?_
  refine advantage_bind_swap_le _ _ _ _ _ fun perm => ?_
  refine advantage_bind_swap_le _ _ _ _ _ fun R => ?_
  let viewBit (vals : BitString (16 * f.val.q * (k + 1))) := D.eval interpretation
    (toFixedBitString _ (encPrvView (PointPermute.viewWord k _ (hybridView (toCircuit f)
      fullInterpretation F (slotTweak _ k) x j key perm R (oracleOfVals k f vals))))) 0
  have hview (g : BitString (k + 1) → BitString (k + 1)) :
      (fun p => PRF.label (fun _ : Unit => g) () (slotTweak (toCircuit f).topology k p)) =
        oracleOfVals k f ((BitString.blocksEquiv (m := 16 * f.val.q) (k := k + 1)).symm
          fun i => g (slotQueries k f i)) :=
    funext fun p => by simp [oracleOfVals, slotQueries, PRF.label]
  simpa only [hview, PMF.map, Function.comp_def, viewBit] using
    GGM.ggm_multiQuery_advantage_le G hG (slotQueries k f) viewBit
      ((complexity_comp_le _ (single fun z => D.eval interpretation z 0)).trans <|
        (Nat.add_le_add (complexity_hybridView_le k f F x j key perm R)
          ((complexity_le_of_computes D
            (Circuit.computes_single_iff.mpr fun _ => rfl)).trans hD)).trans_eq
          (Nat.add_comm _ _))

/-- **Concrete circuit privacy of point-and-permute Yao garbled circuits**: when `gen` realizes a
length-doubling PRG `G` on `(k + 1)`-bit seeds and `8 * f.val.q ≤ 2 ^ k`, `PointPermute.scheme`
with `GGM.eval gen` is `CircuitIndistinguishableAt` from `PointPermute.simWord` with explicit
De Morgan circuit-size overhead `(2 * w + 1) + 16 * q * (k + 1) * ((k + 1) * C + 1)` and
advantage loss `(n + q) * (k + 1) * (16 * q) * ε`. -/
theorem circuitIndistinguishableAt_pointPermute_ggm {k sizeBound : ℕ}
    (G : PRG.Generator (BitString (k + 1)) (BitString (2 * (k + 1))))
    {gen : List Bool → List Bool}
    (hgen : ∀ s : BitString (k + 1), gen (List.ofFn s) = List.ofFn (G s))
    {ε : ℝ≥0} (f : ValidCircuit) (hk : 8 * f.val.q ≤ 2 ^ k)
    {x : List Bool} (hx : x.length = f.val.n)
    (hG : G.Secure (PRG.IsCircuitTest
      (sizeBound + (2 * prvViewWidth k f.val.n f.val.m f.val.q + 1) +
        16 * f.val.q * (k + 1) * ((k + 1) * complexity interpretation ⇑G + 1))) ε) :
    CircuitIndistinguishableAt (prvViewWidth k f.val.n f.val.m f.val.q) sizeBound
      (((f.val.n + f.val.q : ℕ) : ℝ≥0) * ((k + 1 : ℕ) : ℝ≥0) * ((16 * f.val.q : ℕ) : ℝ≥0) * ε)
      (prvViewRealWordDist (GGM.eval gen) k f x)
      (prvViewSimWordDist (GGM.eval gen) k f x) := by
  have hatLevel : PRF.atLevel (GGM.eval gen) (k + 1) = GGM.evalBits G := by
    funext key q
    rw [PRF.atLevel, ← GGM.ofFn_ggmEvalBits_eq_eval G hgen key q, BitString.ofList_ofFn]
  have hevalX : BitString.ofList f.val.m (f.val.evalCirc x) =
      (toCircuit f).eval fullInterpretation (BitString.ofList f.val.n x) := by
    conv_lhs => rw [← BitString.ofFn_ofList hx, ← ConventionalCircuit.eval_toCircuit f]
    rw [BitString.ofList_ofFn]
  rw [prvViewRealWordDist, prvViewSimWordDist, PointPermute.eval_prvView _ k f hx,
    PointPermute.eval_simWord _ k f (f.val.evalCirc x), hatLevel, hevalX, PMF.map_comp,
    PMF.map_comp]
  refine ⟨fun bs hbs => ?_, fun bs hbs => ?_, fun D hD => ?_⟩
  · obtain ⟨g, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
    exact (length_encPrvView_viewWord k f _).le
  · obtain ⟨V, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
    exact (length_encPrvView_viewWord k f V).le
  · let Dtyped : View (toCircuit f).topology (BitString (k + 1)) → ProbComp Bool := fun V =>
      pure (D.eval interpretation (toFixedBitString _ (encPrvView (PointPermute.viewWord k _ V))) 0)
    have hadv := Garbling.advantage_realGame_simGame_le (toCircuit f) fullInterpretation
      (PRF.label (GGM.evalBits G)) (slotTweak _ k) (PointPermute.slotTweak_injective k f hk)
      (BitString.ofList f.val.n x) Dtyped
    simp only [circuitDistinguishingAdvantage, realGame, simGame, Dtyped, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind] at hadv ⊢
    exact hadv.trans <| (Finset.sum_le_sum fun j _ =>
      prf_advantage_garbling_reduction_le G f (BitString.ofList f.val.n x) D hD hG j).trans_eq
      (by simp [size_toCircuit f, mul_assoc])

private theorem prvViewWidth_le_of_sum_le {k n m q cap : ℕ} (h : n + m + q ≤ cap) :
    prvViewWidth k n m q ≤ 4 * (8 * k + 15 * cap + 12) + 2 * (cap * (2 * (k + cap) + 4 * (k + 2))) +
      2 * (cap * (k + 2)) + cap + 10 := by
  have hhdr : (PointPermute.encHeader (k, n, m, q)).length ≤ 8 * k + 4 * n + 2 * m + q + 7 := by
    simp only [PointPermute.encHeader, Turing.MultiTapeTM.encProd_apply,
      Turing.MultiTapeTM.encUnary_apply, List.length_append, Cslib.Encoding.length_delimit,
      List.length_replicate]
    omega
  have hww : PointPermute.wireWidth n q ≤ n + q := Nat.size_le.mpr Nat.lt_two_pow_self
  have hq : q * (2 * PointPermute.wireWidth n q + 4 * (k + 2)) ≤
      cap * (2 * (k + cap) + 4 * (k + 2)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hn : n * (k + 2) ≤ cap * (k + 2) := Nat.mul_le_mul_right _ (by omega)
  dsimp only [prvViewWidth]
  omega

/-- **Uniform-in-circuit sub-exponential privacy of point-and-permute Yao garbled circuits**:
from any `PRG.IsSubexponentiallySecure` length-doubling generator family `G` of polynomial circuit
complexity realized on words by `gen`, and any polynomially bounded circuit-size cap `cap`,
eventually for all `m ^ (d + 1) ≤ k` and ALL valid circuits `f` with `n + m + q ≤ cap k` and
valid inputs `x`, `PointPermute.scheme (GGM.eval gen)` is `(2 ^ m, (2 ^ m)⁻¹)`-indistinguishable
from `PointPermute.simWord (GGM.eval gen)`. -/
theorem eventually_circuitIndistinguishableAt_pointPermute_ggm
    {G : ∀ k, PRG.Generator (BitString k) (BitString (2 * k))}
    {gen : List Bool → List Bool}
    (hgen : ∀ k (s : BitString k), gen (List.ofFn s) = List.ofFn (G k s))
    {d : ℕ} (hG : PRG.IsSubexponentiallySecure G d)
    (hsize : PolynomiallyBounded fun k => complexity interpretation ⇑(G k))
    {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap) :
    ∀ᶠ k in atTop, ∀ m : ℕ, m ^ (d + 1) ≤ k → ∀ (f : ValidCircuit) (x : List Bool),
      f.val.n + f.val.m + f.val.q ≤ cap k → x.length = f.val.n →
      CircuitIndistinguishableAt (prvViewWidth k f.val.n f.val.m f.val.q) (2 ^ m) ((2 : ℝ≥0) ^ m)⁻¹
        (prvViewRealWordDist (GGM.eval gen) k f x)
        (prvViewSimWordDist (GGM.eval gen) k f x) := by
  let wBound (k : ℕ) : ℕ := 4 * (8 * k + 15 * cap k + 12) +
    2 * (cap k * (2 * (k + cap k) + 4 * (k + 2))) + 2 * (cap k * (k + 2)) + cap k + 10
  let ov (k : ℕ) : ℕ := (2 * wBound k + 1) +
    16 * cap k * (k + 1) * ((k + 1) * complexity interpretation ⇑(G (k + 1)) + 1) +
    cap k * (k + 1) * (16 * cap k) + 8 * cap k
  have hovPoly : PolynomiallyBounded ov := by
    have hsize1 : PolynomiallyBounded fun k => complexity interpretation ⇑(G (k + 1)) :=
      hsize.comp (g := fun k => k + 1) (by fun_prop)
    dsimp only [ov, wBound]
    fun_prop
  have hG1 : ∀ᶠ k in atTop, ∀ M : ℕ, M ^ d ≤ k + 1 →
      (G (k + 1)).Secure (PRG.IsCircuitTest (2 ^ M)) ((2 : ℝ≥0) ^ M)⁻¹ :=
    (tendsto_add_atTop_nat 1).eventually hG
  obtain ⟨C, e, hCe⟩ := polynomiallyBounded_iff_le.mp hovPoly
  have hroot : ∀ᶠ k in atTop, ov k ≤ 2 ^ Nat.nthRoot (d + 1) k :=
    (Nat.eventually_mul_pow_le_two_pow_nthRoot (Nat.succ_pos d) C e).mono fun k hk =>
      (hCe k).trans hk
  have hshift := Cslib.ForMathlib.Nat.eventually_mul_add_pow_le d 2 2
  filter_upwards [hG1, hroot, hshift] with k hGk hkov hkshift m hm f x hfc hx
  have hktw : 8 * cap k ≤ 2 ^ k :=
    (show 8 * cap k ≤ ov k by dsimp only [ov]; omega).trans
      (hkov.trans (Nat.pow_le_pow_right (by omega) (Nat.nthRoot_le_self (Nat.succ_pos d) k)))
  let r := max m (Nat.nthRoot (d + 1) k)
  have hrpow : r ^ (d + 1) ≤ k := by
    rcases le_total m (Nat.nthRoot (d + 1) k) with hle | hle
    · simpa only [r, max_eq_right hle] using Nat.pow_nthRoot_le (Or.inl (Nat.succ_pos d).ne')
    · simpa only [r, max_eq_left hle] using hm
  have hM : (2 * r + 2) ^ d ≤ k + 1 := (hkshift r hrpow).trans (Nat.le_succ k)
  have hov_r : ov k ≤ 2 ^ r := hkov.trans (Nat.pow_le_pow_right (by omega) (le_max_right m _))
  have hwle : prvViewWidth k f.val.n f.val.m f.val.q ≤ wBound k := prvViewWidth_le_of_sum_le hfc
  have hqcap : f.val.q ≤ cap k := by omega
  have hnqcap : f.val.n + f.val.q ≤ cap k := by omega
  have hovTerm : (2 * prvViewWidth k f.val.n f.val.m f.val.q + 1) +
      16 * f.val.q * (k + 1) * ((k + 1) * complexity interpretation ⇑(G (k + 1)) + 1) ≤ 2 ^ r := by
    have h2 : 16 * f.val.q * (k + 1) * ((k + 1) * complexity interpretation ⇑(G (k + 1)) + 1) ≤
        16 * cap k * (k + 1) * ((k + 1) * complexity interpretation ⇑(G (k + 1)) + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hqcap))
    dsimp only [ov] at hov_r
    omega
  have hlossTerm : (f.val.n + f.val.q) * (k + 1) * (16 * f.val.q) ≤ 2 ^ r := by
    have h1 : (f.val.n + f.val.q) * (k + 1) * (16 * f.val.q) ≤ cap k * (k + 1) * (16 * cap k) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hnqcap) (Nat.mul_le_mul_left 16 hqcap)
    dsimp only [ov] at hov_r
    omega
  obtain ⟨hsz, hadv⟩ := subexp_budget_absorb (r := r) (le_max_left m _) hovTerm hlossTerm
  have hsec : (G (k + 1)).Secure (PRG.IsCircuitTest
      (2 ^ m + (2 * prvViewWidth k f.val.n f.val.m f.val.q + 1) +
        16 * f.val.q * (k + 1) * ((k + 1) * complexity interpretation ⇑(G (k + 1)) + 1)))
      ((2 : ℝ≥0) ^ (2 * r + 2))⁻¹ :=
    (hGk (2 * r + 2) hM).of_admissible fun _ ⟨φ, hφ, hEq⟩ => ⟨φ, hφ.trans (by omega), hEq⟩
  refine (circuitIndistinguishableAt_pointPermute_ggm (G (k + 1)) (hgen (k + 1)) f
    ((Nat.mul_le_mul_left 8 hqcap).trans hktw) hx hsec).mono le_rfl ?_
  simpa only [Nat.cast_mul, mul_assoc] using hadv

/-- **Sub-exponential circuit privacy of point-and-permute Yao garbled circuits** at reciprocal
exponent `d + 1` for any polynomially bounded circuit family `f : ℕ → ValidCircuit` and valid
inputs `x`. -/
theorem subExpCircuitIndistinguishableWithExp_pointPermute_ggm
    {G : ∀ k, PRG.Generator (BitString k) (BitString (2 * k))}
    {gen : List Bool → List Bool}
    (hgen : ∀ k (s : BitString k), gen (List.ofFn s) = List.ofFn (G k s))
    {d : ℕ} (hG : PRG.IsSubexponentiallySecure G d)
    (hsize : PolynomiallyBounded fun k => complexity interpretation ⇑(G k))
    (f : ℕ → ValidCircuit) (x : ℕ → List Bool)
    (hf : PolynomiallyBounded fun k => (f k).val.n + (f k).val.m + (f k).val.q)
    (hx : ∀ k, (x k).length = (f k).val.n) :
    SubExpCircuitIndistinguishableWithExp (d + 1)
      (fun k => prvViewWidth k (f k).val.n (f k).val.m (f k).val.q)
      (fun k => prvViewRealWordDist (GGM.eval gen) k (f k) (x k))
      (fun k => prvViewSimWordDist (GGM.eval gen) k (f k) (x k)) := by
  refine ⟨Nat.succ_pos d, fun k bs hbs => ?_, fun k bs hbs => ?_, ?_⟩
  · dsimp only at hbs
    rw [prvViewRealWordDist, PointPermute.eval_prvView _ k (f k) (hx k), PMF.map_comp] at hbs
    obtain ⟨g, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
    exact (length_encPrvView_viewWord k (f k) _).le
  · dsimp only at hbs
    rw [prvViewSimWordDist, PointPermute.eval_simWord _ k (f k), PMF.map_comp] at hbs
    obtain ⟨V, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
    exact (length_encPrvView_viewWord k (f k) V).le
  · filter_upwards [eventually_circuitIndistinguishableAt_pointPermute_ggm hgen hG hsize hf]
      with k hk m hm
    exact hk m hm (f k) (x k) le_rfl (hx k)

/-- Existential-exponent sub-exponential circuit privacy of point-and-permute Yao garbled circuits
from any `PRG.IsSubexponentiallySecure` length-doubling generator of polynomial circuit size. -/
theorem subExpCircuitIndistinguishable_pointPermute_ggm
    {G : ∀ k, PRG.Generator (BitString k) (BitString (2 * k))}
    {gen : List Bool → List Bool}
    (hgen : ∀ k (s : BitString k), gen (List.ofFn s) = List.ofFn (G k s))
    {d : ℕ} (hG : PRG.IsSubexponentiallySecure G d)
    (hsize : PolynomiallyBounded fun k => complexity interpretation ⇑(G k))
    (f : ℕ → ValidCircuit) (x : ℕ → List Bool)
    (hf : PolynomiallyBounded fun k => (f k).val.n + (f k).val.m + (f k).val.q)
    (hx : ∀ k, (x k).length = (f k).val.n) :
    SubExpCircuitIndistinguishable
      (fun k => prvViewWidth k (f k).val.n (f k).val.m (f k).val.q)
      (fun k => prvViewRealWordDist (GGM.eval gen) k (f k) (x k))
      (fun k => prvViewSimWordDist (GGM.eval gen) k (f k) (x k)) :=
  (subExpCircuitIndistinguishableWithExp_pointPermute_ggm hgen hG hsize f x hf hx).subExp

/-! ### Instantiation from `PRG.SubExpNC0PRG` -/

/-- `PointPermute.scheme (GGM.eval G.doublingWord)` is an efficient (polynomial-time) garbling
scheme over valid conventional circuits. -/
theorem pointPermute_nc0_isEfficient (G : PRG.NC0PRGFamily) :
    (PointPermute.scheme (GGM.eval G.doublingWord)).IsEfficient encValidCircuit :=
  PointPermute.scheme_isEfficient
    (GGM.computableInPolyTime_eval G.computableInPolyTime_doublingWord)

/-- `PointPermute.simWord (GGM.eval G.doublingWord)` runs in uniform strict PPT. -/
theorem pointPermute_nc0_isPPTOn_simWord (G : PRG.NC0PRGFamily) :
    IsPPTOn (encProd encUnary (encProd encBits encValidTopo)) encPrvView
      (fun (k, y, t) => PointPermute.simWord (GGM.eval G.doublingWord) k y t) :=
  PointPermute.isPPTOn_simWord
    (GGM.computableInPolyTime_eval G.computableInPolyTime_doublingWord)

/-- **Sub-exponential circuit privacy of point-and-permute Yao garbled circuits from
`PRG.SubExpNC0PRG`**: for every polynomially bounded family of valid circuits `f` and valid inputs
`x`, the real garbled view of `PointPermute.scheme (GGM.eval G.doublingWord)` is
`SubExpCircuitIndistinguishable` from the PPT simulator `PointPermute.simWord`. -/
theorem subExpCircuitIndistinguishable_pointPermute_of_subExpNC0PRG {G : PRG.NC0PRGFamily}
    (hG : PRG.SubExpNC0PRG G) (f : ℕ → ValidCircuit) (x : ℕ → List Bool)
    (hf : PolynomiallyBounded fun k => (f k).val.n + (f k).val.m + (f k).val.q)
    (hx : ∀ k, (x k).length = (f k).val.n) :
    SubExpCircuitIndistinguishable
      (fun k => prvViewWidth k (f k).val.n (f k).val.m (f k).val.q)
      (fun k => prvViewRealWordDist (GGM.eval G.doublingWord) k (f k) (x k))
      (fun k => prvViewSimWordDist (GGM.eval G.doublingWord) k (f k) (x k)) := by
  obtain ⟨_, _, hsec⟩ := hG.exists_isSubexponentiallySecure_doublingGen
  exact subExpCircuitIndistinguishable_pointPermute_ggm
    (fun k s => (G.ofFn_doublingGen k s).symm) hsec
    G.polynomiallyBounded_complexity_doublingGen f x hf hx

end Cslib.Crypto.Garbling
