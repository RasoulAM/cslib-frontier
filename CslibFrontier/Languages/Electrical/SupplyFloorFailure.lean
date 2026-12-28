/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.IntervalSign
public import CslibFrontier.Languages.Electrical.SupplyFloor
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.List.GetD

/-!
# A supply that a load can bring down to its floor

The refutation counterpart of `CslibFrontier.Languages.Electrical.SupplyFloor`. A certificate gives
**one** load within the limits of a `SupplyLoad` that, from a start at rest, brings the voltage down
to the floor in a finite time (`Netlist.DropsToFloor`), so the supply does not hold up
(`Netlist.DropsToFloor.not_holdsUp`).

## The certificate

It lists the trajectory: a sequence of pieces (`SupplyPiece`), on each of which **every node
potential and branch current is a polynomial of time** with rational coefficients. The current of
the load is one of these polynomials, so the load need not be constant between its steps. The pieces
solve the circuit equations exactly, not approximately. This is possible since a load may follow any
function of time: one may choose a smooth curve of states and read off the current that it takes.
There is therefore no simulation error to bound, and no condition on the circuit such as stability.
The kernel checks (`SupplyFailureCert.check`)

* that both `c` and `c.withClamp p q` are well formed (`Netlist.check`), so no source of `c` refers
  to the new clamp port, and that the load limits are well formed (`SupplyLoad.check`);
* the circuit equations of each piece, as identities of coefficient lists;
* that the voltage is nonnegative on each piece (and positive on its interior) and the load stays
  within its limits, `minCurrent ≤ w` and `(w - maxCurrent) v ≤ maxPower`, as polynomials that are
  nonnegative on an interval (`Cslib.RealRoot.nonnegOn`);
* that the charges and fluxes agree where two pieces meet, and with those of a rest state at a
  positive voltage at the start;
* that the voltage is at or below the floor at a stated time within the last piece.

## What a failure means

The load of the certificate is defined on a bounded time interval. What it does later does not
matter, since the voltage has already been at the floor. `Netlist.HoldsUp` asks for trajectories on
infinitely many intervals between increasing times, which need not tend to infinity; the proof of
`Netlist.DropsToFloor.not_holdsUp` cuts the last piece into infinitely many.

The load is chosen to do harm. A real converter with the same greatest power may never draw its
current in this way. A rejected certificate says nothing.

## Main definitions

* `Cslib.Electrical.Netlist.IsDrop`, `Cslib.Electrical.Netlist.DropsToFloor`: the failure.
* `Cslib.Electrical.SupplyFailureCert`, `Cslib.Electrical.SupplyFailureCert.check`: the certificate.

## Main results

* `Cslib.Electrical.Netlist.DropsToFloor.not_holdsUp`: a supply that fails does not hold up.
* `Cslib.Electrical.SupplyFailureCert.dropsToFloor_of_check`: soundness.
* `Cslib.Electrical.SupplyFailureCert.check_eq_false`: a failure and an accepted `SupplyFloorCert`
  exclude each other.
-/

public section

open Set Matrix Polynomial Mathlib.Tactic.Matrix Cslib.LinearAlgebra Cslib.RealRoot

namespace Cslib.Electrical

namespace Netlist

variable {c : Netlist} {p q : ℕ} {L : SupplyLoad} {u : Fin c.inputs → ℝ}

variable (c p q L u) in
/-- **A load within its limits that brings the supply down to the floor**: from a start at rest, a
trajectory on finitely many intervals `[τ k, τ (k + 1)]`, `k ≤ n`, with a load `w k` that may jump
between them, whose voltage from `p` to `q` is at most the floor at a time `t < τ (n + 1)`. The
arguments are those of `HoldsUp`. -/
@[expose] def IsDrop (n : ℕ) (τ : ℕ → ℝ) (w : ℕ → ℝ → ℝ) (φ : ℕ → ℝ → Fin c.nodes → ℝ)
    (i : ℕ → ℝ → Fin (c.withClamp p q).branches.length → ℝ) : Prop :=
  (∀ k ≤ n, τ k < τ (k + 1)) ∧ c.IsRestStart p q L u (φ 0 (τ 0)) (i 0 (τ 0)) ∧
    (∀ k ≤ n, c.IsLoadedTrajectoryOn p q u (w k) (φ k) (i k) (Icc (τ k) (τ (k + 1)))) ∧
    (∀ k < n, (c.withClamp p q).stored (φ (k + 1) (τ (k + 1))) (i (k + 1) (τ (k + 1))) =
      (c.withClamp p q).stored (φ k (τ (k + 1))) (i k (τ (k + 1)))) ∧
    (∀ k ≤ n, ∀ t ∈ Icc (τ k) (τ (k + 1)),
      L.Admits (potential (φ k t) p - potential (φ k t) q) (w k t)) ∧
    ∃ t ∈ Ico (τ n) (τ (n + 1)), potential (φ n t) p - potential (φ n t) q ≤ L.floor

variable (c p q L u) in
/-- **Some load within its limits brings the supply down to the floor**, from a start at rest and in
a finite time (`Netlist.IsDrop`). -/
@[expose] def DropsToFloor : Prop := ∃ n τ w φ i, c.IsDrop p q L u n τ w φ i

/-- Finitely many increasing times and a time `t` in the last interval extend to an infinite
sequence whose later intervals divide what is left of the last one after `t`. -/
private theorem exists_strictMono_extend {n : ℕ} {τ : ℕ → ℝ} (hτ : ∀ k ≤ n, τ k < τ (k + 1))
    {t : ℝ} (ht : t ∈ Ico (τ n) (τ (n + 1))) :
    ∃ σ : ℕ → ℝ, StrictMono σ ∧ (∀ k ≤ n, σ k = τ k) ∧ t ≤ σ (n + 1) ∧
      ∀ k > n, σ k ∈ Icc (τ n) (τ (n + 1)) := by
  obtain ⟨h₁, h₂⟩ := ht
  set b := τ (n + 1)
  let σ (k : ℕ) : ℝ := if k ≤ n then τ k else b - (b - t) / 2 / ((k - n : ℕ) : ℝ)
  have hσ {k} (hk : n < k) : σ k = b - (b - t) / 2 / ((k - n : ℕ) : ℝ) := ite_eq_right hk.not_ge
  have hpos : 0 < (b - t) / 2 := by linarith
  have hge {k} (hk : n < k) : t < σ k ∧ σ k < b := by
    have hk' : (1 : ℝ) ≤ ((k - n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - n)
    have := div_le_self hpos.le hk'
    have := div_pos hpos (zero_lt_one.trans_le hk')
    rw [hσ hk]
    constructor <;> linarith
  refine ⟨σ, strictMono_nat_of_lt_succ fun k => ?_, fun k hk => ite_eq_left hk,
    (hge n.lt_succ_self).1.le, fun k hk => ⟨h₁.trans (hge hk).1.le, (hge hk).2.le⟩⟩
  rcases lt_trichotomy k n with hk | rfl | hk
  · simpa only [σ, ite_eq_left hk.le, ite_eq_left (Nat.succ_le_iff.2 hk)] using hτ k hk.le
  · exact (ite_eq_left le_rfl).trans_lt (h₁.trans_lt (hge k.lt_succ_self).1)
  · rw [hσ hk, hσ (hk.trans k.lt_succ_self)]
    refine sub_lt_sub_left (div_lt_div_of_pos_left hpos ?_ ?_) b
    · exact_mod_cast (by omega : 0 < k - n)
    · exact_mod_cast (by omega : k - n < k + 1 - n)

/-- **A trajectory down to the floor, continued to infinitely many intervals**, as `HoldsUp` asks
for. The intervals after the one with the number `n` are parts of it. -/
theorem IsDrop.exists_extension {n : ℕ} {τ : ℕ → ℝ} {w : ℕ → ℝ → ℝ} {φ : ℕ → ℝ → Fin c.nodes → ℝ}
    {i : ℕ → ℝ → Fin (c.withClamp p q).branches.length → ℝ} (h : c.IsDrop p q L u n τ w φ i) :
    ∃ σ : ℕ → ℝ, StrictMono σ ∧ (∀ k ≤ n, σ k = τ k) ∧
      (∀ k, Icc (σ k) (σ (k + 1)) ⊆ Icc (τ (min k n)) (τ (min k n + 1))) ∧
      (∀ k, (c.withClamp p q).stored (φ (min (k + 1) n) (σ (k + 1)))
          (i (min (k + 1) n) (σ (k + 1))) =
        (c.withClamp p q).stored (φ (min k n) (σ (k + 1))) (i (min k n) (σ (k + 1)))) ∧
      ∃ t ∈ Icc (σ n) (σ (n + 1)), potential (φ n t) p - potential (φ n t) q ≤ L.floor := by
  obtain ⟨hτ, -, -, hs, -, t, ht, hv⟩ := h
  obtain ⟨σ, hσ, hστ, htσ, hσn⟩ := exists_strictMono_extend hτ ht
  refine ⟨σ, hσ, hστ, fun k => ?_, fun k => ?_, t, ⟨(hστ n le_rfl).trans_le ht.1, htσ⟩, hv⟩
  · rcases lt_trichotomy k n with hk | rfl | hk
    · rw [min_eq_left hk.le, hστ k hk.le, hστ (k + 1) hk]
    · rw [min_self, hστ k le_rfl]
      exact Icc_subset_Icc_right (hσn _ k.lt_succ_self).2
    · rw [min_eq_right hk.le]
      exact Icc_subset_Icc (hσn k hk).1 (hσn _ (hk.trans k.lt_succ_self)).2
  · rcases lt_or_ge k n with hk | hk
    · simpa only [min_eq_left hk.le, min_eq_left (Nat.succ_le_iff.2 hk), hστ (k + 1) hk]
        using hs k hk
    · rw [min_eq_right hk, min_eq_right (hk.trans k.le_succ)]

/-- **A supply that a load brings down to the floor does not hold up.** -/
theorem DropsToFloor.not_holdsUp (h : c.DropsToFloor p q L u) : ¬c.HoldsUp p q L u := fun H => by
  obtain ⟨n, τ, w, φ, i, h⟩ := h
  obtain ⟨σ, hσ, hστ, hsub, hs, t, ht, hv⟩ := h.exists_extension
  obtain ⟨-, h₀, hφ, -, hw, -⟩ := h
  have hfl := H σ (fun k => w (min k n)) (fun k => φ (min k n)) (fun k => i (min k n)) hσ
    (by simpa only [Nat.zero_min, hστ 0 n.zero_le] using h₀)
    (fun k => Netlist.IsTrajectoryOn.mono (hφ _ (min_le_right k n)) (hsub k)) hs
    (fun k s hs => hw _ (min_le_right k n) s (hsub k hs)) n t ht
  simp only [min_self] at hfl
  exact hfl.not_ge hv

end Netlist

/-! ### The certificate -/

/-- One piece of a trajectory whose potentials and currents are polynomials of time. -/
structure SupplyPiece where
  /-- The duration `h` of the piece, in seconds. -/
  duration : ℚ
  /-- The node potentials, then the branch currents, that of the load last. Each is the list of
  coefficients of a polynomial in `s = (t - a) / h`, constant first, where the piece starts at the
  time `a`. -/
  unknowns : List (List ℚ)
  deriving Inhabited

namespace SupplyPiece

/-- The polynomial `∑ a_j z_j`, for the entries `(j, a_j)` of a sparse row and the polynomials
`z`. -/
@[expose] def combine (row : List (ℕ × ℚ)) (z : List (List ℚ)) : List ℚ :=
  row.foldr (fun e l => CoeffList.add (CoeffList.smul e.2 (z.getD e.1 [])) l) []

variable (P : SupplyPiece) (c : Netlist) (p q : ℕ) (L : SupplyLoad) (u : List ℚ)

/-- The current of the load. -/
@[expose] def load : List ℚ := P.unknowns.getD (c.nodes + c.branches.length) []

/-- The voltage at the load. -/
@[expose] def voltage : List ℚ := combine (vSparse c.nodes p q) P.unknowns

/-- The circuit equations `(E z)' = h (F z + G u + b)`, with the current of the load as the last
input. -/
@[expose] def solves : Bool :=
  let c' := c.withClamp p q
  let src := c'.sourceList fun j => if j < c.inputs then u.getD j 0 else 0
  (List.range c'.size).all fun r =>
    CoeffList.deriv (combine (c'.eSparse.getD r []) P.unknowns) =
      CoeffList.smul P.duration (CoeffList.add (combine (c'.fSparse.getD r []) P.unknowns)
        (CoeffList.add [src.getD r 0] (CoeffList.smul (c'.gEntry r c.inputs) (P.load c))))

/-- Whether the piece solves the circuit equations with a nonnegative voltage (positive on the
interior of the piece) and a load within its limits. -/
@[expose] def check : Bool :=
  0 < P.duration && P.unknowns.length ≤ (c.withClamp p q).size && P.solves c p q u &&
    nonnegOn (P.voltage c p q) 0 (some 1) &&
    nonnegOn (CoeffList.sub (P.load c) [L.minCurrent]) 0 (some 1) &&
    nonnegOn (CoeffList.sub [L.maxPower] (CoeffList.mul (CoeffList.sub (P.load c) [L.maxCurrent])
      (P.voltage c p q))) 0 (some 1)

/-- Whether the charges and fluxes at the end of `P` are those at the start of `P'`. -/
@[expose] def joins (P' : SupplyPiece) : Bool :=
  P.unknowns.length ≤ (c.withClamp p q).size && (c.withClamp p q).eSparse.all fun e =>
    evalAt (combine e P.unknowns) 1 = evalAt (combine e P'.unknowns) 0

end SupplyPiece

/-- An untrusted certificate of `Netlist.DropsToFloor`. -/
structure SupplyFailureCert where
  /-- The constant load current of the rest state at the start. -/
  current : ℚ
  /-- The potentials and currents of that rest state. -/
  rest : List ℚ
  /-- The pieces of the trajectory. -/
  pieces : List SupplyPiece
  /-- The time at which the voltage is at or below the floor, as a fraction of the last piece. -/
  time : ℚ

namespace SupplyFailureCert

/-- The rest state at the start, as a piece with constant potentials and currents. -/
@[expose] def restPiece (cert : SupplyFailureCert) : SupplyPiece := ⟨1, cert.rest.map fun a => [a]⟩

/-- Piece `k` of the trajectory. -/
@[expose] def piece (cert : SupplyFailureCert) (k : ℕ) : SupplyPiece := cert.pieces.getD k default

/-- Whether `cert` is accepted for the circuit `c` with constant input values `u` and the load `L`
from node `p` to node `q`. Both `c` and `c.withClamp p q` must be well formed (so no source of `c`
refers to the new clamp port), `L` must be well formed (`SupplyLoad.check`), and the rest state must
start at a positive voltage (`0 < c.nodeVoltage cert.rest p q`). -/
@[expose] def check (cert : SupplyFailureCert) (c : Netlist) (p q : ℕ) (L : SupplyLoad)
    (u : List ℚ) : Bool :=
  let n := cert.pieces.length - 1
  c.check && (c.withClamp p q).check && L.check && 0 < c.nodeVoltage cert.rest p q &&
    L.minCurrent ≤ cert.current && cert.current ≤ L.peak && 0 ≤ cert.time && cert.time < 1 &&
    evalAt ((cert.piece n).voltage c p q) cert.time ≤ L.floor &&
    c.isSteadyAt p q u cert.current cert.rest && cert.restPiece.joins c p q (cert.piece 0) &&
    (List.range n).all (fun k => (cert.piece k).joins c p q (cert.piece (k + 1))) &&
    !cert.pieces.isEmpty && cert.pieces.all (·.check c p q L u)

end SupplyFailureCert

/-! ### Soundness -/

namespace SupplyPiece

variable {P : SupplyPiece} {c : Netlist} {p q : ℕ} {L : SupplyLoad} {u : List ℚ}

/-- The values of the unknowns at `s`. -/
private noncomputable def values (P : SupplyPiece) (n : ℕ) (s : ℝ) : Fin n → ℝ := fun j =>
  aeval s (ofCoeffList (P.unknowns.getD j []))

private theorem aeval_combine {n : ℕ} (h : P.unknowns.length ≤ n) (s : ℝ) :
    ∀ row : List (ℕ × ℚ), aeval s (ofCoeffList (combine row P.unknowns)) =
      ∑ j : Fin n, ((sparseGet row j : ℚ) : ℝ) * P.values n s j
  | [] => by simp [combine, ofCoeffList_nil]
  | e :: row => by
    have hone : (e.2 : ℝ) * aeval s (ofCoeffList (P.unknowns.getD e.1 [])) =
        ∑ j : Fin n, ((sparseGet [e] j : ℚ) : ℝ) * P.values n s j := by
      by_cases he : e.1 < n
      · rw [Finset.sum_eq_single ⟨e.1, he⟩]
        · simp [sparseGet_cons, values]
        · intro j _ hj
          simp [sparseGet_cons, show e.1 ≠ j from fun h => hj (Fin.ext h.symm)]
        · simp
      · rw [List.getD_eq_default _ _ (h.trans (not_lt.1 he)), Finset.sum_eq_zero fun j _ => by
          simp [sparseGet_cons, show e.1 ≠ j by omega]]
        simp [ofCoeffList_nil]
    rw [show combine (e :: row) P.unknowns = CoeffList.add (CoeffList.smul e.2
      (P.unknowns.getD e.1 [])) (combine row P.unknowns) from rfl, CoeffList.ofCoeffList_add,
      map_add, aeval_combine h s row, CoeffList.ofCoeffList_smul, map_mul, aeval_C, eq_ratCast,
      hone, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show e :: row = [e] ++ row from rfl, sparseGet_append, Rat.cast_add, add_mul]

private theorem mulVec_values {n : ℕ} (h : P.unknowns.length ≤ n) (M : List (List (ℕ × ℚ)))
    (s : ℝ) (r : Fin n) : (realOfSparse n n M *ᵥ P.values n s) r =
      aeval s (ofCoeffList (combine (M.getD r []) P.unknowns)) := by
  rw [aeval_combine h, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => congrArg (fun a : ℚ => (a : ℝ) * _) (ofSparse_apply ..)

/-- The voltage at the load is the polynomial `voltage`. -/
private theorem potential_values (h : P.unknowns.length ≤ (c.withClamp p q).size) (s : ℝ) :
    potential (fun j : Fin c.nodes => P.values (c.withClamp p q).size s (Fin.castAdd _ j)) p -
        potential (fun j : Fin c.nodes => P.values (c.withClamp p q).size s (Fin.castAdd _ j)) q =
      aeval s (ofCoeffList (P.voltage c p q)) := by
  rw [voltage, aeval_combine h, ← sum_vrow (nb := (c.withClamp p q).branches.length) _
    fun b => P.values (c.withClamp p q).size s (Fin.natAdd _ b)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sparseGet_vSparse]
  exact congrArg (_ * ·) (congrFun Fin.append_castAdd_natAdd j)

/-- The source terms with the load current `w`. -/
private theorem source_apply (w : ℝ) (r : Fin (c.withClamp p q).size) :
    ((c.withClamp p q).mna.G *ᵥ ClampCert.clampInput c p q (fun j => (u.getD j 0 : ℝ)) w +
        (c.withClamp p q).mna.b) r =
      (((c.withClamp p q).sourceList fun j =>
        if j < c.inputs then u.getD j 0 else 0).getD r 0 : ℚ) +
        ((c.withClamp p q).gEntry r c.inputs : ℝ) * w := by
  have h := congrFun (Netlist.realOfList_sourceList (c := c.withClamp p q)
    fun j => if j < c.inputs then u.getD j 0 else 0) r
  simp only [realOfList, ofList_apply] at h
  rw [h, Pi.add_apply, Pi.add_apply, add_right_comm]
  congr 1
  change ∑ j : Fin (c.inputs + 1), _ = ∑ j : Fin (c.inputs + 1), _ + _
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [ClampCert.clampInput, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.is_lt,
    ↓reduceIte, Fin.val_last, lt_irrefl, Rat.cast_zero, mul_zero, add_zero]
  exact congrArg (_ + · * w) (Netlist.G_apply r (Fin.last c.inputs))

/-- The curve of a piece that starts at the time `a`. -/
private theorem isLoadedTrajectoryOn (hc : (c.withClamp p q).check = true)
    (h : P.check c p q L u = true) (a : ℝ) :
    c.IsLoadedTrajectoryOn p q (fun j => (u.getD j 0 : ℝ))
      (fun t => aeval ((t - a) / P.duration) (ofCoeffList (P.load c)))
      (fun t j => P.values (c.withClamp p q).size ((t - a) / P.duration) (Fin.castAdd _ j))
      (fun t b => P.values (c.withClamp p q).size ((t - a) / P.duration) (Fin.natAdd _ b))
      (Icc a (a + P.duration)) := by
  simp only [check, solves, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hh, hl⟩, hs⟩, -⟩, -⟩, -⟩ := h
  have hh' : (0 : ℝ) < P.duration := Rat.cast_pos.2 hh
  refine Netlist.isTrajectoryOn_of_isSolutionOn (c := c.withClamp p q)
    (z := fun t => P.values _ ((t - a) / P.duration)) hc (uniqueDiffOn_Icc (by linarith))
    fun t _ => hasDerivWithinAt_pi.2 fun r => ?_
  rw [Netlist.mna_E_eq]
  rw [add_assoc, Pi.add_apply, source_apply, Netlist.mna_F_eq, mulVec_values hl]
  simp only [mulVec_values hl]
  have hd := (Polynomial.hasDerivAt_aeval
    (ofCoeffList (combine ((c.withClamp p q).eSparse.getD r []) P.unknowns))
    ((t - a) / P.duration)).comp t (((hasDerivAt_id t).sub_const a).div_const (P.duration : ℝ))
  refine (hd.congr_deriv ?_).hasDerivWithinAt
  rw [← CoeffList.ofCoeffList_deriv, hs r r.is_lt]
  simp only [CoeffList.ofCoeffList_smul, CoeffList.ofCoeffList_add, ofCoeffList_singleton, map_mul,
    map_add, aeval_C, eq_ratCast]
  field_simp

/-- The load of a piece is within its limits. -/
private theorem admits (hL : 0 < L.floor) (h : P.check c p q L u = true) {s : ℝ}
    (hs : s ∈ Icc 0 1) :
    L.Admits (aeval s (ofCoeffList (P.voltage c p q))) (aeval s (ofCoeffList (P.load c))) := by
  simp only [check, Bool.and_eq_true] at h
  have hs' : s ∈ bandSet 0 (some 1) := ⟨by simpa using hs.1, by simpa using hs.2⟩
  have h₁ := eval_nonneg_of_nonnegOn h.1.2 hs'
  have h₂ := eval_nonneg_of_nonnegOn h.2 hs'
  simp only [eval_map_algebraMap, CoeffList.ofCoeffList_sub, CoeffList.ofCoeffList_mul,
    ofCoeffList_singleton, map_sub, map_mul, aeval_C, eq_ratCast, sub_nonneg] at h₁ h₂
  exact fun hv => ⟨h₁, sub_le_iff_le_add'.1
    ((le_div_iff₀ ((Rat.cast_pos.2 hL).trans_le hv)).2 h₂)⟩

/-- The charges and fluxes agree where two pieces meet. -/
private theorem stored_eq_of_joins {P' : SupplyPiece} (h : P.joins c p q P' = true)
    (h' : P'.unknowns.length ≤ (c.withClamp p q).size) :
    (c.withClamp p q).stored (fun j => P'.values (c.withClamp p q).size 0 (Fin.castAdd _ j))
        (fun b => P'.values (c.withClamp p q).size 0 (Fin.natAdd _ b)) =
      (c.withClamp p q).stored (fun j => P.values (c.withClamp p q).size 1 (Fin.castAdd _ j))
        (fun b => P.values (c.withClamp p q).size 1 (Fin.natAdd _ b)) := by
  simp only [joins, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine Netlist.stored_eq_iff.2 ?_
  rw [Fin.append_castAdd_natAdd, Fin.append_castAdd_natAdd, Netlist.mna_E_eq]
  funext r
  have hr := r.is_lt.trans_eq (Netlist.length_eSparse (c := c.withClamp p q)).symm
  have := h.2 _ (List.getElem_mem hr)
  rw [mulVec_values h', mulVec_values h.1, List.getD_eq_getElem _ _ hr]
  simpa only [Rat.cast_zero, Rat.cast_one, this] using
    (aeval_ratCast _ 0).trans ((congrArg _ this.symm).trans (aeval_ratCast _ 1).symm)

end SupplyPiece

namespace SupplyFailureCert

variable {cert : SupplyFailureCert} {c : Netlist} {p q : ℕ} {L : SupplyLoad} {u : List ℚ}

/-- An accepted certificate has at least one piece, so the indices up to the last one are valid. -/
private theorem piece_mem (h : cert.check c p q L u = true) {k : ℕ}
    (hk : k ≤ cert.pieces.length - 1) : cert.piece k ∈ cert.pieces := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem] at h
  have hn := List.length_pos_iff_exists_mem.2 h.1.2
  have hk' : k < cert.pieces.length := by omega
  rw [piece, List.getD_eq_getElem _ _ hk']
  exact List.getElem_mem hk'

/-- The pieces of an accepted certificate, up to the last one, have been checked. -/
private theorem check_piece (h : cert.check c p q L u = true) {k : ℕ}
    (hk : k ≤ cert.pieces.length - 1) : (cert.piece k).check c p q L u = true := by
  have hm := piece_mem h hk
  simp only [check, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 _ hm

/-- The duration of a checked piece is positive, and it has no unknowns beyond those of the
circuit. -/
private theorem piece_facts (h : cert.check c p q L u = true) {k : ℕ}
    (hk : k ≤ cert.pieces.length - 1) :
    (0 : ℝ) < (cert.piece k).duration ∧
      (cert.piece k).unknowns.length ≤ (c.withClamp p q).size := by
  have := check_piece h hk
  simp only [SupplyPiece.check, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨⟨hh, hl⟩, -⟩, -⟩, -⟩, -⟩ := this
  exact ⟨Rat.cast_pos.2 hh, hl⟩

/-- The start is that of the rest state. -/
private theorem isRestStart (h : cert.check c p q L u = true) :
    c.IsRestStart p q L (fun j => (u.getD j 0 : ℝ))
      (fun j => (cert.piece 0).values (c.withClamp p q).size 0 (Fin.castAdd _ j))
      (fun b => (cert.piece 0).values (c.withClamp p q).size 0 (Fin.natAdd _ b)) := by
  have hl := (piece_facts h (Nat.zero_le _)).2
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hc⟩, -⟩, -⟩, h₁⟩, h₂⟩, -⟩, -⟩, -⟩, hz⟩, hj⟩, -⟩, -⟩, -⟩ := h
  refine ⟨cert.current, ⟨Rat.cast_le.2 h₁, Rat.cast_le.2 h₂⟩, _, _,
    ClampCert.isClampedTrajectoryOn_of_isSolutionOn (g := fun _ _ => cert.current)
      (w := fun _ => cert.current) hc (Netlist.isSolutionOn_of_isSteadyAt hz) fun _ _ => rfl,
    (SupplyPiece.stored_eq_of_joins hj hl).trans ?_⟩
  have hv : cert.restPiece.values (c.withClamp p q).size 1 =
      realOfList (c.withClamp p q).size cert.rest := funext fun j => by
    cases h : cert.rest[(j : ℕ)]? <;>
      simp [SupplyPiece.values, restPiece, realOfList, ofList_apply, h, ofCoeffList_singleton,
        ofCoeffList_nil]
  rw [hv]
  rfl

/-- **The trajectory of an accepted certificate.** The voltage is continuous on each interval, and
the load current at its start is the constant coefficient of the polynomial of one of the pieces. -/
theorem exists_isDrop_of_check (h : cert.check c p q L u = true) :
    ∃ τ w φ i, c.IsDrop p q L (fun j => (u.getD j 0 : ℝ)) (cert.pieces.length - 1) τ w φ i ∧
      ∀ k ≤ cert.pieces.length - 1,
        Continuous (fun t => potential (φ k t) p - potential (φ k t) q) ∧
          ∃ P ∈ cert.pieces, w k (τ k) = (evalAt (P.load c) 0 : ℚ) := by
  have h₀ := isRestStart h
  have hm {k} (hk) := piece_mem (k := k) h hk
  have hP {k} (hk) := check_piece (k := k) h hk
  have hf {k} (hk) := piece_facts (k := k) h hk
  simp only [check, SupplyLoad.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hc⟩, ⟨⟨hL, -⟩, -⟩⟩, -⟩, -⟩, -⟩, ht₀⟩, ht₁⟩, hv⟩, -⟩, -⟩, hj⟩, -⟩, -⟩ := h
  set n := cert.pieces.length - 1
  let τ (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, ((cert.piece j).duration : ℝ)
  have hτ (k : ℕ) : τ (k + 1) = τ k + (cert.piece k).duration := Finset.sum_range_succ _ k
  have hsub {k} (hk : k ≤ n) (s : ℝ) :
      (τ k + s * (cert.piece k).duration - τ k) / (cert.piece k).duration = s := by
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (hf hk).1.ne']
  have hstart {k} : (τ k - τ k) / ((cert.piece k).duration : ℝ) = 0 := by
    rw [sub_self, zero_div]
  refine ⟨τ, _, _, _, ⟨fun k hk => ?_, ?_,
    fun k hk => hτ k ▸ (cert.piece k).isLoadedTrajectoryOn hc (hP hk) (τ k), fun k hk => ?_,
    fun k hk t ht => ?_, τ n + cert.time * (cert.piece n).duration, ⟨?_, ?_⟩, ?_⟩,
    fun k hk => ⟨?_, _, hm hk, ?_⟩⟩
  · exact hτ k ▸ lt_add_of_pos_right _ (hf hk).1
  · simpa only [hstart] using h₀
  · have hend := hsub hk.le 1
    rw [one_mul, ← hτ k] at hend
    simp only [hstart, hend]
    exact SupplyPiece.stored_eq_of_joins (hj k hk) (hf hk).2
  · rw [hτ] at ht
    rw [SupplyPiece.potential_values (hf hk).2]
    exact SupplyPiece.admits hL (hP hk) ⟨div_nonneg (sub_nonneg.2 ht.1) (hf hk).1.le,
      (div_le_one (hf hk).1).2 (sub_le_iff_le_add'.2 ht.2)⟩
  · exact le_add_of_nonneg_right (mul_nonneg (Rat.cast_nonneg.2 ht₀) (hf le_rfl).1.le)
  · rw [hτ]
    have := mul_lt_mul_of_pos_right (show (cert.time : ℝ) < 1 by exact_mod_cast ht₁) (hf le_rfl).1
    linarith
  · rw [SupplyPiece.potential_values (hf le_rfl).2, hsub le_rfl, aeval_ratCast]
    exact Rat.cast_le.2 hv
  · simp only [SupplyPiece.potential_values (hf hk).2]
    exact (Polynomial.continuous_aeval _).comp (by fun_prop)
  · simpa only [hstart, Rat.cast_zero] using aeval_ratCast ((cert.piece k).load c) 0

/-- **An accepted certificate proves that a load brings the supply down to the floor.** -/
theorem dropsToFloor_of_check (h : cert.check c p q L u = true) :
    c.DropsToFloor p q L fun j => (u.getD j 0 : ℝ) :=
  let ⟨τ, w, φ, i, h, _⟩ := exists_isDrop_of_check h
  ⟨_, τ, w, φ, i, h⟩

/-- **A supply cannot both fail and hold up**: if a failure is accepted, no `SupplyFloorCert` is. -/
theorem check_eq_false (h : cert.check c p q L u = true) (cert' : SupplyFloorCert) :
    cert'.check c p q L u = false :=
  Bool.eq_false_iff.2 fun h' =>
    (dropsToFloor_of_check h).not_holdsUp (SupplyFloorCert.holdsUp_of_check h')

end SupplyFailureCert

end Cslib.Electrical
