/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.MaxFlow.Transportation
public import CslibFrontier.Algorithms.TemporalNetworks.WindowNetwork
meta import CslibFrontier.Algorithms.Lean.MaxFlow.Transportation
meta import CslibFrontier.Algorithms.ShortestPaths.Closure
import CslibFrontier.Algorithms.ShortestPaths.PotentialAssignment
import CslibFrontier.Algorithms.TemporalNetworks.DifferenceCostCertificate
import CslibFrontier.Foundations.LinearAlgebra.Matrix.MarginalSums
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Int -- shake: keep (ordered additive monoid instance on ℤ)
import Mathlib.Data.FinEnum.Option

/-!
# Greatest total width of integer time windows

When each event has finite shortest distances to and from the reference, each lower-to-upper
shortest distance in the endpoint network is finite. Using these distances as assignment costs,
the least permutation cost is the greatest total width of attained decoupling windows.
For natural weights on events, the minimum integral transport cost with those weights
as both margins equals the greatest weighted width of attained windows. Given two attained
optimal pairs, rounding their midpoint in either direction preserves optimality.
A feasible endpoint potential with a balanced flow supported on tight original window arcs
attains the greatest weighted width, regardless of whether the computation returns a value.
With finite distances to and from the reference, an optimal transport plan yields such a flow
along shortest walks in the original window network.

## Main definitions

* `weightedWidthValue`: computes the minimum integral transport cost for the supplied integer
  costs, with the event weights as both margins. This cost is the greatest attained weighted
  width when the costs are finite lower-to-upper shortest distances in the window network,
  as specified by `weightedWidthValue_correct`.
* `weightedWidthFromConstraints`: closes the window network and computes its greatest weighted
  width when closure succeeds and all lower-to-upper costs are finite.

## Main results

* `exists_perm_isGreatest_totalWidth`: a least-cost permutation with shortest-distance costs
  and an attained greatest total width.
* `exists_transport_isGreatest_weightedWidth`: a least-cost integral transport plan with
  shortest-distance costs and an attained greatest weighted width.
* `exists_isDecoupling_hasTimeWindows_weightedWidth_midpoints`: rounding all endpoints down
  or all endpoints up at the midpoint of two attained optimal pairs gives another attained
  pair of the same greatest weighted width.
* `weightedWidthValue_correct`: the computed value is the greatest attained weighted width
  when the supplied costs are lower-to-upper shortest distances in the endpoint network.
* `weightedWidthFromConstraints_correct`: any returned value is the greatest attained weighted
  width of decoupling windows.
* `isGreatest_weightedWidth_of_tight_flow`: a feasible endpoint potential and balanced flow
  on tight original window arcs certify an attained greatest weighted width.
* `exists_weightedWidth_tight_flow`: finite distances to and from the reference guarantee a
  feasible endpoint potential and a balanced natural flow on tight original window arcs.
* `weightedWidthFromConstraints_eq_of_tight_flow`: any returned value agrees with the
  weighted width certified by a tight flow.
* `weightedWidthFromConstraints_some`: a shortest-distance matrix with finite distances both to
  and from the reference guarantees a returned value.

## References

This independent formulation combines the window characterization in
`CslibFrontier.Algorithms.TemporalNetworks.WindowNetwork` with the assignment and transport
theorems in `CslibFrontier.Algorithms.ShortestPaths.PotentialAssignment`.
Discrete midpoint convexity in [Murota 2003][Murota2003], Section 5.5, is background for the
rounding argument. Section 7.3 is background for the separate difference-cost certificate
used to verify weighted widths from tight window arcs. The existence of these certificates
under the reference-distance hypotheses is an independent composition with transport attainment.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths
open scoped BigOperators

private theorem exists_windowNetwork_costs {V ι : Type*} [Finite V] [DecidableEq V]
    [DecidableEq ι] (owner : Option V → ι) {D d : Option V → Option V → WithTop ℤ}
    (hd : IsShortestDistanceMatrix D d)
    (hto : ∀ i, d (some i) none ≠ ⊤) (hfrom : ∀ i, d none (some i) ≠ ⊤) :
    ∃ e, ∃ c : V → V → ℤ, IsShortestDistanceMatrix (windowNetwork owner D) e ∧
      ∀ i j, e (some (.inl i)) (some (.inr j)) = ↑(c i j) := by
  obtain ⟨e, he, hbound⟩ := exists_isShortestDistanceMatrix_windowNetwork owner hd
  have hfinite (i j : V) : e (some (.inl i)) (some (.inr j)) ≠ ⊤ :=
    ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨hto i, hfrom j⟩) (hbound i j)
  choose c hc using fun i j => WithTop.ne_top_iff_exists.mp (hfinite i j)
  exact ⟨e, c, he, fun i j => (hc i j).symm⟩

private theorem weightedWidths_eq {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (owner : Option V → ι) (D : Option V → Option V → WithTop ℤ) (w : V → ℕ) :
    {a : ℤ | ∃ C L U, IsDecoupling none owner D C ∧ HasTimeWindows none C L U ∧
      (∑ i, w i • (U (some i) - L (some i))) = a} =
      (fun h : Option (V ⊕ V) → ℤ => ∑ i, w i • (h (some (.inr i)) - h (some (.inl i)))) ''
        {h | (distanceGraph (windowNetwork owner D)).IsFeasiblePotential (fun _ => True) h} := by
  ext a
  constructor
  · rintro ⟨C, L, U, hC, hw, rfl⟩
    obtain ⟨h, hh, hl, hu⟩ :=
      (exists_isDecoupling_hasTimeWindows_iff_windowNetwork owner D L U).mp ⟨C, hC, hw⟩
    exact ⟨h, hh, by simp only [hl, hu, Option.map, sub_sub_sub_cancel_right]⟩
  · rintro ⟨h, hh, rfl⟩
    let L (i : Option V) := h (i.map Sum.inl) - h none
    let U (i : Option V) := h (i.map Sum.inr) - h none
    obtain ⟨C, hC, hw⟩ := (exists_isDecoupling_hasTimeWindows_iff_windowNetwork owner D L U).mpr
      ⟨h, hh, fun _ => rfl, fun _ => rfl⟩
    exact ⟨C, L, U, hC, hw, by simp only [L, U, Option.map, sub_sub_sub_cancel_right]⟩

/-- If each event has finite shortest distances to and from the reference, then the greatest total
width of attained integer decoupling windows equals the minimum assignment cost from lower
endpoints to upper endpoints in the window network. -/
theorem exists_perm_isGreatest_totalWidth {ι : Type*} [DecidableEq ι] {n : ℕ}
    (owner : Option (Fin n) → ι)
    {D d : Option (Fin n) → Option (Fin n) → WithTop ℤ}
    (hd : IsShortestDistanceMatrix D d)
    (hto : ∀ i, d (some i) none ≠ ⊤) (hfrom : ∀ i, d none (some i) ≠ ⊤) :
    ∃ e, ∃ c : Fin n × Fin n → ℤ, ∃ σ : Equiv.Perm (Fin n),
      IsShortestDistanceMatrix (windowNetwork owner D) e ∧
      (∀ i j, e (some (.inl i)) (some (.inr j)) = ↑(c (i, j))) ∧
      (∀ τ : Equiv.Perm (Fin n), (∑ i, c (i, σ i)) ≤ ∑ i, c (i, τ i)) ∧
      IsGreatest {w : ℤ | ∃ C L U, IsDecoupling none owner D C ∧ HasTimeWindows none C L U ∧
        (∑ i, (U (some i) - L (some i))) = w} (∑ i, c (i, σ i)) := by
  obtain ⟨e, cost, he, hc⟩ := exists_windowNetwork_costs owner hd hto hfrom
  let c : Fin n × Fin n → ℤ := fun p => cost p.1 p.2
  obtain ⟨σ, hmin, hbest⟩ := he.exists_perm_isGreatest_sum_sub
    (fun i => some (.inl i)) (fun i => some (.inr i)) c hc
  refine ⟨e, c, σ, he, hc, hmin, ?_⟩
  have hwidths := weightedWidths_eq owner D (fun _ => 1)
  simp only [one_nsmul] at hwidths
  rw [hwidths]
  exact hbest

/-- If each event has finite shortest distances to and from the reference, then the greatest
weighted width of attained integer decoupling windows equals the minimum transport cost from
lower to upper endpoints, with natural event weights as both margins. -/
theorem exists_transport_isGreatest_weightedWidth {V ι : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq ι] (owner : Option V → ι) (w : V → ℕ)
    {D d : Option V → Option V → WithTop ℤ} (hd : IsShortestDistanceMatrix D d)
    (hto : ∀ i, d (some i) none ≠ ⊤) (hfrom : ∀ i, d none (some i) ≠ ⊤) :
    ∃ e, ∃ (c : V → V → ℤ) (X : V → V → ℕ),
      IsShortestDistanceMatrix (windowNetwork owner D) e ∧
      (∀ i j, e (some (.inl i)) (some (.inr j)) = ↑(c i j)) ∧
      Lean.MaxFlow.IsIntegralTransportPlan w w X ∧
      (∀ Y : V → V → ℕ, Lean.MaxFlow.IsIntegralTransportPlan w w Y →
        (∑ i, ∑ j, X i j • c i j) ≤ ∑ i, ∑ j, Y i j • c i j) ∧
      IsGreatest {a : ℤ | ∃ C L U, IsDecoupling none owner D C ∧ HasTimeWindows none C L U ∧
        (∑ i, w i • (U (some i) - L (some i))) = a} (∑ i, ∑ j, X i j • c i j) := by
  obtain ⟨e, c, he, hc⟩ := exists_windowNetwork_costs owner hd hto hfrom
  obtain ⟨X, hX, hmin, hbest⟩ := he.exists_transport_isGreatest_sum_nsmul_sub
    (fun i => some (.inl i)) (fun i => some (.inr i)) w c hc
  exact ⟨e, c, X, he, hc, hX, hmin, (weightedWidths_eq owner D w).symm ▸ hbest⟩

/-- For a fixed integer network and owner map, take two attained pairs with greatest weighted
width. Averaging corresponding endpoints and rounding all of them down, or all of them up,
gives attained pairs with the same greatest weighted width. -/
theorem exists_isDecoupling_hasTimeWindows_weightedWidth_midpoints
    {V ι : Type*} [Fintype V] {owner : Option V → ι} {D : Option V → Option V → WithTop ℤ}
    (w : V → ℕ) {L₁ U₁ L₂ U₂ : Option V → ℤ} {a : ℤ}
    (hbest : IsGreatest {b : ℤ | ∃ C L U, IsDecoupling none owner D C ∧
      HasTimeWindows none C L U ∧ (∑ i, w i • (U (some i) - L (some i))) = b} a)
    (h₁ : ∃ C, IsDecoupling none owner D C ∧ HasTimeWindows none C L₁ U₁ ∧
      (∑ i, w i • (U₁ (some i) - L₁ (some i))) = a)
    (h₂ : ∃ C, IsDecoupling none owner D C ∧ HasTimeWindows none C L₂ U₂ ∧
      (∑ i, w i • (U₂ (some i) - L₂ (some i))) = a) :
    let Lfloor (i : Option V) := (L₁ i + L₂ i) / 2
    let Ufloor (i : Option V) := (U₁ i + U₂ i) / 2
    let Lceil (i : Option V) := (L₁ i + L₂ i + 1) / 2
    let Uceil (i : Option V) := (U₁ i + U₂ i + 1) / 2
    (∃ C, IsDecoupling none owner D C ∧ HasTimeWindows none C Lfloor Ufloor ∧
      (∑ i, w i • (Ufloor (some i) - Lfloor (some i))) = a) ∧
    (∃ C, IsDecoupling none owner D C ∧ HasTimeWindows none C Lceil Uceil ∧
      (∑ i, w i • (Uceil (some i) - Lceil (some i))) = a) := by
  intro Lfloor Ufloor Lceil Uceil
  obtain ⟨C₁, hd₁, hw₁, ha₁⟩ := h₁
  obtain ⟨C₂, hd₂, hw₂, ha₂⟩ := h₂
  obtain ⟨⟨Cf, hdf, hwf⟩, ⟨Cc, hdc, hwc⟩⟩ :=
    exists_isDecoupling_hasTimeWindows_midpoints ⟨C₁, hd₁, hw₁⟩ ⟨C₂, hd₂, hw₂⟩
  let width (L U : Option V → ℤ) := ∑ i, w i • (U (some i) - L (some i))
  have hf : width Lfloor Ufloor ≤ a := hbest.2 ⟨Cf, Lfloor, Ufloor, hdf, hwf, rfl⟩
  have hc : width Lceil Uceil ≤ a := hbest.2 ⟨Cc, Lceil, Uceil, hdc, hwc, rfl⟩
  have hsum : width Lfloor Ufloor + width Lceil Uceil = width L₁ U₁ + width L₂ U₂ := by
    simp only [width, ← Finset.sum_add_distrib, ← smul_add]
    refine Finset.sum_congr rfl fun i _ => congrArg (w i • ·) ?_
    have halves (x : ℤ) : x / 2 + (x + 1) / 2 = x := by omega
    have hl := halves (L₁ (some i) + L₂ (some i))
    have hu := halves (U₁ (some i) + U₂ (some i))
    dsimp only [Lfloor, Ufloor, Lceil, Uceil]
    omega
  change width L₁ U₁ = a at ha₁
  change width L₂ U₂ = a at ha₂
  have hfloor : width Lfloor Ufloor = a := by omega
  have hceil : width Lceil Uceil = a := by omega
  exact ⟨⟨Cf, hdf, hwf, hfloor⟩, ⟨Cc, hdc, hwc, hceil⟩⟩

/-- Compute the minimum integral transport cost for the supplied integer costs, using the
natural event weights as both margins. When the costs are finite lower-to-upper shortest
distances in the window network, this value is the greatest attained weighted width of
integer decoupling windows, by `weightedWidthValue_correct`. -/
def weightedWidthValue {n : ℕ} (w : Fin n → ℕ) (c : Fin n → Fin n → ℤ) : ℤ :=
  let out := Lean.MaxFlow.minCostTransport w c
  ∑ i, ∑ j, out.plan i j • c i j

/-- With finite lower-to-upper shortest distances as costs, `weightedWidthValue` gives the
greatest weighted width of attained integer decoupling windows. -/
theorem weightedWidthValue_correct {ι : Type*} [DecidableEq ι] {n : ℕ}
    (owner : Option (Fin n) → ι) (w : Fin n → ℕ)
    {D : Option (Fin n) → Option (Fin n) → WithTop ℤ}
    {e : Option (Fin n ⊕ Fin n) → Option (Fin n ⊕ Fin n) → WithTop ℤ}
    (he : IsShortestDistanceMatrix (windowNetwork owner D) e) (c : Fin n → Fin n → ℤ)
    (hc : ∀ i j, e (some (.inl i)) (some (.inr j)) = ↑(c i j)) :
    IsGreatest {a : ℤ | ∃ C L U, IsDecoupling none owner D C ∧ HasTimeWindows none C L U ∧
      (∑ i, w i • (U (some i) - L (some i))) = a} (weightedWidthValue w c) := by
  obtain ⟨X, hX, hmin, hbest⟩ := he.exists_transport_isGreatest_sum_nsmul_sub
    (fun i => some (.inl i)) (fun i => some (.inr i)) w c hc
  obtain ⟨hplan, hopt, _, _⟩ := Lean.MaxFlow.minCostTransport_correct w c
  have hvalue : weightedWidthValue w c = ∑ i, ∑ j, X i j • c i j :=
    le_antisymm (hopt X hX) (hmin _ hplan)
  rwa [← hvalue, ← weightedWidths_eq owner D w] at hbest

@[instance_reducible]
private def windowEndpointEnum (n : ℕ) : FinEnum (Option (Fin n ⊕ Fin n)) :=
  -- The default Fin and Sum instances go through `ofList`, which deduplicates.
  letI : FinEnum (Fin (n + n)) := ⟨n + n, Equiv.refl _⟩
  letI := FinEnum.ofEquiv (Fin (n + n)) finSumFinEquiv
  FinEnum.insertNone (Fin n ⊕ Fin n) 0

private def windowEndpoints (n : ℕ) : List (Option (Fin n ⊕ Fin n)) :=
  @FinEnum.toList _ (windowEndpointEnum n)

/-- Compute the greatest attained weighted width of integer decoupling windows by closing the
window network and sending its lower-to-upper distances to `weightedWidthValue`. Return `none`
if closure stops or any lower-to-upper distance is infinite. A failure alone gives no conclusion
about the existence or boundedness of windows. -/
def weightedWidthFromConstraints {ι : Type*} [DecidableEq ι] {n : ℕ}
    (owner : Option (Fin n) → ι) (D : Option (Fin n) → Option (Fin n) → WithTop ℤ)
    (w : Fin n → ℕ) : Option ℤ :=
  match close (windowNetwork owner D) (windowEndpoints n) with
  | .inl _ => none
  | .inr e =>
    let cross := fun i j => zeroDiag e (some (.inl i)) (some (.inr j))
    if h : ∀ i j, cross i j ≠ ⊤ then
      some (weightedWidthValue w fun i j => (cross i j).untop (h i j))
    else none

/-- Every successful computation gives the greatest attained weighted width of integer
decoupling windows for the original constraints. -/
theorem weightedWidthFromConstraints_correct {ι : Type*} [DecidableEq ι] {n : ℕ}
    (owner : Option (Fin n) → ι) (D : Option (Fin n) → Option (Fin n) → WithTop ℤ)
    (w : Fin n → ℕ) {a : ℤ} (h : weightedWidthFromConstraints owner D w = some a) :
    IsGreatest {b : ℤ | ∃ C L U, IsDecoupling none owner D C ∧ HasTimeWindows none C L U ∧
      (∑ i, w i • (U (some i) - L (some i))) = b} a := by
  unfold weightedWidthFromConstraints at h
  split at h
  · contradiction
  · rename_i e he
    dsimp only at h
    split at h
    · cases h
      exact weightedWidthValue_correct owner w
        (isShortestDistanceMatrix_zeroDiag_of_close_eq_inr
          (@FinEnum.mem_toList _ (windowEndpointEnum n)) he) _
        (fun _ _ => (WithTop.coe_untop _ _).symm)
    · contradiction

private theorem linearPenalty_step (c : ℝ) (z : ℤ) :
    c * ((z + 1 : ℤ) : ℝ) - c * (z : ℝ) = c := by
  rw [Int.cast_add, Int.cast_one, mul_add, mul_one, add_sub_cancel_left]

open Cslib.ForMathlib.Matrix _root_.Matrix in
/-- A feasible window potential attains the greatest weighted width if an indexed integral flow
has net outflow `w i` at each lower endpoint, net inflow `w i` at each upper endpoint, and zero
net outflow at the reference. Only positive-flow arcs must have finite bounds attained by the
potential in the original window network. The same arc may appear at several indices.

The certificate directly proves attainment and optimality over integer decoupling windows. -/
theorem isGreatest_weightedWidth_of_tight_flow {ι A : Type*}
    [DecidableEq ι] [Fintype A] {n : ℕ} (owner : Option (Fin n) → ι) (w : Fin n → ℕ)
    {D : Option (Fin n) → Option (Fin n) → WithTop ℤ}
    {h : Option (Fin n ⊕ Fin n) → ℤ}
    (hh : (distanceGraph (windowNetwork owner D)).IsFeasiblePotential (fun _ => True) h)
    (tail head : A → Option (Fin n ⊕ Fin n)) (flow : A → ℕ)
    (htight : ∀ a, 0 < flow a →
      windowNetwork owner D (tail a) (head a) = ↑(h (head a) - h (tail a)))
    (hbalance : ∀ v, (∑ a, if v = tail a then (flow a : ℤ) else 0) -
        (∑ a, if v = head a then (flow a : ℤ) else 0) =
      match v with
      | none => 0
      | some (.inl i) => (w i : ℤ)
      | some (.inr i) => -(w i : ℤ)) :
    IsGreatest {a : ℤ | ∃ C L U, IsDecoupling none owner D C ∧ HasTimeWindows none C L U ∧
      (∑ i, w i • (U (some i) - L (some i))) = a}
      (∑ i, w i • (h (some (.inr i)) - h (some (.inl i)))) := by
  let src : A ⊕ Fin n → Option (Fin n ⊕ Fin n) := Sum.elim tail (fun i => some (.inl i))
  let dst : A ⊕ Fin n → Option (Fin n ⊕ Fin n) := Sum.elim head (fun i => some (.inr i))
  let price : A ⊕ Fin n → ℝ := Sum.elim (fun a => flow a) (fun i => -(w i : ℝ))
  let penalty : A ⊕ Fin n → ℤ → ℝ := Sum.elim (fun _ _ => 0) (fun i z => -(w i : ℝ) * z)
  have hprices : signedIncidence ℝ src dst *ᵥ price = 0 := by
    funext v
    rw [signedIncidence_mulVec]
    simp only [Pi.zero_apply, Fintype.sum_sum_type, src, dst, price, Sum.elim_inl, Sum.elim_inr,
      add_sub_add_comm]
    change ((∑ a, if v = tail a then (flow a : ℝ) else 0) -
      (∑ a, if v = head a then (flow a : ℝ) else 0)) + _ = 0
    have hv := congrArg (Int.cast : ℤ → ℝ) (hbalance v)
    simp only [Int.cast_sub, Int.cast_sum, apply_ite (Int.cast : ℤ → ℝ), Int.cast_natCast,
      Int.cast_zero] at hv
    rw [hv]
    rcases v with (_ | (i | i)) <;> simp [Finset.sum_ite_eq]
  have hconvex (i : A ⊕ Fin n) : Monotone fun z => penalty i (z + 1) - penalty i z := by
    cases i <;> simp only [penalty, Sum.elim_inl, Sum.elim_inr, linearPenalty_step, sub_self,
      monotone_const]
  have hback (i : A ⊕ Fin n) :
      penalty i (h (dst i) - h (src i)) - penalty i (h (dst i) - h (src i) - 1) ≤
        price i := by
    rcases i with a | i
    · simp [penalty, price]
    · let z := h (dst (Sum.inr i)) - h (src (Sum.inr i))
      change -(w i : ℝ) * (z : ℝ) - -(w i : ℝ) * ((z - 1 : ℤ) : ℝ) ≤
        -(w i : ℝ)
      simpa only [sub_add_cancel] using
        (linearPenalty_step (-(w i : ℝ)) (z - 1)).le
  have hforward (i : A ⊕ Fin n)
      (hnext : (↑(h (dst i) - h (src i) + 1) : WithTop ℤ) ≤
        windowNetwork owner D (src i) (dst i)) :
      price i ≤ penalty i (h (dst i) - h (src i) + 1) -
        penalty i (h (dst i) - h (src i)) := by
    rcases i with a | i
    · have hz : flow a = 0 := by
        by_contra hne
        change (↑(h (head a) - h (tail a) + 1) : WithTop ℤ) ≤
          windowNetwork owner D (tail a) (head a) at hnext
        rw [htight a (Nat.pos_of_ne_zero hne), WithTop.coe_le_coe] at hnext
        omega
      simp [price, penalty, hz]
    · simp only [price, penalty, Sum.elim_inr, linearPenalty_step, le_refl]
  let width (p : Option (Fin n ⊕ Fin n) → ℤ) : ℤ :=
    ∑ i, w i • (p (some (.inr i)) - p (some (.inl i)))
  have hcost (p : _) (hp : (distanceGraph (windowNetwork owner D)).IsFeasiblePotential
      (fun _ => True) p) : differenceCost (windowNetwork owner D) src dst penalty p =
        ↑(-(width p : ℝ)) := by
    rw [differenceCost_of_feasible src dst penalty hp]
    simp [width, penalty, Fintype.sum_sum_type, src, dst, Int.cast_sum, neg_mul]
  rw [weightedWidths_eq owner D w]
  refine ⟨⟨h, hh, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hle := differenceCost_le_of_balanced_slopes hh hprices hconvex hback hforward t
  rw [hcost h hh, hcost t ht, WithTop.coe_le_coe, neg_le_neg_iff] at hle
  exact_mod_cast hle

private theorem tight_arc_of_walkWeight_eq {V : Type*} {D : V → V → WithTop ℤ}
    {h : V → ℤ} (hh : (distanceGraph D).IsFeasiblePotential (fun _ => True) h)
    {u v : V} {p : List _}
    (hp : (distanceGraph D).IsWalk (fun _ => True) u v p)
    (hw : (distanceGraph D).walkWeight p = h v - h u) {a} (ha : a ∈ p) :
    D ((distanceGraph D).src a) ((distanceGraph D).dst a) =
      ↑(h ((distanceGraph D).dst a) - h ((distanceGraph D).src a)) := by
  induction p generalizing u with
  | nil => exact (List.not_mem_nil ha).elim
  | cons b p ih =>
    obtain ⟨rfl, -, hrest⟩ := hp
    have hstep := hh b trivial
    have htail := hh.le_add_walkWeight hrest
    rw [ArcGraph.walkWeight_cons] at hw
    rcases List.mem_cons.mp ha with rfl | ha
    · change D a.val.1 a.val.2 = _
      rw [← coe_distanceGraph_weight D a]
      congr 1
      omega
    · exact ih hrest (by omega) ha

private theorem sum_windowWalk_balance {V : Type*} [DecidableEq V] {D : V → V → WithTop ℤ}
    (v : V) {s t : V} {p : List _}
    (hp : (distanceGraph D).IsWalk (fun _ => True) s t p) :
    (∑ k : Fin p.length, ((if v = (distanceGraph D).src (p.get k) then (1 : ℤ) else 0) -
      (if v = (distanceGraph D).dst (p.get k) then 1 else 0))) =
      (if v = s then 1 else 0) - (if v = t then 1 else 0) := by
  induction p generalizing s with
  | nil =>
    change s = t at hp
    subst t
    simp
  | cons a p ih =>
    obtain ⟨rfl, -, hrest⟩ := hp
    simp only [List.length_cons, Fin.sum_univ_succ, List.get_cons_zero, List.get_cons_succ',
      ih hrest]
    exact sub_add_sub_cancel _ _ _

open Cslib.ForMathlib.Matrix in
/-- If the original network has integer shortest distances and each event has finite distances
to and from the reference, there is a feasible window potential and a finite natural flow on
tight original window arcs. Its net outflow is the event weight at each lower endpoint, its
net inflow is the event weight at each upper endpoint, and it balances at the reference.
Together these witnesses give the certificate in `isGreatest_weightedWidth_of_tight_flow`. -/
theorem exists_weightedWidth_tight_flow {ι : Type*} [DecidableEq ι] {n : ℕ}
    (owner : Option (Fin n) → ι) (w : Fin n → ℕ)
    {D d : Option (Fin n) → Option (Fin n) → WithTop ℤ}
    (hd : IsShortestDistanceMatrix D d)
    (hto : ∀ i, d (some i) none ≠ ⊤) (hfrom : ∀ i, d none (some i) ≠ ⊤) :
    ∃ (h : Option (Fin n ⊕ Fin n) → ℤ) (m : ℕ)
      (tail head : Fin m → Option (Fin n ⊕ Fin n)) (flow : Fin m → ℕ),
      (distanceGraph (windowNetwork owner D)).IsFeasiblePotential (fun _ => True) h ∧
      (∀ a, 0 < flow a →
        windowNetwork owner D (tail a) (head a) = ↑(h (head a) - h (tail a))) ∧
      ∀ v, (∑ a, if v = tail a then (flow a : ℤ) else 0) -
          (∑ a, if v = head a then (flow a : ℤ) else 0) =
        match v with
        | none => 0
        | some (.inl i) => (w i : ℤ)
        | some (.inr i) => -(w i : ℤ) := by
  let lower (i : Fin n) : Option (Fin n ⊕ Fin n) := some (.inl i)
  let upper (i : Fin n) : Option (Fin n ⊕ Fin n) := some (.inr i)
  obtain ⟨e, c, he, hc⟩ := exists_windowNetwork_costs owner hd hto hfrom
  obtain ⟨X, hX, -, ⟨h, hh, hcost⟩, -⟩ :=
    he.exists_transport_isGreatest_sum_nsmul_sub lower upper w c hc
  have hle (i j) : h (upper j) - h (lower i) ≤ c i j := by
    have hbound := isFeasiblePotential_distanceGraph_iff.mp (he.isFeasiblePotential_iff.mp hh)
      (lower i) (upper j)
    rw [hc i j, ← WithTop.coe_add, WithTop.coe_le_coe] at hbound
    omega
  have hsum : (∑ i, ∑ j, X i j • (h (upper j) - h (lower i))) = ∑ i, ∑ j, X i j • c i j := by
    rw [← hcost]
    simpa only [← sub_eq_neg_add, ← Finset.sum_add_distrib, ← nsmul_add] using
      sum_smul_add_of_row_col_sums hX.row_sum hX.col_sum
        (fun i => -h (lower i)) (fun j => h (upper j))
  -- The endpoint bound holds termwise, so positive shipments use the full bound.
  have hrow := (Finset.sum_eq_sum_iff_of_le (fun i _ => Finset.sum_le_sum
    fun j _ => nsmul_le_nsmul_right (hle i j) (X i j))).mp hsum
  have hzero (i j) (hpos : 0 < X i j) : h (upper j) - h (lower i) = c i j := by
    have hcell := (Finset.sum_eq_sum_iff_of_le
      (fun j _ => nsmul_le_nsmul_right (hle i j) (X i j))).mp (hrow i (Finset.mem_univ i))
        j (Finset.mem_univ j)
    simp only [nsmul_eq_mul] at hcell
    exact mul_left_cancel₀ (by exact_mod_cast hpos.ne') hcell
  choose route hw hc' using fun (i j : Fin n) => he.walk _ _ _ (hc i j)
  let G := distanceGraph (windowNetwork owner D)
  -- Counting occurrences preserves the multiplicity of any repeated arc.
  let Occurrence := Σ ij : Fin n × Fin n, Fin (route ij.fst ij.snd).length
  let arc (a : Occurrence) := (route a.1.fst a.1.snd).get a.2
  let mult (a : Occurrence) := X a.1.fst a.1.snd
  let index := (Fintype.equivFin Occurrence).symm
  refine ⟨h, _, G.src ∘ arc ∘ index, G.dst ∘ arc ∘ index, mult ∘ index, hh, ?_, ?_⟩
  · intro a ha
    let i := (index a).1.fst
    let j := (index a).1.snd
    exact tight_arc_of_walkWeight_eq hh (hw i j) ((hc' i j).trans (hzero i j ha).symm)
      (List.get_mem _ _)
  · intro v
    let source (i : Fin n) : ℤ := if v = lower i then 1 else 0
    let sink (j : Fin n) : ℤ := if v = upper j then 1 else 0
    rw [← Finset.sum_sub_distrib]
    change (∑ a, ((if v = G.src (arc (index a)) then (mult (index a) : ℤ) else 0) -
      (if v = G.dst (arc (index a)) then (mult (index a) : ℤ) else 0))) = _
    rw [index.sum_comp (fun a => (if v = G.src (arc a) then (mult a : ℤ) else 0) -
      (if v = G.dst (arc a) then (mult a : ℤ) else 0))]
    simp only [Occurrence, Fintype.sum_sigma, Fintype.sum_prod_type, arc, mult]
    calc
      _ = ∑ i, ∑ j, X i j • (source i + -sink j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        dsimp only [source, sink]
        rw [← sub_eq_add_neg, ← sum_windowWalk_balance v (hw i j), Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ => by
          simp only [G, nsmul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero]
      _ = _ := by
        rw [sum_smul_add_of_row_col_sums hX.row_sum hX.col_sum]
        rcases v with (_ | (i | i)) <;>
          simp [source, sink, lower, upper, Finset.sum_ite_eq]

/-- Every returned weighted width agrees with the greatest weighted width certified by a
feasible window potential and a balanced integral flow on tight original window arcs. -/
theorem weightedWidthFromConstraints_eq_of_tight_flow {ι A : Type*}
    [DecidableEq ι] [Fintype A] {n : ℕ} (owner : Option (Fin n) → ι) (w : Fin n → ℕ)
    {D : Option (Fin n) → Option (Fin n) → WithTop ℤ}
    {h : Option (Fin n ⊕ Fin n) → ℤ}
    (hh : (distanceGraph (windowNetwork owner D)).IsFeasiblePotential (fun _ => True) h)
    (tail head : A → Option (Fin n ⊕ Fin n)) (flow : A → ℕ)
    (htight : ∀ a, 0 < flow a →
      windowNetwork owner D (tail a) (head a) = ↑(h (head a) - h (tail a)))
    (hbalance : ∀ v, (∑ a, if v = tail a then (flow a : ℤ) else 0) -
        (∑ a, if v = head a then (flow a : ℤ) else 0) =
      match v with
      | none => 0
      | some (.inl i) => (w i : ℤ)
      | some (.inr i) => -(w i : ℤ))
    {a : ℤ} (hresult : weightedWidthFromConstraints owner D w = some a) :
    a = ∑ i, w i • (h (some (.inr i)) - h (some (.inl i))) :=
  (weightedWidthFromConstraints_correct owner D w hresult).unique
    (isGreatest_weightedWidth_of_tight_flow owner w hh tail head flow htight hbalance)

/-- If the original constraints have shortest distances and every event has finite distances to
and from the reference, the weighted-width computation returns a value. The shortest distances
of the original network are used only in the proof. -/
theorem weightedWidthFromConstraints_some {ι : Type*} [DecidableEq ι] {n : ℕ}
    (owner : Option (Fin n) → ι) (w : Fin n → ℕ)
    {D d : Option (Fin n) → Option (Fin n) → WithTop ℤ}
    (hd : IsShortestDistanceMatrix D d)
    (hto : ∀ i, d (some i) none ≠ ⊤) (hfrom : ∀ i, d none (some i) ≠ ⊤) :
    ∃ a, weightedWidthFromConstraints owner D w = some a := by
  obtain ⟨e, c, he, hc⟩ := exists_windowNetwork_costs owner hd hto hfrom
  unfold weightedWidthFromConstraints
  split
  · rename_i k hk
    obtain ⟨p, hp, hneg⟩ := exists_isWalk_walkWeight_neg_of_close_eq_inl hk
    exact (not_lt_of_ge
      (exists_isShortestDistanceMatrix_iff_walkWeight_nonneg.mp ⟨e, he⟩ k p hp) hneg).elim
  · rename_i e' he'
    have hdist := he.unique (isShortestDistanceMatrix_zeroDiag_of_close_eq_inr
      (@FinEnum.mem_toList _ (windowEndpointEnum n)) he')
    have hfinite (i j : Fin n) : zeroDiag e' (some (.inl i)) (some (.inr j)) ≠ ⊤ := by
      rw [← hdist, hc i j]
      exact WithTop.coe_ne_top
    rw [dite_eq_left hfinite]
    exact ⟨_, rfl⟩

-- Two parallel arcs carry one unit each from the lower endpoint to the reference.
-- Both units continue to the upper endpoint. The missing lower-to-upper arc and the
-- reverse reference-to-lower arc (finite bound 1, duration -1) each carry zero flow.
private theorem oneEvent_weightedWidthFromConstraints :
    let D : Option (Fin 1) → Option (Fin 1) → WithTop ℤ := fun u v => if u = v then 0 else 1
    (weightedWidthFromConstraints id D (fun _ => 2)).isSome ∧
      ∀ a, weightedWidthFromConstraints id D (fun _ => 2) = some a → a = 4 := by
  dsimp only
  refine ⟨by decide, fun a ha => ?_⟩
  let h : Option (Fin 1 ⊕ Fin 1) → ℤ
    | none => 2
    | some (.inl _) => 1
    | some (.inr _) => 3
  let tail (i : Fin 5) : Option (Fin 1 ⊕ Fin 1) :=
    if i = 2 ∨ i = 4 then none else some (.inl 0)
  let head (i : Fin 5) : Option (Fin 1 ⊕ Fin 1) :=
    if i < 2 then none else if i = 4 then some (.inl 0) else some (.inr 0)
  let flow (i : Fin 5) : ℕ := if i < 2 then 1 else if i = 2 then 2 else 0
  have hh : (distanceGraph (windowNetwork id fun u v => if u = v then 0 else 1)).IsFeasiblePotential
      (fun _ => True) h := by
    rw [isFeasiblePotential_distanceGraph_iff]
    decide +revert
  exact weightedWidthFromConstraints_eq_of_tight_flow id (fun _ => 2) hh tail head flow
    (by clear hh; decide +revert) (by decide +revert) ha

-- The missing direct arc forces the shortest route of weight two through the reference.
private example :
    let D : Option (Fin 1) → Option (Fin 1) → WithTop ℤ := fun u v => if u = v then 0 else 1
    windowNetwork id D (some (.inl 0)) (some (.inr 0)) = ⊤ ∧
      windowNetwork id D (some (.inl 0)) none = 1 ∧
      windowNetwork id D none (some (.inr 0)) = 1 ∧
      IsGreatest {a : ℤ | ∃ C L U, IsDecoupling none id D C ∧ HasTimeWindows none C L U ∧
        (∑ i, (2 : ℕ) • (U (some i) - L (some i))) = a} 4 := by
  intro D
  refine ⟨by decide +revert, by decide +revert, by decide +revert, ?_⟩
  have hd : IsShortestDistanceMatrix D (zeroDiag D) :=
    isShortestDistanceMatrix_zeroDiag_of_close_eq_inr (ks := [none, some 0])
      (by decide) (close_eq_inr_self (by decide +revert) _)
  obtain ⟨h, m, tail, head, flow, hh, htight, hbalance⟩ :=
    exists_weightedWidth_tight_flow id (fun _ => 2) hd
      (by clear hd; decide +revert) (by clear hd; decide +revert)
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp oneEvent_weightedWidthFromConstraints.1
  have hfour := oneEvent_weightedWidthFromConstraints.2 a ha
  subst a
  have hvalue := weightedWidthFromConstraints_eq_of_tight_flow id (fun _ => 2) hh
    tail head flow htight hbalance ha
  rw [hvalue]
  exact isGreatest_weightedWidth_of_tight_flow id (fun _ => 2) hh tail head flow htight hbalance

-- A disconnected zero-weight event has a feasible potential and an empty tight flow.
-- Closure succeeds, but the evaluator still requires a finite lower-to-upper distance.
private example :
    let D : Option (Fin 1) → Option (Fin 1) → WithTop ℤ := fun u v => if u = v then 0 else ⊤
    let w : Fin 1 → ℕ := fun _ => 0
    IsGreatest {a : ℤ | ∃ C L U, IsDecoupling none id D C ∧ HasTimeWindows none C L U ∧
      (∑ i, w i • (U (some i) - L (some i))) = a} 0 ∧
      (close (windowNetwork id D) (windowEndpoints 1)).isRight = true ∧
      weightedWidthFromConstraints id D w = none := by
  intro D w
  refine ⟨?_, by decide +revert, by decide +revert⟩
  let h : Option (Fin 1 ⊕ Fin 1) → ℤ := fun _ => 0
  let endpoint : Fin 0 → Option (Fin 1 ⊕ Fin 1) := Fin.elim0
  let flow : Fin 0 → ℕ := Fin.elim0
  have hh : (distanceGraph (windowNetwork id D)).IsFeasiblePotential (fun _ => True) h := by
    rw [isFeasiblePotential_distanceGraph_iff]
    decide +revert
  simpa only [w, zero_nsmul, Finset.sum_const_zero] using
    isGreatest_weightedWidth_of_tight_flow id w hh endpoint endpoint flow
      (by
        clear hh
        decide +revert)
      (by
        clear hh
        decide +revert)

private def twoEventCosts (i j : Option (Fin 2)) : WithTop ℤ :=
  if j = none ∨ i = j then 0 else if i = none then 4 else 1

private theorem twoEventCosts_shortest :
    IsShortestDistanceMatrix twoEventCosts (zeroDiag twoEventCosts) :=
  isShortestDistanceMatrix_zeroDiag_of_close_eq_inr (ks := [none, some 0, some 1])
    (by decide) (close_eq_inr_self (by decide) _)

-- The reference allows [0, 4] at each event. The two cross-owner constraints of weight 1
-- reduce the greatest total width to 2, attained by [0, 1] at both events.
private theorem twoEvent_totalWidth :
    IsGreatest {w : ℤ | ∃ C L U, IsDecoupling none id twoEventCosts C ∧
      HasTimeWindows none C L U ∧ (∑ i : Fin 2, (U (some i) - L (some i))) = w} 2 := by
  obtain ⟨e, c, σ, he, hc, hmin, hbest⟩ :=
    exists_perm_isGreatest_totalWidth id twoEventCosts_shortest (by decide) (by decide)
  have h01 : c (0, 1) ≤ 1 := WithTop.coe_le_coe.mp <| by
    rw [← hc]
    exact (he.le (some (.inl 0)) (some (.inr 1))).trans (by decide)
  have h10 : c (1, 0) ≤ 1 := WithTop.coe_le_coe.mp <| by
    rw [← hc]
    exact (he.le (some (.inl 1)) (some (.inr 0))).trans (by decide)
  have hupper : (∑ i, c (i, σ i)) ≤ 2 := by
    apply (hmin (Equiv.swap 0 1)).trans
    rw [Fin.sum_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right]
    omega
  have hlower : 2 ≤ ∑ i, c (i, σ i) := by
    let L : Option (Fin 2) → ℤ := fun _ => 0
    let U : Option (Fin 2) → ℤ := fun i => if i = none then 0 else 1
    obtain ⟨C, hC, hw⟩ := (exists_isDecoupling_hasTimeWindows_iff none id twoEventCosts L U).mpr
      (by decide)
    exact hbest.2 ⟨C, L, U, hC, hw, by decide⟩
  rwa [le_antisymm hupper hlower] at hbest

private def twoEventWeights (i : Fin 2) : ℕ := if i = 0 then 2 else 1

private example : windowEndpoints 2 =
    [none, some (.inl 0), some (.inl 1), some (.inr 0), some (.inr 1)] := by decide

private def twoEventDisconnectedCosts (i j : Option (Fin 2)) : WithTop ℤ :=
  if i = none ∨ j = none then if i = j then 0 else ⊤ else twoEventCosts i j

private def twoEventEndpointDistances : Option (Fin 2 ⊕ Fin 2) → Option (Fin 2 ⊕ Fin 2) →
    WithTop ℤ :=
  match close (windowNetwork id twoEventDisconnectedCosts) (windowEndpoints 2) with
  | .inl _ => fun _ _ => ⊤
  | .inr e => zeroDiag e

private def twoEventCrossCosts (i j : Fin 2) : ℤ := if i = j then 2 else 1

-- Both events lie outside the reference component, but the cross costs are finite.
private example :
    (∀ i, twoEventEndpointDistances (some (.inl i)) none = ⊤ ∧
      twoEventEndpointDistances none (some (.inr i)) = ⊤) ∧
    (∀ i j, twoEventEndpointDistances (some (.inl i)) (some (.inr j)) =
      ↑(twoEventCrossCosts i j)) := by decide

private example :
    IsGreatest {a : ℤ | ∃ C L U, IsDecoupling none id twoEventDisconnectedCosts C ∧
      HasTimeWindows none C L U ∧ (∑ i, (2 : ℕ) • (U (some i) - L (some i))) = a}
      (weightedWidthValue (fun _ => 2) twoEventCrossCosts) := by
  have hr : (close (windowNetwork id twoEventDisconnectedCosts) (windowEndpoints 2)).isRight =
      true := by decide
  have hd : IsShortestDistanceMatrix (windowNetwork id twoEventDisconnectedCosts)
      twoEventEndpointDistances := by
    cases hc : close (windowNetwork id twoEventDisconnectedCosts) (windowEndpoints 2) with
    | inl k => simp [hc] at hr
    | inr e =>
      simp only [twoEventEndpointDistances, hc]
      exact isShortestDistanceMatrix_zeroDiag_of_close_eq_inr
        (@FinEnum.mem_toList _ (windowEndpointEnum 2)) hc
  exact weightedWidthValue_correct id (fun _ => 2) hd twoEventCrossCosts (by decide)

-- With equal priorities of two, the computed value uses the cheaper off-diagonal routes.
/-- info: some 4 -/
#guard_msgs in
#eval weightedWidthFromConstraints id twoEventDisconnectedCosts (fun _ => 2)

-- Giving both disconnected events the same owner leaves no lower-to-upper path.
private example :
    (close (windowNetwork (fun _ => ()) twoEventDisconnectedCosts) (windowEndpoints 2)).isRight =
      true ∧ weightedWidthFromConstraints (fun _ => ()) twoEventDisconnectedCosts (fun _ => 2) =
      none := by decide

-- The evaluator also handles zero margins and an empty event type.
/-- info: (0, 0) -/
#guard_msgs in
#eval (weightedWidthValue (fun _ => 0) twoEventCrossCosts,
  weightedWidthValue (fun _ : Fin 0 => 2) (fun _ _ => 0))

-- The weighted optimum is attained by [0, 2] and [1, 1].
private example :
    let L : Option (Fin 2) → ℤ := fun i => if i = some 1 then 1 else 0
    let U : Option (Fin 2) → ℤ := fun i => if i = none then 0 else if i = some 0 then 2 else 1
    (∃ C, IsDecoupling none id twoEventCosts C ∧ HasTimeWindows none C L U ∧
      (∑ i, twoEventWeights i • (U (some i) - L (some i))) = 4) ∧
      IsGreatest {a : ℤ | ∃ C L U, IsDecoupling none id twoEventCosts C ∧
        HasTimeWindows none C L U ∧
        (∑ i, twoEventWeights i • (U (some i) - L (some i))) = a} 4 := by
  intro L U
  obtain ⟨C, hC, hw⟩ :=
    (exists_isDecoupling_hasTimeWindows_iff none id twoEventCosts L U).mpr (by decide)
  refine ⟨⟨C, hC, hw, by decide⟩, ?_⟩
  obtain ⟨e, c, X, he, hc, hX, hmin, hbest⟩ :=
    exists_transport_isGreatest_weightedWidth id twoEventWeights twoEventCosts_shortest
      (by decide) (by decide)
  have hlo : 4 ≤ ∑ i, ∑ j, X i j • c i j := hbest.2 ⟨C, L, U, hC, hw, by decide⟩
  obtain ⟨C', L', U', hC', hw', hcost⟩ := hbest.1
  obtain ⟨_, _, hord, _, hcross⟩ :=
    (exists_isDecoupling_hasTimeWindows_iff none id twoEventCosts L' U').mp ⟨C', hC', hw'⟩
  have h01 : U' (some 1) - L' (some 0) ≤ 1 :=
    WithTop.coe_le_coe.mp (hcross (some 0) (some 1) (by decide))
  have h10 : U' (some 0) - L' (some 1) ≤ 1 :=
    WithTop.coe_le_coe.mp (hcross (some 1) (some 0) (by decide))
  have hw0 : twoEventWeights 0 = 2 := rfl
  have hw1 : twoEventWeights 1 = 1 := rfl
  have hhi : (∑ i, ∑ j, X i j • c i j) ≤ 4 := by
    rw [← hcost]
    simp only [Fin.sum_univ_two, hw0, hw1, two_nsmul, one_nsmul]
    have := hord (some 1)
    omega
  rwa [le_antisymm hhi hlo] at hbest

private example :
    ∃ (c : Fin 2 → Fin 2 → ℤ) (X : Fin 2 → Fin 2 → ℕ),
      Lean.MaxFlow.IsIntegralTransportPlan (fun _ => 1) (fun _ => 1) X ∧
        (∑ i, ∑ j, X i j • c i j) = 2 := by
  obtain ⟨_, c, X, _, _, hX, _, hbest⟩ :=
    exists_transport_isGreatest_weightedWidth id (fun _ => 1) twoEventCosts_shortest
      (by decide) (by decide)
  simp only [one_nsmul] at hbest
  exact ⟨c, X, hX, le_antisymm (twoEvent_totalWidth.2 hbest.1) (hbest.2 twoEvent_totalWidth.1)⟩

private example :
    ∃ (c : Fin 2 → Fin 2 → ℤ) (X : Fin 2 → Fin 2 → ℕ),
      Lean.MaxFlow.IsIntegralTransportPlan (fun _ => 0) (fun _ => 0) X ∧
        (∑ i, ∑ j, X i j • c i j) = 0 := by
  obtain ⟨_, c, X, _, _, hX, _, hbest⟩ :=
    exists_transport_isGreatest_weightedWidth id (fun _ => 0) twoEventCosts_shortest
      (by decide) (by decide)
  obtain ⟨C, L, U, _, _, hcost⟩ := hbest.1
  exact ⟨c, X, hX, by simpa only [zero_nsmul, Finset.sum_const_zero] using hcost.symm⟩

-- The tight-flow existence theorem also applies when the reference is the only vertex.
private example :
    let D : Option (Fin 0) → Option (Fin 0) → WithTop ℤ := fun _ _ => 0
    weightedWidthFromConstraints id D (fun _ => 2) = some 0 ∧
      IsGreatest {a : ℤ | ∃ C L U, IsDecoupling none id D C ∧ HasTimeWindows none C L U ∧
        (∑ i : Fin 0, (2 : ℕ) • (U (some i) - L (some i))) = a} 0 := by
  intro D
  refine ⟨by decide +revert, ?_⟩
  have hd : IsShortestDistanceMatrix D (zeroDiag D) :=
    isShortestDistanceMatrix_zeroDiag_of_close_eq_inr (ks := [none])
      (by decide) (close_eq_inr_self (by decide +revert) _)
  obtain ⟨h, m, tail, head, flow, hh, htight, hbalance⟩ :=
    exists_weightedWidth_tight_flow id (fun _ => 2) hd (fun i => i.elim0) (fun i => i.elim0)
  simpa only [Finset.univ_eq_empty, Finset.sum_empty] using
    isGreatest_weightedWidth_of_tight_flow id (fun _ => 2) hh tail head flow htight hbalance

-- With no events, the reference is still a pivot and its negative diagonal stops closure.
private example :
    weightedWidthFromConstraints (n := 0) id (fun _ _ => -1) (fun _ => 2) = none := by decide

-- Each free event is in [-4, 0], with event 1 at most one unit after event 0.
private def midpointCosts (i j : Option (Fin 2)) : WithTop ℤ :=
  if i = j ∨ i = none then 0 else if j = none then 4 else if i = some 0 then 1 else ⊤

-- The negative odd sums at the lower endpoint of event 0 and the upper endpoint of event 1
-- round differently. The reference endpoints are zero in both outputs.
private example :
    let Lfloor (i : Option (Fin 2)) : ℤ := if i = none then 0 else if i = some 0 then -3 else -4
    let Ufloor (i : Option (Fin 2)) : ℤ := if i = some 1 then -2 else 0
    let Lceil (i : Option (Fin 2)) : ℤ := if i = none then 0 else if i = some 0 then -2 else -4
    let Uceil (i : Option (Fin 2)) : ℤ := if i = some 1 then -1 else 0
    (∃ C, IsDecoupling none id midpointCosts C ∧ HasTimeWindows none C Lfloor Ufloor ∧
      (∑ i : Fin 2, (Ufloor (some i) - Lfloor (some i))) = 5) ∧
    (∃ C, IsDecoupling none id midpointCosts C ∧ HasTimeWindows none C Lceil Uceil ∧
      (∑ i : Fin 2, (Uceil (some i) - Lceil (some i))) = 5) := by
  intro Lfloor Ufloor Lceil Uceil
  let L₁ (i : Option (Fin 2)) : ℤ := if i = none then 0 else -4
  let U₁ (i : Option (Fin 2)) : ℤ := if i = some 1 then -3 else 0
  let L₂ (i : Option (Fin 2)) : ℤ := if i = none then 0 else if i = some 0 then -1 else -4
  let U₂ (_ : Option (Fin 2)) : ℤ := 0
  obtain ⟨C₁, hC₁, hw₁⟩ :=
    (exists_isDecoupling_hasTimeWindows_iff none id midpointCosts L₁ U₁).mpr (by decide)
  obtain ⟨C₂, hC₂, hw₂⟩ :=
    (exists_isDecoupling_hasTimeWindows_iff none id midpointCosts L₂ U₂).mpr (by decide)
  have hbest : IsGreatest {a : ℤ | ∃ C L U, IsDecoupling none id midpointCosts C ∧
      HasTimeWindows none C L U ∧ (∑ i : Fin 2, (1 : ℕ) • (U (some i) - L (some i))) = a} 5 := by
    refine ⟨⟨C₁, L₁, U₁, hC₁, hw₁, by decide⟩, ?_⟩
    rintro _ ⟨C, L, U, hC, hw, rfl⟩
    obtain ⟨hL, hU, _, hlocal, hcross⟩ :=
      (exists_isDecoupling_hasTimeWindows_iff none id midpointCosts L U).mp ⟨C, hC, hw⟩
    have h01 : U (some 1) - L (some 0) ≤ 1 :=
      WithTop.coe_le_coe.mp (hcross (some 0) (some 1) (by decide))
    have h0 : U (some 0) - U none ≤ 0 :=
      WithTop.coe_le_coe.mp (hlocal none (some 0) (Or.inl rfl)).2
    have h1 : L none - L (some 1) ≤ 4 :=
      WithTop.coe_le_coe.mp (hlocal (some 1) none (Or.inr (Or.inl rfl))).1
    simp only [Fin.sum_univ_two, one_nsmul]
    omega
  have hlF : (fun i => (L₁ i + L₂ i) / 2) = Lfloor := by
    exact funext (by decide)
  have huF : (fun i => (U₁ i + U₂ i) / 2) = Ufloor := by
    exact funext (by decide)
  have hlC : (fun i => (L₁ i + L₂ i + 1) / 2) = Lceil := by
    exact funext (by decide)
  have huC : (fun i => (U₁ i + U₂ i + 1) / 2) = Uceil := by
    exact funext (by decide)
  have hmid := exists_isDecoupling_hasTimeWindows_weightedWidth_midpoints (fun _ => 1)
    hbest ⟨C₁, hC₁, hw₁, by decide⟩ ⟨C₂, hC₂, hw₂, by decide⟩
  rw [← hlF, ← huF, ← hlC, ← huC]
  simpa only [one_nsmul] using hmid

end Cslib.Algorithms.TemporalNetworks
