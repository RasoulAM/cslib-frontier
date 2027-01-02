/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
public import CslibFrontier.Crypto.Computational.DiscreteLog.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.StatisticalDistance.Filter
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Hardness of finding discrete-logarithm relations among random generators

Over a `PrimeOrderGroupFamily` `F`, the Discrete-Log Relation problem
([BunzBootleBonehPoelstraWuilleMaxwell2018], Definition 1, p. 8, Stanford author PDF of June 20,
2018) asks an adversary given `m` independently sampled group elements `gen_0, ..., gen_{m-1}` to
output a non-trivial linear relation among them (optionally including a scalar weight `gCoeff` on
the fixed generator `F.generator d`, as arises from Pedersen commitment collisions alongside
vector-generator relations in Bulletproofs range proofs).

## Reduction

Given a discrete-logarithm challenge `h = α • g` (`F.discreteLogGame`), the uniform strict-PPT
reduction `vectorRelationToDLAdversary` embeds `h` into `len n` group elements by sampling
independent exponents `c, β` via `F.sampleExp` and setting `gen_j = c_j • h + β_j • g`. For any
fixed `α` the embedded generators are statistically within `2 * len n / 2 ^ n` of independent
uniform group elements, while conditioned on `gen_j = r_j • g` the mask `c` remains independent and
uniform. Any non-trivial relation `gCoeff • g + ∑ δ_j • gen_j = 0` must have some `δ_{j₀} ≠ 0`
(since `g ≠ 0`), giving `(c ⋅ δ) * α + (gCoeff + β ⋅ δ) = 0`, which reveals `α` whenever
`c ⋅ δ ≠ 0` (probability `1 - 1 / q`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.VectorRelWord`, `.encVectorRelWord`: word-level candidate
  relation `(gCoeff, coeffs)` and its `enc_structure` encoding.
* `Cslib.Crypto.PrimeOrderGroupFamily.VectorRelAdversary`, `.VectorRelAdversary.IsPPT`: word-level
  adversary and its uniform strict-PPT admissibility predicate.
* `Cslib.Crypto.PrimeOrderGroupFamily.vectorGensOfExps`, `.vectorIdealGensLaw`,
  `.vectorSampleGensWord`: ideal uniform and fair-coin strict-PPT vector-generator samplers.
* `Cslib.Crypto.PrimeOrderGroupFamily.IsVectorRelation`, `.vectorRelationGame`,
  `.vectorRelationToDLAdversary`, `.encVectorChallengeInput`, `.WithinVectorRelControl`,
  `.vectorRelControlSteps`, `.vectorRelControlProfile`: relation-finding game, explicit
  discrete-log reduction, and finite-control admissibility predicate and profile map.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_vectorSampleGensWord`,
  `.vectorSampleGensWord_of_lt`, `.mem_support_vectorSampleGensWord`,
  `.closeTo_vectorSampleGensWord`: without-replacement generator sampler efficiency, fail-closed
  small-order behavior, support validity (excluding identity `0`, base generator `F.generator d`,
  and duplicates), and statistical closeness `(len * (len + 3) / 2) / q + len / 2 ^ n` to
  `vectorIdealGensLaw`.
* `Cslib.Crypto.PrimeOrderGroupFamily.discreteLogGame_dlogZeroGuesser_eq`: exact probability
  `∑' d, setup n d * (F.order d)⁻¹` of `dlogZeroGuesser` winning `discreteLogGame`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_vectorRelationToDLAdversary`,
  `.polynomiallyBounded_vectorRelControlSteps`,
  `.exists_withinControlProfile_vectorRelationToDLAdversary`,
  `.succProbability_vectorRelationGame_le`,
  `.succWithin_vectorRelationGame_of_discreteLog_controlWithin`,
  `.DiscreteLog.negligible_vectorRelationGame`: uniform strict-PPT and finite-control efficiency
  certificates, concrete `Game.SuccWithin` and per-adversary bounds
  `Adv_DL + (len n * (len n + 3) / 2 + 1) / m + 3 * len n / 2 ^ n`, and asymptotic hardness under
  `PrimeOrderGroupFamily.DiscreteLog`.

## References

* [B. Bünz, J. Bootle, D. Boneh, A. Poelstra, P. Wuille, and G. Maxwell, *Bulletproofs: Short
  Proofs for Confidential Transactions and More*][BunzBootleBonehPoelstraWuilleMaxwell2018],
  Definition 1, p. 8 (Stanford author PDF, June 20, 2018).
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal BigOperators

/-! ### Without-replacement exponent unranking helpers -/

/-- Advance `x` past every already-chosen exponent in sorted list `used`, capped at `q`. -/
private def skipSorted (q : ℕ) (used : List ℕ) (x : ℕ) : ℕ :=
  used.foldl (fun acc u => if u ≤ acc ∧ acc < q then acc + 1 else acc) x

private theorem skipSorted_bounds (q : ℕ) :
    ∀ (used : List ℕ) (x : ℕ),
      x ≤ skipSorted q used x ∧ skipSorted q used x ≤ x + used.length
  | [], _ => ⟨le_rfl, le_rfl⟩
  | u :: us, x => by
    simp only [List.length_cons]
    change x ≤ skipSorted q us (if u ≤ x ∧ x < q then x + 1 else x) ∧
      skipSorted q us (if u ≤ x ∧ x < q then x + 1 else x) ≤ x + (us.length + 1)
    split_ifs
    · have ih := skipSorted_bounds q us (x + 1)
      exact ⟨by omega, by omega⟩
    · have ih := skipSorted_bounds q us x
      exact ⟨ih.1, by omega⟩

private theorem skipSorted_eq_self_of_lt (q : ℕ) :
    ∀ (used : List ℕ) {x : ℕ}, (∀ u ∈ used, x < u) → skipSorted q used x = x
  | [], _, _ => rfl
  | u :: us, x, h => by
    have hux : ¬ u ≤ x := Nat.not_le.mpr (h u List.mem_cons_self)
    simp only [skipSorted, List.foldl_cons, hux, false_and, ↓reduceIte]
    exact skipSorted_eq_self_of_lt q us fun v hv => h v (List.mem_cons_of_mem u hv)

private theorem skipSorted_strictMono (q : ℕ) :
    ∀ (used : List ℕ) {x y : ℕ}, x < y → y + used.length ≤ q →
      skipSorted q used x < skipSorted q used y
  | [], _, _, hxy, _ => hxy
  | u :: us, x, y, hxy, hy => by
    simp only [List.length_cons] at hy
    simp only [skipSorted, List.foldl_cons]
    have hxq : x < q := by omega
    have hyq : y < q := by omega
    simp only [hxq, hyq, and_true]
    split_ifs with hx hy'
    · exact skipSorted_strictMono q us (by omega) (by omega)
    · omega
    · exact skipSorted_strictMono q us (by omega) (by omega)
    · exact skipSorted_strictMono q us hxy (by omega)

private theorem skipSorted_not_mem (q : ℕ) :
    ∀ {used : List ℕ}, used.Pairwise (· < ·) → ∀ {x : ℕ}, x + used.length ≤ q →
      skipSorted q used x ∉ used
  | [], _, _, _ => by simp
  | u :: us, hpw, x, hx => by
    obtain ⟨hu, hus⟩ := List.pairwise_cons.mp hpw
    simp only [List.length_cons] at hx
    change skipSorted q us (if u ≤ x ∧ x < q then x + 1 else x) ∉ u :: us
    simp only [show x < q by omega, and_true]
    split_ifs with hux
    · have hbd := (skipSorted_bounds q us (x + 1)).1
      have hnot := skipSorted_not_mem q hus (x := x + 1) (by omega)
      simp only [List.mem_cons, not_or]
      exact ⟨by omega, hnot⟩
    · have hlt : ∀ v ∈ us, x < v := fun v hv => lt_trans (Nat.lt_of_not_ge hux) (hu v hv)
      rw [skipSorted_eq_self_of_lt q us hlt]
      simp only [List.mem_cons, not_or]
      exact ⟨by omega, fun hv => (Nat.lt_irrefl x) (hlt x hv)⟩

private theorem length_filter_insert (x : ℕ) (used : List ℕ) :
    (used.filter (fun u => decide (u < x)) ++
      x :: used.filter (fun u => decide (x ≤ u))).length = used.length + 1 := by
  induction used with
  | nil => rfl
  | cons u us ih =>
    simp only [List.filter_cons, List.length_append, List.length_cons] at ih ⊢
    by_cases h : u < x
    · have hge : ¬ x ≤ u := by omega
      simp only [h, decide_true, hge, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]
      omega
    · have hge : x ≤ u := by omega
      simp only [h, decide_false, hge, decide_true, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]
      omega

private theorem mem_filter_insert {x y : ℕ} {used : List ℕ} :
    y ∈ used.filter (fun u => decide (u < x)) ++
      x :: used.filter (fun u => decide (x ≤ u)) ↔ y = x ∨ y ∈ used := by
  simp only [List.mem_append, List.mem_cons, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨hy, _⟩ | rfl | ⟨hy, _⟩)
    · exact Or.inr hy
    · exact Or.inl rfl
    · exact Or.inr hy
  · rintro (rfl | hy)
    · exact Or.inr (Or.inl rfl)
    · by_cases h : y < x
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr (Or.inr ⟨hy, by omega⟩)

private theorem pairwise_filter_insert {x : ℕ} {used : List ℕ} (hpw : used.Pairwise (· < ·))
    (hx : x ∉ used) :
    (used.filter (fun u => decide (u < x)) ++
      x :: used.filter (fun u => decide (x ≤ u))).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨hpw.filter _, List.pairwise_cons.mpr ⟨fun y hy => ?_, hpw.filter _⟩, fun a ha b hb => ?_⟩
  · simp only [List.mem_filter, decide_eq_true_eq] at hy
    have hne : x ≠ y := fun h => hx (h ▸ hy.1)
    omega
  · simp only [List.mem_filter, decide_eq_true_eq] at ha
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ha.2
    · simp only [List.mem_filter, decide_eq_true_eq] at hb'
      omega

/-- One sequential without-replacement step turning a raw rank `r` into an exponent in
`{2, ..., q - 1}` disjoint from `st.2`. -/
private def unrankDistinctStep (q len : ℕ) (st : List ℕ × List ℕ) (r : ℕ) : List ℕ × List ℕ :=
  if st.1.length < len ∧ st.2.length < len ∧ st.2.length + 2 < q then
    let e := skipSorted q st.2 (r % (q - 2 - st.2.length) + 2)
    (st.1 ++ [e],
      st.2.filter (fun u => decide (u < e)) ++ e :: st.2.filter (fun u => decide (e ≤ u)))
  else st

/-- Convert a list of raw ranks into pairwise distinct exponents in `{2, ..., q - 1}`. -/
private def unrankDistinctExps (q len : ℕ) (raws : List ℕ) : List ℕ :=
  (raws.foldl (unrankDistinctStep q len) ([], [])).1

private theorem unrankDistinctStep_prefix (q len : ℕ) :
    ∀ (raws : List ℕ) (st : List ℕ × List ℕ),
      st.1 <+: (raws.foldl (unrankDistinctStep q len) st).1
  | [], _ => List.prefix_rfl
  | r :: rs, st => by
    simp only [List.foldl_cons]
    refine List.IsPrefix.trans ?_ (unrankDistinctStep_prefix q len rs _)
    unfold unrankDistinctStep
    split_ifs
    · exact List.prefix_append _ _
    · exact List.prefix_rfl

private theorem unrankDistinctStep_inv (q len : ℕ) (hq : len + 2 ≤ q) :
    ∀ (raws : List ℕ) (st : List ℕ × List ℕ),
      st.1.length = st.2.length → st.2.length + raws.length ≤ len →
      st.2.Pairwise (· < ·) → (∀ x, x ∈ st.1 ↔ x ∈ st.2) → (∀ x ∈ st.1, 2 ≤ x ∧ x < q) →
      let res := raws.foldl (unrankDistinctStep q len) st
      res.1.length = st.1.length + raws.length ∧ res.1.Nodup ∧
        ∀ x ∈ res.1, 2 ≤ x ∧ x < q
  | [], st, hlen, _, hpw, heq, hbd => by
    have hnd : st.1.Nodup := by
      have hft : st.1.toFinset = st.2.toFinset := Finset.ext fun x => by simp [heq]
      have hcard : st.1.dedup.length = st.1.length := by
        rw [← List.card_toFinset, hft, List.toFinset_card_of_nodup (hpw.imp ne_of_lt), hlen]
      exact (st.1.dedup_sublist.eq_of_length hcard) ▸ List.nodup_dedup st.1
    exact ⟨by simp, hnd, hbd⟩
  | r :: rs, st, hlen, hrem, hpw, heq, hbd => by
    simp only [List.length_cons] at hrem
    have hcond : st.1.length < len ∧ st.2.length < len ∧ st.2.length + 2 < q := by omega
    set e := skipSorted q st.2 (r % (q - 2 - st.2.length) + 2)
    have hrlt : r % (q - 2 - st.2.length) < q - 2 - st.2.length := Nat.mod_lt r (by omega)
    have hebd : r % (q - 2 - st.2.length) + 2 + st.2.length < q := by omega
    have hbounds := skipSorted_bounds q st.2 (r % (q - 2 - st.2.length) + 2)
    have henot : e ∉ st.2 := skipSorted_not_mem q hpw (le_of_lt hebd)
    set used' := st.2.filter (fun u => decide (u < e)) ++ e :: st.2.filter (fun u => decide (e ≤ u))
    have ih := unrankDistinctStep_inv q len hq rs (st.1 ++ [e], used')
      (by rw [List.length_append, List.length_singleton, length_filter_insert, hlen])
      ((length_filter_insert e st.2).symm ▸ (by omega : st.2.length + 1 + rs.length ≤ len))
      (pairwise_filter_insert hpw henot)
      (fun x => by rw [List.mem_append, List.mem_singleton, mem_filter_insert, heq, or_comm])
      (fun x hx => by
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact hbd x hx1
        · rw [List.mem_singleton.mp hx2]
          exact ⟨by omega, by omega⟩)
    simp only [List.foldl_cons, unrankDistinctStep, hcond, and_self, ↓reduceIte]
    exact ⟨by
      have hlen1 :
          (List.foldl (unrankDistinctStep q len) (st.1 ++ [e], used') rs).1.length =
            st.1.length + 1 + rs.length := by
        simpa only [List.length_append, List.length_singleton] using ih.1
      change (List.foldl (unrankDistinctStep q len)
        (st.1 ++ [e], used') rs).1.length = st.1.length + (rs.length + 1)
      omega, ih.2.1, ih.2.2⟩

private theorem unrankDistinctExps_spec {q len : ℕ} (hq : len + 2 ≤ q) {raws : List ℕ}
    (hrlen : raws.length = len) :
    (unrankDistinctExps q len raws).length = len ∧ (unrankDistinctExps q len raws).Nodup ∧
      ∀ x ∈ unrankDistinctExps q len raws, 2 ≤ x ∧ x < q := by
  have h := unrankDistinctStep_inv q len hq raws ([], []) rfl (by simp [hrlen])
    List.Pairwise.nil (fun _ => Iff.rfl) (by simp)
  simpa [unrankDistinctExps, hrlen] using h

private theorem unrankDistinctStep_mod_congr (q len : ℕ) :
    ∀ (l₁ l₂ : List ℕ) (st : List ℕ × List ℕ),
      l₁.length = l₂.length →
      (∀ (j : ℕ) (h1 : j < l₁.length) (h2 : j < l₂.length),
        l₁[j] % (q - 2 - (st.2.length + j)) = l₂[j] % (q - 2 - (st.2.length + j))) →
      l₁.foldl (unrankDistinctStep q len) st = l₂.foldl (unrankDistinctStep q len) st
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | a :: as, b :: bs, st, hlen, hmod => by
    simp only [List.length_cons] at hlen
    by_cases hcond : st.1.length < len ∧ st.2.length < len ∧ st.2.length + 2 < q
    · have h0 : a % (q - 2 - st.2.length) = b % (q - 2 - st.2.length) := by
        have h := hmod 0 (by simp) (by simp)
        simpa only [List.getElem_cons_zero, Nat.add_zero] using h
      simp only [List.foldl_cons, unrankDistinctStep, hcond, and_self, ↓reduceIte, h0]
      refine unrankDistinctStep_mod_congr q len as bs _ (by omega) fun j hj1 hj2 => ?_
      have hstep := hmod (j + 1) (by simp; omega) (by simp; omega)
      have hstep' : as[j] % (q - 2 - (st.2.length + (j + 1))) =
          bs[j] % (q - 2 - (st.2.length + (j + 1))) := hstep
      simpa only [length_filter_insert, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hstep'
    · have hfix : ∀ l : List ℕ, l.foldl (unrankDistinctStep q len) st = st := fun l => by
        induction l with
        | nil => rfl
        | cons r rs ih =>
          simp only [List.foldl_cons, unrankDistinctStep, hcond, ↓reduceIte]
          exact ih
      rw [hfix, hfix]

private theorem unrankDistinctStep_inj (q len : ℕ) :
    ∀ (l₁ l₂ : List ℕ) (st : List ℕ × List ℕ),
      l₁.length = l₂.length → st.1.length = st.2.length → st.2.length + l₁.length ≤ len →
      (∀ (j : ℕ) (h1 : j < l₁.length), l₁[j] < q - 2 - (st.2.length + j)) →
      (∀ (j : ℕ) (h2 : j < l₂.length), l₂[j] < q - 2 - (st.2.length + j)) →
      (l₁.foldl (unrankDistinctStep q len) st).1 = (l₂.foldl (unrankDistinctStep q len) st).1 →
      l₁ = l₂
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], _ :: _, _, h, _, _, _, _, _ => by simp at h
  | _ :: _, [], _, h, _, _, _, _, _ => by simp at h
  | a :: as, b :: bs, st, hlen, hs, hrem, ha, hb, heq => by
    simp only [List.length_cons] at hlen hrem
    have ha0 : a < q - 2 - st.2.length := by
      have h := ha 0 (by simp)
      simpa only [List.getElem_cons_zero, Nat.add_zero] using h
    have hb0 : b < q - 2 - st.2.length := by
      have h := hb 0 (by simp)
      simpa only [List.getElem_cons_zero, Nat.add_zero] using h
    have hcond : st.1.length < len ∧ st.2.length < len ∧ st.2.length + 2 < q := by omega
    simp only [List.foldl_cons, unrankDistinctStep, hcond, and_self, ↓reduceIte,
      Nat.mod_eq_of_lt ha0, Nat.mod_eq_of_lt hb0] at heq
    set ea := skipSorted q st.2 (a + 2)
    set eb := skipSorted q st.2 (b + 2)
    set ua := st.2.filter (fun u => decide (u < ea)) ++ ea :: st.2.filter (fun u => decide (ea ≤ u))
    set ub := st.2.filter (fun u => decide (u < eb)) ++ eb :: st.2.filter (fun u => decide (eb ≤ u))
    have hpa := unrankDistinctStep_prefix q len as (st.1 ++ [ea], ua)
    have hpb := unrankDistinctStep_prefix q len bs (st.1 ++ [eb], ub)
    have hidx : ea = eb := by
      have hia : st.1.length < (st.1 ++ [ea]).length := by simp
      have hib : st.1.length < (st.1 ++ [eb]).length := by simp
      have h1 := List.IsPrefix.getElem hpa hia
      have h2 := List.IsPrefix.getElem hpb hib
      have h3 : (as.foldl (unrankDistinctStep q len) (st.1 ++ [ea], ua)).1[st.1.length]'
            (lt_of_lt_of_le hia hpa.length_le) =
          (bs.foldl (unrankDistinctStep q len) (st.1 ++ [eb], ub)).1[st.1.length]'
            (lt_of_lt_of_le hib hpb.length_le) := by
        simp only [heq]
      rw [← h1, ← h2] at h3
      simpa only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] using h3
    have hab : a = b := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (Nat.ne_of_lt (skipSorted_strictMono q st.2 (by omega) (by omega))) hidx
      · exact (Nat.ne_of_gt (skipSorted_strictMono q st.2 (by omega) (by omega))) hidx
    subst hab
    congr 1
    exact unrankDistinctStep_inj q len as bs (st.1 ++ [ea], ua) (by omega)
      (by rw [List.length_append, List.length_singleton, length_filter_insert, hs])
      ((length_filter_insert ea st.2).symm ▸ (by omega : st.2.length + 1 + as.length ≤ len))
      (fun j hj => by
        have h : as[j] < q - 2 - (st.2.length + (j + 1)) := ha (j + 1) (by simp; omega)
        simpa only [ua, length_filter_insert, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using h)
      (fun j hj => by
        have h : bs[j] < q - 2 - (st.2.length + (j + 1)) := hb (j + 1) (by simp; omega)
        simpa only [ua, length_filter_insert, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using h)
      heq

/-- Sequential fair-coin rank sampler drawing `r_j ← sampleModNat width (q - 2 - (i + j))`. -/
private noncomputable def sampleDistinctRanks (width q : ℕ) : ℕ → ℕ → ProbComp (List ℕ)
  | 0, _ => pure []
  | k + 1, i => do
    let r ← ProbComp.sampleModNat width (q - 2 - i)
    let rest ← sampleDistinctRanks width q k (i + 1)
    return r :: rest

private theorem eval_sampleDistinctRanks (width q : ℕ) :
    ∀ (len i : ℕ),
      ProbComp.eval (sampleDistinctRanks width q len i) =
        (PMF.piFin fun j : Fin len =>
          ProbComp.eval (ProbComp.sampleModNat width (q - 2 - (i + j.val)))).map List.ofFn
  | 0, _ => by simp [sampleDistinctRanks, PMF.piFin]
  | k + 1, i => by
    simp only [sampleDistinctRanks, ProbComp.eval_bind, ProbComp.eval_pure,
      eval_sampleDistinctRanks width q k (i + 1), PMF.piFin, PMF.map_bind, PMF.bind_map,
      PMF.map_comp, Function.comp_def]
    congr 1
    funext r
    have hshift : (fun j : Fin k =>
          ProbComp.eval (ProbComp.sampleModNat width (q - 2 - (i + 1 + j.val)))) =
        (fun j : Fin k =>
          ProbComp.eval (ProbComp.sampleModNat width (q - 2 - (i + j.succ.val)))) := by
      funext j
      rw [show i + 1 + j.val = i + j.succ.val by simp [Fin.val_succ]; omega]
    rw [hshift]
    congr 1
    funext v
    simp [List.ofFn_succ]

private theorem computableInPolyTime_skipSorted :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => skipSorted p.1.1 p.1.2 p.2)
      (encProd (encProd encNat (encList encNat)) encNat) encNat :=
  (ComputableInPolyTime.foldlWith_nat_le (encP := encNat) (encA := encNat)
    (encL := encList encNat) (par := fun p : (ℕ × List ℕ) × ℕ => p.1.1)
    (list := fun p => p.1.2) (init := fun p => p.2) (bound := fun p => p.1.1 + p.2)
    (step := fun q acc u => if decide (u ≤ acc ∧ acc < q) then acc + 1 else acc)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun _ => Nat.le_add_left _ _) fun p acc _ _ hacc => by
      simp only [decide_eq_true_eq]
      split_ifs <;> omega).of_enc_eq fun _ => by simp [skipSorted, decide_eq_true_eq]

private theorem computableInPolyTime_unrankDistinctStep :
    ComputableInPolyTime (fun z : ((ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ =>
      unrankDistinctStep z.1.1.1 z.1.1.2 z.1.2 z.2)
      (encProd (encProd (encProd encNat encUnary) (encProd (encList encNat) (encList encNat)))
        encNat) (encProd (encList encNat) (encList encNat)) := by
  have _ := computableInPolyTime_skipSorted.comp (by realize_ppt : ComputableInPolyTime
    (fun z : ((ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ =>
      ((z.1.1.1, z.1.2.2), z.2 % (z.1.1.1 - 2 - z.1.2.2.length) + 2))
    (encProd (encProd (encProd encNat encUnary) (encProd (encList encNat) (encList encNat)))
      encNat) _)
  refine (ComputableInPolyTime.ite'
    (c := fun z => decide (z.1.2.1.length < z.1.1.2 ∧ z.1.2.2.length < z.1.1.2 ∧
      z.1.2.2.length + 2 < z.1.1.1))
    (f := fun z =>
      let e := skipSorted z.1.1.1 z.1.2.2 (z.2 % (z.1.1.1 - 2 - z.1.2.2.length) + 2)
      (z.1.2.1 ++ [e],
        z.1.2.2.filter (fun u => decide (u < e)) ++ e :: z.1.2.2.filter (fun u => decide (e ≤ u))))
    (g := fun z => z.1.2)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)).of_enc_eq fun _ =>
      by simp only [unrankDistinctStep, decide_eq_true_eq]

private theorem computableInPolyTime_unrankDistinctExps :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => unrankDistinctExps p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encUnary) (encList encNat)) (encList encNat) :=
  (ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp <|
    ComputableInPolyTime.foldlWith_inv
      (par := fun p : (ℕ × ℕ) × List ℕ => p.1) (list := fun p => p.2) (init := fun _ => ([], []))
      (step := fun ql st r => unrankDistinctStep ql.1 ql.2 st r)
      (by realize_ppt) (by realize_ppt) (.const ([], [])) computableInPolyTime_unrankDistinctStep
      (fun (p : (ℕ × ℕ) × List ℕ) (st : List ℕ × List ℕ) => st.1.length ≤ p.1.2 ∧
        st.2.length ≤ p.1.2 ∧ (∀ x ∈ st.1, x ≤ p.1.1) ∧ (∀ x ∈ st.2, x ≤ p.1.1))
      (fun _ => by simp)
      (fun p st r _ hinv => by
        unfold unrankDistinctStep
        split_ifs with hc
        · have := Nat.mod_lt r (by omega : 0 < p.1.1 - 2 - st.2.length)
          have hbd : skipSorted p.1.1 st.2 (r % (p.1.1 - 2 - st.2.length) + 2) ≤ p.1.1 :=
            Nat.le_trans (skipSorted_bounds p.1.1 st.2 _).2 (by omega)
          exact ⟨by simp [hc.1], length_filter_insert .. ▸ Nat.succ_le_of_lt hc.2.1,
            fun x hx => (List.mem_append.mp hx).elim (hinv.2.2.1 x)
              fun h => (List.mem_singleton.mp h) ▸ hbd,
            fun x hx => (mem_filter_insert.mp hx).elim (· ▸ hbd) (hinv.2.2.2 x)⟩
        · exact hinv)
      (size := fun p => 3 * (p.1.2 * (2 * (encNat p.1.1).length + 1)) + 1)
      (by
        have h1 : PolyBounded (fun p : (ℕ × ℕ) × List ℕ =>
            ((encProd (encProd encNat encUnary) (encList encNat)) p).length) (·.1.2) := by
          simpa only [encUnary_apply, List.length_replicate] using
            (by realize_ppt : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.1.2)
              (encProd (encProd encNat encUnary) (encList encNat)) encUnary).polyBounded_length
        have h2 := (by realize_ppt : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.1.1)
          (encProd (encProd encNat encUnary) (encList encNat)) encNat).polyBounded_length
        growth_poly)
      fun p st hinv => by
        have := length_encList_le_mul encNat hinv.1 fun _ h => length_encNat_mono (hinv.2.2.1 _ h)
        have := length_encList_le_mul encNat hinv.2.1 fun _ h => length_encNat_mono (hinv.2.2.2 _ h)
        have := length_encProd (encList encNat) (encList encNat) st
        omega

private theorem falling_mul_diff_le (q : ℕ) :
    ∀ k : ℕ,
      q * (q ^ k - ∏ i : Fin k, (q - 2 - i.val)) ≤ (k * (k + 3) / 2) * q ^ k
  | 0 => by simp
  | k + 1 => by
    by_cases hk : k + 2 ≤ q
    · have ih := falling_mul_diff_le q k
      set P := ∏ i : Fin k, (q - 2 - i.val)
      have hPle : P ≤ q ^ k := by
        have hprod := Finset.prod_le_prod (f := fun i : Fin k => q - 2 - i.val) (g := fun _ => q)
          (s := Finset.univ) (fun _ _ => by omega)
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hprod
      have hPnext : (∏ i : Fin (k + 1), (q - 2 - i.val)) = P * (q - 2 - k) := by
        rw [Fin.prod_univ_castSucc]
        rfl
      have hstep : q ^ (k + 1) - P * (q - 2 - k) ≤ q * (q ^ k - P) + (k + 2) * q ^ k := by
        have hsub : q - 2 - k = q - (k + 2) := by omega
        have hmul2 : P * (q - (k + 2)) ≤ q ^ (k + 1) := by
          rw [pow_succ]
          exact Nat.mul_le_mul hPle (by omega)
        have hdiff : q ^ (k + 1) - P * (q - 2 - k) = q * (q ^ k - P) + (k + 2) * P := by
          rw [hsub]
          zify [hmul2, hPle, hk]
          ring
        rw [hdiff]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left (k + 2) hPle) _
      have hsum : k * (k + 3) / 2 + (k + 2) = (k + 1) * (k + 1 + 3) / 2 := by
        have hev : (k + 1) * (k + 1 + 3) = k * (k + 3) + 2 * (k + 2) := by ring
        rw [hev]
        omega
      calc q * (q ^ (k + 1) - ∏ i : Fin (k + 1), (q - 2 - i.val))
          ≤ q * (q * (q ^ k - P) + (k + 2) * q ^ k) :=
            Nat.mul_le_mul_left q (hPnext ▸ hstep)
        _ = q * (q * (q ^ k - P)) + (k + 2) * q ^ (k + 1) := by ring
        _ ≤ q * ((k * (k + 3) / 2) * q ^ k) + (k + 2) * q ^ (k + 1) :=
            Nat.add_le_add_right (Nat.mul_le_mul_left q ih) _
        _ = (k * (k + 3) / 2 + (k + 2)) * q ^ (k + 1) := by ring
        _ = ((k + 1) * (k + 1 + 3) / 2) * q ^ (k + 1) := by rw [hsum]
    · have hqle : q ≤ (k + 1) * (k + 1 + 3) / 2 := by
        have : 2 * (k + 1) ≤ (k + 1) * (k + 1 + 3) := by nlinarith
        omega
      exact (Nat.mul_le_mul_left q (Nat.sub_le _ _)).trans (Nat.mul_le_mul_right _ hqle)

variable (F : PrimeOrderGroupFamily)

/-! ### Candidate relations and vector-generator sampling -/

/-- A word-level candidate linear relation `gCoeff • F.generator d + ∑ coeffs_j • gen_j = 0`. -/
@[ext] structure VectorRelWord where
  /-- Scalar weight on the fixed group generator `F.generator d` (`0` for relations among the
  sampled generators alone). -/
  gCoeff : ℕ
  /-- Scalar weights on the sampled generators `gen_0, ..., gen_{m-1}`. -/
  coeffs : List ℕ
  deriving DecidableEq, Repr

/-- Bit-string encoding of `VectorRelWord`. -/
enc_structure encVectorRelWord : VectorRelWord where
  gCoeff : encNat,
  coeffs : (encList encNat)

/-- A word-level discrete-logarithm relation adversary: given `(n, d, gensWord)` where `gensWord`
encodes `len n` sampled group elements, outputs a candidate `VectorRelWord`. -/
abbrev VectorRelAdversary : Type :=
  ℕ → F.Desc × List (List Bool) → ProbComp VectorRelWord

/-- Uniform strict-PPT predicate for a `VectorRelAdversary`. -/
@[expose] def VectorRelAdversary.IsPPT {F : PrimeOrderGroupFamily} (A : F.VectorRelAdversary) :
    Prop :=
  IsPPTOn (encProd encUnary (encProd F.encDesc (encList encBits))) encVectorRelWord
    (fun input => A input.1 input.2)

/-- Convert `len` `ZMod (F.order d)` exponents into a vector of group elements `exps j • g`. -/
@[expose] def vectorGensOfExps (d : F.Desc) (len : ℕ) (exps : Fin len → ZMod (F.order d)) :
    Fin len → F.Carrier d :=
  fun j => exps j • F.generator d

/-- Exact independent uniform law over `len` elements of `F.Carrier d`. -/
@[expose] noncomputable def vectorIdealGensLaw (d : F.Desc) (len : ℕ) :
    PMF (Fin len → F.Carrier d) :=
  (PMF.uniformOfFintype (Fin len → ZMod (F.order d))).map (F.vectorGensOfExps d len)

/-- Encode `len` group elements from exponent words using `F.smul`. -/
private def vectorGensFromExps (d : F.Desc) (exps : List ℕ) : List (List Bool) :=
  let gWord := F.encode d (F.generator d)
  exps.map fun e => F.smul (d, e, gWord)

private theorem vectorGensFromExps_ofFn (d : F.Desc) (len : ℕ) (exps : Fin len → ℕ) :
    F.vectorGensFromExps d (List.ofFn exps) =
      List.ofFn fun j => F.encode d
        (F.vectorGensOfExps d len (fun i => (exps i : ZMod (F.order d))) j) := by
  simp only [vectorGensFromExps, vectorGensOfExps, List.map_ofFn]
  congr 1
  funext j
  exact F.smul_encode d (exps j) (F.generator d)

/-- Sample `len` pairwise distinct non-identity generators different from `F.generator d` via
sequential without-replacement sampling of exponents in `{2, ..., F.order d - 1}` (failing closed
to `[]` when `F.order d < len + 2`), and encode them. -/
noncomputable def vectorSampleGensWord (n : ℕ) (d : F.Desc) (len : ℕ) :
    ProbComp (List (List Bool)) :=
  let q := F.order d
  if q < len + 2 then
    pure []
  else do
    let ranks ← sampleDistinctRanks (n + (encNat q).length) q len 0
    return F.vectorGensFromExps d (unrankDistinctExps q len ranks)

/-- When `F.order d < len + 2`, `vectorSampleGensWord n d len` fails closed to `pure []`. -/
theorem vectorSampleGensWord_of_lt (n : ℕ) (d : F.Desc) {len : ℕ}
    (hord : F.order d < len + 2) :
    F.vectorSampleGensWord n d len = pure [] := by
  simp [vectorSampleGensWord, hord]

/-- Fair-coin without-replacement vector-generator sampling is uniform strict PPT in
`(1^n, d, 1^len)`. -/
theorem isPPTOn_vectorSampleGensWord :
    IsPPTOn (encProd encUnary (encProd F.encDesc encUnary)) (encList encBits)
      (fun ⟨n, d, len⟩ => F.vectorSampleGensWord n d len) := by
  let alt : ℕ × F.Desc × ℕ → ProbComp (List (List Bool)) := fun p => do
    let raws ← OracleComp.replicate p.2.2
      (ProbComp.sampleBinaryNat (p.1 + (encNat (F.order p.2.1)).length))
    return if F.order p.2.1 < p.2.2 + 2 then []
      else F.vectorGensFromExps p.2.1 (unrankDistinctExps (F.order p.2.1) p.2.2 raws)
  have halt : IsPPTOn (encProd encUnary (encProd F.encDesc encUnary)) (encList encBits) alt := by
    have _ := computableInPolyTime_unrankDistinctExps.comp (by realize_ppt : ComputableInPolyTime
      (fun p : (ℕ × F.Desc × ℕ) × List ℕ => ((F.order p.1.2.1, p.1.2.2), p.2))
      (encProd (encProd encUnary (encProd F.encDesc encUnary)) (encList encNat)) _)
    realize_ppt [alt, vectorGensFromExps]
  refine halt.congr fun ⟨n, d, len⟩ => ?_
  dsimp only [alt, vectorSampleGensWord]
  split_ifs with hlt
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
  · set q := F.order d
    set w := n + (encNat q).length
    rw [ProbComp.eval_bind, ProbComp.eval_bind, eval_sampleDistinctRanks,
      ProbComp.eval_replicate_iid, ← PMF.piFin_const]
    simp only [ProbComp.sampleModNat, ProbComp.eval_map, Nat.zero_add]
    rw [PMF.piFin_map (fun _ : Fin len => ProbComp.eval (ProbComp.sampleBinaryNat w))
      (fun j r => r % (q - 2 - j.val)), PMF.map_comp, PMF.bind_map, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun v _ => ?_
    have hcongr := unrankDistinctStep_mod_congr q len
      (List.ofFn v) (List.ofFn fun j => v j % (q - 2 - j.val)) ([], [])
      (by simp) fun j _ _ => by simp
    simp only [Function.comp_apply, unrankDistinctExps, hcongr]

/-- Every output in the support of `vectorSampleGensWord n d len` when `len + 2 ≤ F.order d`
encodes a `Fin len` vector of pairwise distinct non-identity group elements all distinct from
`F.generator d`. -/
theorem mem_support_vectorSampleGensWord (n : ℕ) (d : F.Desc) (len : ℕ)
    (hord : len + 2 ≤ F.order d) {gw : List (List Bool)}
    (hgw : gw ∈ (ProbComp.eval (F.vectorSampleGensWord n d len)).support) :
    ∃ gens : Fin len → F.Carrier d,
      gw = (List.ofFn fun j => F.encode d (gens j)) ∧
        (∀ j, gens j ≠ 0) ∧ (∀ j, gens j ≠ F.generator d) ∧ Function.Injective gens := by
  have hnot : ¬ F.order d < len + 2 := by omega
  simp only [vectorSampleGensWord, hnot, ↓reduceIte] at hgw
  supp_cases hgw with ⟨ranks, hranks, rfl⟩
  rw [eval_sampleDistinctRanks, PMF.mem_support_map_iff] at hranks
  obtain ⟨v, _, rfl⟩ := hranks
  set exps := unrankDistinctExps (F.order d) len (List.ofFn v)
  obtain ⟨hlen, hnd, hbd⟩ := unrankDistinctExps_spec hord (by simp : (List.ofFn v).length = len)
  let eFn : Fin len → ℕ := fun i => exps.getD i.val 0
  have heFn : List.ofFn eFn = exps := by
    apply List.ext_getElem
    · rw [List.length_ofFn, hlen]
    · intro i _ hi₂
      simp only [eFn, List.getElem_ofFn, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi₂, Option.getD_some]
  have heBd : ∀ j : Fin len, 2 ≤ eFn j ∧ eFn j < F.order d := fun j =>
    hbd (eFn j) (Eq.mp (congrArg (eFn j ∈ ·) heFn) (List.mem_ofFn.mpr ⟨j, rfl⟩))
  refine ⟨F.vectorGensOfExps d len fun i => (eFn i : ZMod (F.order d)),
    by rw [← F.vectorGensFromExps_ofFn d len eFn, heFn], fun j => ?_, fun j => ?_,
    fun i j hij => ?_⟩
  · intro h0
    have hz : (eFn j : ZMod (F.order d)) = 0 :=
      F.smul_generator_injective d (by simpa [vectorGensOfExps] using h0)
    have hval := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (heBd j).2, ZMod.val_zero] at hval
    have := (heBd j).1
    omega
  · intro h1
    have ho : (eFn j : ZMod (F.order d)) = 1 :=
      F.smul_generator_injective d (by simpa [vectorGensOfExps] using h1)
    have hval := congrArg ZMod.val ho
    rw [ZMod.val_natCast_of_lt (heBd j).2, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (F.prime_order d).one_lt] at hval
    have := (heBd j).1
    omega
  · have hcast : (eFn i : ZMod (F.order d)) = (eFn j : ZMod (F.order d)) :=
      F.smul_generator_injective d hij
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (heBd i).2, ZMod.val_natCast_of_lt (heBd j).2] at hval
    have hndFn : (List.ofFn eFn).Nodup := heFn.symm ▸ hnd
    exact (List.nodup_ofFn.mp hndFn) hval

private theorem piFin_dep_apply :
    ∀ {k : ℕ} {α : Fin k → Type*} (p : ∀ i, PMF (α i)) (v : ∀ i, α i),
      PMF.piFin p v = ∏ i, p i (v i)
  | 0, _, _, v => by
    simp only [PMF.piFin, PMF.pure_apply, Finset.univ_eq_empty, Finset.prod_empty,
      Subsingleton.elim v (fun i => i.elim0), ↓reduceIte]
  | _ + 1, _, p, v => by
    rw [PMF.piFin, PMF.bind_apply, Fin.prod_univ_succ, tsum_eq_single (v 0) fun a ha => by
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun w =>
        ite_eq_right fun h => (ha.symm (by rw [h, Fin.cons_zero])).elim, mul_zero]]
    rw [PMF.map_apply, tsum_eq_single (Fin.tail v) fun w hw =>
      ite_eq_right fun h => (hw.symm (by rw [h, Fin.tail_cons])).elim, piFin_dep_apply]
    simp only [Fin.cons_self_tail, ↓reduceIte, Fin.tail]

private theorem piFin_dep_map :
    ∀ {k : ℕ} {α β : Fin k → Type*} (p : ∀ i, PMF (α i)) (f : ∀ i, α i → β i),
      (PMF.piFin fun j => (p j).map (f j)) = (PMF.piFin p).map (fun v j => f j (v j))
  | 0, _, _, _, _ => by
    simpa only [PMF.piFin, PMF.pure_map] using congrArg PMF.pure (Subsingleton.elim _ _)
  | _ + 1, _, _, p, f => by
    simp only [PMF.piFin, PMF.map_bind, PMF.bind_map, piFin_dep_map (fun j => p j.succ),
      PMF.map_comp, Function.comp_def]
    refine congrArg (p 0).bind (funext fun a => congrArg (PMF.map · _) (funext fun v => ?_))
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ _ => rfl

private def unrankDistinctVec (q len : ℕ) (r : ∀ i : Fin len, ZMod (q - 2 - i.val)) :
    Fin len → ZMod q :=
  fun j => ((unrankDistinctExps q len (List.ofFn fun i => (r i).val)).getD j.val 0 : ZMod q)

private theorem unrankDistinctVec_injective {q len : ℕ} (hq : len + 2 ≤ q) :
    Function.Injective (unrankDistinctVec q len) := by
  have : NeZero q := ⟨by omega⟩
  intro r₁ r₂ h
  have hs (r : ∀ i : Fin len, ZMod (q - 2 - i.val)) :=
    unrankDistinctExps_spec hq (by simp : (List.ofFn fun i => (r i).val).length = len)
  have hexp : unrankDistinctExps q len (List.ofFn fun i => (r₁ i).val) =
      unrankDistinctExps q len (List.ofFn fun i => (r₂ i).val) :=
    List.ext_getElem ((hs r₁).1.trans (hs r₂).1.symm) fun i hi₁ hi₂ => by
      simpa only [unrankDistinctVec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
        List.getElem?_eq_getElem hi₂, Option.getD_some,
        ZMod.val_natCast_of_lt ((hs r₁).2.2 _ (List.getElem_mem hi₁)).2,
        ZMod.val_natCast_of_lt ((hs r₂).2.2 _ (List.getElem_mem hi₂)).2] using
        congrArg ZMod.val (congrFun h ⟨i, (hs r₁).1 ▸ hi₁⟩)
  have hbd (r : ∀ i : Fin len, ZMod (q - 2 - i.val)) j
      (hj : j < (List.ofFn fun i => (r i).val).length) :
      (List.ofFn fun i => (r i).val)[j] < q - 2 - (([] : List ℕ).length + j) := by
    have hj' : j < len := by simpa using hj
    have : NeZero (q - 2 - j) := ⟨by omega⟩
    simpa only [List.getElem_ofFn, List.length_nil, Nat.zero_add] using ZMod.val_lt (r ⟨j, hj'⟩)
  funext i
  have : NeZero (q - 2 - i.val) := ⟨by omega⟩
  exact ZMod.val_injective _ (congrFun (List.ofFn_injective
    (unrankDistinctStep_inj q len _ _ ([], []) (by simp) rfl (by simp)
      (hbd r₁) (hbd r₂) hexp)) i)

private theorem closeTo_unrankDistinct_uniform (n : ℕ) (d : F.Desc) (len : ℕ)
    (hord : len + 2 ≤ F.order d) :
    haveI (i : Fin len) : NeZero (F.order d - 2 - i.val) := ⟨by omega⟩
    CloseTo ((PMF.uniformOfFintype (∀ i : Fin len, ZMod (F.order d - 2 - i.val))).map
        ((fun exps => List.ofFn fun j => F.encode d (F.vectorGensOfExps d len exps j)) ∘
          unrankDistinctVec (F.order d) len))
      (ProbComp.eval (F.vectorSampleGensWord n d len)) ((len : ℝ≥0∞) / 2 ^ n) := by
  set q := F.order d
  have (i : Fin len) : NeZero (q - 2 - i.val) := ⟨by omega⟩
  have hcoord (j : Fin len) :
      CloseTo (PMF.uniformOfFintype (ZMod (q - 2 - j.val)))
        ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat q).length) (q - 2 - j.val))).map
          (Nat.cast : ℕ → ZMod (q - 2 - j.val))) ((1 : ℝ≥0∞) / 2 ^ n) := by
    refine (Probability.closeTo_uniform_sampleModNat (n + (encNat q).length) _).mono ?_
    rw [pow_add, ← ENNReal.mul_div_mul_right 1 (2 ^ n)
      (show (2 : ℝ≥0∞) ^ (encNat q).length ≠ 0 by positivity) (by finiteness), one_mul]
    exact ENNReal.div_le_div_right (by
      have hsz : q < 2 ^ (encNat q).length := by
        simpa only [encNat_apply, ← Nat.size_eq_bits_len] using Nat.lt_size_self q
      exact_mod_cast (by omega : q - 2 - j.val ≤ 2 ^ (encNat q).length)) _
  have hpi := (CloseTo.piFin_sum hcoord).map
    ((fun exps => List.ofFn fun j => F.encode d (F.vectorGensOfExps d len exps j)) ∘
      unrankDistinctVec q len)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
    show PMF.piFin (fun j : Fin len => PMF.uniformOfFintype (ZMod (q - 2 - j.val))) =
      PMF.uniformOfFintype (∀ i : Fin len, ZMod (q - 2 - i.val)) from
        (PMF.ext fun v => piFin_dep_apply _ v).trans PMF.pi_uniformOfFintype] at hpi
  refine (Eq.mp (congrArg (CloseTo _ · _) ?_) hpi)
  rw [piFin_dep_map, PMF.map_comp, vectorSampleGensWord, ite_eq_right_iff.mpr fun h => by omega,
    ProbComp.eval_bind, eval_sampleDistinctRanks, PMF.bind_map, ← PMF.bind_pure_comp]
  simp only [ProbComp.eval_pure, Function.comp_def, Nat.zero_add]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun v hv => congrArg PMF.pure ?_
  have hofFn : (List.ofFn fun i : Fin len => ((v i : ZMod (q - 2 - i.val))).val) = List.ofFn v :=
    congrArg List.ofFn (funext fun i => ZMod.val_natCast_of_lt (by
      obtain ⟨x, _, hx⟩ := (PMF.mem_support_map_iff _ _ _).mp
        (ProbComp.eval_sampleModNat .. ▸ (PMF.mem_support_piFin_iff _ _).mp hv i)
      exact hx ▸ Nat.mod_lt x (by omega)))
  set exps := unrankDistinctExps q len (List.ofFn v)
  have heq : List.ofFn (fun j : Fin len => exps.getD j.val 0) = exps :=
    List.ext_getElem (by rw [List.length_ofFn, (unrankDistinctExps_spec hord (by simp)).1])
      fun i _ hi₂ => by simp [List.getD_eq_getElem?_getD, hi₂]
  unfold unrankDistinctVec
  rw [hofFn, ← F.vectorGensFromExps_ofFn d len (fun j => exps.getD j.val 0), heq]

private theorem closeTo_vectorSampleGensWord_of_le (n : ℕ) (d : F.Desc) (len : ℕ)
    (hord : len + 2 ≤ F.order d) :
    CloseTo ((F.vectorIdealGensLaw d len).map fun gens => List.ofFn fun j => F.encode d (gens j))
      (ProbComp.eval (F.vectorSampleGensWord n d len))
      ((((len * (len + 3) / 2 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) +
        (len : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  set q := F.order d
  have (i : Fin len) : NeZero (q - 2 - i.val) := ⟨by omega⟩
  have : NeZero q := ⟨(F.prime_order d).ne_zero⟩
  have hraw := (PMF.closeTo_uniformOfFintype_map_of_injective
    (unrankDistinctVec_injective hord)).map
    (fun exps => List.ofFn fun j => F.encode d (F.vectorGensOfExps d len exps j))
  rw [PMF.map_comp, show (PMF.uniformOfFintype (Fin len → ZMod q)).map
      (fun exps => List.ofFn fun j => F.encode d (F.vectorGensOfExps d len exps j)) =
      (F.vectorIdealGensLaw d len).map fun gens => List.ofFn fun j => F.encode d (gens j) from
        by simp only [vectorIdealGensLaw, PMF.map_comp, Function.comp_def, q]] at hraw
  have h1 := hraw.mono (δ := (((len * (len + 3) / 2 : ℕ) : ℝ≥0∞) / q)) (by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi, ZMod.card]
    have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
    rw [ENNReal.div_le_iff (Nat.cast_ne_zero.mpr (pow_ne_zero len (F.prime_order d).ne_zero))
        (ENNReal.natCast_ne_top _), div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl hq0) (Or.inl (ENNReal.natCast_ne_top _)),
      mul_comm _ (q : ℝ≥0∞)]
    exact_mod_cast falling_mul_diff_le q len)
  refine (h1.trans (F.closeTo_unrankDistinct_uniform n d len hord)).mono (le_of_eq ?_)
  rw [ENNReal.coe_add, ENNReal.coe_div (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero),
    ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_natCast,
    ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat]

open Classical in
/-- Fair-coin without-replacement `vectorSampleGensWord` is within statistical distance
`(len * (len + 3) / 2) / F.order d + len / 2 ^ n` of the exact uniform `vectorIdealGensLaw`. -/
theorem closeTo_vectorSampleGensWord (n : ℕ) (d : F.Desc) (len : ℕ) :
    CloseTo ((F.vectorIdealGensLaw d len).map fun gens => List.ofFn fun j => F.encode d (gens j))
      (ProbComp.eval (F.vectorSampleGensWord n d len))
      (((len * (len + 3) / 2 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) + (len : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  by_cases hord : len + 2 ≤ F.order d
  · exact F.closeTo_vectorSampleGensWord_of_le n d len hord
  · have hq : 2 ≤ F.order d := (F.prime_order d).two_le
    have hnum : F.order d ≤ len * (len + 3) / 2 := by
      have : 2 * (len + 1) ≤ len * (len + 3) := by nlinarith
      omega
    have hge1 : (1 : ℝ≥0∞) ≤
        ((((len * (len + 3) / 2 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) +
          (len : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_add, ENNReal.coe_div (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero),
        ENNReal.coe_natCast, ENNReal.coe_natCast]
      refine le_trans ?_ le_self_add
      rw [ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
      exact_mod_cast hnum
    exact fun E => (PMF.toOuterMeasure_le_one _ E).trans (le_add_of_nonneg_of_le zero_le hge1)

/-- Encoding a `Fin len` vector of group elements via `F.encode d` is injective. -/
theorem ofFn_encode_injective (d : F.Desc) (len : ℕ) :
    Function.Injective (fun gens : Fin len → F.Carrier d =>
      List.ofFn fun j => F.encode d (gens j)) := fun _ _ h =>
  funext fun j => F.encode_injective d (congrFun (List.ofFn_injective h) j)

/-! ### Non-trivial vector-relation predicate and game -/

/-- `rel` is a non-trivial canonical linear relation among `F.generator d` and `gens`:
`rel.coeffs` has length `len`, every scalar is canonical (`< F.order d`), at least one scalar (on
`F.generator d` or on `gens`) is nonzero modulo `F.order d`, and the weighted sum vanishes in
`F.Carrier d`. -/
@[expose] def IsVectorRelation (d : F.Desc) {len : ℕ} (gens : Fin len → F.Carrier d)
    (rel : VectorRelWord) : Prop :=
  rel.coeffs.length = len ∧
  rel.gCoeff < F.order d ∧
  (∀ c ∈ rel.coeffs, c < F.order d) ∧
  ((rel.gCoeff : ZMod (F.order d)) ≠ 0 ∨
    ∃ j : Fin len, (rel.coeffs.getD j.val 0 : ZMod (F.order d)) ≠ 0) ∧
  (rel.gCoeff : ZMod (F.order d)) • F.generator d +
    ∑ j : Fin len, (rel.coeffs.getD j.val 0 : ZMod (F.order d)) • gens j = 0

/-- Because `F.generator d ≠ 0`, every non-trivial relation has a nonzero coefficient among the
sampled generators `gens`. -/
theorem exists_coeff_ne_zero_of_isVectorRelation {d : F.Desc} {len : ℕ}
    {gens : Fin len → F.Carrier d} {rel : VectorRelWord} (h : F.IsVectorRelation d gens rel) :
    ∃ j : Fin len, (rel.coeffs.getD j.val 0 : ZMod (F.order d)) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hsum : (∑ j : Fin len, (rel.coeffs.getD j.val 0 : ZMod (F.order d)) • gens j) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hall j, zero_smul]
  have hg0 : (rel.gCoeff : ZMod (F.order d)) • F.generator d = 0 := by
    simpa only [hsum, add_zero] using h.2.2.2.2
  have hc0 : (rel.gCoeff : ZMod (F.order d)) = 0 :=
    F.smul_generator_injective d (by simpa only [zero_smul] using hg0)
  rcases h.2.2.2.1 with hne | ⟨j, hj⟩
  · exact hne hc0
  · exact hj (hall j)

/-- The discrete-logarithm relation game at vector length `len n`: draw `d ← setup n`, sample
`len n` generators with `vectorSampleGensWord`, run `A`, and accept when `A` outputs a valid
non-trivial `IsVectorRelation`. -/
@[expose] noncomputable def vectorRelationGame (setup : ℕ → PMF F.Desc) (len : ℕ → ℕ)
    (A : F.VectorRelAdversary) (n : ℕ) : Game := do
  let d ← setup n
  let gw ← ProbComp.eval (F.vectorSampleGensWord n d (len n))
  let rel ← ProbComp.eval (A n (d, gw))
  return open Classical in
    decide (∃ gens : Fin (len n) → F.Carrier d,
      (List.ofFn fun j => F.encode d (gens j)) = gw ∧ F.IsVectorRelation d gens rel)

/-! ### Generator-embedding reduction to `DiscreteLog` -/

/-- Embed `h : F.Carrier d` into `len` group elements using scalar pairs `(c, β)`: slot `j`
receives `c j • h + β j • F.generator d`. -/
private def vectorEmbedExps (d : F.Desc) (h : F.Carrier d) (len : ℕ)
    (c β : Fin len → ZMod (F.order d)) : Fin len → F.Carrier d :=
  fun j => c j • h + β j • F.generator d

private theorem vectorEmbedExps_smul_generator (d : F.Desc) (α : ZMod (F.order d)) (len : ℕ)
    (c β : Fin len → ZMod (F.order d)) :
    F.vectorEmbedExps d (α • F.generator d) len c β =
      F.vectorGensOfExps d len (fun j => c j * α + β j) :=
  funext fun j => by simp [vectorEmbedExps, vectorGensOfExps, smul_smul, add_smul]

/-- Word-level generator embedding `c_j • hWord + β_j • gWord`. -/
private def vectorEmbedGensFromExps (d : F.Desc) (hWord : List Bool)
    (cExps βExps : List ℕ) : List (List Bool) :=
  let gWord := F.encode d (F.generator d)
  (cExps.zip βExps).map fun p =>
    F.add (d, F.smul (d, p.1, hWord), F.smul (d, p.2, gWord))

private theorem vectorEmbedGensFromExps_ofFn (d : F.Desc) (len : ℕ) (h : F.Carrier d)
    (c β : Fin len → ℕ) :
    F.vectorEmbedGensFromExps d (F.encode d h) (List.ofFn c) (List.ofFn β) =
      List.ofFn fun j => F.encode d (F.vectorEmbedExps d h len
        (fun i => (c i : ZMod (F.order d))) (fun i => (β i : ZMod (F.order d))) j) := by
  simp only [vectorEmbedGensFromExps, vectorEmbedExps]
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_map, List.length_zip, List.length_ofFn, min_self] at hi
  simp [F.smul_encode, F.add_encode]

private theorem computableInPolyTime_vectorEmbedGensFromExps {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {hWord : α → List Bool} {cExps βExps : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hh : ComputableInPolyTime hWord enc encBits)
    (hc : ComputableInPolyTime cExps enc (encList encNat))
    (hβ : ComputableInPolyTime βExps enc (encList encNat)) :
    ComputableInPolyTime (fun a => F.vectorEmbedGensFromExps (d a) (hWord a) (cExps a) (βExps a))
      enc (encList encBits) := by
  realize_ppt [vectorEmbedGensFromExps]

/-- Recover the embedded discrete logarithm `α` from a candidate relation `rel` under
`(cExps, βExps)` by computing `-(gCoeff + β ⋅ rel.coeffs) / (c ⋅ rel.coeffs) mod q`. -/
private def vectorDLFromRelWord (d : F.Desc) (cExps βExps : List ℕ)
    (rel : VectorRelWord) : List Bool :=
  let q := F.order d
  let denom := dotProductNat q cExps rel.coeffs
  let numer := negModNat q ((rel.gCoeff % q + dotProductNat q βExps rel.coeffs) % q)
  if denom % q = 0 then [] else ((numer * invModNat q denom) % q).bits

private theorem computableInPolyTime_vectorDLFromRelWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {cExps βExps : α → List ℕ} {rel : α → VectorRelWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hc : ComputableInPolyTime cExps enc (encList encNat))
    (hβ : ComputableInPolyTime βExps enc (encList encNat))
    (hrel : ComputableInPolyTime rel enc encVectorRelWord) :
    ComputableInPolyTime (fun a => F.vectorDLFromRelWord (d a) (cExps a) (βExps a) (rel a))
      enc encBits := by
  refine (ComputableInPolyTime.ite'
    (by realize_ppt : ComputableInPolyTime (fun a =>
      decide (dotProductNat (F.order (d a)) (cExps a) (rel a).coeffs % F.order (d a) = 0))
      enc encBool) (.const [])
    (by realize_ppt : ComputableInPolyTime (fun a =>
      ((negModNat (F.order (d a))
          (((rel a).gCoeff % F.order (d a) +
              dotProductNat (F.order (d a)) (βExps a) (rel a).coeffs) % F.order (d a)) *
        invModNat (F.order (d a))
          (dotProductNat (F.order (d a)) (cExps a) (rel a).coeffs)) % F.order (d a)).bits)
      enc encBits)).of_enc_eq fun _ => by
    simp only [vectorDLFromRelWord, decide_eq_true_eq]

private theorem dotProductNat_ofFn_list {q len : ℕ} (exps : Fin len → ℕ) (cs : List ℕ)
    (hlen : cs.length = len) :
    (dotProductNat q (List.ofFn exps) cs : ZMod q) =
      ∑ j : Fin len, (exps j : ZMod q) * (cs.getD j.val 0 : ZMod q) := by
  rw [dotProductNat_cast]
  have hzip : (List.ofFn exps).zip cs = List.ofFn fun j : Fin len => (exps j, cs.getD j.val 0) := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi _
    have hil : i < cs.length := by
      simp only [List.length_zip, List.length_ofFn, hlen, min_self] at hi
      omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil]
  rw [hzip, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem vectorDLFromRelWord_spec (d : F.Desc) (α : ZMod (F.order d)) (len : ℕ)
    (cExps βExps : Fin len → ℕ) {rel : VectorRelWord}
    (hrel : F.IsVectorRelation d (F.vectorEmbedExps d (α • F.generator d) len
      (fun j => (cExps j : ZMod (F.order d))) (fun j => (βExps j : ZMod (F.order d)))) rel)
    (hcne : ∑ j : Fin len, (cExps j : ZMod (F.order d)) *
      (rel.coeffs.getD j.val 0 : ZMod (F.order d)) ≠ 0) :
    (ofBits (F.vectorDLFromRelWord d (List.ofFn cExps) (List.ofFn βExps) rel) :
      ZMod (F.order d)) = α := by
  have hcd : (dotProductNat (F.order d) (List.ofFn cExps) rel.coeffs : ZMod (F.order d)) ≠ 0 := by
    rwa [dotProductNat_ofFn_list cExps rel.coeffs hrel.1]
  have hcond : ¬ (dotProductNat (F.order d) (List.ofFn cExps) rel.coeffs % F.order d = 0) :=
    fun h0 => hcd (by rw [← ZMod.natCast_mod, h0, Nat.cast_zero])
  let v (j : Fin len) : ZMod (F.order d) := (rel.coeffs.getD j.val 0 : ZMod (F.order d))
  have hlin := F.smul_generator_injective d (show ((∑ j, (cExps j : ZMod (F.order d)) * v j) * α +
      ((rel.gCoeff : ZMod (F.order d)) + ∑ j, (βExps j : ZMod (F.order d)) * v j)) •
        F.generator d = (0 : ZMod (F.order d)) • F.generator d by
    have h0 := hrel.2.2.2.2
    simp only [vectorEmbedExps, smul_add, smul_smul, Finset.sum_add_distrib] at h0
    simp only [add_smul, Finset.sum_mul, Finset.sum_smul, zero_smul, mul_assoc, v]
    simp_rw [mul_comm (cExps _ : ZMod (F.order d)), mul_comm (βExps _ : ZMod (F.order d)),
      mul_assoc, mul_comm α]
    rw [← h0]
    abel)
  simp only [vectorDLFromRelWord, hcond, ↓reduceIte, ofBits_bits, ZMod.natCast_mod, Nat.cast_mul,
    negModNat_natCast, Nat.cast_add, invModNat_cast hcd, dotProductNat_ofFn_list _ _ hrel.1]
  symm
  field_simp [hcne]
  linear_combination hlin

private theorem prob_dot_eq_zero {q m : ℕ} [Fact q.Prime] {v : Fin m → ZMod q}
    (hne : ∃ j₀ : Fin m, v j₀ ≠ 0) :
    ((PMF.uniformOfFintype (Fin m → ZMod q)).bind fun c =>
      PMF.pure (decide (∑ j : Fin m, c j * v j = 0))) true = (q : ℝ≥0∞)⁻¹ := by
  classical
  obtain ⟨j₀, hj₀⟩ := hne
  let f : (Fin m → ZMod q) →+ ZMod q :=
    ⟨⟨fun c => ∑ j, c j * v j, by simp⟩, fun a b => by simp [add_mul, Finset.sum_add_distrib]⟩
  have hmap := Probability.PMF.uniformOfFintype_map_addHom f fun a =>
    ⟨Pi.single j₀ (a * (v j₀)⁻¹), by simp [f, Pi.single_apply, hj₀]⟩
  rw [show ((PMF.uniformOfFintype (Fin m → ZMod q)).bind fun c =>
      PMF.pure (decide (∑ j, c j * v j = 0))) =
      ((PMF.uniformOfFintype (Fin m → ZMod q)).map f).bind fun y => PMF.pure (decide (y = 0)) from
    (PMF.bind_map (PMF.uniformOfFintype (Fin m → ZMod q)) f fun y =>
      PMF.pure (decide (y = 0))).symm, hmap]
  simp [Probability.PMF.uniformOfFintype_apply, ZMod.card]

/-- Discrete-logarithm adversary built from a vector-relation adversary `A`: embeds `h` into
`len n` group elements via `(c, β)` and solves
`(c ⋅ rel.coeffs) * α + (gCoeff + β ⋅ rel.coeffs) = 0`. -/
noncomputable def vectorRelationToDLAdversary (len : ℕ → ℕ) (A : F.VectorRelAdversary)
    (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let q := F.order input.1
  let cRaw ← OracleComp.replicate (len n) (F.sampleExp n input.1)
  let βRaw ← OracleComp.replicate (len n) (F.sampleExp n input.1)
  let cExps := cRaw.map (· % q)
  let βExps := βRaw.map (· % q)
  let gw := F.vectorEmbedGensFromExps input.1 input.2 cExps βExps
  let rel ← A n (input.1, gw)
  return F.vectorDLFromRelWord input.1 cExps βExps rel

/-- `vectorRelationToDLAdversary len A` is uniform strict PPT whenever `len` is computable in unary
polynomial time and `A` is uniform strict PPT. -/
theorem isPPTOn_vectorRelationToDLAdversary {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary)
    {A : F.VectorRelAdversary} (hA : A.IsPPT) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => F.vectorRelationToDLAdversary len A input.1 input.2) := by
  let E0 := encProd encUnary (encProd F.encDesc encBits)
  let E2 := encProd (encProd E0 (encList encNat)) (encList encNat)
  let E3 := encProd E2 encVectorRelWord
  have _ : ComputableInPolyTime (fun a : ((ℕ × F.Desc × List Bool) × List ℕ) × List ℕ =>
      F.vectorEmbedGensFromExps a.1.1.2.1 a.1.1.2.2
        (a.1.2.map (· % F.order a.1.1.2.1)) (a.2.map (· % F.order a.1.1.2.1)))
      E2 (encList encBits) :=
    F.computableInPolyTime_vectorEmbedGensFromExps (by realize_ppt [E2, E0])
      (by realize_ppt [E2, E0]) (by realize_ppt [E2, E0]) (by realize_ppt [E2, E0])
  have _ : ComputableInPolyTime
      (fun a : (((ℕ × F.Desc × List Bool) × List ℕ) × List ℕ) × VectorRelWord =>
        F.vectorDLFromRelWord a.1.1.1.2.1
          (a.1.1.2.map (· % F.order a.1.1.1.2.1)) (a.1.2.map (· % F.order a.1.1.1.2.1)) a.2)
      E3 encBits :=
    F.computableInPolyTime_vectorDLFromRelWord (by realize_ppt [E3, E2, E0])
      (by realize_ppt [E3, E2, E0]) (by realize_ppt [E3, E2, E0]) (by realize_ppt [E3, E2, E0])
  have _ : IsPPTOn (encProd encUnary (encProd F.encDesc (encList encBits))) encVectorRelWord
      (fun input => A input.1 input.2) := hA
  dsimp only [vectorRelationToDLAdversary, E3, E2, E0] at *
  realize_ppt

section ControlProfileReduction

open Probability.ControlTime

/-- Word encoding for vector-generator challenge inputs `(n, d, gw)`. -/
abbrev encVectorChallengeInput : (ℕ × F.Desc × List (List Bool)) ↪ List Bool :=
  encProd encUnary (encProd F.encDesc (encList encBits))

/-- Finite-control `ControlProfile` admissibility for a `VectorRelAdversary`. -/
abbrev WithinVectorRelControl (n : ℕ) (B : ControlProfile)
    (A : F.VectorRelAdversary) : Prop :=
  WithinControlProfile F.encVectorChallengeInput encVectorRelWord n B
    (fun input => A input.1 input.2)

-- Checked input-reading non-vacuity witness for `WithinVectorRelControl`: reads `input.1`
-- (`F.Desc`) and `input.2` (`List (List Bool)`) via `F.add`.
private example :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, F.WithinVectorRelControl n B fun _ input =>
        let g := F.encode input.1 0
        pure ⟨(F.add (input.1, input.2.headD g, g)).length, []⟩ := by
  have h1 : ComputableInPolyTime (fun p : ℕ × F.Desc × List (List Bool) => p.2.1)
      F.encVectorChallengeInput F.encDesc := by realize_ppt
  have h2 : ComputableInPolyTime (fun p : ℕ × F.Desc × List (List Bool) =>
      p.2.2.headD (F.encode p.2.1 0)) F.encVectorChallengeInput encBits := by realize_ppt
  have h3 : ComputableInPolyTime (fun p : ℕ × F.Desc × List (List Bool) => F.encode p.2.1 0)
      F.encVectorChallengeInput encBits := by realize_ppt
  have _ := F.computableInPolyTime_add_comp h1 h2 h3
  have hout : ComputableInPolyTime (fun p : ℕ × F.Desc × List (List Bool) =>
      (⟨(F.add (p.2.1, p.2.2.headD (F.encode p.2.1 0), F.encode p.2.1 0)).length, []⟩ :
        VectorRelWord)) F.encVectorChallengeInput encVectorRelWord := by realize_ppt
  exact exists_withinControlProfile_of_isPPTOn hout.isPPTOn

/-- Step schedule of the three-stage `vectorRelationToDLAdversary` reduction over a
`WithinVectorRelControl` subroutine with step profile `t` and glue constants `(c, d)`. -/
@[expose] def vectorRelControlSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (seqTime (fun m => 2 * gluePoly c d m) (fun m => gluePoly c d m + prepareSteps c d t m))
    (gluePoly c d)

/-- Finite-control profile lifted across `vectorRelationToDLAdversary` with reduction overheads
`(kGlue, sGlue, c, d)`. -/
@[expose] def vectorRelControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := vectorRelControlSteps c d B.profile

/-- Polynomial closure of `vectorRelControlSteps`. -/
theorem polynomiallyBounded_vectorRelControlSteps {c d : ℕ} {t : ℕ → ℕ}
    (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (vectorRelControlSteps c d t) :=
  polynomiallyBounded_seqTime
    (polynomiallyBounded_seqTime
      ((PolynomiallyBounded.const 2).mul (polynomiallyBounded_gluePoly c d))
      ((polynomiallyBounded_gluePoly c d).add (polynomiallyBounded_prepareSteps ht)))
    (polynomiallyBounded_gluePoly c d)

private lemma prepareSteps_mono_le {c₁ c₂ d₁ d₂ : ℕ} (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) (t : ℕ → ℕ)
    (m : ℕ) : prepareSteps c₁ d₁ t m ≤ prepareSteps c₂ d₂ t m := by
  have h₁ := gluePoly_mono hc hd (le_refl m)
  have h₂ := stepEnvelope_mono t h₁
  simp only [prepareSteps]
  omega

private noncomputable def vectorEmbedSampleStage (len : ℕ → ℕ)
    (p : ℕ × F.Desc × List Bool) : ProbComp (List ℕ × List ℕ × List (List Bool)) := do
  let q := F.order p.2.1
  let cRaw ← OracleComp.replicate (len p.1) (F.sampleExp p.1 p.2.1)
  let βRaw ← OracleComp.replicate (len p.1) (F.sampleExp p.1 p.2.1)
  let cExps := cRaw.map (· % q)
  let βExps := βRaw.map (· % q)
  return (cExps, βExps, F.vectorEmbedGensFromExps p.2.1 p.2.2 cExps βExps)

private theorem isPPTOn_vectorEmbedSampleStage {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    IsPPTOn F.encDiscreteLogInput
      (encProd (encList encNat) (encProd (encList encNat) (encList encBits)))
      (F.vectorEmbedSampleStage len) := by
  have _ : ComputableInPolyTime (fun p : ((ℕ × F.Desc × List Bool) × List ℕ) × List ℕ =>
      (p.1.2.map (· % F.order p.1.1.2.1), p.2.map (· % F.order p.1.1.2.1),
        F.vectorEmbedGensFromExps p.1.1.2.1 p.1.1.2.2
          (p.1.2.map (· % F.order p.1.1.2.1)) (p.2.map (· % F.order p.1.1.2.1))))
      (encProd (encProd F.encDiscreteLogInput (encList encNat)) (encList encNat))
      (encProd (encList encNat) (encProd (encList encNat) (encList encBits))) :=
    (by realize_ppt : ComputableInPolyTime
        (fun p : ((ℕ × F.Desc × List Bool) × List ℕ) × List ℕ =>
          p.1.2.map (· % F.order p.1.1.2.1)) _ _).prod
      ((by realize_ppt : ComputableInPolyTime
          (fun p : ((ℕ × F.Desc × List Bool) × List ℕ) × List ℕ =>
            p.2.map (· % F.order p.1.1.2.1)) _ _).prod
        (F.computableInPolyTime_vectorEmbedGensFromExps (by realize_ppt) (by realize_ppt)
          (by realize_ppt) (by realize_ppt)))
  realize_ppt [vectorEmbedSampleStage]

private noncomputable def vectorEmbedPostStage (F : PrimeOrderGroupFamily)
    (A : F.VectorRelAdversary)
    (z : (ℕ × F.Desc × List Bool) × (List ℕ × List ℕ × List (List Bool))) :
    ProbComp ((F.Desc × List ℕ × List ℕ) × VectorRelWord) :=
  (fun rel => ((z.1.2.1, z.2.1, z.2.2.1), rel)) <$> A z.1.1 (z.1.2.1, z.2.2.2)

private theorem exists_withinControlProfile_vectorEmbedStage2 :
    ∃ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : F.VectorRelAdversary),
        F.WithinVectorRelControl n B A →
        WithinControlProfile
          (encProd F.encDiscreteLogInput
            (encProd (encList encNat) (encProd (encList encNat) (encList encBits))))
          (encProd (encProd F.encDesc (encProd (encList encNat) (encList encNat)))
            encVectorRelWord)
          n ⟨B.tapes + k₂, B.states + s₂,
            fun m => gluePoly c₂ d₂ m + prepareSteps c₂ d₂ B.profile m⟩
          (F.vectorEmbedPostStage A) := by
  let EM := encProd (encList encNat) (encProd (encList encNat) (encList encBits))
  let EK := encProd F.encDesc (encProd (encList encNat) (encList encNat))
  have hprep : ComputableInPolyTime
      (fun z : (ℕ × F.Desc × List Bool) × (List ℕ × List ℕ × List (List Bool)) =>
        (z.1.1, z.1.2.1, z.2.2.2))
      (encProd F.encDiscreteLogInput EM) F.encVectorChallengeInput := by realize_ppt [EM]
  have hkeep1 : ComputableInPolyTime
      (fun z : (ℕ × F.Desc × List Bool) × (List ℕ × List ℕ × List (List Bool)) =>
        (z.1.2.1, z.2.1, z.2.2.1))
      (encProd F.encDiscreteLogInput EM) EK := by realize_ppt [EM, EK]
  obtain ⟨tp, sp, cp, dp, hcp, hdp, hprepare⟩ := exists_prepare_controlTime hprep
  obtain ⟨tk, sk, ck, dk, hck, hdk, hkeep⟩ := exists_keep_controlTime hkeep1
  refine ⟨tk + tp + 2, sk + sp + compOverheadStates, cp + ck, dp + dk,
    by omega, by omega, fun n B A hA => ?_⟩
  refine (hkeep (hprepare hA)).mono (by dsimp only; omega) (by dsimp only; omega) fun z => ?_
  dsimp only [EM, prepareSteps]
  set len := (encProd F.encDiscreteLogInput
    (encProd (encList encNat) (encProd (encList encNat) (encList encBits))) z).length
  have hg₁ := gluePoly_mono (Nat.le_add_left ck cp) (Nat.le_add_left dk dp) (le_refl len)
  have hg₂ := gluePoly_mono (Nat.le_add_right cp ck) (Nat.le_add_right dp dk) (le_refl len)
  have hse := stepEnvelope_mono B.profile hg₂
  omega

/-- Finite-control bound for `vectorRelationToDLAdversary len A`: there exist reduction overheads
`(kGlue, sGlue, c, d)` depending only on `(F, len)` (independent of `n`, `B`, and `A`) that lift
any `WithinVectorRelControl` adversary to `WithinDiscreteLogControl` at the explicit profile shape
`vectorRelControlProfile kGlue sGlue c d B`. -/
theorem exists_withinControlProfile_vectorRelationToDLAdversary {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : F.VectorRelAdversary),
        F.WithinVectorRelControl n B A →
        F.WithinDiscreteLogControl n (vectorRelControlProfile kGlue sGlue c d B)
          (F.vectorRelationToDLAdversary len A) := by
  let EK := encProd F.encDesc (encProd (encList encNat) (encList encNat))
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, hfirst⟩ :=
    exists_keep_ppt_controlTime (F.isPPTOn_vectorEmbedSampleStage hlen)
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hstage2⟩ := F.exists_withinControlProfile_vectorEmbedStage2
  have hpost : ComputableInPolyTime
      (fun w : (F.Desc × List ℕ × List ℕ) × VectorRelWord =>
        F.vectorDLFromRelWord w.1.1 w.1.2.1 w.1.2.2 w.2)
      (encProd EK encVectorRelWord) encBits :=
    F.computableInPolyTime_vectorDLFromRelWord (by realize_ppt [EK]) (by realize_ppt [EK])
      (by realize_ppt [EK]) (by realize_ppt)
  obtain ⟨tpost, spost, cpost, dpost, hcp, hdp, hpure⟩ := exists_pure_controlTime hpost
  let c := max c₁ (max c₂ cpost)
  let d := max d₁ (max d₂ dpost)
  refine ⟨tpost + k₂ + t₁ + 4, s₁ + s₂ + spost + compOverheadStates + compOverheadStates,
    c, d, le_trans hc₁ (le_max_left _ _), le_trans hd₁ (le_max_left _ _), fun n B A hA => ?_⟩
  have hc₂' : c₂ ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
  have hd₂' : d₂ ≤ d := le_trans (le_max_left _ _) (le_max_right _ _)
  have hcp' : cpost ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
  have hdp' : dpost ≤ d := le_trans (le_max_right _ _) (le_max_right _ _)
  have h1 := hfirst.mono le_rfl le_rfl
    (t₂ := fun p => 2 * gluePoly c d (F.encDiscreteLogInput p).length)
    fun p => Nat.mul_le_mul_left 2 (gluePoly_mono (le_max_left _ _) (le_max_left _ _) le_rfl)
  let EM := encProd F.encDiscreteLogInput
    (encProd (encList encNat) (encProd (encList encNat) (encList encBits)))
  have h2 := (hstage2 n B A hA).mono le_rfl le_rfl
    (t₂ := fun z => gluePoly c d (EM z).length + prepareSteps c d B.profile (EM z).length)
    fun z => Nat.add_le_add (gluePoly_mono hc₂' hd₂' le_rfl)
      (prepareSteps_mono_le hc₂' hd₂' B.profile (EM z).length)
  have h3 := hpure.mono le_rfl le_rfl
    (t₂ := fun w => gluePoly c d ((encProd EK encVectorRelWord) w).length)
    fun w => gluePoly_mono hcp' hdp' le_rfl
  have hcomb12 := ComputesInControlTimeOn.bind_seqTime
    (t₁ := fun m => 2 * gluePoly c d m)
    (t₂ := fun m => gluePoly c d m + prepareSteps c d B.profile m)
    ((gluePoly_mono_right c d).add (prepareSteps_mono c d B.profile)) h1 h2
  refine ((hcomb12.bind_seqTime (gluePoly_mono_right c d) h3).mono
    (by dsimp only [vectorRelControlProfile]; omega)
    (by dsimp only [vectorRelControlProfile]; omega) fun _ => le_rfl).congr fun p => ?_
  simp [vectorEmbedSampleStage, vectorEmbedPostStage, vectorRelationToDLAdversary,
    ProbComp.eval_bind, ProbComp.eval_map]

end ControlProfileReduction

/-! ### Exact zero-guesser law and game hops -/

/-- The zero guesser `F.dlogZeroGuesser` wins `F.discreteLogGame setup` with probability equal to
the expected reciprocal group order `∑' d, setup n d * (F.order d)⁻¹`. -/
theorem discreteLogGame_dlogZeroGuesser_eq (setup : ℕ → PMF F.Desc) (n : ℕ) :
    F.discreteLogGame setup F.dlogZeroGuesser n true =
      ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ := by
  rw [discreteLogGame, PMF.monad_bind_eq_bind, PMF.bind_apply]
  refine tsum_congr fun d => congrArg (setup n d * ·) ?_
  have h0 : (ofBits ([] : List Bool) : ZMod (F.order d)) = 0 := by simp [ofBits]
  simp only [dlogZeroGuesser, ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.pure_bind, h0, Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true, ZMod.card]

private noncomputable def vectorRelIdealGame (setup : ℕ → PMF F.Desc) (len : ℕ → ℕ)
    (A : F.VectorRelAdversary) (n : ℕ) : Game := do
  let d ← setup n
  let gens ← F.vectorIdealGensLaw d (len n)
  let rel ← ProbComp.eval (A n (d, List.ofFn fun j => F.encode d (gens j)))
  return open Classical in decide (F.IsVectorRelation d gens rel)

private noncomputable def vectorRelToDLIdealGame (setup : ℕ → PMF F.Desc) (len : ℕ → ℕ)
    (A : F.VectorRelAdversary) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let c ← PMF.uniformOfFintype (Fin (len n) → ZMod (F.order d))
  let β ← PMF.uniformOfFintype (Fin (len n) → ZMod (F.order d))
  let gens := F.vectorEmbedExps d (α • F.generator d) (len n) c β
  let rel ← ProbComp.eval (A n (d, List.ofFn fun j => F.encode d (gens j)))
  let guess := F.vectorDLFromRelWord d (List.ofFn fun j => (c j).val)
    (List.ofFn fun j => (β j).val) rel
  return decide ((ofBits guess : ZMod (F.order d)) = α)

private theorem vectorRelationGame_le_ideal_add (setup : ℕ → PMF F.Desc) (len : ℕ → ℕ)
    (A : F.VectorRelAdversary) (n : ℕ) :
    F.vectorRelationGame setup len A n true ≤
      F.vectorRelIdealGame setup len A n true +
        ((len n * (len n + 3) / 2 : ℕ) : ℝ≥0∞) *
          F.discreteLogGame setup F.dlogZeroGuesser n true +
        ((len n : ℝ≥0∞) / 2 ^ n) := by
  classical
  simp only [vectorRelationGame, vectorRelIdealGame, discreteLogGame_dlogZeroGuesser_eq,
    rhl_inline]
  rw [← ENNReal.tsum_mul_left, PMF.bind_apply, PMF.bind_apply,
    ← one_mul ((len n : ℝ≥0∞) / 2 ^ n), ← PMF.tsum_coe (setup n), ← ENNReal.tsum_mul_right,
    ← tsum_add, ← tsum_add]
  refine tsum_le_tsum fun d => ?_
  have hrew : ((F.vectorIdealGensLaw d (len n)).map
      fun gens => List.ofFn fun j => F.encode d (gens j)).bind
      (fun gw => (ProbComp.eval (A n (d, gw))).bind fun rel =>
        PMF.pure (decide (∃ gens : Fin (len n) → F.Carrier d,
          (List.ofFn fun j => F.encode d (gens j)) = gw ∧ F.IsVectorRelation d gens rel))) =
      (F.vectorIdealGensLaw d (len n)).bind fun gens =>
        (ProbComp.eval (A n (d, List.ofFn fun j => F.encode d (gens j)))).bind fun rel =>
          PMF.pure (decide (F.IsVectorRelation d gens rel)) := by
    rw [PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun gens _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun rel _ => ?_
    congr 1
    simp only [decide_eq_decide]
    exact ⟨fun ⟨g, hg, h⟩ => (F.ofFn_encode_injective d (len n) hg) ▸ h, fun h => ⟨gens, rfl, h⟩⟩
  have hpt := ((F.closeTo_vectorSampleGensWord n d (len n)).symm.bind_left
    (fun gw => (ProbComp.eval (A n (d, gw))).bind fun rel =>
      PMF.pure (decide (∃ gens : Fin (len n) → F.Carrier d,
        (List.ofFn fun j => F.encode d (gens j)) = gw ∧ F.IsVectorRelation d gens rel)))) {true}
  simp only [PMF.toOuterMeasure_apply_singleton, hrew] at hpt
  rw [ENNReal.coe_add, ENNReal.coe_div (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero),
    ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_natCast,
    ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat, div_eq_mul_inv, ← add_assoc] at hpt
  calc setup n d * _ ≤ setup n d * _ := mul_le_mul_of_nonneg_left hpt zero_le
    _ = _ := by ring

private noncomputable def dlVecCont (d : F.Desc) (m n : ℕ) (A : F.VectorRelAdversary)
    (α : ZMod (F.order d)) (c β : Fin m → ZMod (F.order d)) : Game := do
  let cExps := List.ofFn fun j => (c j).val
  let βExps := List.ofFn fun j => (β j).val
  let gw := F.vectorEmbedGensFromExps d (F.encode d (α • F.generator d)) cExps βExps
  let rel ← ProbComp.eval (A n (d, gw))
  return decide ((ofBits (F.vectorDLFromRelWord d cExps βExps rel) : ZMod (F.order d)) = α)

private theorem advantage_dl_vectorRel_ideal_le (setup : ℕ → PMF F.Desc) (len : ℕ → ℕ)
    (A : F.VectorRelAdversary) (n : ℕ) :
    Game.advantage (F.vectorRelToDLIdealGame setup len A n)
        (F.discreteLogGame setup (F.vectorRelationToDLAdversary len A) n) ≤
      2 * (len n : ℝ≥0) / 2 ^ n := by
  classical
  simp only [vectorRelToDLIdealGame, discreteLogGame, rhl_inline]
  peel_binds d α
  set m := len n
  have hideal : ((PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun c =>
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun β =>
        let gens := F.vectorEmbedExps d (α • F.generator d) m c β
        (ProbComp.eval (A n (d, List.ofFn fun j => F.encode d (gens j)))).bind fun rel =>
          PMF.pure (decide ((ofBits (F.vectorDLFromRelWord d (List.ofFn fun j => (c j).val)
            (List.ofFn fun j => (β j).val) rel) : ZMod (F.order d)) = α))) =
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) m).bind fun c =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) m).bind fun β =>
          F.dlVecCont d m n A α c β := by
    simp only [PMF.iid_uniformOfFintype]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun β _ => ?_
    simp only [dlVecCont, F.vectorEmbedGensFromExps_ofFn, ZMod.natCast_zmod_val, rhl_inline]
  have hprob : ((ProbComp.eval (F.vectorRelationToDLAdversary len A n
        (d, F.encode d (α • F.generator d)))).bind fun guess =>
        PMF.pure (decide ((ofBits guess : ZMod (F.order d)) = α))) =
      (PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind fun c =>
        (PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind fun β =>
          F.dlVecCont d m n A α (fun j => (c j : ZMod (F.order d)))
            (fun j => (β j : ZMod (F.order d))) := by
    simp only [vectorRelationToDLAdversary, dlVecCont, rhl_inline, ProbComp.eval_replicate_iid,
      List.map_ofFn]
    simp_rw [← ZMod.val_natCast]
    rfl
  let hmid := (PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind fun c =>
    (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) m).bind fun β =>
      F.dlVecCont d m n A α (fun j => (c j : ZMod (F.order d))) β
  have hb1 : Game.advantage
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) m).bind fun c =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) m).bind fun β =>
          F.dlVecCont d m n A α c β)
      hmid ≤ (m : ℝ≥0) / 2 ^ n := by
    rw [Game.advantage_comm]
    exact F.advantage_bind_iid_sampleExp_le n d m fun c =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) m).bind fun β =>
        F.dlVecCont d m n A α c β
  have hb2 : Game.advantage hmid
      ((PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind fun c =>
        (PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind fun β =>
          F.dlVecCont d m n A α (fun j => (c j : ZMod (F.order d)))
            (fun j => (β j : ZMod (F.order d)))) ≤ (m : ℝ≥0) / 2 ^ n :=
    Game.advantage_bind_le_nnreal _ _ _ fun c => by
      rw [Game.advantage_comm]
      exact F.advantage_bind_iid_sampleExp_le n d m fun β =>
        F.dlVecCont d m n A α (fun j => (c j : ZMod (F.order d))) β
  change Game.advantage _ _ ≤ _
  rw [hideal, hprob]
  calc _ ≤ (m : ℝ≥0) / 2 ^ n + (m : ℝ≥0) / 2 ^ n :=
        (Game.advantage_triangle _ hmid _).trans (add_le_add hb1 hb2)
    _ = 2 * (m : ℝ≥0) / 2 ^ n := by ring

private theorem vectorRelIdeal_embed_rew (d : F.Desc) (m n : ℕ) (A : F.VectorRelAdversary)
    (α : ZMod (F.order d)) :
    let U := PMF.uniformOfFintype (Fin m → ZMod (F.order d))
    (U.bind fun c => U.bind fun β =>
      let gens := F.vectorEmbedExps d (α • F.generator d) m c β
      (ProbComp.eval (A n (d, List.ofFn fun j => F.encode d (gens j)))).bind fun rel =>
        PMF.pure (decide ((ofBits (F.vectorDLFromRelWord d (List.ofFn fun j => (c j).val)
          (List.ofFn fun j => (β j).val) rel) : ZMod (F.order d)) = α))) =
    (U.bind fun r =>
      let gens := F.vectorGensOfExps d m r
      (ProbComp.eval (A n (d, List.ofFn fun j => F.encode d (gens j)))).bind fun rel =>
        U.bind fun c =>
          PMF.pure (decide ((ofBits (F.vectorDLFromRelWord d (List.ofFn fun j => (c j).val)
            (List.ofFn fun j => (r j - c j * α).val) rel) : ZMod (F.order d)) = α))) := by
  intro U
  rhl_swap right c to_front
  refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
  simpa only [F.vectorEmbedExps_smul_generator, Pi.add_def, Pi.neg_apply, neg_add_eq_sub,
    Pi.sub_apply] using
    Probability.PMF.uniformOfFintype_bind_add_offset (fun j => c j * α) fun r β =>
      (ProbComp.eval (A n (d, List.ofFn fun j => F.encode d (F.vectorGensOfExps d m r j)))).bind
        fun rel => PMF.pure (decide ((ofBits (F.vectorDLFromRelWord d
          (List.ofFn fun j => (c j).val) (List.ofFn fun j => (β j).val) rel) :
          ZMod (F.order d)) = α))

open Classical in
private theorem vectorRelIdeal_point_le (d : F.Desc) (m : ℕ) (α : ZMod (F.order d))
    (r : Fin m → ZMod (F.order d)) (rel : VectorRelWord) :
    let U := PMF.uniformOfFintype (Fin m → ZMod (F.order d))
    PMF.pure (decide (F.IsVectorRelation d (F.vectorGensOfExps d m r) rel)) true ≤
      (U.bind fun c =>
        PMF.pure (decide ((ofBits (F.vectorDLFromRelWord d (List.ofFn fun j => (c j).val)
          (List.ofFn fun j => (r j - c j * α).val) rel) : ZMod (F.order d)) = α))) true +
      (F.order d : ℝ≥0∞)⁻¹ := by
  classical
  intro U
  by_cases hwin : F.IsVectorRelation d (F.vectorGensOfExps d m r) rel
  · rw [decide_eq_true hwin, PMF.pure_apply_self]
    let v : Fin m → ZMod (F.order d) := fun j => (rel.coeffs.getD j.val 0 : ZMod (F.order d))
    have h1 : (1 : ℝ≥0∞) = (U.bind fun c => PMF.pure (decide (∑ j, c j * v j ≠ 0))) true +
        (U.bind fun c => PMF.pure (decide (∑ j, c j * v j = 0))) true := by
      simp only [PMF.bind_apply, PMF.pure_apply, true_eq_decide_iff, ← tsum_add]
      exact (PMF.tsum_coe U).symm.trans (tsum_congr fun c => by
        by_cases hc : ∑ j, c j * v j = 0 <;> simp [hc])
    rw [h1, prob_dot_eq_zero (F.exists_coeff_ne_zero_of_isVectorRelation hwin)]
    gcongr
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun c _ => ?_
    by_cases hc : ∑ j, c j * v j = 0
    · simp [hc]
    · have hdl := F.vectorDLFromRelWord_spec d α m (fun j => (c j).val)
        (fun j => (r j - c j * α).val)
        (by simpa only [F.vectorEmbedExps_smul_generator, ZMod.natCast_zmod_val,
          add_sub_cancel] using hwin)
        (by simpa [v, ZMod.natCast_zmod_val] using hc)
      exact (PMF.coe_le_one _ true).trans_eq (by rw [decide_eq_true hdl, PMF.pure_apply_self])
  · simp [hwin]

open Classical in
private theorem vectorRelIdeal_le_dlIdeal_add_triv (setup : ℕ → PMF F.Desc) (len : ℕ → ℕ)
    (A : F.VectorRelAdversary) (n : ℕ) :
    F.vectorRelIdealGame setup len A n true ≤
      F.vectorRelToDLIdealGame setup len A n true +
        F.discreteLogGame setup F.dlogZeroGuesser n true := by
  classical
  simp only [vectorRelIdealGame, vectorRelToDLIdealGame, discreteLogGame_dlogZeroGuesser_eq,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [PMF.bind_apply, PMF.bind_apply, ← tsum_add]
  refine tsum_le_tsum fun d => (mul_add (setup n d) _ _).symm ▸ mul_le_mul_of_nonneg_left
    (by
      let U := PMF.uniformOfFintype (Fin (len n) → ZMod (F.order d))
      have hfix (α : ZMod (F.order d)) :=
        (Probability.PMF.bind_apply_le_add_const_on_support U true fun r _ =>
          Probability.PMF.bind_apply_le_add_const_on_support _ true fun rel _ =>
            F.vectorRelIdeal_point_le d (len n) α r rel).trans_eq
          (congrArg (· + (F.order d : ℝ≥0∞)⁻¹)
            (congrArg (fun p : Game => p true) (F.vectorRelIdeal_embed_rew d (len n) n A α).symm))
      rw [vectorIdealGensLaw, PMF.bind_map, ← one_mul ((U.bind _) true),
        ← PMF.tsum_coe (PMF.uniformOfFintype (ZMod (F.order d))), ← ENNReal.tsum_mul_right]
      refine (tsum_le_tsum fun α => mul_le_mul_of_nonneg_left (hfix α) zero_le).trans_eq ?_
      simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      exact congrArg (· + _) (PMF.bind_apply _ _ _).symm) zero_le

/-! ### Concrete and asymptotic hardness under `DiscreteLog` -/

private theorem ennreal_le_add_mul_succ {a b e c d : ℝ≥0∞} {k : ℕ}
    (h1 : a ≤ b + (k : ℝ≥0∞) * c + d) (h2 : b ≤ e + c) :
    a ≤ e + ((k + 1 : ℕ) : ℝ≥0∞) * c + d :=
  h1.trans ((by gcongr : b + (k : ℝ≥0∞) * c + d ≤ (e + c) + (k : ℝ≥0∞) * c + d).trans_eq (by
    push_cast
    ring))

/-- **Concrete Discrete-Log Relation bound**: `succProbability` of
`vectorRelationGame setup len A n` is at most the discrete-log success probability of
`vectorRelationToDLAdversary len A` plus
`(len n * (len n + 3) / 2 + 1) / m + 3 * len n / 2 ^ n` whenever every supported group at `n` has
order at least `m > 0`. -/
theorem succProbability_vectorRelationGame_le (setup : ℕ → PMF F.Desc) (len : ℕ → ℕ)
    (A : F.VectorRelAdversary) (n m : ℕ) (hm0 : 0 < m)
    (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    (Game.succProbability (F.vectorRelationGame setup len A n) : ℝ) ≤
      Game.succProbability (F.discreteLogGame setup (F.vectorRelationToDLAdversary len A) n) +
        ((len n * (len n + 3) / 2 + 1 : ℕ) : ℝ) / m + 3 * (len n : ℝ) / 2 ^ n := by
  have h3 := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (F.advantage_dl_vectorRel_ideal_le setup len A n))
  have htriv : F.discreteLogGame setup F.dlogZeroGuesser n true ≤ (m : ℝ≥0∞)⁻¹ := by
    rw [discreteLogGame_dlogZeroGuesser_eq]
    calc ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹
        ≤ ∑' d, setup n d * (m : ℝ≥0∞)⁻¹ := by
          refine tsum_le_tsum fun d => ?_
          by_cases hd : d ∈ (setup n).support
          · exact mul_le_mul_of_nonneg_left
              (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hm d hd))) zero_le
          · simp [(PMF.apply_eq_zero_iff (setup n) d).mpr hd]
      _ = (m : ℝ≥0∞)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have h12_enn : F.vectorRelationGame setup len A n true ≤
      F.vectorRelToDLIdealGame setup len A n true +
        ((len n * (len n + 3) / 2 + 1 : ℕ) : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹ +
        ((len n : ℝ≥0∞) / 2 ^ n) :=
    (ennreal_le_add_mul_succ (F.vectorRelationGame_le_ideal_add setup len A n)
      (F.vectorRelIdeal_le_dlIdeal_add_triv setup len A n)).trans (by gcongr)
  have h12 : (Game.succProbability (F.vectorRelationGame setup len A n) : ℝ) ≤
      Game.succProbability (F.vectorRelToDLIdealGame setup len A n) +
        ((len n * (len n + 3) / 2 + 1 : ℕ) : ℝ) / m + (len n : ℝ) / 2 ^ n := by
    ennreal_to_real at h12_enn
    simpa only [Game.coe_succProbability, div_eq_mul_inv] using h12_enn
  simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow,
    NNReal.coe_natCast] at h3
  linarith [show ((len n : ℝ) / (2 : ℝ) ^ n) + (2 * (len n : ℝ) / (2 : ℝ) ^ n) =
    3 * (len n : ℝ) / 2 ^ n by ring]

/-- **Finite-control Discrete-Log Relation bound**: there exist reduction overheads
`(kGlue, sGlue, c, d)` depending only on `(F, len)` (independent of `setup`, `ε_dl`, `hdl`, `m`,
`n`, `B`, and `A`) such that any `Game.SuccWithin` bound on `discreteLogGame setup` under
`WithinDiscreteLogControl` lifts to `vectorRelationGame setup len` under
`WithinVectorRelControl` with the explicit profile shape `vectorRelControlProfile`. -/
theorem succWithin_vectorRelationGame_of_discreteLog_controlWithin
    {len : ℕ → ℕ} (hlen : ComputableInPolyTime len encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (setup : ℕ → PMF F.Desc) {ε_dl : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0},
        Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) ε_dl →
        ∀ {m : ℕ → ℕ}, (∀ n, 0 < m n) → (∀ n, ∀ desc ∈ (setup n).support, m n ≤ F.order desc) →
        Game.SuccWithin (F.vectorRelationGame setup len) (F.WithinVectorRelControl)
          (fun n B => ε_dl n (vectorRelControlProfile kGlue sGlue c d B) +
            ((len n * (len n + 3) / 2 + 1 : ℕ) : ℝ≥0) / (m n : ℝ≥0) +
            3 * (len n : ℝ≥0) / 2 ^ n) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    F.exists_withinControlProfile_vectorRelationToDLAdversary hlen
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun setup ε_dl hdl m hm0 hm n B A hA => ?_⟩
  have h1 := F.succProbability_vectorRelationGame_le setup len A n (m n) (hm0 n) (hm n)
  have h2 : (Game.succProbability (F.discreteLogGame setup
      (F.vectorRelationToDLAdversary len A) n) : ℝ) ≤
      ε_dl n (vectorRelControlProfile kGlue sGlue c d B) :=
    NNReal.coe_le_coe.mpr (hdl n (vectorRelControlProfile kGlue sGlue c d B) _ (hmap n B A hA))
  have h3 : (Game.succProbability (F.vectorRelationGame setup len A n) : ℝ) ≤
      ((ε_dl n (vectorRelControlProfile kGlue sGlue c d B) +
        ((len n * (len n + 3) / 2 + 1 : ℕ) : ℝ≥0) / (m n : ℝ≥0) +
        3 * (len n : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_mul,
      NNReal.coe_ofNat, NNReal.coe_pow]
    linarith
  exact NNReal.coe_le_coe.mp h3

/-- **Discrete-Log Relation hardness under `DiscreteLog`**
([BunzBootleBonehPoelstraWuilleMaxwell2018], Definition 1, p. 8): when `len` is computable in unary
polynomial time, every uniform strict-PPT adversary finds a non-trivial linear relation among
`F.generator d` and `len n` sampled generators with negligible probability under
`F.DiscreteLog setup`. -/
theorem DiscreteLog.negligible_vectorRelationGame {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup)
    {len : ℕ → ℕ} (hlen : ComputableInPolyTime len encUnary encUnary)
    {A : F.VectorRelAdversary} (hA : A.IsPPT) :
    Negligible fun n => Game.succProbability (F.vectorRelationGame setup len A n) := by
  have hdl := hDL _ (F.isPPTOn_vectorRelationToDLAdversary hlen hA)
  have htriv := hDL _ F.isPPTOn_dlogZeroGuesser
  have hpolyLen := hlen.polynomiallyBounded
  have hp : Cslib.PolynomiallyBounded (fun n => 3 * len n) :=
    (Cslib.PolynomiallyBounded.const 3).mul hpolyLen
  have hqPoly : Cslib.PolynomiallyBounded (fun n => len n * (len n + 3) + 1) :=
    (hpolyLen.mul (hpolyLen.add (.const 3))).add (.const 1)
  have herr : Negligible fun n => ((3 * len n : ℕ) : ℝ≥0) / 2 ^ n :=
    hp.negligible_div_two_pow
  have hcoll : Negligible fun n =>
      Game.succProbability (F.discreteLogGame setup F.dlogZeroGuesser n) *
        ((len n * (len n + 3) + 1 : ℕ) : ℝ≥0) :=
    htriv.mul_polynomiallyBounded hqPoly
  have hbd (n : ℕ) : (Game.succProbability (F.vectorRelationGame setup len A n) : ℝ) ≤
      (Game.succProbability (F.discreteLogGame setup (F.vectorRelationToDLAdversary len A) n) : ℝ) +
      (Game.succProbability (F.discreteLogGame setup F.dlogZeroGuesser n) *
        ((len n * (len n + 3) + 1 : ℕ) : ℝ≥0) : ℝ≥0) +
      (((3 * len n : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) := by
    have h12 := ennreal_le_add_mul_succ (F.vectorRelationGame_le_ideal_add setup len A n)
      (F.vectorRelIdeal_le_dlIdeal_add_triv setup len A n)
    ennreal_to_real at h12
    have h3 := Game.coe_succProbability_le_add_of_advantage_le
      (NNReal.coe_le_coe.mpr (F.advantage_dl_vectorRel_ideal_le setup len A n))
    simp only [← Game.coe_succProbability] at h12
    simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow,
      NNReal.coe_natCast] at h3 ⊢
    have hle_div : ((len n * (len n + 3) / 2 + 1 : ℕ) : ℝ) ≤
        ((len n * (len n + 3) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (Nat.div_le_self _ 2) 1
    have hmul_le : ((len n * (len n + 3) / 2 + 1 : ℕ) : ℝ) *
        (Game.succProbability (F.discreteLogGame setup F.dlogZeroGuesser n) : ℝ) ≤
        (Game.succProbability (F.discreteLogGame setup F.dlogZeroGuesser n) : ℝ) *
          ((len n * (len n + 3) + 1 : ℕ) : ℝ) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hle_div (NNReal.coe_nonneg _)
    have hpush : ((len n : ℝ) / (2 : ℝ) ^ n) + (2 * (len n : ℝ) / (2 : ℝ) ^ n) =
        ((3 * len n : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      push_cast
      ring
    linarith
  negligible using hbd

/-! ### Inline non-vacuity and boundary witnesses -/

/-- Non-trivial input-reading `VectorRelAdversary` that reads the number of input generators and
echoes a length-matched candidate relation. -/
private example (F : PrimeOrderGroupFamily) :
    VectorRelAdversary.IsPPT (F := F)
      (fun _ input => pure ⟨0, input.2.map fun w => w.length⟩) := by
  dsimp only [VectorRelAdversary.IsPPT]
  realize_ppt

/-- Satisfiability, non-triviality, and canonical-scalar rejection of `IsVectorRelation`: both a
pure sampled-generator relation (`gCoeff = 0`, `coeffs = [1, q - 1]`) and a fixed-base Pedersen
collision relation (`gCoeff = 1`, `coeffs = [q - 1]`) hold, while `[1, 0]` and non-canonical
shifted scalars `gCoeff + q` / `c + q` fail. -/
private example (F : PrimeOrderGroupFamily) (d : F.Desc) :
    F.IsVectorRelation d (fun _ : Fin 2 => F.generator d) ⟨0, [1, F.order d - 1]⟩ ∧
      F.IsVectorRelation d (fun _ : Fin 1 => F.generator d) ⟨1, [F.order d - 1]⟩ ∧
      ¬ F.IsVectorRelation d (fun _ : Fin 2 => F.generator d) ⟨0, [1, 0]⟩ ∧
      ¬ F.IsVectorRelation d (fun _ : Fin 2 => F.generator d) ⟨F.order d, [1, F.order d - 1]⟩ ∧
      ¬ F.IsVectorRelation d (fun _ : Fin 2 => F.generator d)
          ⟨0, [1 + F.order d, F.order d - 1]⟩ := by
  have hq : 2 ≤ F.order d := (F.prime_order d).two_le
  have hsub : ((F.order d - 1 : ℕ) : ZMod (F.order d)) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ F.order d), ZMod.natCast_self, Nat.cast_one, zero_sub]
  refine ⟨⟨rfl, (F.prime_order d).pos, fun c hc => ?_, Or.inr ⟨0, by simp⟩, ?_⟩,
    ⟨rfl, (F.prime_order d).one_lt, fun c hc => ?_, Or.inl (by simp), ?_⟩,
    fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> omega
  · simp only [Nat.cast_zero, zero_smul, zero_add, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      List.getD_cons_zero, List.getD_cons_succ, Nat.cast_one, one_smul, hsub, neg_one_smul,
      add_neg_cancel]
  · simp only [List.mem_singleton] at hc
    omega
  · simp only [Nat.cast_one, one_smul, Fin.sum_univ_one, Fin.val_zero, List.getD_cons_zero, hsub,
      neg_one_smul, add_neg_cancel]
  · have hsum := h.2.2.2.2
    simp only [Nat.cast_zero, zero_smul, zero_add, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      List.getD_cons_zero, List.getD_cons_succ, Nat.cast_one, one_smul, add_zero] at hsum
    exact F.generator_ne_zero d hsum
  · exact Nat.lt_irrefl _ h.2.1
  · have := h.2.2.1 (1 + F.order d) (by simp)
    omega

/-- Non-vacuity of the concrete error bound at `(n = 10, m = 257, len = 4)`:
`(4 * 7 / 2 + 1) / 257 + 3 * 4 / 2 ^ 10 < 1`. -/
private example : ((4 * (4 + 3) / 2 + 1 : ℕ) : ℝ) / 257 + 3 * (4 : ℝ) / 2 ^ 10 < 1 := by
  norm_num

open Classical in
/-- Positive finite-control witness for
`succWithin_vectorRelationGame_of_discreteLog_controlWithin`: extracting the reduction overheads
`(kGlue, sGlue, c, d)` before choosing `setup` and a `B'`-dependent cutoff `ε_dl` (gating `tapes`,
`states`, and pointwise `profile` through `vectorRelControlProfile`) yields `succProbability < 1`
at `(n = 10, m = 257, len = 4)`. -/
private example (F : PrimeOrderGroupFamily) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (setup : ℕ → PMF F.Desc),
        (∀ n, ∀ desc ∈ (setup n).support, 257 ≤ F.order desc) →
        ∀ (B : Probability.ControlTime.ControlProfile),
          let B_dl := vectorRelControlProfile kGlue sGlue c d B
          let ε_dl : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0 := fun n B' =>
            if n = 10 ∧ B'.tapes ≤ B_dl.tapes ∧ B'.states ≤ B_dl.states ∧
                ∀ k, B'.profile k ≤ B_dl.profile k then
              1 / 2
            else 1
          Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) ε_dl →
          ∀ A : F.VectorRelAdversary, F.WithinVectorRelControl 10 B A →
            Game.succProbability (F.vectorRelationGame setup (fun _ => 4) A 10) < 1 := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hred⟩ :=
    F.succWithin_vectorRelationGame_of_discreteLog_controlWithin (ComputableInPolyTime.const 4)
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun setup hm B => ?_⟩
  intro B_dl ε_dl hdl A hA
  have hle := hred setup hdl (m := fun _ => 257) (fun _ => by omega) hm 10 B A hA
  have hε : ε_dl 10 B_dl = 1 / 2 := by
    simp only [ε_dl, le_rfl, forall_const, and_self, ↓reduceIte]
  refine hle.trans_lt ?_
  change ε_dl 10 B_dl + ((4 * (4 + 3) / 2 + 1 : ℕ) : ℝ≥0) / (257 : ℝ≥0) +
    3 * (4 : ℝ≥0) / 2 ^ 10 < 1
  rw [hε, ← NNReal.coe_lt_coe]
  push_cast
  norm_num

/-- Negative fixed-group boundary witness: for any fixed group description `d : F.Desc` and
constant setup `fun _ => PMF.pure d`, `F.dlogZeroGuesser` wins `discreteLogGame` with exact
probability `(F.order d : ℝ≥0)⁻¹ > 0`, refuting any `WithinDiscreteLogControl` bound `ε_dl` that
drops strictly below `(F.order d : ℝ≥0)⁻¹` across all finite-control profiles. -/
private example (F : PrimeOrderGroupFamily) (d : F.Desc) (n : ℕ)
    {ε_dl : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hε : ∀ B : Probability.ControlTime.ControlProfile, ε_dl n B < (F.order d : ℝ≥0)⁻¹) :
    (0 : ℝ≥0) < (F.order d : ℝ≥0)⁻¹ ∧
      ¬ Game.SuccWithin (F.discreteLogGame (fun _ => PMF.pure d))
          (WithinDiscreteLogControl F) ε_dl := by
  refine ⟨inv_pos.mpr (Nat.cast_pos.mpr (F.prime_order d).pos), fun hdl => ?_⟩
  obtain ⟨B, _, hB⟩ :=
    Probability.ControlTime.exists_withinControlProfile_of_isPPTOn F.isPPTOn_dlogZeroGuesser
  have hle := hdl n B F.dlogZeroGuesser (hB n)
  have hraw := F.discreteLogGame_dlogZeroGuesser_eq (fun _ => PMF.pure d) n
  rw [tsum_eq_single d (fun d' hd' => by simp [PMF.pure_apply_of_ne _ _ hd']),
    PMF.pure_apply_self, one_mul] at hraw
  have heq : Game.succProbability (F.discreteLogGame (fun _ => PMF.pure d) F.dlogZeroGuesser n) =
      (F.order d : ℝ≥0)⁻¹ := by
    rw [Game.succProbability, hraw, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  rw [heq] at hle
  exact not_lt_of_ge hle (hε B)

end Cslib.Crypto.PrimeOrderGroupFamily
