/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.OneWay
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Computability.Communication.Asymmetric.RoundElim
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Linear one-way randomized communication lower bound for Greater-Than

Every public-coin one-way protocol computing the `d`-bit Greater-Than function
`greaterThan : Fin (2 ^ d) → Fin (2 ^ d) → Bool` (`y < x`) with worst-case error `γ ≤ 1 / 2`
requires at least `2 * (1 / 2 - γ) ^ 2 * d / Real.log 2` bits of Alice-to-Bob communication
(`ecomplexityFun_greaterThan_lower_bound`; cf. [Vadhan2016, §8.3, p. 72]).

The proof reduces the `d`-bit augmented-index problem `aliceElimPrefix d (fun b _ => b)` under
`aliceElimDist d hd (PMF.uniformOfFintype (Bool × Unit))` to `greaterThan` on `Fin (2 ^ d)` via the
big-endian bit embedding `encodeBE`: Alice encodes `x : BitString d` as `encodeBE x`, while Bob
maps `(i, prev)` to `encodeBE y` where `y` agrees with `prev` on positions `< i`, is `false` at `i`,
and is `true` on positions `> i`. On any consistent pair (`prev j = x j` for `j < i`),
`greaterThan (encodeBE x) (encodeBE y) = x i` identically. Compiling a `c`-bit one-way protocol to
a 2-round `[c, 1]`-bit `AsymProto` and invoking `dist_round_elim_alice_prefix` eliminates Alice's
message at error cost `√(c * Real.log 2 / (2 * d))`, leaving a protocol whose output cannot depend
on Alice's uniform bit `b : Bool` and therefore has distributional error `1 / 2`.

## Main definitions

* `Cslib.Communication.greaterThanOneWayDist`: the explicit hard joint distribution on
  `Fin (2 ^ d) × Fin (2 ^ d)` (`0 < d`) for one-way Greater-Than.

## Main results

* `Cslib.Communication.distributionalComplexity_greaterThan_lower_bound`: distributional one-way
  communication lower bound `2 * (1 / 2 - γ) ^ 2 * d / Real.log 2` under
  `greaterThanOneWayDist d hd`.
* `Cslib.Communication.ecomplexityFun_greaterThan_lower_bound`: worst-case public-coin one-way
  communication lower bound `2 * (1 / 2 - γ) ^ 2 * d / Real.log 2` for `greaterThan` on
  `Fin (2 ^ d)` for all `d : ℕ` and `γ ≤ 1 / 2`.

## References

* [S. Vadhan, *The Complexity of Differential Privacy*][Vadhan2016], §8.3 (printed p. 72 / PDF
  p. 73 of the August 9, 2016 tutorial manuscript), citing Miltersen–Nisan–Safra–Wigderson (1998)
  for the `Ω(d)` one-way randomized communication lower bound for Greater-Than.
-/

open scoped ENNReal

public section

namespace Cslib.Communication

open Cslib.BitString Cslib.Probability

/-- Big-endian binary encoding of `x : BitString d` into `Fin (2 ^ d)`, reversing bit order into
`BitString.equivFin` so index `0` is the most significant bit. -/
private def encodeBE {d : ℕ} (x : BitString d) : Fin (2 ^ d) :=
  BitString.equivFin d (x ∘ Fin.rev)

/-- Every bitstring is at most the all-`true` bitstring under `BitString.equivFin`. -/
private theorem decide_equivFin_le_allTrue :
    ∀ {d : ℕ} (u : BitString d),
      decide (BitString.equivFin d u ≤ BitString.equivFin d (fun _ : Fin d => true)) = true
  | 0, u => by
    simp only [decide_eq_true_eq, Fin.le_iff_val_le_val]
    have h1 := (BitString.equivFin 0 u).isLt
    have h2 := (BitString.equivFin 0 (fun _ : Fin 0 => true)).isLt
    omega
  | d + 1, u => by
    rw [BitString.decide_equivFin_le_succ]
    have hinit : Fin.init (fun _ : Fin (d + 1) => true) = fun _ : Fin d => true := rfl
    rw [hinit, decide_equivFin_le_allTrue (Fin.init u)]
    cases u (Fin.last d) <;> rfl

/-- Bob's query bitstring for augmented index `(i, prev)`: matches `prev` on coordinates `< i`,
puts `false` at `i`, and puts `true` on coordinates `> i`. -/
private def bobVec {d : ℕ} (i : Fin d) (prev : (j : Fin d) → j < i → Bool) : BitString d :=
  fun j => if h : j < i then prev j h else if j = i then false else true

/-- On consistent augmented-index inputs, big-endian `greaterThan` recovers `x i` identically. -/
private theorem greaterThan_encodeBE_bobVec :
    ∀ {d : ℕ} (x : BitString d) (i : Fin d),
      greaterThan (encodeBE x) (encodeBE (bobVec i fun j _ => x j)) = x i
  | 0, _, i => i.elim0
  | d + 1, x, i => by
    have hgt (u v : BitString (d + 1)) :
        greaterThan (encodeBE u) (encodeBE v) =
          !decide (BitString.equivFin (d + 1) (u ∘ Fin.rev) ≤
            BitString.equivFin (d + 1) (v ∘ Fin.rev)) := by
      rw [greaterThan, encodeBE, encodeBE, Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_le]
    have hinit (u : BitString (d + 1)) : Fin.init (u ∘ Fin.rev) = (Fin.tail u) ∘ Fin.rev := by
      funext j
      simp [Fin.init, Fin.tail, Fin.rev_castSucc]
    rw [hgt, BitString.decide_equivFin_le_succ, hinit, hinit]
    simp only [Function.comp_apply, Fin.rev_last]
    cases i using Fin.cases with
    | zero =>
      have hhead : bobVec (0 : Fin (d + 1)) (fun j _ => x j) 0 = false := by simp [bobVec]
      have htail :
          Fin.tail (bobVec (0 : Fin (d + 1)) (fun j _ => x j)) ∘ Fin.rev =
            fun _ : Fin d => true := by
        funext j
        simp [Fin.tail, bobVec, Fin.succ_ne_zero]
      rw [hhead, htail, decide_equivFin_le_allTrue]
      cases x 0 <;> rfl
    | succ i' =>
      have hhead : bobVec i'.succ (fun j _ => x j) 0 = x 0 := by simp [bobVec, Fin.succ_pos]
      have htail : Fin.tail (bobVec i'.succ (fun j _ => x j)) =
          bobVec i' (fun j _ => Fin.tail x j) := by
        funext j
        simp [Fin.tail, bobVec, Fin.succ_lt_succ_iff, Fin.succ_inj]
      rw [hhead, htail]
      have hih := greaterThan_encodeBE_bobVec (Fin.tail x) i'
      have hle : decide (BitString.equivFin d ((Fin.tail x) ∘ Fin.rev) ≤
          BitString.equivFin d ((bobVec i' fun j _ => Fin.tail x j) ∘ Fin.rev)) = !x i'.succ := by
        change _ = !Fin.tail x i'
        rw [← hih, greaterThan, encodeBE, encodeBE, Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
      rw [hle]
      cases x 0 <;> cases x i'.succ <;> rfl

/-- Compile a deterministic one-way Boolean protocol of cost `c` into a 2-round `[c, 1]`-bit
Alice-first `AsymProto` with identical output. -/
private def oneWayToAsym {X Y : Type*} (P : OneWayProtocol X Y Bool) :
    AsymProto X Y Bool P.bits 1 2 true :=
  .alice P.send fun m =>
    .bob (fun y _ => P.decide m y) fun b =>
      .output (b 0)

/-- Any 1-round Bob-first protocol with Bob's input in `Unit` ignores Alice's input `Bool`, so it
errs with distributional error `1 / 2` on `PMF.uniformOfFintype (Bool × Unit)`. -/
private theorem asym_unit_distError_eq_half {a : ℕ} (Q : AsymProto Bool Unit Bool a 1 1 false) :
    Q.distError (PMF.uniformOfFintype (Bool × Unit)) (fun b _ => b) = 1 / 2 := by
  have hconst : ∃ z : Bool, ∀ b : Bool, Q.run b () = z := by
    cases Q with
    | output z => exact ⟨z, fun _ => rfl⟩
    | bob send next =>
      cases hnext : next (send ()) with
      | output z =>
        refine ⟨z, fun b => ?_⟩
        simp only [AsymProto.run_bob, hnext, AsymProto.run_output]
  obtain ⟨z, hz⟩ := hconst
  simp only [AsymProto.distError, PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_unique, mul_one, ENNReal.toReal_inv, Fintype.sum_prod_type, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton, Fintype.sum_bool, hz]
  cases z <;> norm_num

/-- **Hard joint distribution for one-way Greater-Than** on `Fin (2 ^ d)` (`0 < d`): draws
`x : BitString d` and `i : Fin d` uniformly, encodes Alice's input as `encodeBE x`, and encodes
Bob's input as `encodeBE y` matching `x` above `i`, `false` at `i`, and `true` below `i`. -/
noncomputable def greaterThanOneWayDist (d : ℕ) (hd : 0 < d) :
    PMF (Fin (2 ^ d) × Fin (2 ^ d)) :=
  (aliceElimDist d hd (PMF.uniformOfFintype (Bool × Unit))).map fun ⟨x, ⟨i, prev, _⟩⟩ =>
    (encodeBE x, encodeBE (bobVec i prev))

/-- Every deterministic one-way protocol for `greaterThan` on `Fin (2 ^ d)` (`0 < d`) satisfies
`1 / 2 ≤ P.distributionalError (greaterThanOneWayDist d hd) _ + √(P.bits * log 2 / (2 * d))`. -/
private theorem half_le_distributionalError_greaterThan_add_sqrt {d : ℕ} (hd : 0 < d)
    (P : OneWayProtocol (Fin (2 ^ d)) (Fin (2 ^ d)) Bool) :
    (1 / 2 : ℝ) ≤
      P.distributionalError (greaterThanOneWayDist d hd) (fun x y b => greaterThan x y = b) +
        Real.sqrt ((P.bits : ℝ) * Real.log 2 / (2 * (d : ℝ))) := by
  let ν₀ := PMF.uniformOfFintype (Bool × Unit)
  let φ : BitString d → Fin (2 ^ d) := encodeBE
  let ψ : PrefixBobInput d Bool Unit → Fin (2 ^ d) := fun q => encodeBE (bobVec q.1 q.2.1)
  have herr_eq :
      P.distributionalError (greaterThanOneWayDist d hd) (fun x y b => greaterThan x y = b) =
        (oneWayToAsym P).distError (greaterThanOneWayDist d hd) greaterThan := by
    rw [OneWayProtocol.distributionalError, RandomizedCost.distributionalError, PMF.errorProb,
      PMF.toOuterMeasure_apply_toReal, AsymProto.distError]
    refine Finset.sum_congr rfl fun xy _ => ?_
    simp only [OneWayProtocol.randomizedCost, Set.mem_ofPred_eq, oneWayToAsym, AsymProto.run_alice,
      AsymProto.run_bob, AsymProto.run_output, OneWayProtocol.run]
    by_cases h : P.decide (P.send xy.1) xy.2 = greaterThan xy.1 xy.2
    · simp [h]
    · simp [h, Ne.symm h]
  have hcomap :
      ((oneWayToAsym P).comap φ ψ).distError (aliceElimDist d hd ν₀)
          (aliceElimPrefix d fun b _ => b) =
        (oneWayToAsym P).distError (greaterThanOneWayDist d hd) greaterThan :=
    AsymProto.distError_comap_of_support φ ψ (oneWayToAsym P) (aliceElimDist d hd ν₀)
      greaterThan (aliceElimPrefix d fun b _ => b) fun ⟨x, ⟨i, prev, u⟩⟩ hq => by
        obtain ⟨rfl, -⟩ := mem_support_aliceElimDist hd ν₀ hq
        exact greaterThan_encodeBE_bobVec x i
  obtain ⟨Q, hQ⟩ := dist_round_elim_alice_prefix hd ν₀ (fun b _ => b)
    ((oneWayToAsym P).comap φ ψ) hcomap.le
  rw [asym_unit_distError_eq_half Q, ← herr_eq] at hQ
  exact hQ

/-- **Distributional one-way communication lower bound for Greater-Than**: under
`greaterThanOneWayDist d hd`, every deterministic one-way protocol achieving error at most
`γ ≤ 1 / 2` sends at least `2 * (1 / 2 - γ) ^ 2 * d / Real.log 2` bits. -/
theorem distributionalComplexity_greaterThan_lower_bound {d : ℕ} (hd : 0 < d) {γ : ℝ}
    (hγ : γ ≤ 1 / 2) :
    ENNReal.ofReal (2 * (1 / 2 - γ) ^ 2 * (d : ℝ) / Real.log 2) ≤
      (OneWayProtocol.distributionalComplexity γ (fun x y b => greaterThan x y = b)
        (greaterThanOneWayDist d hd) : ℝ≥0∞) := by
  cases h : OneWayProtocol.distributionalComplexity γ (fun x y b => greaterThan x y = b)
      (greaterThanOneWayDist d hd) using ENat.recTopCoe with
  | top => simp
  | coe c =>
    obtain ⟨P, hPerr, hPbits⟩ := OneWayProtocol.distributionalComplexity_le_iff.mp h.le
    have hlb := half_le_distributionalError_greaterThan_add_sqrt hd P
    have hgap : 1 / 2 - γ ≤ Real.sqrt ((P.bits : ℝ) * Real.log 2 / (2 * (d : ℝ))) := by linarith
    have hsq : (1 / 2 - γ) ^ 2 ≤ (P.bits : ℝ) * Real.log 2 / (2 * (d : ℝ)) := by
      calc (1 / 2 - γ) ^ 2
          ≤ (Real.sqrt ((P.bits : ℝ) * Real.log 2 / (2 * (d : ℝ)))) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hgap 2
        _ = (P.bits : ℝ) * Real.log 2 / (2 * (d : ℝ)) :=
            Real.sq_sqrt (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
              (Real.log_nonneg one_le_two)) (by positivity))
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    have hreal : 2 * (1 / 2 - γ) ^ 2 * (d : ℝ) / Real.log 2 ≤ (c : ℝ) := by
      have hmul : 2 * (1 / 2 - γ) ^ 2 * (d : ℝ) ≤ (P.bits : ℝ) * Real.log 2 := by
        have h1 := (le_div_iff₀ (show (0 : ℝ) < 2 * d by positivity)).mp hsq
        linarith
      have hdiv : 2 * (1 / 2 - γ) ^ 2 * (d : ℝ) / Real.log 2 ≤ (P.bits : ℝ) :=
        (div_le_iff₀ hlog2_pos).mpr hmul
      exact hdiv.trans (Nat.cast_le.mpr hPbits)
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hreal

/-- **Public-coin one-way communication lower bound for Greater-Than** (cf. [Vadhan2016, §8.3,
p. 72]): for every `d : ℕ` and `γ ≤ 1 / 2`, every public-coin one-way protocol computing
`greaterThan` on `Fin (2 ^ d)` with worst-case error at most `γ` requires at least
`2 * (1 / 2 - γ) ^ 2 * d / Real.log 2` bits. -/
theorem ecomplexityFun_greaterThan_lower_bound (d : ℕ) {γ : ℝ} (hγ : γ ≤ 1 / 2) :
    ENNReal.ofReal (2 * (1 / 2 - γ) ^ 2 * (d : ℝ) / Real.log 2) ≤
      (OneWayPublicCoin.ecomplexityFun γ (greaterThan (X := Fin (2 ^ d))) : ℝ≥0∞) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · refine (distributionalComplexity_greaterThan_lower_bound hd hγ).trans ?_
    exact ENat.toENNReal_mono
      (OneWayPublicCoin.distributionalComplexity_le_ecomplexity fun _ _ => trivial)

end Cslib.Communication
