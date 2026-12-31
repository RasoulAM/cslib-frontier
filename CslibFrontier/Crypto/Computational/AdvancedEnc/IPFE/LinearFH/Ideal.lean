/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.AdvancedEnc.IPFE.LinearFH.Core
public import CslibFrontier.Crypto.Computational.Pairing.SXDH
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Crypto.Computational.AdvancedEnc.IPFE.LinearFH.Time
import CslibFrontier.Foundations.Control.Monad.MapM
import CslibFrontier.Foundations.Data.Nat.ResidueSum
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Ideal Model and PPT DDH Switch Reductions for Linear-`msk` FH-IPFE

Provides the exact `ZMod q` ideal model (`LinFHIdealMsk`, `linFHKeyWordOfExps`,
`linFHCtWordOfExps`, `linFHIdealView`, `linFHIdealEnsemble`), statistical closeness from
executable `linFHViewComp` (`closeTo_linFHView_ideal`), the uniform strict-PPT `G₀`-DDH and
`G₁`-DDH single-row switch reductions (`linFHKeySwitchRed`, `linFHCtSwitchRed`), support-width
bounds, and exact algebraic pair identities consumed by the downstream function-hiding security
proof.

## Main definitions

* `Cslib.Crypto.AdvancedEnc.IPFE.LinFHIdealMsk`, `linFHIdealMskEquiv`, `linFHKeyWordOfExps`,
  `linFHCtWordOfExps`, `linFHIdealView`, `linFHIdealEnsemble`: exact `ZMod q` ideal model.
* `Cslib.Crypto.AdvancedEnc.IPFE.twoSlotMod`: reduced-residue double-slot vector of length `2 * ℓ`.
* `Cslib.Crypto.AdvancedEnc.IPFE.LinFHSwitchMeta`, `LinFHSwitchAux`, `linFHKeyFromPair`,
  `linFHCtFromPair`, `linFHKeySwitchPost`, `linFHKeySwitchRed`, `linFHCtSwitchPost`,
  `linFHCtSwitchRed`: strict-PPT `G₀`-DDH and `G₁`-DDH single-row switch reductions.

## Main results

* `Cslib.Crypto.AdvancedEnc.IPFE.closeTo_linFHSetup_ideal`, `closeTo_linFHView_ideal`:
  statistical closeness of executable `linFHSetupGivenDesc` and `linFHViewComp` to the ideal
  `ZMod q` master secret and view distributions.
* `Cslib.Crypto.AdvancedEnc.IPFE.isPPTOn_linFHKeySwitchRed`, `isPPTOn_linFHCtSwitchRed`:
  uniform strict-PPT certificates for both DDH switch reductions.
* `Cslib.Crypto.AdvancedEnc.IPFE.linFHKeyFromPair_eq_wordOfExps`,
  `linFHCtFromPair_eq_wordOfExps`: exact algebraic agreement of pair encoders with ideal views.

## References

* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021] (STOC 2021; Appendix B).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.4 (p. 625).
* Nested `ALS16`-in-`ALS16` linear-`msk` FH-IPFE follows S. Agrawal, B. Libert, D. Stehle
  (CRYPTO 2016) and H. Lin (CRYPTO 2017).
* Reuses existing `cslib-frontier` modules (`https://github.com/cslib-community/cslib-frontier`,
  Apache-2.0, commit `428361c2f6a65f4b3eb9917c542a9a2bba5d3a1e`), including
  `CslibFrontier/Foundations/Control/Monad/MapM.lean` (Samuel Schlesinger,
  Christian Reitwiessner), `CslibFrontier/Probability/PMF/Bind.lean` (Josha Dekker, Devon Tuma,
  Kexing Ying, Karn Seth, Samuel Schlesinger), `CslibFrontier/Tactic/EncLen.lean`
  (Christian Reitwiessner, Samuel Schlesinger), and `Core.lean`, `Time.lean`, `SXDH.lean`,
  `FoldBounds.lean`, `ResidueSum.lean`, `Traverse.lean`, `Product.lean` (Samuel Schlesinger).
-/

public section

namespace Cslib.Crypto.AdvancedEnc.IPFE

open Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Probability
open Cslib.Complexity.ZModLinAlg Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Matrix

/-! ### 1. Exact `ZMod q` ideal model and uniform helpers -/

/-- Exact `ZMod q` master secret scalars `(a, b, w'0, w'1, v'0, v'1, w, v, w', v')`. -/
@[ext] structure LinFHIdealMsk (q L : ℕ) where
  /-- Outer `G₁`-DDH secret `a`. -/ a : ZMod q
  /-- Inner `G₀`-DDH secret `b`. -/ b : ZMod q
  /-- Inner header mask `w'_0`. -/ w'0 : ZMod q
  /-- Inner header mask `w'_1`. -/ w'1 : ZMod q
  /-- Inner header mask `v'_0`. -/ v'0 : ZMod q
  /-- Inner header mask `v'_1`. -/ v'1 : ZMod q
  /-- Outer slot mask vector `w`. -/ w : Fin L → ZMod q
  /-- Outer slot mask vector `v`. -/ v : Fin L → ZMod q
  /-- Inner slot mask vector `w'`. -/ w' : Fin L → ZMod q
  /-- Inner slot mask vector `v'`. -/ v' : Fin L → ZMod q

/-- Flat tuple equivalence for `LinFHIdealMsk q L` inducing its `Fintype` structure. -/
@[expose] def linFHIdealMskEquiv (q L : ℕ) :
    LinFHIdealMsk q L ≃
      (ZMod q × ZMod q × ZMod q × ZMod q × ZMod q × ZMod q) ×
      (Fin L → ZMod q × ZMod q × ZMod q × ZMod q) where
  toFun m := ((m.a, m.b, m.w'0, m.w'1, m.v'0, m.v'1), fun t => (m.w t, m.v t, m.w' t, m.v' t))
  invFun p :=
    let ((a, b, w'0, w'1, v'0, v'1), sl) := p
    ⟨a, b, w'0, w'1, v'0, v'1,
      fun t => match sl t with | (w, _, _, _) => w,
      fun t => match sl t with | (_, v, _, _) => v,
      fun t => match sl t with | (_, _, w', _) => w',
      fun t => match sl t with | (_, _, _, v') => v'⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (q L : ℕ) [NeZero q] : Fintype (LinFHIdealMsk q L) :=
  Fintype.ofEquiv _ (linFHIdealMskEquiv q L).symm

instance (q L : ℕ) : Nonempty (LinFHIdealMsk q L) :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- Exact `ZMod q` key word in `G₀^{L + 4}` parameterized by explicit `(r, rb)`. -/
@[expose] def linFHKeyWordOfExps (F : PrimeOrderGroupFamily) (d : F.Desc) {L : ℕ}
    (m : LinFHIdealMsk (F.order d) L) (x : Fin L → ZMod (F.order d))
    (r rb : ZMod (F.order d)) : List (List Bool) :=
  let g0 := F.generator d
  let e2 := -(∑ t : Fin L, m.w t * x t) + r * m.w'0 + rb * m.v'0
  let e3 := -(∑ t : Fin L, m.v t * x t) + r * m.w'1 + rb * m.v'1
  [F.encode d (r • g0), F.encode d (rb • g0), F.encode d (e2 • g0), F.encode d (e3 • g0)] ++
    List.ofFn fun t : Fin L => F.encode d ((x t + r * m.w' t + rb * m.v' t) • g0)

/-- Exact `ZMod q` ciphertext word in `G₁^{L + 4}` parameterized by explicit `(s, sa)`. -/
@[expose] def linFHCtWordOfExps (F : PrimeOrderGroupFamily) (d : F.Desc) {L : ℕ}
    (m : LinFHIdealMsk (F.order d) L) (y : Fin L → ZMod (F.order d))
    (s sa : ZMod (F.order d)) : List (List Bool) :=
  let g1 := F.generator d
  let yt (t : Fin L) := y t + s * m.w t + sa * m.v t
  let e0 := -(m.w'0 * s + m.w'1 * sa + ∑ t : Fin L, m.w' t * yt t)
  let e1 := -(m.v'0 * s + m.v'1 * sa + ∑ t : Fin L, m.v' t * yt t)
  [F.encode d (e0 • g1), F.encode d (e1 • g1), F.encode d (s • g1), F.encode d (sa • g1)] ++
    List.ofFn fun t : Fin L => F.encode d (yt t • g1)

/-- Convert an ideal `LinFHIdealMsk` to canonical natural-number `LinFHMskData`. -/
@[expose] def LinFHIdealMsk.toData {q L : ℕ} (m : LinFHIdealMsk q L) : LinFHMskData where
  a := m.a.val
  b := m.b.val
  w'0 := m.w'0.val
  w'1 := m.w'1.val
  v'0 := m.v'0.val
  v'1 := m.v'1.val
  slots := List.ofFn fun t : Fin L => ⟨(m.w t).val, (m.v t).val, (m.w' t).val, (m.v' t).val⟩

/-- Ideal encoded multi-key multi-ciphertext view for double-slot `ZMod q` vectors `(X2, Y2)`. -/
@[expose] noncomputable def linFHIdealView (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    {L : ℕ} (X2 Y2 : List (Fin L → ZMod (P.G₀.order d))) : PMF (List Bool) :=
  letI : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  (PMF.uniformOfFintype (LinFHIdealMsk (P.G₀.order d) L)).bind fun m =>
    (PMF.uniformOfFintype (Fin X2.length → ZMod (P.G₀.order d))).bind fun r =>
      (PMF.uniformOfFintype (Fin Y2.length → ZMod (P.G₀.order d))).map fun s =>
        encDPVSView P.G₀ ⟨d,
          List.ofFn fun i : Fin X2.length =>
            linFHKeyWordOfExps P.G₀ d m X2[i] (r i) (r i * m.b),
          List.ofFn fun j : Fin Y2.length =>
            linFHCtWordOfExps P.G₁.toFamily d m Y2[j] (s j) (s j * m.a)⟩

/-- Setup-averaged ideal encoded FH-IPFE word ensemble for double-slot `List ℕ` vectors `(U, V)`. -/
@[expose] noncomputable def linFHIdealEnsemble (S : PrimePairingSetup) (κ L : ℕ)
    (U V : List (List ℕ)) : PMF (List Bool) :=
  (S.setupLaw κ).bind fun d =>
    linFHIdealView S.P d
      (U.map (toZModVec (S.P.G₀.order d) L)) (V.map (toZModVec (S.P.G₀.order d) L))

/-- Canonical reduced-residue double-slot vector `(xL mod q, xR mod q)` of length `2 * ℓ`. -/
@[expose] def twoSlotMod (q ℓ : ℕ) (xL xR : List ℕ) : List ℕ :=
  (padZero ℓ xL).map (· % q) ++ (padZero ℓ xR).map (· % q)

/-- Length of `twoSlotMod q ℓ xL xR` is `2 * ℓ`. -/
@[simp, scoped grind =]
theorem length_twoSlotMod (q ℓ : ℕ) (xL xR : List ℕ) : (twoSlotMod q ℓ xL xR).length = 2 * ℓ := by
  simp [twoSlotMod]
  omega

/-- Every entry of `twoSlotMod q ℓ xL xR` is strictly less than `q` when `0 < q`. -/
theorem twoSlotMod_mem_lt {q : ℕ} (hq : 0 < q) (ℓ : ℕ) (xL xR : List ℕ) :
    ∀ a ∈ twoSlotMod q ℓ xL xR, a < q := fun a ha => by
  rcases List.mem_append.mp ha with h | h
  · rcases List.mem_map.mp h with ⟨_, _, rfl⟩
    exact Nat.mod_lt _ hq
  · rcases List.mem_map.mp h with ⟨_, _, rfl⟩
    exact Nat.mod_lt _ hq

/-- `twoSlotMod` and `twoSlot` induce the same `ZMod q` vector. -/
theorem toZModVec_twoSlotMod (q ℓ : ℕ) (xL xR : List ℕ) :
    toZModVec q (2 * ℓ) (twoSlotMod q ℓ xL xR) = toZModVec q (2 * ℓ) (twoSlot ℓ xL xR) := by
  funext i
  rw [toZModVec_twoSlot_apply, toZModVec_apply, twoSlotMod, List.getD_eq_getElem?_getD,
    List.getElem?_append, List.length_map, length_padZero]
  by_cases h : i.val < ℓ
  · simp [h, padZero, ZMod.natCast_mod]
  · have h2 : i.val - ℓ < ℓ := by omega
    simp [h, h2, padZero, ZMod.natCast_mod]

private theorem closeTo_uniform_prod {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] {μ : PMF α} {ν : PMF β} {ε₁ ε₂ : ℝ≥0}
    (h₁ : CloseTo (PMF.uniformOfFintype α) μ ε₁) (h₂ : CloseTo (PMF.uniformOfFintype β) ν ε₂) :
    CloseTo (PMF.uniformOfFintype (α × β)) (μ.bind fun a => ν.map fun b => (a, b))
      ((ε₁ + ε₂ : ℝ≥0)) := by
  rw [← PMF.uniformOfFintype_prod, ENNReal.coe_add]
  exact h₁.bind fun _ _ => h₂.map _

private theorem map_smul_eq_of_zmod_coords (F : PrimeOrderGroupFamily) (d : F.Desc) {L : ℕ}
    {l : List ℕ} (hlen : l.length = L + 4) (v0 v1 v2 v3 : ZMod (F.order d))
    (vt : Fin L → ZMod (F.order d))
    (h0 : toZModVec (F.order d) (L + 4) l ⟨0, by omega⟩ = v0)
    (h1 : toZModVec (F.order d) (L + 4) l ⟨1, by omega⟩ = v1)
    (h2 : toZModVec (F.order d) (L + 4) l ⟨2, by omega⟩ = v2)
    (h3 : toZModVec (F.order d) (L + 4) l ⟨3, by omega⟩ = v3)
    (h4 : ∀ t : Fin L, toZModVec (F.order d) (L + 4) l ⟨t.val + 4, by omega⟩ = vt t) :
    l.map (fun e => F.smul (d, e, F.encode d (F.generator d))) =
      [F.encode d (v0 • F.generator d), F.encode d (v1 • F.generator d),
        F.encode d (v2 • F.generator d), F.encode d (v3 • F.generator d)] ++
      List.ofFn fun t : Fin L => F.encode d (vt t • F.generator d) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hcoord (i : Fin (L + 4)) :
      ((l[i.val]'(hlen.symm ▸ i.isLt) : ℕ) : ZMod (F.order d)) =
        toZModVec (F.order d) (L + 4) l i := by
    have hi : i.val < l.length := hlen.symm ▸ i.isLt
    simp [toZModVec_apply, List.getD_eq_getElem?_getD, hi]
  refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
  simp only [List.length_map, hlen] at hi
  rw [List.getElem_map, F.smul_encode, hcoord ⟨i, hi⟩]
  match i with
  | 0 =>
    rw [h0]
    rfl
  | 1 =>
    rw [h1]
    rfl
  | 2 =>
    rw [h2]
    rfl
  | 3 =>
    rw [h3]
    rfl
  | t + 4 =>
    have ht : t < L := by omega
    rw [h4 ⟨t, ht⟩]
    simp

private theorem linFHKeyExps_toData_eq_wordOfExps (F : PrimeOrderGroupFamily) (d : F.Desc) {L : ℕ}
    (m : LinFHIdealMsk (F.order d) L) {x2 : List ℕ} (hx : x2.length = L) (r : ℕ) :
    (linFHKeyExps (F.order d) m.toData x2 r).map
        (fun e => F.smul (d, e, F.encode d (F.generator d))) =
      linFHKeyWordOfExps F d m (toZModVec (F.order d) L x2) (r : ZMod (F.order d))
        ((r : ZMod (F.order d)) * m.b) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  obtain ⟨hK0, hK1, hK2, hK3, hK4⟩ := linFHKeyExps_zmod_coords (q := F.order d) m.toData
    (by simp [LinFHIdealMsk.toData]) hx r
  exact map_smul_eq_of_zmod_coords F d
    (by
      rw [length_linFHKeyExps (by simp [LinFHIdealMsk.toData, hx])]
      simp [LinFHIdealMsk.toData])
    _ _ _ _ _ hK0 (by simpa [LinFHIdealMsk.toData] using hK1)
    (by simpa [LinFHIdealMsk.toData] using hK2) (by simpa [LinFHIdealMsk.toData] using hK3)
    fun t => by simpa [LinFHIdealMsk.toData] using hK4 t

private theorem linFHCtExps_toData_eq_wordOfExps (F : PrimeOrderGroupFamily) (d : F.Desc) {L : ℕ}
    (m : LinFHIdealMsk (F.order d) L) {y2 : List ℕ} (hy : y2.length = L) (s : ℕ) :
    (linFHCtExps (F.order d) m.toData y2 s).map
        (fun e => F.smul (d, e, F.encode d (F.generator d))) =
      linFHCtWordOfExps F d m (toZModVec (F.order d) L y2) (s : ZMod (F.order d))
        ((s : ZMod (F.order d)) * m.a) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  obtain ⟨hC0, hC1, hC2, hC3, hC4⟩ := linFHCtExps_zmod_coords (q := F.order d) m.toData
    (by simp [LinFHIdealMsk.toData]) hy s
  exact map_smul_eq_of_zmod_coords F d
    (by
      rw [length_linFHCtExps (by simp [LinFHIdealMsk.toData, hy])]
      simp [LinFHIdealMsk.toData])
    _ _ _ _ _ (by simpa [LinFHIdealMsk.toData] using hC0)
    (by simpa [LinFHIdealMsk.toData] using hC1) hC2 (by simpa [LinFHIdealMsk.toData] using hC3)
    fun t => by simpa [LinFHIdealMsk.toData] using hC4 t

private theorem closeTo_linFHSampleSlot (F : PrimeOrderGroupFamily) (κ : ℕ) (d : F.Desc) :
    letI : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    CloseTo
      (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) ×
        ZMod (F.order d)))
      ((ProbComp.eval (linFHSampleSlot F κ d)).map fun sl =>
        ((sl.w : ZMod (F.order d)), (sl.v : ZMod (F.order d)),
          (sl.w' : ZMod (F.order d)), (sl.v' : ZMod (F.order d))))
      ((4 : ℝ≥0∞) * ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞)) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have h1 := F.closeTo_uniform_sampleExp κ d
  have h4 := closeTo_uniform_prod h1 (closeTo_uniform_prod h1 (closeTo_uniform_prod h1 h1))
  have heq : (((ProbComp.eval (F.sampleExp κ d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind
      fun w => (((ProbComp.eval (F.sampleExp κ d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind
        fun v => (((ProbComp.eval (F.sampleExp κ d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind
          fun w' => ((ProbComp.eval (F.sampleExp κ d)).map (Nat.cast : ℕ → ZMod (F.order d))).map
            fun v' => (w', v')).map fun p => (v, p)).map fun p => (w, p)) =
      (ProbComp.eval (linFHSampleSlot F κ d)).map fun sl =>
        ((sl.w : ZMod (F.order d)), (sl.v : ZMod (F.order d)),
          (sl.w' : ZMod (F.order d)), (sl.v' : ZMod (F.order d))) := by
    simp only [linFHSampleSlot, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
      Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  rw [heq] at h4
  refine h4.mono (le_of_eq ?_)
  exact congrArg ENNReal.ofNNReal (by ring)

/-- Statistical closeness of replicated `linFHSampleSlot` draws to uniform slot vectors. -/
theorem closeTo_replicate_linFHSampleSlot (F : PrimeOrderGroupFamily) (κ L : ℕ) (d : F.Desc) :
    letI : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    CloseTo
      (PMF.uniformOfFintype (Fin L → ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) ×
        ZMod (F.order d)))
      ((ProbComp.eval (OracleComp.replicate L (linFHSampleSlot F κ d))).map fun slots t =>
        let sl := slots.getD t.val default
        ((sl.w : ZMod (F.order d)), (sl.v : ZMod (F.order d)),
          (sl.w' : ZMod (F.order d)), (sl.v' : ZMod (F.order d))))
      ((L : ℝ≥0) * ((4 : ℝ≥0) * (1 / 2 ^ κ : ℝ≥0)) : ℝ≥0) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have h := (closeTo_linFHSampleSlot F κ d).iid L
  rw [PMF.iid_uniformOfFintype] at h
  have heq : PMF.iid ((ProbComp.eval (linFHSampleSlot F κ d)).map fun sl =>
        ((sl.w : ZMod (F.order d)), (sl.v : ZMod (F.order d)),
          (sl.w' : ZMod (F.order d)), (sl.v' : ZMod (F.order d)))) L =
      (ProbComp.eval (OracleComp.replicate L (linFHSampleSlot F κ d))).map fun slots t =>
        let sl := slots.getD t.val default
        ((sl.w : ZMod (F.order d)), (sl.v : ZMod (F.order d)),
          (sl.w' : ZMod (F.order d)), (sl.v' : ZMod (F.order d))) := by
    rw [ProbComp.eval_replicate_iid, PMF.iid_map, PMF.map_comp]
    refine PMF.map_congr_on_support _ _ _ fun f _ => funext fun t => ?_
    simp [List.getD_eq_getElem?_getD, t.isLt]
  rw [heq] at h
  refine h.mono (le_of_eq ?_)
  simp only [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_ofNat]

/-- Round-trip identity for supported replicated `linFHSampleSlot` lists through `ZMod q`. -/
theorem list_ofFn_linFHSampleSlot_cast {F : PrimeOrderGroupFamily} {κ L : ℕ} {d : F.Desc}
    {slots : List LinFHSlot}
    (hslots : slots ∈ (ProbComp.eval (OracleComp.replicate L (linFHSampleSlot F κ d))).support) :
    letI : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    (List.ofFn fun t : Fin L =>
      let sl := slots.getD t.val default
      (⟨(sl.w : ZMod (F.order d)).val, (sl.v : ZMod (F.order d)).val,
        (sl.w' : ZMod (F.order d)).val, (sl.v' : ZMod (F.order d)).val⟩ : LinFHSlot)) = slots := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  obtain ⟨hlen, hmem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hslots
  refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
  simp only [List.length_ofFn] at hi
  have hi' : i < slots.length := hlen.symm ▸ hi
  have hsi := hmem slots[i] (List.getElem_mem hi')
  supp_cases hsi [linFHSampleSlot] with ⟨w, hw, v, hv, w', hw', v', hv', hEq⟩
  simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi', Option.getD_some]
  rw [hEq]
  simp only [ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hw),
    ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hv),
    ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hw'),
    ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hv')]

private def linFHToMsk (F : PrimeOrderGroupFamily) (ℓ : ℕ) (d : F.Desc) :
    ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) ×
      ZMod (F.order d) × ZMod (F.order d) ×
      (Fin (2 * ℓ) → ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) ×
        ZMod (F.order d)) → LinFHMsk F :=
  fun (a, b, w0, w1, v0, v1, sl) =>
    ⟨d, ℓ, ⟨a.val, b.val, w0.val, w1.val, v0.val, v1.val,
      List.ofFn fun t => ⟨(sl t).1.val, (sl t).2.1.val, (sl t).2.2.1.val, (sl t).2.2.2.val⟩⟩⟩

private theorem linFHSetup_bind_toMsk (F : PrimeOrderGroupFamily) (κ ℓ : ℕ) (d : F.Desc) :
    let q := F.order d
    letI : NeZero q := ⟨(F.prime_order d).ne_zero⟩
    ((((ProbComp.eval (F.sampleExp κ d)).map (Nat.cast : ℕ → ZMod q)).bind fun a =>
      (((ProbComp.eval (F.sampleExp κ d)).map (Nat.cast : ℕ → ZMod q)).bind fun b =>
      (((ProbComp.eval (F.sampleExp κ d)).map (Nat.cast : ℕ → ZMod q)).bind fun w0 =>
      (((ProbComp.eval (F.sampleExp κ d)).map (Nat.cast : ℕ → ZMod q)).bind fun w1 =>
      (((ProbComp.eval (F.sampleExp κ d)).map (Nat.cast : ℕ → ZMod q)).bind fun v0 =>
      (((ProbComp.eval (F.sampleExp κ d)).map (Nat.cast : ℕ → ZMod q)).bind fun v1 =>
      ((ProbComp.eval (OracleComp.replicate (2 * ℓ) (linFHSampleSlot F κ d))).map fun slots t =>
        let sl := slots.getD t.val default
        ((sl.w : ZMod q), (sl.v : ZMod q), (sl.w' : ZMod q), (sl.v' : ZMod q))).map fun sl =>
          (v1, sl)).map fun p => (v0, p)).map fun p => (w1, p)).map fun p => (w0, p)).map
          fun p => (b, p)).map fun p => (a, p)).map (linFHToMsk F ℓ d)) =
      ProbComp.eval (linFHSetupGivenDesc F κ ℓ d) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  simp only [linFHSetupGivenDesc, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
    Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun a ha =>
    PMF.bind_congr_on_support _ _ _ fun b hb =>
    PMF.bind_congr_on_support _ _ _ fun w0 hw0 =>
    PMF.bind_congr_on_support _ _ _ fun w1 hw1 =>
    PMF.bind_congr_on_support _ _ _ fun v0 hv0 =>
    PMF.bind_congr_on_support _ _ _ fun v1 hv1 =>
    PMF.bind_congr_on_support _ _ _ fun slots hslots => ?_
  simp only [linFHToMsk, ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp ha),
    ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hb),
    ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hw0),
    ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hw1),
    ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hv0),
    ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hv1),
    list_ofFn_linFHSampleSlot_cast hslots]

/-- Statistical closeness of `linFHSetupGivenDesc` to ideal uniform `LinFHIdealMsk`. -/
theorem closeTo_linFHSetup_ideal (F : PrimeOrderGroupFamily) (κ ℓ : ℕ) (d : F.Desc) :
    letI : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    CloseTo
      ((PMF.uniformOfFintype (LinFHIdealMsk (F.order d) (2 * ℓ))).map fun m =>
        (⟨d, ℓ, m.toData⟩ : LinFHMsk F))
      (ProbComp.eval (linFHSetupGivenDesc F κ ℓ d))
      (((8 * ℓ + 6 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let q := F.order d
  have h1 := F.closeTo_uniform_sampleExp κ d
  have hsl := closeTo_replicate_linFHSampleSlot F κ (2 * ℓ) d
  have h6 := closeTo_uniform_prod h1 (closeTo_uniform_prod h1 (closeTo_uniform_prod h1
    (closeTo_uniform_prod h1 (closeTo_uniform_prod h1 (closeTo_uniform_prod h1 hsl)))))
  have hL : (PMF.uniformOfFintype _).map (linFHToMsk F ℓ d) =
      (PMF.uniformOfFintype (LinFHIdealMsk q (2 * ℓ))).map fun m => ⟨d, ℓ, m.toData⟩ := by
    let e := (linFHIdealMskEquiv q (2 * ℓ)).trans
      ((Equiv.prodAssoc ..).trans (Equiv.prodCongrRight fun _ =>
        (Equiv.prodAssoc ..).trans (Equiv.prodCongrRight fun _ =>
          (Equiv.prodAssoc ..).trans (Equiv.prodCongrRight fun _ =>
            (Equiv.prodAssoc ..).trans (Equiv.prodCongrRight fun _ => Equiv.prodAssoc ..)))))
    relabel_uniform e.symm with z
  have hmap := h6.map (linFHToMsk F ℓ d)
  rw [hL, linFHSetup_bind_toMsk F κ ℓ d] at hmap
  refine hmap.mono (le_of_eq ?_)
  refine congrArg ENNReal.ofNNReal ?_
  push_cast
  ring

private theorem closeTo_mapM_exps {α β : Type} (F : PrimeOrderGroupFamily) (κ : ℕ) (d : F.Desc)
    (l : List α) (f : α → ZMod (F.order d) → β) :
    letI : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    CloseTo
      ((PMF.uniformOfFintype (Fin l.length → ZMod (F.order d))).map fun r =>
        List.ofFn fun i : Fin l.length => f l[i] (r i))
      (ProbComp.eval (l.mapM fun x => (fun r => f x (r : ZMod (F.order d))) <$> F.sampleExp κ d))
      ((l.length : ℝ≥0∞) * ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞)) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let q := F.order d
  have h := (CloseTo.piFin fun i : Fin l.length =>
    (F.closeTo_uniform_sampleExp κ d).map (f l[i])).map List.ofFn
  have hL : (PMF.piFin fun i : Fin l.length =>
        (PMF.uniformOfFintype (ZMod q)).map (f l[i])).map List.ofFn =
      (PMF.uniformOfFintype (Fin l.length → ZMod q)).map fun r =>
        List.ofFn fun i : Fin l.length => f l[i] (r i) := by
    rw [PMF.piFin_map, PMF.piFin_const, PMF.iid_uniformOfFintype, PMF.map_comp]
    rfl
  have hstep : (fun i : Fin l.length =>
      ((ProbComp.eval (F.sampleExp κ d)).map (Nat.cast : ℕ → ZMod q)).map (f l[i])) =
      fun i : Fin l.length =>
        ProbComp.eval ((fun r => f l[i] (r : ZMod q)) <$> F.sampleExp κ d) :=
    funext fun i => by
      simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
        Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  have hR : (PMF.piFin fun i : Fin l.length =>
        ((ProbComp.eval (F.sampleExp κ d)).map (Nat.cast : ℕ → ZMod q)).map (f l[i])).map
        List.ofFn =
      ProbComp.eval (l.mapM fun x => (fun r => f x (r : ZMod q)) <$> F.sampleExp κ d) := by
    have hl : l = (List.finRange l.length).map fun i => l[i] :=
      List.ext_getElem (by simp) fun i hi _ => by simp
    rw [hstep, ← ProbComp.eval_pi_eq_piFin, ProbComp.eval_pi_map_ofFn]
    conv_rhs => rw [hl, List.mapM_map]
    rfl
  rwa [hL, hR] at h

private theorem linFHIdealView_given_msk_eq_bind (P : BiDecodablePairingGroupFamily)
    (ℓ : ℕ) (d : P.G₀.Desc) (X Y : List (List ℕ))
    (m : LinFHIdealMsk (P.G₀.order d) (2 * ℓ)) :
    letI : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    ((PMF.uniformOfFintype (Fin ((X.map (leftSlot ℓ)).map
          (toZModVec (P.G₀.order d) (2 * ℓ))).length → ZMod (P.G₀.order d))).bind fun r =>
        (PMF.uniformOfFintype (Fin ((Y.map (leftSlot ℓ)).map
          (toZModVec (P.G₀.order d) (2 * ℓ))).length → ZMod (P.G₀.order d))).map fun s =>
          encDPVSView P.G₀ ⟨d,
            List.ofFn fun i => linFHKeyWordOfExps P.G₀ d m
              (((X.map (leftSlot ℓ)).map (toZModVec (P.G₀.order d) (2 * ℓ)))[i]) (r i) (r i * m.b),
            List.ofFn fun j => linFHCtWordOfExps P.G₁.toFamily d m
              (((Y.map (leftSlot ℓ)).map (toZModVec (P.G₀.order d) (2 * ℓ)))[j]) (s j)
                (s j * m.a)⟩) =
      ((PMF.uniformOfFintype (Fin X.length → ZMod (P.G₀.order d))).map fun r =>
        List.ofFn fun i : Fin X.length => linFHKeyWordOfExps P.G₀ d m
          (toZModVec (P.G₀.order d) (2 * ℓ) (leftSlot ℓ X[i])) (r i) (r i * m.b)).bind fun sks =>
      ((PMF.uniformOfFintype (Fin Y.length → ZMod (P.G₀.order d))).map fun s =>
        List.ofFn fun j : Fin Y.length => linFHCtWordOfExps P.G₁.toFamily d m
          (toZModVec (P.G₀.order d) (2 * ℓ) (leftSlot ℓ Y[j])) (s j) (s j * m.a)).map fun cts =>
        encDPVSView P.G₀ ⟨d, sks, cts⟩ := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let eX : (Fin X.length → ZMod (P.G₀.order d)) ≃
      (Fin ((X.map (leftSlot ℓ)).map (toZModVec (P.G₀.order d) (2 * ℓ))).length →
        ZMod (P.G₀.order d)) := Equiv.arrowCongr (finCongr (by simp)) (Equiv.refl _)
  let eY : (Fin Y.length → ZMod (P.G₀.order d)) ≃
      (Fin ((Y.map (leftSlot ℓ)).map (toZModVec (P.G₀.order d) (2 * ℓ))).length →
        ZMod (P.G₀.order d)) := Equiv.arrowCongr (finCongr (by simp)) (Equiv.refl _)
  rw [PMF.bind_map]
  relabel_uniform eX with r
  relabel_uniform eY with s
  congr 2
  · refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp [eX, List.length_map] at hi ⊢
  · refine List.ext_getElem (by simp) fun j hj _ => ?_
    simp [eY, List.length_map] at hj ⊢

private theorem closeTo_linFHView_ideal_given_msk (P : BiDecodablePairingGroupFamily)
    (κ ℓ : ℕ) (d : P.G₀.Desc) (X Y : List (List ℕ))
    (m : LinFHIdealMsk (P.G₀.order d) (2 * ℓ)) :
    letI : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    CloseTo
      ((PMF.uniformOfFintype (Fin ((X.map (leftSlot ℓ)).map
          (toZModVec (P.G₀.order d) (2 * ℓ))).length → ZMod (P.G₀.order d))).bind fun r =>
        (PMF.uniformOfFintype (Fin ((Y.map (leftSlot ℓ)).map
          (toZModVec (P.G₀.order d) (2 * ℓ))).length → ZMod (P.G₀.order d))).map fun s =>
          encDPVSView P.G₀ ⟨d,
            List.ofFn fun i => linFHKeyWordOfExps P.G₀ d m
              (((X.map (leftSlot ℓ)).map (toZModVec (P.G₀.order d) (2 * ℓ)))[i]) (r i) (r i * m.b),
            List.ofFn fun j => linFHCtWordOfExps P.G₁.toFamily d m
              (((Y.map (leftSlot ℓ)).map (toZModVec (P.G₀.order d) (2 * ℓ)))[j]) (s j)
                (s j * m.a)⟩)
      ((ProbComp.eval do
          let sks ← X.mapM (linFHKeyGen P κ ⟨d, ℓ, m.toData⟩)
          let cts ← Y.mapM (linFHEnc P κ ⟨d, ℓ, m.toData⟩)
          pure (⟨d, sks, cts⟩ : DPVSView P.G₀)).map (encDPVSView P.G₀))
      (((X.length : ℝ≥0∞) + (Y.length : ℝ≥0∞)) * ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞)) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hb : m.toData.IsBounded (P.G₀.order d) ℓ :=
    ⟨ZMod.val_lt _, ZMod.val_lt _, ZMod.val_lt _, ZMod.val_lt _, ZMod.val_lt _, ZMod.val_lt _,
      by simp [LinFHIdealMsk.toData], fun sl hsl => by
        obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hsl
        exact ⟨ZMod.val_lt _, ZMod.val_lt _, ZMod.val_lt _, ZMod.val_lt _⟩⟩
  have hK := closeTo_mapM_exps P.G₀ κ d X fun x r =>
    linFHKeyWordOfExps P.G₀ d m (toZModVec (P.G₀.order d) (2 * ℓ) (leftSlot ℓ x)) r (r * m.b)
  have hC := closeTo_mapM_exps P.G₀ κ d Y fun y s =>
    linFHCtWordOfExps P.G₁.toFamily d m (toZModVec (P.G₀.order d) (2 * ℓ) (leftSlot ℓ y)) s
      (s * m.a)
  rw [ProbComp.eval_mapM, List.mapM_congr_left
      (g := ProbComp.eval ∘ linFHKeyGen P κ ⟨d, ℓ, m.toData⟩) fun x _ => by
        simp only [Function.comp_apply, linFHKeyGen, ProbComp.eval_bind, ProbComp.eval_pure,
          ProbComp.eval_map, PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
        exact PMF.bind_congr_on_support _ _ _ fun r _ =>
          congrArg PMF.pure
            (linFHKeyExps_toData_eq_wordOfExps P.G₀ d m (length_leftSlot ℓ x) r).symm,
    ← ProbComp.eval_mapM] at hK
  rw [ProbComp.eval_mapM, List.mapM_congr_left
      (g := ProbComp.eval ∘ linFHEnc P κ ⟨d, ℓ, m.toData⟩) fun y _ => by
        simp only [Function.comp_apply, linFHEnc, ProbComp.eval_bind, ProbComp.eval_pure,
          ProbComp.eval_map, PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
        refine PMF.bind_congr_on_support _ _ _ fun s _ => congrArg PMF.pure ?_
        rw [linFHEncDetWord_eq P d hb y s]
        exact (linFHCtExps_toData_eq_wordOfExps P.G₁.toFamily d m (length_leftSlot ℓ y) s).symm,
    ← ProbComp.eval_mapM] at hC
  have hpair := hK.bind fun sks _ => hC.map fun cts => encDPVSView P.G₀ ⟨d, sks, cts⟩
  rw [linFHIdealView_given_msk_eq_bind P ℓ d X Y m]
  have hcastR : ((ProbComp.eval do
        let sks ← X.mapM (linFHKeyGen P κ ⟨d, ℓ, m.toData⟩)
        let cts ← Y.mapM (linFHEnc P κ ⟨d, ℓ, m.toData⟩)
        pure (⟨d, sks, cts⟩ : DPVSView P.G₀)).map (encDPVSView P.G₀)) =
      (ProbComp.eval (X.mapM (linFHKeyGen P κ ⟨d, ℓ, m.toData⟩))).bind fun sks =>
        (ProbComp.eval (Y.mapM (linFHEnc P κ ⟨d, ℓ, m.toData⟩))).map fun cts =>
          encDPVSView P.G₀ ⟨d, sks, cts⟩ := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def, PMF.bind_bind,
      PMF.pure_bind]
  rw [hcastR]
  exact hpair.mono (le_of_eq (add_mul _ _ _).symm)

/-- **Statistical closeness of executable `linFHViewComp` to exact `ZMod q` `linFHIdealView`**:
the distance is at most `(8 * ℓ + 6 + X.length + Y.length) / 2 ^ κ`. -/
theorem closeTo_linFHView_ideal (P : BiDecodablePairingGroupFamily) (κ ℓ : ℕ) (d : P.G₀.Desc)
    (X Y : List (List ℕ)) :
    CloseTo
      (linFHIdealView P d
        ((X.map (leftSlot ℓ)).map (toZModVec (P.G₀.order d) (2 * ℓ)))
        ((Y.map (leftSlot ℓ)).map (toZModVec (P.G₀.order d) (2 * ℓ))))
      ((ProbComp.eval (linFHViewComp P κ ℓ d X Y)).map (encDPVSView P.G₀))
      (((8 * ℓ + 6 + X.length + Y.length : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let cont (msk : LinFHMsk P.G₀) : PMF (List Bool) :=
    (ProbComp.eval do
      let sks ← X.mapM (linFHKeyGen P κ msk)
      let cts ← Y.mapM (linFHEnc P κ msk)
      pure (⟨d, sks, cts⟩ : DPVSView P.G₀)).map (encDPVSView P.G₀)
  have h1 := (closeTo_linFHSetup_ideal P.G₀ κ ℓ d).bind_left cont
  have hview : (ProbComp.eval (linFHSetupGivenDesc P.G₀ κ ℓ d)).bind cont =
      (ProbComp.eval (linFHViewComp P κ ℓ d X Y)).map (encDPVSView P.G₀) := by
    simp only [linFHViewComp, cont, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_map]
  rw [linFHIdealView, ← hview]
  refine ((CloseTo.bind_right _ fun m _ =>
    closeTo_linFHView_ideal_given_msk P κ ℓ d X Y m).trans (by rwa [PMF.bind_map] at h1)).mono
    (le_of_eq ?_)
  rw [show (((X.length : ℝ≥0∞) + (Y.length : ℝ≥0∞)) * ((1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞)) =
      ((((X.length : ℝ≥0) + (Y.length : ℝ≥0)) * (1 / 2 ^ κ : ℝ≥0) : ℝ≥0) : ℝ≥0∞) by
    simp only [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_natCast], ← ENNReal.coe_add]
  refine congrArg ENNReal.ofNNReal ?_
  push_cast
  ring

/-! ### 2. `G₀`-DDH key-switch and `G₁`-DDH ciphertext-switch PPT reductions -/

/-- Public metadata prepended to a DDH challenge in single-key or single-ciphertext switch
reductions. -/
structure LinFHSwitchMeta where
  /-- Double-slot dimension `L = 2 * ℓ` (unary). -/ dim : ℕ
  /-- Target key or ciphertext index `k` or `m` (unary). -/ idx : ℕ
  /-- Reduced double-slot key vectors `X2` (each length `L`, entries `< q`). -/ keyVecs :
    List (List ℕ)
  /-- Reduced double-slot ciphertext vectors `Y2` (each length `L`, entries `< q`). -/ msgVecs :
    List (List ℕ)

/-- Framed binary encoding of `LinFHSwitchMeta`. -/
enc_structure encLinFHSwitchMeta : LinFHSwitchMeta where
  dim : encUnary, idx : encUnary, keyVecs : encMatNat, msgVecs : encMatNat

/-- Auxiliary sampled scalars shared by both `G₀` and `G₁` DDH switch reductions. -/
structure LinFHSwitchAux where
  /-- Opposite DDH secret (`a` for `G₀`-DDH, `b` for `G₁`-DDH). -/ sec : ℕ
  /-- Header mask `w'0`. -/ w'0 : ℕ
  /-- Header mask `w'1`. -/ w'1 : ℕ
  /-- Header mask `v'0`. -/ v'0 : ℕ
  /-- Header mask `v'1`. -/ v'1 : ℕ
  /-- `L` four-scalar slot entries. -/ slots : List LinFHSlot
  /-- Key randomness scalars (length `qK`). -/ rList : List ℕ
  /-- Ciphertext randomness scalars (length `qC`). -/ sList : List ℕ

private enc_structure encLinFHSwitchAux : LinFHSwitchAux where
  sec : encNat, w'0 : encNat, w'1 : encNat, v'0 : encNat, v'1 : encNat,
  slots : (encList encLinFHSlot), rList : (encList encNat), sList : (encList encNat)

/-- Single-key word built from a group-element pair `(R₀, R₁)` in `G₀` without needing `b`. -/
@[expose] def linFHKeyFromPair (F : PrimeOrderGroupFamily) (d : F.Desc)
    (w'0 w'1 v'0 v'1 : ℕ) (slots : List LinFHSlot) (x2 : List ℕ)
    (r0Word r1Word : List Bool) : List (List Bool) :=
  let q := F.order d
  let g0 := F.encode d (F.generator d)
  let paired := slots.zip x2
  let dotW := paired.foldl (fun acc (sl, x) => (acc + sl.w * x) % q) 0
  let dotV := paired.foldl (fun acc (sl, x) => (acc + sl.v * x) % q) 0
  let h2 := F.add (d, F.smul (d, negModNat q dotW, g0),
    F.add (d, F.smul (d, w'0, r0Word), F.smul (d, v'0, r1Word)))
  let h3 := F.add (d, F.smul (d, negModNat q dotV, g0),
    F.add (d, F.smul (d, w'1, r0Word), F.smul (d, v'1, r1Word)))
  let tail := paired.map fun (sl, x) =>
    F.add (d, F.smul (d, x, g0), F.add (d, F.smul (d, sl.w', r0Word), F.smul (d, sl.v', r1Word)))
  [r0Word, r1Word, h2, h3] ++ tail

/-- Single-ciphertext word built from `(S₀, S₁)` in `G₁` without needing `a`. -/
@[expose] def linFHCtFromPair (F : PrimeOrderGroupFamily) (d : F.Desc)
    (w'0 w'1 v'0 v'1 : ℕ) (slots : List LinFHSlot) (y2 : List ℕ)
    (s0Word s1Word : List Bool) : List (List Bool) :=
  let q := F.order d
  let g1 := F.encode d (F.generator d)
  let paired := slots.zip y2
  let cw0 := (w'0 + slots.foldl (fun acc sl => (acc + sl.w' * sl.w) % q) 0) % q
  let cw1 := (w'1 + slots.foldl (fun acc sl => (acc + sl.w' * sl.v) % q) 0) % q
  let cwy := paired.foldl (fun acc (sl, y) => (acc + sl.w' * y) % q) 0
  let cv0 := (v'0 + slots.foldl (fun acc sl => (acc + sl.v' * sl.w) % q) 0) % q
  let cv1 := (v'1 + slots.foldl (fun acc sl => (acc + sl.v' * sl.v) % q) 0) % q
  let cvy := paired.foldl (fun acc (sl, y) => (acc + sl.v' * y) % q) 0
  let h0 := F.add (d, F.smul (d, negModNat q cwy, g1),
    F.add (d, F.smul (d, negModNat q cw0, s0Word), F.smul (d, negModNat q cw1, s1Word)))
  let h1 := F.add (d, F.smul (d, negModNat q cvy, g1),
    F.add (d, F.smul (d, negModNat q cv0, s0Word), F.smul (d, negModNat q cv1, s1Word)))
  let tail := paired.map fun (sl, y) =>
    F.add (d, F.smul (d, y, g1), F.add (d, F.smul (d, sl.w, s0Word), F.smul (d, sl.v, s1Word)))
  [h0, h1, s0Word, s1Word] ++ tail

/-- Sample auxiliary scalars for a DDH switch reduction. -/
@[expose] noncomputable def linFHSampleSwitchAux (F : PrimeOrderGroupFamily)
    (κ L qK qC : ℕ) (d : F.Desc) : ProbComp LinFHSwitchAux := do
  let sec ← F.sampleExp κ d
  let w'0 ← F.sampleExp κ d
  let w'1 ← F.sampleExp κ d
  let v'0 ← F.sampleExp κ d
  let v'1 ← F.sampleExp κ d
  let slots ← OracleComp.replicate L (linFHSampleSlot F κ d)
  let rList ← OracleComp.replicate qK (F.sampleExp κ d)
  let sList ← OracleComp.replicate qC (F.sampleExp κ d)
  pure ⟨sec, w'0, w'1, v'0, v'1, slots, rList, sList⟩

/-- Deterministic post-processor of the `G₀`-DDH key-switch reduction. -/
@[expose] def linFHKeySwitchPost (P : BiDecodablePairingGroupFamily)
    (meta_ : LinFHSwitchMeta) (ddh : P.G₀.DDHInput) (aux : LinFHSwitchAux) : DPVSView P.G₀ :=
  let d := ddh.groupParameters
  let g0 := P.G₀.encode d (P.G₀.generator d)
  let g1 := P.G₁.toFamily.encode d (P.G₁.toFamily.generator d)
  let uW := P.G₀.encode d ddh.leftPublic
  let vW := P.G₀.encode d ddh.rightPublic
  let wW := P.G₀.encode d ddh.candidateShared
  let sks := (List.range meta_.keyVecs.length).map fun i =>
    let x2 := meta_.keyVecs.getD i []
    let r0 := if i == meta_.idx then vW else P.G₀.smul (d, aux.rList.getD i 0, g0)
    let r1 := if i == meta_.idx then wW else P.G₀.smul (d, aux.rList.getD i 0, uW)
    linFHKeyFromPair P.G₀ d aux.w'0 aux.w'1 aux.v'0 aux.v'1 aux.slots x2 r0 r1
  let cts := (List.range meta_.msgVecs.length).map fun j =>
    let sj := aux.sList.getD j 0
    let sa := (sj * aux.sec) % P.G₀.order d
    linFHCtFromPair P.G₁.toFamily d aux.w'0 aux.w'1 aux.v'0 aux.v'1 aux.slots
      (meta_.msgVecs.getD j [])
      (P.G₁.toFamily.smul (d, sj, g1)) (P.G₁.toFamily.smul (d, sa, g1))
  ⟨d, sks, cts⟩

/-- Strict-PPT `G₀`-DDH key-switch reduction program. -/
@[expose] noncomputable def linFHKeySwitchRed (P : BiDecodablePairingGroupFamily)
    (meta_ : LinFHSwitchMeta) (ddh : P.G₀.DDHInput) : ProbComp (DPVSView P.G₀) := do
  let aux ← linFHSampleSwitchAux P.G₀ ddh.secParam meta_.dim meta_.keyVecs.length
    meta_.msgVecs.length ddh.groupParameters
  pure (linFHKeySwitchPost P meta_ ddh aux)

/-- Deterministic post-processor of the `G₁`-DDH ciphertext-switch reduction. -/
@[expose] def linFHCtSwitchPost (P : BiDecodablePairingGroupFamily)
    (meta_ : LinFHSwitchMeta) (ddh : P.G₁.toFamily.DDHInput) (aux : LinFHSwitchAux) :
    DPVSView P.G₀ :=
  let d := ddh.groupParameters
  let g0 := P.G₀.encode d (P.G₀.generator d)
  let g1 := P.G₁.toFamily.encode d (P.G₁.toFamily.generator d)
  let uW := P.G₁.toFamily.encode d ddh.leftPublic
  let vW := P.G₁.toFamily.encode d ddh.rightPublic
  let wW := P.G₁.toFamily.encode d ddh.candidateShared
  let sks := (List.range meta_.keyVecs.length).map fun i =>
    let ri := aux.rList.getD i 0
    let rb := (ri * aux.sec) % P.G₀.order d
    linFHKeyFromPair P.G₀ d aux.w'0 aux.w'1 aux.v'0 aux.v'1 aux.slots
      (meta_.keyVecs.getD i []) (P.G₀.smul (d, ri, g0)) (P.G₀.smul (d, rb, g0))
  let cts := (List.range meta_.msgVecs.length).map fun j =>
    let y2 := meta_.msgVecs.getD j []
    let s0 := if j == meta_.idx then vW else P.G₁.toFamily.smul (d, aux.sList.getD j 0, g1)
    let s1 := if j == meta_.idx then wW else P.G₁.toFamily.smul (d, aux.sList.getD j 0, uW)
    linFHCtFromPair P.G₁.toFamily d aux.w'0 aux.w'1 aux.v'0 aux.v'1 aux.slots y2 s0 s1
  ⟨d, sks, cts⟩

/-- Strict-PPT `G₁`-DDH ciphertext-switch reduction program. -/
@[expose] noncomputable def linFHCtSwitchRed (P : BiDecodablePairingGroupFamily)
    (meta_ : LinFHSwitchMeta) (ddh : P.G₁.toFamily.DDHInput) : ProbComp (DPVSView P.G₀) := do
  let aux ← linFHSampleSwitchAux P.G₀ ddh.secParam meta_.dim meta_.keyVecs.length
    meta_.msgVecs.length ddh.groupParameters
  pure (linFHCtSwitchPost P meta_ ddh aux)

private abbrev LinFHPairIn (F : PrimeOrderGroupFamily) :=
  ((((F.Desc × (ℕ × ℕ)) × (ℕ × ℕ)) × List LinFHSlot) × List ℕ) × (List Bool × List Bool)

private abbrev encLinFHPairIn (F : PrimeOrderGroupFamily) : LinFHPairIn F ↪ List Bool :=
  encProd (encProd (encProd (encProd (encProd F.encDesc (encProd encNat encNat))
    (encProd encNat encNat)) (encList encLinFHSlot)) (encList encNat)) (encProd encBits encBits)

private theorem computableInPolyTime_linFHPairZip (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p : LinFHPairIn F => p.1.1.2.zip p.1.2)
      (encLinFHPairIn F) (encList (encProd encLinFHSlot encNat)) :=
  (ComputableInPolyTime.zip encLinFHSlot encNat).comp
    (g := fun p : LinFHPairIn F => (p.1.1.2, p.1.2)) (by polytime)

private theorem computableInPolyTime_linFHPairTail (F : PrimeOrderGroupFamily)
    (f1 f2 : LinFHSlot → ℕ)
    (hf1 : ComputableInPolyTime f1 encLinFHSlot encNat)
    (hf2 : ComputableInPolyTime f2 encLinFHSlot encNat) :
    ComputableInPolyTime (fun p : LinFHPairIn F => (p.1.1.2.zip p.1.2).map fun (sl, x) =>
      F.add (p.1.1.1.1.1, F.smul (p.1.1.1.1.1, x, F.encode p.1.1.1.1.1 (F.generator p.1.1.1.1.1)),
        F.add (p.1.1.1.1.1, F.smul (p.1.1.1.1.1, f1 sl, p.2.1),
          F.smul (p.1.1.1.1.1, f2 sl, p.2.2)))) (encLinFHPairIn F) encElemVec := by
  let encT := encProd (encProd (encProd F.encDesc encBits) (encProd encBits encBits))
    (encProd encLinFHSlot encNat)
  have _ : ComputableInPolyTime (fun p : LinFHPairIn F =>
      F.encode p.1.1.1.1.1 (F.generator p.1.1.1.1.1)) (encLinFHPairIn F) encBits :=
    F.computableInPolyTime_generator.comp (by polytime)
  have hstep : ComputableInPolyTime (fun q : ((F.Desc × List Bool) × (List Bool × List Bool)) ×
      (LinFHSlot × ℕ) =>
      F.add (q.1.1.1, F.smul (q.1.1.1, q.2.2, q.1.1.2),
        F.add (q.1.1.1, F.smul (q.1.1.1, f1 q.2.1, q.1.2.1),
          F.smul (q.1.1.1, f2 q.2.1, q.1.2.2)))) encT encBits := by
    have _ := hf1.comp (by polytime : ComputableInPolyTime
      (fun q : ((F.Desc × List Bool) × (List Bool × List Bool)) × (LinFHSlot × ℕ) => q.2.1)
      encT encLinFHSlot)
    have _ := hf2.comp (by polytime : ComputableInPolyTime
      (fun q : ((F.Desc × List Bool) × (List Bool × List Bool)) × (LinFHSlot × ℕ) => q.2.1)
      encT encLinFHSlot)
    polytime
  exact ComputableInPolyTime.mapWith hstep
    (by polytime : ComputableInPolyTime
      (fun p : LinFHPairIn F =>
        ((p.1.1.1.1.1, F.encode p.1.1.1.1.1 (F.generator p.1.1.1.1.1)), (p.2.1, p.2.2)))
      (encLinFHPairIn F) (encProd (encProd F.encDesc encBits) (encProd encBits encBits)))
    (computableInPolyTime_linFHPairZip F)

private theorem computableInPolyTime_linFHZipDot (F : PrimeOrderGroupFamily)
    (f : LinFHSlot → ℕ) (hf : ComputableInPolyTime f encLinFHSlot encNat) :
    ComputableInPolyTime (fun p : LinFHPairIn F =>
      (p.1.1.2.zip p.1.2).foldl (fun acc (sl, x) => (acc + f sl * x) % F.order p.1.1.1.1.1) 0)
      (encLinFHPairIn F) encNat := by
  have hq : ComputableInPolyTime (fun p : LinFHPairIn F => F.order p.1.1.1.1.1)
      (encLinFHPairIn F) encNat := F.computableInPolyTime_order.comp (by polytime)
  have _ : ComputableInPolyTime (fun r : (ℕ × ℕ) × (LinFHSlot × ℕ) => f r.2.1)
      (encProd (encProd encNat encNat) (encProd encLinFHSlot encNat)) encNat :=
    hf.comp (by polytime)
  exact ComputableInPolyTime.foldlWith_nat_le (encA := encProd encLinFHSlot encNat)
    (encL := encList (encProd encLinFHSlot encNat)) (encP := encNat)
    (step := fun qm acc (sl, x) => (acc + f sl * x) % qm)
    hq (computableInPolyTime_linFHPairZip F) (.const 0) hq (by polytime) (fun _ => Nat.zero_le _)
    (fun p _ _ _ _ => (Nat.mod_lt _ (F.prime_order p.1.1.1.1.1).pos).le)

private theorem computableInPolyTime_linFHKeyFromPair (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun p : LinFHPairIn F =>
        linFHKeyFromPair F p.1.1.1.1.1 p.1.1.1.1.2.1 p.1.1.1.1.2.2 p.1.1.1.2.1 p.1.1.1.2.2
          p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encLinFHPairIn F) encElemVec := by
  have hd : ComputableInPolyTime (fun p : LinFHPairIn F => p.1.1.1.1.1)
      (encLinFHPairIn F) F.encDesc := by polytime
  have _ := F.computableInPolyTime_order.comp hd
  have _ := F.computableInPolyTime_generator.comp hd
  have _ := computableInPolyTime_linFHZipDot F LinFHSlot.w (by polytime)
  have _ := computableInPolyTime_linFHZipDot F LinFHSlot.v (by polytime)
  have hh2 : ComputableInPolyTime (fun p : LinFHPairIn F =>
      F.add (p.1.1.1.1.1, F.smul (p.1.1.1.1.1, negModNat (F.order p.1.1.1.1.1)
        ((p.1.1.2.zip p.1.2).foldl (fun acc (sl, x) => (acc + sl.w * x) % F.order p.1.1.1.1.1) 0),
        F.encode p.1.1.1.1.1 (F.generator p.1.1.1.1.1)),
      F.add (p.1.1.1.1.1, F.smul (p.1.1.1.1.1, p.1.1.1.1.2.1, p.2.1),
        F.smul (p.1.1.1.1.1, p.1.1.1.2.1, p.2.2)))) (encLinFHPairIn F) encBits := by polytime
  have hh3 : ComputableInPolyTime (fun p : LinFHPairIn F =>
      F.add (p.1.1.1.1.1, F.smul (p.1.1.1.1.1, negModNat (F.order p.1.1.1.1.1)
        ((p.1.1.2.zip p.1.2).foldl (fun acc (sl, x) => (acc + sl.v * x) % F.order p.1.1.1.1.1) 0),
        F.encode p.1.1.1.1.1 (F.generator p.1.1.1.1.1)),
      F.add (p.1.1.1.1.1, F.smul (p.1.1.1.1.1, p.1.1.1.1.2.2, p.2.1),
        F.smul (p.1.1.1.1.1, p.1.1.1.2.2, p.2.2)))) (encLinFHPairIn F) encBits := by polytime
  have htail := computableInPolyTime_linFHPairTail F LinFHSlot.w' LinFHSlot.v'
    (by polytime) (by polytime)
  unfold linFHKeyFromPair
  exact (by polytime : ComputableInPolyTime (fun p : LinFHPairIn F => p.2.1) _ encBits).cons'
    ((by polytime : ComputableInPolyTime (fun p : LinFHPairIn F => p.2.2) _ encBits).cons'
      (hh2.cons' (hh3.cons' htail)))

private theorem computableInPolyTime_linFHCtHead (F : PrimeOrderGroupFamily)
    (proj0 proj1 : LinFHPairIn F → ℕ) (fSlot : LinFHSlot → ℕ)
    (hp0 : ComputableInPolyTime proj0 (encLinFHPairIn F) encNat)
    (hp1 : ComputableInPolyTime proj1 (encLinFHPairIn F) encNat)
    (hf : ComputableInPolyTime fSlot encLinFHSlot encNat) :
    ComputableInPolyTime (fun p : LinFHPairIn F =>
      let q := F.order p.1.1.1.1.1
      let c0 := (proj0 p + p.1.1.2.foldl (fun acc sl => (acc + fSlot sl * sl.w) % q) 0) % q
      let c1 := (proj1 p + p.1.1.2.foldl (fun acc sl => (acc + fSlot sl * sl.v) % q) 0) % q
      let cy := (p.1.1.2.zip p.1.2).foldl (fun acc (sl, y) => (acc + fSlot sl * y) % q) 0
      F.add (p.1.1.1.1.1, F.smul (p.1.1.1.1.1, negModNat q cy,
        F.encode p.1.1.1.1.1 (F.generator p.1.1.1.1.1)),
      F.add (p.1.1.1.1.1, F.smul (p.1.1.1.1.1, negModNat q c0, p.2.1),
        F.smul (p.1.1.1.1.1, negModNat q c1, p.2.2)))) (encLinFHPairIn F) encBits := by
  have hd : ComputableInPolyTime (fun p : LinFHPairIn F => p.1.1.1.1.1)
      (encLinFHPairIn F) F.encDesc := by polytime
  have hq := F.computableInPolyTime_order.comp hd
  have _ := F.computableInPolyTime_generator.comp hd
  have hsl : ComputableInPolyTime (fun p : LinFHPairIn F => p.1.1.2)
      (encLinFHPairIn F) (encList encLinFHSlot) := by polytime
  have _ : ComputableInPolyTime (fun r : (ℕ × ℕ) × LinFHSlot => fSlot r.2)
      (encProd (encProd encNat encNat) encLinFHSlot) encNat :=
    hf.comp (by polytime)
  have _ := hq
  have _ := hp0
  have _ := hp1
  have hslotDot (g : LinFHSlot → ℕ) (hg : ComputableInPolyTime g encLinFHSlot encNat) :
      ComputableInPolyTime (fun p : LinFHPairIn F =>
        p.1.1.2.foldl (fun acc sl => (acc + fSlot sl * g sl) % F.order p.1.1.1.1.1) 0)
        (encLinFHPairIn F) encNat :=
    ComputableInPolyTime.foldlWith_nat_le (encA := encLinFHSlot)
      (encL := encList encLinFHSlot) (encP := encNat)
      (step := fun qm acc sl => (acc + fSlot sl * g sl) % qm)
      hq hsl (.const 0) hq
      (by
        have _ : ComputableInPolyTime (fun r : (ℕ × ℕ) × LinFHSlot => g r.2)
            (encProd (encProd encNat encNat) encLinFHSlot) encNat := hg.comp (by polytime)
        polytime)
      (fun _ => Nat.zero_le _)
      (fun p _ _ _ _ => (Nat.mod_lt _ (F.prime_order p.1.1.1.1.1).pos).le)
  have _ := hslotDot LinFHSlot.w (by polytime)
  have _ := hslotDot LinFHSlot.v (by polytime)
  have _ := computableInPolyTime_linFHZipDot F fSlot hf
  polytime

private theorem computableInPolyTime_linFHCtFromPair (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun p : LinFHPairIn F =>
        linFHCtFromPair F p.1.1.1.1.1 p.1.1.1.1.2.1 p.1.1.1.1.2.2 p.1.1.1.2.1 p.1.1.1.2.2
          p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encLinFHPairIn F) encElemVec := by
  have hh0 := computableInPolyTime_linFHCtHead F (fun p => p.1.1.1.1.2.1) (fun p => p.1.1.1.1.2.2)
    LinFHSlot.w' (by polytime) (by polytime) (by polytime)
  have hh1 := computableInPolyTime_linFHCtHead F (fun p => p.1.1.1.2.1) (fun p => p.1.1.1.2.2)
    LinFHSlot.v' (by polytime) (by polytime) (by polytime)
  have htail := computableInPolyTime_linFHPairTail F LinFHSlot.w LinFHSlot.v
    (by polytime) (by polytime)
  unfold linFHCtFromPair
  exact hh0.cons' (hh1.cons'
    ((by polytime : ComputableInPolyTime (fun p : LinFHPairIn F => p.2.1) _ encBits).cons'
      ((by polytime : ComputableInPolyTime (fun p : LinFHPairIn F => p.2.2) _ encBits).cons'
        htail)))

private theorem isPPTOn_linFHSampleSwitchAux (F : PrimeOrderGroupFamily) :
    IsPPTOn (encProd (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) F.encDesc)
      encLinFHSwitchAux
      (fun p => linFHSampleSwitchAux F p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) := by
  have _ := isPPTOn_linFHSampleSlot F
  realize_ppt [linFHSampleSwitchAux]

private theorem isPPTOn_linFHSwitchRed_of_post {F : PrimeOrderGroupFamily} {D : Type}
    {encD : D ↪ List Bool} (secP : D → ℕ) (grp : D → F.Desc)
    (post : LinFHSwitchMeta → D → LinFHSwitchAux → DPVSView F)
    (hsec : ComputableInPolyTime secP encD encUnary)
    (hgrp : ComputableInPolyTime grp encD F.encDesc)
    (hdesc : ∀ m d a, (post m d a).desc = grp d)
    (hsks : ComputableInPolyTime
      (fun q : (LinFHSwitchMeta × D) × LinFHSwitchAux => (post q.1.1 q.1.2 q.2).leftWords)
      (encProd (encProd encLinFHSwitchMeta encD) encLinFHSwitchAux) encElemMat)
    (hcts : ComputableInPolyTime
      (fun q : (LinFHSwitchMeta × D) × LinFHSwitchAux => (post q.1.1 q.1.2 q.2).rightWords)
      (encProd (encProd encLinFHSwitchMeta encD) encLinFHSwitchAux) encElemMat) :
    IsPPTOn (encProd encLinFHSwitchMeta encD) (encDPVSView F)
      (fun p => do
        let aux ← linFHSampleSwitchAux F (secP p.2) p.1.dim p.1.keyVecs.length
          p.1.msgVecs.length (grp p.2)
        pure (post p.1 p.2 aux)) := by
  let encIn := encProd encLinFHSwitchMeta encD
  let encAll := encProd encIn encLinFHSwitchAux
  have haux : IsPPTOn encIn encLinFHSwitchAux
      (fun p => linFHSampleSwitchAux F (secP p.2) p.1.dim p.1.keyVecs.length
        p.1.msgVecs.length (grp p.2)) :=
    (isPPTOn_linFHSampleSwitchAux F).preprocess
      ((((((hsec.comp (g := fun p : LinFHSwitchMeta × D => p.2) (by polytime)).prod
        (by polytime : ComputableInPolyTime (fun p : LinFHSwitchMeta × D => p.1.dim)
          encIn encUnary)).prod
        (by polytime : ComputableInPolyTime (fun p : LinFHSwitchMeta × D => p.1.keyVecs.length)
          encIn encUnary)).prod
        (by polytime : ComputableInPolyTime (fun p : LinFHSwitchMeta × D => p.1.msgVecs.length)
          encIn encUnary)).prod
        (hgrp.comp (g := fun p : LinFHSwitchMeta × D => p.2) (by polytime))))
  have hpost : ComputableInPolyTime (fun q : (LinFHSwitchMeta × D) × LinFHSwitchAux =>
      post q.1.1 q.1.2 q.2) encAll (encDPVSView F) :=
    encDPVSView_mk_polyTime F
      ((hgrp.comp (by polytime : ComputableInPolyTime
        (fun q : (LinFHSwitchMeta × D) × LinFHSwitchAux => q.1.2) encAll encD)).of_enc_eq
        fun q => congrArg F.encDesc (hdesc q.1.1 q.1.2 q.2))
      hsks hcts
  exact (haux.map_with (f := fun p aux => post p.1 p.2 aux) hpost).congr fun p => by simp

/-- `linFHKeySwitchRed` is uniform strict PPT. -/
theorem isPPTOn_linFHKeySwitchRed (P : BiDecodablePairingGroupFamily) :
    IsPPTOn (encProd encLinFHSwitchMeta P.G₀.encDDHInput) (encDPVSView P.G₀)
      (fun p => linFHKeySwitchRed P p.1 p.2) :=
  isPPTOn_linFHSwitchRed_of_post (F := P.G₀) (encD := P.G₀.encDDHInput)
    (fun d => d.secParam) (fun d => d.groupParameters) (linFHKeySwitchPost P)
    (by polytime) (by polytime) (fun _ _ _ => rfl)
    (ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encElemVec) (by polytime)
      ((computableInPolyTime_linFHKeyFromPair P.G₀).comp
        (g := fun r : ((LinFHSwitchMeta × P.G₀.DDHInput) × LinFHSwitchAux) × ℕ =>
          let d := r.1.1.2.groupParameters
          let g0 := P.G₀.encode d (P.G₀.generator d)
          (((((d, (r.1.2.w'0, r.1.2.w'1)), (r.1.2.v'0, r.1.2.v'1)), r.1.2.slots),
            r.1.1.1.keyVecs.getD r.2 []),
            (if r.2 == r.1.1.1.idx then P.G₀.encode d r.1.1.2.rightPublic
              else P.G₀.smul (d, r.1.2.rList.getD r.2 0, g0),
             if r.2 == r.1.1.1.idx then P.G₀.encode d r.1.1.2.candidateShared
              else P.G₀.smul (d, r.1.2.rList.getD r.2 0, P.G₀.encode d r.1.1.2.leftPublic))))
        (by polytime)))
    (ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encElemVec) (by polytime)
      ((computableInPolyTime_linFHCtFromPair P.G₁.toFamily).comp
        (g := fun r : ((LinFHSwitchMeta × P.G₀.DDHInput) × LinFHSwitchAux) × ℕ =>
          let d := r.1.1.2.groupParameters
          let g1 := P.G₁.toFamily.encode d (P.G₁.toFamily.generator d)
          let sj := r.1.2.sList.getD r.2 0
          (((((d, (r.1.2.w'0, r.1.2.w'1)), (r.1.2.v'0, r.1.2.v'1)), r.1.2.slots),
            r.1.1.1.msgVecs.getD r.2 []),
            (P.G₁.toFamily.smul (d, sj, g1),
              P.G₁.toFamily.smul (d, sj * r.1.2.sec % P.G₀.order d, g1))))
        (by polytime)))

/-- `linFHCtSwitchRed` is uniform strict PPT. -/
theorem isPPTOn_linFHCtSwitchRed (P : BiDecodablePairingGroupFamily) :
    IsPPTOn (encProd encLinFHSwitchMeta P.G₁.toFamily.encDDHInput) (encDPVSView P.G₀)
      (fun p => linFHCtSwitchRed P p.1 p.2) :=
  isPPTOn_linFHSwitchRed_of_post (F := P.G₀) (encD := P.G₁.toFamily.encDDHInput)
    (fun d => d.secParam) (fun d => d.groupParameters) (linFHCtSwitchPost P)
    (by polytime) (by polytime) (fun _ _ _ => rfl)
    (ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encElemVec) (by polytime)
      ((computableInPolyTime_linFHKeyFromPair P.G₀).comp
        (g := fun r : ((LinFHSwitchMeta × P.G₁.toFamily.DDHInput) × LinFHSwitchAux) × ℕ =>
          let d := r.1.1.2.groupParameters
          let g0 := P.G₀.encode d (P.G₀.generator d)
          let ri := r.1.2.rList.getD r.2 0
          (((((d, (r.1.2.w'0, r.1.2.w'1)), (r.1.2.v'0, r.1.2.v'1)), r.1.2.slots),
            r.1.1.1.keyVecs.getD r.2 []),
            (P.G₀.smul (d, ri, g0), P.G₀.smul (d, ri * r.1.2.sec % P.G₀.order d, g0))))
        (by polytime)))
    (ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encElemVec) (by polytime)
      ((computableInPolyTime_linFHCtFromPair P.G₁.toFamily).comp
        (g := fun r : ((LinFHSwitchMeta × P.G₁.toFamily.DDHInput) × LinFHSwitchAux) × ℕ =>
          let d := r.1.1.2.groupParameters
          let g1 := P.G₁.toFamily.encode d (P.G₁.toFamily.generator d)
          (((((d, (r.1.2.w'0, r.1.2.w'1)), (r.1.2.v'0, r.1.2.v'1)), r.1.2.slots),
            r.1.1.1.msgVecs.getD r.2 []),
            (if r.2 == r.1.1.1.idx then P.G₁.toFamily.encode d r.1.1.2.rightPublic
              else P.G₁.toFamily.smul (d, r.1.2.sList.getD r.2 0, g1),
             if r.2 == r.1.1.1.idx then P.G₁.toFamily.encode d r.1.1.2.candidateShared
              else P.G₁.toFamily.smul (d, r.1.2.sList.getD r.2 0,
                P.G₁.toFamily.encode d r.1.1.2.leftPublic))))
        (by polytime)))

/-! ### 3. Support-width bounds and algebraic pair identities -/

/-- Support word-length bound for `linFHIdealView`. -/
theorem linFHIdealView_support_le (P : BiDecodablePairingGroupFamily)
    {descLen N qK qC : ℕ → ℕ} {κ : ℕ} {d : P.G₀.Desc}
    (hdesc : (P.G₀.encDesc d).length ≤ descLen κ)
    {L : ℕ} (hN : L + 4 ≤ N κ)
    {X2 Y2 : List (Fin L → ZMod (P.G₀.order d))}
    (hX : X2.length ≤ qK κ) (hY : Y2.length ≤ qC κ) :
    ∀ bs ∈ (linFHIdealView P d X2 Y2).support,
      bs.length ≤ dpvsWordWidth P.G₀ P.G₁ descLen N qK qC κ := by
  intro bs hbs
  supp_cases hbs [linFHIdealView] with ⟨m, r, s, rfl⟩
  refine length_encDPVSView_le P.G₀ P.G₁ _ hdesc (by simpa) (by simpa) ?_ ?_
  · intro row hrow
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
    refine ⟨by
        simp only [linFHKeyWordOfExps, List.length_append, List.length_cons, List.length_nil,
          List.length_ofFn]
        omega, fun w hw => ?_⟩
    simp only [linFHKeyWordOfExps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_ofFn] at hw
    rcases hw with (rfl | rfl | rfl | rfl) | ⟨t, rfl⟩ <;> exact ⟨_, rfl⟩
  · intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    refine ⟨by
        simp only [linFHCtWordOfExps, List.length_append, List.length_cons, List.length_nil,
          List.length_ofFn]
        omega, fun w hw => ?_⟩
    simp only [linFHCtWordOfExps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_ofFn] at hw
    rcases hw with (rfl | rfl | rfl | rfl) | ⟨t, rfl⟩ <;> exact ⟨_, rfl⟩

/-- Support word-length bound for executable `linFHViewComp`. -/
theorem linFHViewComp_support_le (P : BiDecodablePairingGroupFamily)
    {descLen N qK qC : ℕ → ℕ} {κ ℓ : ℕ} {d : P.G₀.Desc}
    (hdesc : (P.G₀.encDesc d).length ≤ descLen κ) (hN : 2 * ℓ + 4 ≤ N κ)
    {X Y : List (List ℕ)} (hX : X.length ≤ qK κ) (hY : Y.length ≤ qC κ) :
    ∀ bs ∈ ((ProbComp.eval (linFHViewComp P κ ℓ d X Y)).map (encDPVSView P.G₀)).support,
      bs.length ≤ dpvsWordWidth P.G₀ P.G₁ descLen N qK qC κ := by
  intro bs hbs
  rcases (PMF.mem_support_map_iff ..).mp hbs with ⟨v, hv, rfl⟩
  supp_cases hv [linFHViewComp] with ⟨msk, hmsk, sks, hsks, cts, hcts, rfl⟩
  obtain ⟨rfl, rfl, hb⟩ := mem_support_linFHSetupGivenDesc hmsk
  have hskF := (ProbComp.mem_support_mapM_iff _ _ _).mp hsks
  have hctF := (ProbComp.mem_support_mapM_iff _ _ _).mp hcts
  refine length_encDPVSView_le P.G₀ P.G₁ _ hdesc
    (hskF.length_eq.symm.trans_le hX) (hctF.length_eq.symm.trans_le hY) ?_ ?_
  · intro row hrow
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
    dsimp only
    have hmem := hskF.get (hskF.length_eq ▸ hi) hi
    simp only [List.get_eq_getElem] at hmem
    supp_cases hmem [linFHKeyGen] with ⟨r, _, hEq⟩
    rw [hEq]
    refine ⟨by
        rw [List.length_map, length_linFHKeyExps (by simp [hb.2.2.2.2.2.2.1]), hb.2.2.2.2.2.2.1]
        exact hN, fun w hw => ?_⟩
    rcases List.mem_map.mp hw with ⟨e, _, rfl⟩
    rw [P.G₀.smul_encode]
    exact ⟨_, rfl⟩
  · intro row hrow
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
    dsimp only
    have hmem := hctF.get (hctF.length_eq ▸ hj) hj
    simp only [List.get_eq_getElem] at hmem
    supp_cases hmem [linFHEnc] with ⟨s, _, hEq⟩
    rw [hEq, linFHEncDetWord_eq P msk.desc hb _ s]
    refine ⟨by
        rw [List.length_map, length_linFHCtExps (by simp [hb.2.2.2.2.2.2.1]), hb.2.2.2.2.2.2.1]
        exact hN, fun w hw => ?_⟩
    rcases List.mem_map.mp hw with ⟨e, _, rfl⟩
    rw [P.G₁.smul_encode]
    exact ⟨_, rfl⟩

private theorem linFHKeyFromPair_support (F : PrimeOrderGroupFamily) (d : F.Desc) {L : ℕ}
    (w0 w1 v0 v1 : ℕ) {slots : List LinFHSlot} (x2 : List ℕ) (r0 r1 : List Bool)
    (hs : slots.length ≤ L)
    (hr0 : r0 ∈ Set.range (F.encode d)) (hr1 : r1 ∈ Set.range (F.encode d)) :
    (linFHKeyFromPair F d w0 w1 v0 v1 slots x2 r0 r1).length ≤ L + 4 ∧
      ∀ w ∈ linFHKeyFromPair F d w0 w1 v0 v1 slots x2 r0 r1, w ∈ Set.range (F.encode d) := by
  obtain ⟨g0', rfl⟩ := hr0
  obtain ⟨g1', rfl⟩ := hr1
  refine ⟨by
      simp only [linFHKeyFromPair, List.length_append, List.length_cons, List.length_nil,
        List.length_map, List.length_zip]
      omega, fun w hw => ?_⟩
  simp only [linFHKeyFromPair, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hw
  rcases hw with (rfl | rfl | rfl | rfl) | ⟨⟨sl, x⟩, _, rfl⟩ <;>
    simp [F.smul_encode, F.add_encode]

private theorem linFHCtFromPair_support (F : PrimeOrderGroupFamily) (d : F.Desc) {L : ℕ}
    (w0 w1 v0 v1 : ℕ) {slots : List LinFHSlot} (y2 : List ℕ) (s0 s1 : List Bool)
    (hs : slots.length ≤ L)
    (hs0 : s0 ∈ Set.range (F.encode d)) (hs1 : s1 ∈ Set.range (F.encode d)) :
    (linFHCtFromPair F d w0 w1 v0 v1 slots y2 s0 s1).length ≤ L + 4 ∧
      ∀ w ∈ linFHCtFromPair F d w0 w1 v0 v1 slots y2 s0 s1, w ∈ Set.range (F.encode d) := by
  obtain ⟨g0', rfl⟩ := hs0
  obtain ⟨g1', rfl⟩ := hs1
  refine ⟨by
      simp only [linFHCtFromPair, List.length_append, List.length_cons, List.length_nil,
        List.length_map, List.length_zip]
      omega, fun w hw => ?_⟩
  simp only [linFHCtFromPair, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hw
  rcases hw with (rfl | rfl | rfl | rfl) | ⟨⟨sl, y⟩, _, rfl⟩ <;>
    simp [F.smul_encode, F.add_encode]

private theorem linFHSwitchRed_support_of_rows (P : BiDecodablePairingGroupFamily)
    {descLen N qK qC : ℕ → ℕ} {κ secP : ℕ} {d : P.G₀.Desc} {meta_ : LinFHSwitchMeta}
    (post : LinFHSwitchAux → DPVSView P.G₀)
    (hdesc : (P.G₀.encDesc d).length ≤ descLen κ) (hN : meta_.dim + 4 ≤ N κ)
    (hXlen : meta_.keyVecs.length ≤ qK κ) (hYlen : meta_.msgVecs.length ≤ qC κ)
    (hpost : ∀ aux : LinFHSwitchAux, aux.slots.length = meta_.dim →
      (post aux).desc = d ∧
      (post aux).leftWords.length = meta_.keyVecs.length ∧
      (post aux).rightWords.length = meta_.msgVecs.length ∧
      (∀ row ∈ (post aux).leftWords,
        ∃ i < meta_.keyVecs.length, ∃ r0 r1,
          r0 ∈ Set.range (P.G₀.encode d) ∧ r1 ∈ Set.range (P.G₀.encode d) ∧
          row = linFHKeyFromPair P.G₀ d aux.w'0 aux.w'1 aux.v'0 aux.v'1 aux.slots
            (meta_.keyVecs.getD i []) r0 r1) ∧
      (∀ row ∈ (post aux).rightWords,
        ∃ j < meta_.msgVecs.length, ∃ s0 s1,
          s0 ∈ Set.range (P.G₁.encode d) ∧ s1 ∈ Set.range (P.G₁.encode d) ∧
          row = linFHCtFromPair P.G₁.toFamily d aux.w'0 aux.w'1 aux.v'0 aux.v'1 aux.slots
            (meta_.msgVecs.getD j []) s0 s1)) :
    ∀ v ∈ (ProbComp.eval do
        let aux ← linFHSampleSwitchAux P.G₀ secP meta_.dim meta_.keyVecs.length
          meta_.msgVecs.length d
        pure (post aux)).support,
      (encDPVSView P.G₀ v).length ≤ dpvsWordWidth P.G₀ P.G₁ descLen N qK qC κ := by
  intro v hv
  supp_cases hv with ⟨aux, haux, rfl⟩
  supp_cases haux [linFHSampleSwitchAux] with
    ⟨_, _, _, _, _, _, _, _, _, _, slots, hslots, _, _, _, _, rfl⟩
  obtain ⟨hslLen, _⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hslots
  obtain ⟨hd, hL, hR, hLeft, hRight⟩ := hpost ⟨_, _, _, _, _, slots, _, _⟩ hslLen
  refine length_encDPVSView_le P.G₀ P.G₁ _ (hd.symm ▸ hdesc) (hL.trans_le hXlen)
    (hR.trans_le hYlen) ?_ ?_
  · intro row hrow
    obtain ⟨i, _, r0, r1, hr0, hr1, rfl⟩ := hLeft row hrow
    rw [hd]
    exact (linFHKeyFromPair_support P.G₀ d _ _ _ _ _ r0 r1 hslLen.le hr0 hr1).imp
      (fun h => h.trans hN) id
  · intro row hrow
    obtain ⟨j, _, s0, s1, hs0, hs1, rfl⟩ := hRight row hrow
    rw [hd]
    exact (linFHCtFromPair_support P.G₁.toFamily d _ _ _ _ _ s0 s1 hslLen.le hs0 hs1).imp
      (fun h => h.trans hN) id

/-- Support word-length bound for `linFHKeySwitchRed`. -/
theorem linFHKeySwitchRed_support_le (P : BiDecodablePairingGroupFamily)
    {descLen N qK qC : ℕ → ℕ} {κ : ℕ} {meta_ : LinFHSwitchMeta} {ddh : P.G₀.DDHInput}
    (hdesc : (P.G₀.encDesc ddh.groupParameters).length ≤ descLen κ)
    (hN : meta_.dim + 4 ≤ N κ)
    (hXlen : meta_.keyVecs.length ≤ qK κ) (hYlen : meta_.msgVecs.length ≤ qC κ) :
    ∀ v ∈ (ProbComp.eval (linFHKeySwitchRed P meta_ ddh)).support,
      (encDPVSView P.G₀ v).length ≤ dpvsWordWidth P.G₀ P.G₁ descLen N qK qC κ := by
  refine linFHSwitchRed_support_of_rows P (linFHKeySwitchPost P meta_ ddh) hdesc hN hXlen hYlen
    fun aux _ => ⟨rfl, by simp [linFHKeySwitchPost], by simp [linFHKeySwitchPost],
      fun row hrow => ?_, fun row hrow => ?_⟩
  · rcases List.mem_map.mp hrow with ⟨i, hi, rfl⟩
    exact ⟨i, List.mem_range.mp hi, _, _, by split_ifs <;> simp [P.G₀.smul_encode],
      by split_ifs <;> simp [P.G₀.smul_encode], rfl⟩
  · rcases List.mem_map.mp hrow with ⟨j, hj, rfl⟩
    exact ⟨j, List.mem_range.mp hj, _, _, by simp [P.G₁.smul_encode],
      by simp [P.G₁.smul_encode], rfl⟩

/-- Support word-length bound for `linFHCtSwitchRed`. -/
theorem linFHCtSwitchRed_support_le (P : BiDecodablePairingGroupFamily)
    {descLen N qK qC : ℕ → ℕ} {κ : ℕ} {meta_ : LinFHSwitchMeta} {ddh : P.G₁.toFamily.DDHInput}
    (hdesc : (P.G₀.encDesc ddh.groupParameters).length ≤ descLen κ)
    (hN : meta_.dim + 4 ≤ N κ)
    (hXlen : meta_.keyVecs.length ≤ qK κ) (hYlen : meta_.msgVecs.length ≤ qC κ) :
    ∀ v ∈ (ProbComp.eval (linFHCtSwitchRed P meta_ ddh)).support,
      (encDPVSView P.G₀ v).length ≤ dpvsWordWidth P.G₀ P.G₁ descLen N qK qC κ := by
  refine linFHSwitchRed_support_of_rows P (linFHCtSwitchPost P meta_ ddh) hdesc hN hXlen hYlen
    fun aux _ => ⟨rfl, by simp [linFHCtSwitchPost], by simp [linFHCtSwitchPost],
      fun row hrow => ?_, fun row hrow => ?_⟩
  · rcases List.mem_map.mp hrow with ⟨i, hi, rfl⟩
    exact ⟨i, List.mem_range.mp hi, _, _, by simp [P.G₀.smul_encode],
      by simp [P.G₀.smul_encode], rfl⟩
  · rcases List.mem_map.mp hrow with ⟨j, hj, rfl⟩
    exact ⟨j, List.mem_range.mp hj, _, _, by split_ifs <;> simp [P.G₁.smul_encode],
      by split_ifs <;> simp [P.G₁.smul_encode], rfl⟩

/-- Bit-length upper bound for `encLinFHSwitchMeta`. -/
theorem length_encLinFHSwitchMeta_le {q L k qK qC : ℕ} {X2 Y2 : List (List ℕ)}
    (hk : k ≤ qK + qC) (hXlen : X2.length ≤ qK) (hYlen : Y2.length ≤ qC)
    (hX : ∀ x ∈ X2, x.length ≤ L ∧ ∀ a ∈ x, a ≤ q)
    (hY : ∀ y ∈ Y2, y.length ≤ L ∧ ∀ a ∈ y, a ≤ q) :
    (encLinFHSwitchMeta ⟨L, k, X2, Y2⟩).length ≤
      2 * L + 2 * (qK + qC) + 2 * (qK * (2 * (L * (2 * (encNat q).length + 1)) + 1)) +
        qC * (2 * (L * (2 * (encNat q).length + 1)) + 1) + 3 := by
  have hmat (Z : List (List ℕ)) (hZ : ∀ z ∈ Z, z.length ≤ L ∧ ∀ a ∈ z, a ≤ q) :
      (encMatNat Z).length ≤ Z.length * (2 * (L * (2 * (encNat q).length + 1)) + 1) :=
    length_encList_le (encList encNat) Z fun z hz => by
      obtain ⟨hzl, hzm⟩ := hZ z hz
      exact (length_encList_le encNat z fun a ha => length_encNat_mono (hzm a ha)).trans
        (Nat.mul_le_mul_right _ hzl)
  have hXbd := (hmat X2 hX).trans (Nat.mul_le_mul_right _ hXlen)
  have hYbd := (hmat Y2 hY).trans (Nat.mul_le_mul_right _ hYlen)
  rw [encLinFHSwitchMeta_apply]
  have hlen : (encLinFHSwitchMetaFields (L, k, X2, Y2)).length =
      2 * L + 2 * k + 2 * (encMatNat X2).length + (encMatNat Y2).length + 3 := by
    enc_len [encLinFHSwitchMetaFields]
  rw [hlen]
  omega

private theorem linFHSlots_zip_eq_ofFn {q L : ℕ} (m : LinFHIdealMsk q L) {v : List ℕ}
    (hv : L ≤ v.length) :
    m.toData.slots.zip v = List.ofFn fun t : Fin L =>
      (⟨(m.w t).val, (m.v t).val, (m.w' t).val, (m.v' t).val⟩, v[t.val]'(by omega)) :=
  List.ext_getElem (by
      simp only [List.length_zip, LinFHIdealMsk.toData, List.length_ofFn]
      omega) fun i hi _ => by
    simp [LinFHIdealMsk.toData]

private theorem linFHSlots_zip_foldl_eq_sum {q L : ℕ} (m : LinFHIdealMsk q L)
    {v : List ℕ} (hv : L ≤ v.length) (f : LinFHSlot → ℕ) (g : Fin L → ZMod q)
    (hfg : ∀ t : Fin L, (f ⟨(m.w t).val, (m.v t).val, (m.w' t).val, (m.v' t).val⟩ : ZMod q) = g t) :
    (((m.toData.slots.zip v).foldl (fun acc (sl, x) => (acc + f sl * x) % q) 0 : ℕ) : ZMod q) =
      ∑ t : Fin L, g t * toZModVec q L v t := by
  have hfold := Nat.foldl_add_mod (fun p : LinFHSlot × ℕ => f p.1 * p.2) q (m.toData.slots.zip v) 0
  rw [Nat.zero_mod, Nat.zero_add] at hfold
  rw [hfold, ZMod.natCast_mod, linFHSlots_zip_eq_ofFn m hv, List.map_ofFn, List.sum_ofFn,
    Nat.cast_sum]
  exact Finset.sum_congr rfl fun t _ => by
    simp [hfg t, toZModVec_apply, List.getD_eq_getElem?_getD, show t.val < v.length by omega]

/-- Exact algebraic agreement of `linFHKeyFromPair` with `linFHKeyWordOfExps`. -/
theorem linFHKeyFromPair_eq_wordOfExps (F : PrimeOrderGroupFamily) (d : F.Desc) {L : ℕ}
    (m : LinFHIdealMsk (F.order d) L) {x2 : List ℕ} (hx : L ≤ x2.length)
    (r rb : ZMod (F.order d)) :
    linFHKeyFromPair F d m.w'0.val m.w'1.val m.v'0.val m.v'1.val m.toData.slots x2
        (F.encode d (r • F.generator d)) (F.encode d (rb • F.generator d)) =
      linFHKeyWordOfExps F d m (toZModVec (F.order d) L x2) r rb := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  unfold linFHKeyFromPair linFHKeyWordOfExps
  simp only [List.cons_append, List.nil_append, F.smul_encode, F.add_encode, smul_smul, ← add_smul,
    negModNat_natCast,
    linFHSlots_zip_foldl_eq_sum m hx LinFHSlot.w m.w (fun _ => ZMod.natCast_zmod_val _),
    linFHSlots_zip_foldl_eq_sum m hx LinFHSlot.v m.v (fun _ => ZMod.natCast_zmod_val _),
    ZMod.natCast_zmod_val, List.cons.injEq, true_and]
  refine ⟨congrArg (F.encode d) (congrArg (· • F.generator d) (by ring)),
    congrArg (F.encode d) (congrArg (· • F.generator d) (by ring)), ?_⟩
  rw [linFHSlots_zip_eq_ofFn m hx, List.map_ofFn]
  exact List.ofFn_inj.mpr (funext fun t => by
    simp only [Function.comp_apply, ZMod.natCast_zmod_val, toZModVec_apply,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t.val < x2.length by omega),
      Option.getD_some]
    congr 2
    ring)

private theorem linFHCtFromPair_lin_comb {q L : ℕ} (c0 c1 s sa : ZMod q)
    (u y w v : Fin L → ZMod q) :
    -(∑ t : Fin L, u t * y t) +
      (-(c0 + ∑ t : Fin L, u t * w t) * s + -(c1 + ∑ t : Fin L, u t * v t) * sa) =
    -(c0 * s + c1 * sa + ∑ t : Fin L, u t * (y t + s * w t + sa * v t)) := by
  have hsplit : ∑ t : Fin L, u t * (y t + s * w t + sa * v t) =
      (∑ t : Fin L, u t * y t) + s * (∑ t : Fin L, u t * w t) +
      sa * (∑ t : Fin L, u t * v t) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [hsplit]
  ring

/-- Exact algebraic agreement of `linFHCtFromPair` with `linFHCtWordOfExps`. -/
theorem linFHCtFromPair_eq_wordOfExps (F : PrimeOrderGroupFamily) (d : F.Desc) {L : ℕ}
    (m : LinFHIdealMsk (F.order d) L) {y2 : List ℕ} (hy : L ≤ y2.length)
    (s sa : ZMod (F.order d)) :
    linFHCtFromPair F d m.w'0.val m.w'1.val m.v'0.val m.v'1.val m.toData.slots y2
        (F.encode d (s • F.generator d)) (F.encode d (sa • F.generator d)) =
      linFHCtWordOfExps F d m (toZModVec (F.order d) L y2) s sa := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hss (f g : LinFHSlot → ℕ) (uf ug : Fin L → ZMod (F.order d))
      (hf : ∀ t, (f ⟨(m.w t).val, (m.v t).val, (m.w' t).val, (m.v' t).val⟩ :
        ZMod (F.order d)) = uf t)
      (hg : ∀ t, (g ⟨(m.w t).val, (m.v t).val, (m.w' t).val, (m.v' t).val⟩ :
        ZMod (F.order d)) = ug t) :
      ((m.toData.slots.foldl (fun acc sl => (acc + f sl * g sl) % F.order d) 0 : ℕ) :
          ZMod (F.order d)) =
        ∑ t : Fin L, uf t * ug t := by
    have hfold := Nat.foldl_add_mod (fun sl : LinFHSlot => f sl * g sl) (F.order d)
      m.toData.slots 0
    rw [Nat.zero_mod, Nat.zero_add] at hfold
    rw [hfold, ZMod.natCast_mod]
    simp only [LinFHIdealMsk.toData, List.map_ofFn, List.sum_ofFn, Nat.cast_sum]
    exact Finset.sum_congr rfl fun t _ => by simp [hf t, hg t]
  unfold linFHCtFromPair linFHCtWordOfExps
  simp only [List.cons_append, List.nil_append, F.smul_encode, F.add_encode, smul_smul, ← add_smul,
    negModNat_natCast, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val,
    hss LinFHSlot.w' LinFHSlot.w m.w' m.w (fun _ => ZMod.natCast_zmod_val _)
      (fun _ => ZMod.natCast_zmod_val _),
    hss LinFHSlot.w' LinFHSlot.v m.w' m.v (fun _ => ZMod.natCast_zmod_val _)
      (fun _ => ZMod.natCast_zmod_val _),
    hss LinFHSlot.v' LinFHSlot.w m.v' m.w (fun _ => ZMod.natCast_zmod_val _)
      (fun _ => ZMod.natCast_zmod_val _),
    hss LinFHSlot.v' LinFHSlot.v m.v' m.v (fun _ => ZMod.natCast_zmod_val _)
      (fun _ => ZMod.natCast_zmod_val _),
    linFHSlots_zip_foldl_eq_sum m hy LinFHSlot.w' m.w' (fun _ => ZMod.natCast_zmod_val _),
    linFHSlots_zip_foldl_eq_sum m hy LinFHSlot.v' m.v' (fun _ => ZMod.natCast_zmod_val _),
    List.cons.injEq, true_and, linFHCtFromPair_lin_comb]
  rw [linFHSlots_zip_eq_ofFn m hy, List.map_ofFn]
  exact List.ofFn_inj.mpr (funext fun t => by
    simp only [Function.comp_apply, ZMod.natCast_zmod_val, toZModVec_apply,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t.val < y2.length by omega),
      Option.getD_some]
    congr 2
    ring)

end Cslib.Crypto.AdvancedEnc.IPFE
