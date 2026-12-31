/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.PublicKeyCPA
public import CslibFrontier.Crypto.Computational.LinearEncryption.DLIN
public import CslibFrontier.Crypto.Computational.LinearEncryption.Scheme
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Chosen-Plaintext Security of Boneh–Boyen–Shacham Linear Encryption

This module proves word-level IND-CPA, bitwise word-IND-CPA (`Encryption.WordINDCPA`), and
chosen-plaintext oracle security (`Encryption.WordINDCPAOracle`) for Boneh–Boyen–Shacham Linear
Encryption ([BonehBoyenShacham2004], Section 3.2.1, p. 4 of the authors' copy; `linearKeyGenProb`,
`linearEncryptGroupProb`, `linearBitEncryptProb`, `linearWordEncryptProb`) under Decision Linear
(`DLIN`) (and thus under `DDH` via `DDH.dlin`).

## Main definitions

* `Cslib.Crypto.LinearEncryption.cpaToDLINDistinguisher`: 1-call uniform strict-PPT DLIN
  distinguisher simulating an IND-CPA adversary against Linear Encryption.

## Main results

* `Cslib.Crypto.LinearEncryption.advantage_bind_sampleLinearCoinDraws_le`: `2 / 2 ^ n` statistical
  distance replacing the `sampleLinearCoins` draws by exact uniform draws on
  `(ZMod (F.order d))ˣ × Fin (F.order d - 2)` when `2 < F.order d`.
* `Cslib.Crypto.LinearEncryption.isPPT_cpaToDLINDistinguisher`: uniform strict-PPT certificate for
  `cpaToDLINDistinguisher`.
* `Cslib.Crypto.LinearEncryption.advantage_cpa_dlin_le`: explicit quantitative CPA-to-DLIN
  reduction bound (`10 / 2 ^ n + 13 / F.order (d n)` additive slack).
* `Cslib.Crypto.LinearEncryption.DLIN.indcpaOn_linearEncryptGroupProb`,
  `Cslib.Crypto.LinearEncryption.DLIN.indcpa_linearBitEncryptProb`,
  `Cslib.Crypto.LinearEncryption.DLIN.wordINDCPA_linearWordEncryptProb`,
  `Cslib.Crypto.LinearEncryption.DLIN.wordINDCPAOracle_linearWordEncryptProb`: security under
  `DLIN`.
-/

public section

namespace Cslib.Crypto.LinearEncryption

open Probability Turing.MultiTapeTM PrimeOrderGroupFamily Encryption
open scoped ENNReal NNReal Cslib.Probability.PMF

section SamplingBounds

private theorem uniform_toOuterMeasure_union3_zero_le {α : Type} [Fintype α] [Nonempty α]
    {q : ℕ} [Fact q.Prime] (f₁ f₂ f₃ : α → ZMod q)
    (h₁ : (PMF.uniformOfFintype α).map f₁ = PMF.uniformOfFintype (ZMod q))
    (h₂ : (PMF.uniformOfFintype α).map f₂ = PMF.uniformOfFintype (ZMod q))
    (h₃ : (PMF.uniformOfFintype α).map f₃ = PMF.uniformOfFintype (ZMod q)) :
    (PMF.uniformOfFintype α).toOuterMeasure {p | f₁ p = 0 ∨ f₂ p = 0 ∨ f₃ p = 0} ≤
      ((3 / (q : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  have hπ (f : α → ZMod q) (hf : (PMF.uniformOfFintype α).map f = PMF.uniformOfFintype (ZMod q)) :
      (PMF.uniformOfFintype α).toOuterMeasure {p | f p = 0} = (q : ℝ≥0∞)⁻¹ := by
    rw [show {p | f p = 0} = f ⁻¹' {0} from rfl, ← PMF.toOuterMeasure_map_apply, hf,
      PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ZMod.card]
  refine ((MeasureTheory.measure_union_le _ _).trans (add_le_add (hπ f₁ h₁).le
    ((MeasureTheory.measure_union_le _ _).trans (add_le_add (hπ f₂ h₂).le (hπ f₃ h₃).le)))).trans_eq
    ?_
  rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero),
    ENNReal.coe_ofNat, ENNReal.coe_natCast, div_eq_mul_inv]
  ring

private def linearCoinPair (q : ℕ) (u : (ZMod q)ˣ) (r : Fin (q - 2)) : ZMod q × ZMod q :=
  ((u : ZMod q), (((if r.val + 1 < q - (u : ZMod q).val then r.val + 1 else r.val + 2) : ℕ) :
    ZMod q))

/-- Replacing the two coin draws `(F.sampleNonzeroExp n d, ProbComp.sampleModNat (n + |encNat q|)
(q - 2))` of `sampleLinearCoins` (for `2 < F.order d`) by exact uniform draws on
`(ZMod (F.order d))ˣ × Fin (F.order d - 2)` changes `Game.advantage` by at most `2 / 2 ^ n`. -/
theorem advantage_bind_sampleLinearCoinDraws_le (F : PrimeOrderGroupFamily) (n : ℕ) {d : F.Desc}
    (hgt : 2 < F.order d) (k : ZMod (F.order d) → ℕ → Game) :
    have : NeZero (F.order d - 2) := ⟨by omega⟩
    Game.advantage
      ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a =>
        (ProbComp.eval (ProbComp.sampleModNat (n + (encNat (F.order d)).length)
          (F.order d - 2))).bind fun r => k (a : ZMod (F.order d)) r)
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u =>
        (PMF.uniformOfFintype (Fin (F.order d - 2))).bind fun j => k (u : ZMod (F.order d)) j.val) ≤
      2 / 2 ^ n := by
  let q := F.order d
  have : NeZero (q - 2) := ⟨by omega⟩
  have hmod : ((q - 2 : ℕ) : ℝ≥0) / 2 ^ (n + (encNat q).length) ≤ 1 / 2 ^ n := by
    rw [Nat.add_comm n, pow_add, ← div_div]
    refine div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr ?_) (by positivity)
    exact_mod_cast (Nat.sub_le q 2).trans
      (by simpa only [encNat_apply, ← Nat.size_eq_bits_len] using (Nat.lt_size_self q).le)
  have h1 := F.advantage_bind_sampleNonzeroExp_units_le n d fun α =>
    (ProbComp.eval (ProbComp.sampleModNat (n + (encNat q).length) (q - 2))).bind fun r => k α r
  have h2 : Game.advantage _
      ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun u =>
        (PMF.uniformOfFintype (Fin (q - 2))).bind fun j => k (u : ZMod q) j.val) ≤ 1 / 2 ^ n :=
    Game.advantage_bind_le_nnreal _ _ _ fun u =>
      (Game.advantage_bind_sampleModNat_fin_le _ (q - 2) (k u)).trans hmod
  exact ((Game.advantage_triangle _ _ _).trans (add_le_add h1 h2)).trans_eq
    (by rw [← add_div, one_add_one_eq_two])

private def coinStep (q : ℕ) (k : ZMod q → ZMod q → Game) (α : ZMod q) (r : ℕ) : Game :=
  k α (((if r + 1 < q - α.val then r + 1 else r + 2) : ℕ) : ZMod q)

private theorem advantage_bind_linearCoinsUniform_le (q : ℕ) [Fact q.Prime] (hgt : 2 < q)
    (k : ZMod q → ZMod q → Game) :
    have : NeZero (q - 2) := ⟨by omega⟩
    Game.advantage
      ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun u =>
        (PMF.uniformOfFintype (Fin (q - 2))).bind fun j => coinStep q k u j.val)
      ((PMF.uniformOfFintype (ZMod q)).bind fun α =>
        (PMF.uniformOfFintype (ZMod q)).bind fun β => k α β) ≤
      3 / (q : ℝ≥0) := by
  have : NeZero (q - 2) := ⟨by omega⟩
  let bad : Set (ZMod q × ZMod q) := {p | p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = 0}
  have hc : CloseTo
      ((PMF.uniformOfFintype ((ZMod q)ˣ × Fin (q - 2))).map fun p => linearCoinPair q p.1 p.2)
      (PMF.uniformOfFintype (ZMod q × ZMod q)) ((3 / (q : ℝ≥0) : ℝ≥0)) := by
    refine (CloseTo.of_le_off_event bad fun ⟨α, β⟩ hp => ?_).symm.mono ?_
    · obtain ⟨hα, hβ, hsum⟩ : α ≠ 0 ∧ β ≠ 0 ∧ α + β ≠ 0 := by simpa [bad] using hp
      have hαpos := Nat.pos_of_ne_zero ((ZMod.val_ne_zero α).mpr hα)
      have hβpos := Nat.pos_of_ne_zero ((ZMod.val_ne_zero β).mpr hβ)
      have hαlt := ZMod.val_lt α
      have hβlt := ZMod.val_lt β
      have hne : β.val ≠ q - α.val := fun heq => hsum <| by
        simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using
          (show ((α.val + β.val : ℕ) : ZMod q) = 0 by
            rw [heq, Nat.add_sub_of_le hαlt.le, ZMod.natCast_self])
      let r : Fin (q - 2) :=
        ⟨if β.val < q - α.val then β.val - 1 else β.val - 2, by split_ifs <;> omega⟩
      have hhit : linearCoinPair q (Units.mk0 α hα) r = (α, β) :=
        Prod.ext rfl ((congrArg Nat.cast (by
          dsimp only [Units.val_mk0, r]
          split_ifs <;> omega)).trans (ZMod.natCast_zmod_val β))
      rw [PMF.map_apply]
      refine le_trans ?_ (le_tsum _ (Units.mk0 α hα, r))
      rw [ite_eq_left hhit.symm, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
        Fintype.card_prod, Fintype.card_prod, ZMod.card_units_eq_totient,
        Nat.totient_prime Fact.out, Fintype.card_fin, ZMod.card]
      exact ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.mul_le_mul (by omega) (by omega))
    · refine uniform_toOuterMeasure_union3_zero_le Prod.fst Prod.snd (fun p => p.1 + p.2)
        PMF.uniformOfFintype_prod_map_fst PMF.uniformOfFintype_prod_map_snd ?_
      rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
      have hstep (a : ZMod q) :
          ((PMF.uniformOfFintype (ZMod q)).map (a, ·)).map (fun p => p.1 + p.2) =
            PMF.uniformOfFintype (ZMod q) := by
        rw [PMF.map_comp, ← PMF.bind_pure_comp]
        relabel_uniform (Equiv.addLeft a) with b
      simp only [hstep, PMF.bind_const]
  simpa only [PMF.bind_map, ← PMF.uniformOfFintype_prod, pmf_norm, coinStep, linearCoinPair] using
    Game.advantage_bind_le_of_closeTo hc (fun p : ZMod q × ZMod q => k p.1 p.2)

private theorem advantage_bind_sampleLinearCoins_le (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (k : ZMod (F.order d) → ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (sampleLinearCoins F n d)).bind fun p =>
        k (p.1 : ZMod (F.order d)) (p.2 : ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β => k α β) ≤
      2 / 2 ^ n + 3 / (F.order d : ℝ≥0) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  by_cases hle : F.order d ≤ 2
  · exact (Game.advantage_le_one _ _).trans (((one_le_div (Nat.cast_pos.mpr
      (F.prime_order d).pos)).mpr (Nat.cast_le.mpr (by omega : F.order d ≤ 3))).trans le_add_self)
  · have hgt : 2 < F.order d := Nat.lt_of_not_ge hle
    have : NeZero (F.order d - 2) := ⟨Nat.sub_ne_zero_of_lt hgt⟩
    rw [eval_sampleLinearCoins_of_two_lt F n hgt, PMF.bind_bind]
    refine (congrArg (Game.advantage · _) ?_).trans_le ((Game.advantage_triangle _ _ _).trans
      (add_le_add (advantage_bind_sampleLinearCoinDraws_le F n hgt (coinStep _ k))
        (advantage_bind_linearCoinsUniform_le (F.order d) hgt k)))
    refine PMF.bind_congr_on_support _ _ _ fun a ha => ?_
    simp only [coinStep, PMF.bind_bind, PMF.pure_bind,
      ZMod.val_natCast_of_lt (F.mem_support_sampleNonzeroExp n d ha).2]

end SamplingBounds

section KeyTripleDistribution

private def keyExpTriple {q : ℕ} (x y z : ZMod q) : ZMod q × ZMod q × ZMod q :=
  (y * z, x * z, x * y * z)

private noncomputable def keyExpTriplePMF (q : ℕ) [Fact q.Prime] :
    PMF (ZMod q × ZMod q × ZMod q) :=
  (PMF.uniformOfFintype ((ZMod q)ˣ × (ZMod q)ˣ × (ZMod q)ˣ)).map fun ⟨x, y, z⟩ =>
    keyExpTriple (x : ZMod q) (y : ZMod q) (z : ZMod q)

private theorem closeTo_keyExpTriple_uniform (q : ℕ) [Fact q.Prime] :
    CloseTo (PMF.uniformOfFintype (ZMod q × ZMod q × ZMod q)) (keyExpTriplePMF q)
      ((3 / (q : ℝ≥0) : ℝ≥0)) := by
  let bad : Set (ZMod q × ZMod q × ZMod q) := {p | p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0}
  refine (CloseTo.of_le_off_event bad fun ⟨u, v, h⟩ hp => ?_).mono ?_
  · obtain ⟨hu, hv, hh⟩ : u ≠ 0 ∧ v ≠ 0 ∧ h ≠ 0 := by simpa [bad] using hp
    let w : (ZMod q)ˣ × (ZMod q)ˣ × (ZMod q)ˣ :=
      (Units.mk0 (h * u⁻¹) (mul_ne_zero hh (inv_ne_zero hu)),
       Units.mk0 (h * v⁻¹) (mul_ne_zero hh (inv_ne_zero hv)),
       Units.mk0 (u * v * h⁻¹) (mul_ne_zero (mul_ne_zero hu hv) (inv_ne_zero hh)))
    rw [keyExpTriplePMF, PMF.map_apply]
    refine le_trans ?_ (le_tsum _ w)
    have hhit : keyExpTriple (w.1 : ZMod q) (w.2.1 : ZMod q) (w.2.2 : ZMod q) = (u, v, h) := by
      simp only [keyExpTriple, w, Units.val_mk0]
      exact Prod.ext (by field_simp) (Prod.ext (by field_simp) (by field_simp))
    rw [ite_eq_left hhit.symm, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      ZMod.card_units_eq_totient, Nat.totient_prime Fact.out, ZMod.card]
    exact ENNReal.inv_le_inv.mpr (by
      exact_mod_cast Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
  · exact uniform_toOuterMeasure_union3_zero_le Prod.fst (Prod.fst ∘ Prod.snd)
      (Prod.snd ∘ Prod.snd) PMF.uniformOfFintype_prod_map_fst
      (by rw [← PMF.map_comp, PMF.uniformOfFintype_prod_map_snd, PMF.uniformOfFintype_prod_map_fst])
      (by rw [← PMF.map_comp, PMF.uniformOfFintype_prod_map_snd, PMF.uniformOfFintype_prod_map_snd])

end KeyTripleDistribution

section CPAToDLIN

variable (F : PrimeOrderGroupFamily)

/-- Uniform strict-PPT DLIN distinguisher built from an IND-CPA adversary against
Boneh–Boyen–Shacham Linear Encryption: embeds the DLIN challenge `(u, v, h)` into the public key
`encodeLinearPublicKey F d u v h` and the challenge tuple `(t₁, t₂, t₃)` into the challenge
ciphertext `(encode t₁, encode t₂, encodeMsg d m + encode t₃)`. -/
@[expose] noncomputable def cpaToDLINDistinguisher {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) : DLINDistinguisher F :=
  fun n d u v h t₁ t₂ t₃ => do
    let pk := encodeLinearPublicKey F d u v h
    let choice ← adversary.choose n pk
    if valid n pk choice.msg₀ choice.msg₁ then
      let m := if bit then choice.msg₁ else choice.msg₀
      let t₃' := F.add (d, encodeMsg d m, F.encode d t₃)
      let ct := encProd encBits (encProd encBits encBits)
        (F.encode d t₁, F.encode d t₂, t₃')
      adversary.guess n choice.state ct
    else
      return false

/-- `cpaToDLINDistinguisher` is uniform strict PPT whenever `valid`, `encodeMsg`, and `adversary`
are computable / uniform strict PPT. -/
theorem isPPT_cpaToDLINDistinguisher {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encMsg) encBool)
    {encodeMsg : F.Desc → Msg → List Bool}
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    {adversary : Encryption.AdversaryOf Msg}
    (hA : Encryption.AdversaryOf.IsPPT encMsg adversary) (bit : Bool) :
    (cpaToDLINDistinguisher F valid encodeMsg adversary bit).IsPPT := by
  realize_ppt [DLINDistinguisher.IsPPT, cpaToDLINDistinguisher, encodeLinearPublicKey]

private noncomputable def cpaGuess {Msg : Type} (encodeMsg : F.Desc → Msg → List Bool)
    (d : F.Desc) (adversary : Encryption.AdversaryOf Msg) (n : ℕ) (state : List Bool)
    (m : Msg) (t₁ t₂ t₃ : F.Carrier d) : Game :=
  ProbComp.eval (adversary.guess n state (encProd encBits (encProd encBits encBits)
    (F.encode d t₁, F.encode d t₂, F.add (d, encodeMsg d m, F.encode d t₃))))

private noncomputable def cpaKeyBody {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ)
    (p : ZMod (F.order (d n)) × ZMod (F.order (d n)) × ZMod (F.order (d n))) : Game :=
  let g := F.generator (d n)
  let pk := encodeLinearPublicKey F (d n) (p.1 • g) (p.2.1 • g) (p.2.2 • g)
  (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
    if valid n pk choice.msg₀ choice.msg₁ then
      (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
          cpaGuess F encodeMsg (d n) adversary n choice.state
            (if bit then choice.msg₁ else choice.msg₀)
            (α • (p.1 • g)) (β • (p.2.1 • g)) ((α + β) • (p.2.2 • g))
    else
      PMF.pure false

private noncomputable def realKeyBody {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ)
    (p : ZMod (F.order (d n)) × ZMod (F.order (d n)) × ZMod (F.order (d n))) : Game :=
  let g := F.generator (d n)
  let pk := encodeLinearPublicKey F (d n) (p.1 • g) (p.2.1 • g) (p.2.2 • g)
  (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
    if valid n pk choice.msg₀ choice.msg₁ then
      (ProbComp.eval (sampleLinearCoins F n (d n))).bind fun ab =>
        cpaGuess F encodeMsg (d n) adversary n choice.state
          (if bit then choice.msg₁ else choice.msg₀)
          ((ab.1 : ZMod (F.order (d n))) • (p.1 • g))
          ((ab.2 : ZMod (F.order (d n))) • (p.2.1 • g))
          (((ab.1 : ZMod (F.order (d n))) + (ab.2 : ZMod (F.order (d n)))) • (p.2.2 • g))
    else
      PMF.pure false

private noncomputable def realKeyUniformCoinsGame {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) : Game :=
  let S := ProbComp.eval (F.sampleNonzeroExp n (d n))
  S.bind fun x => S.bind fun y => S.bind fun z =>
    cpaKeyBody F valid encodeMsg d adversary bit n (keyExpTriple x y z)

private noncomputable def idealCPAGame {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) : Game :=
  (keyExpTriplePMF (F.order (d n))).bind (cpaKeyBody F valid encodeMsg d adversary bit n)

private theorem advantage_gameOn_realKeyUniformCoins_le {Msg : Type}
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ)
    (hsound : ∀ (u v h : F.Carrier (d n)) m₀ m₁,
      valid n (encodeLinearPublicKey F (d n) u v h) m₀ m₁ = true →
        (∃ x₀ : F.Carrier (d n), encodeMsg (d n) m₀ = F.encode (d n) x₀) ∧
          (∃ x₁ : F.Carrier (d n), encodeMsg (d n) m₁ = F.encode (d n) x₁)) :
    Game.advantage
      (ProbComp.eval (Encryption.gameOn valid (linearKeyGenProb F d)
        (linearEncryptGroupProb F isElem encodeMsg d) adversary bit n))
      (realKeyUniformCoinsGame F valid encodeMsg d adversary bit n) ≤
      2 / 2 ^ n + 3 / (F.order (d n) : ℝ≥0) := by
  have hreal : ProbComp.eval (Encryption.gameOn valid (linearKeyGenProb F d)
        (linearEncryptGroupProb F isElem encodeMsg d) adversary bit n) =
      (ProbComp.eval (F.sampleNonzeroExp n (d n))).bind fun x =>
        (ProbComp.eval (F.sampleNonzeroExp n (d n))).bind fun y =>
          (ProbComp.eval (F.sampleNonzeroExp n (d n))).bind fun z =>
            realKeyBody F valid encodeMsg d adversary bit n (keyExpTriple x y z) := by
    dsimp only [realKeyBody, keyExpTriple]
    simp only [Encryption.gameOn, linearKeyGenProb, pmf_norm, apply_ite ProbComp.eval]
    refine PMF.bind_congr_on_support _ _ _ fun x hx =>
      PMF.bind_congr_on_support _ _ _ fun y hy =>
        PMF.bind_congr_on_support _ _ _ fun z hz => congrArg (PMF.bind _) (funext fun choice => ?_)
    have hpk := isWellFormedLinearPublicKey_of_nonzero_exps F hmem (d n)
      (F.mem_support_sampleNonzeroExp n (d n) hx) (F.mem_support_sampleNonzeroExp n (d n) hy)
      (F.mem_support_sampleNonzeroExp n (d n) hz)
    set m := if bit then choice.msg₁ else choice.msg₀
    split_ifs with hv
    · have hm : isElem (d n, encodeMsg (d n) m) = true := by
        obtain ⟨⟨_, h₀⟩, ⟨_, h₁⟩⟩ := hsound _ _ _ _ _ hv
        cases bit <;> exact (hmem _ _).mpr ⟨_, by first | exact h₀.symm | exact h₁.symm⟩
      simp only [linearEncryptGroupProb, hpk, hm, Bool.and_self, ↓reduceIte]
      simp only [encodeLinearPublicKey, undelimit_encProd, dropDelimited_encProd, encBits_apply,
        F.smul_encode, Nat.cast_add, pmf_norm, cpaGuess]
    · rfl
  rw [hreal]
  dsimp only [realKeyUniformCoinsGame, realKeyBody, cpaKeyBody]
  peel_binds x y z choice
  set m := if bit then choice.msg₁ else choice.msg₀
  split_ifs
  · exact advantage_bind_sampleLinearCoins_le F n (d n) fun α β =>
      cpaGuess F encodeMsg (d n) adversary n choice.state m (α • _) (β • _) ((α + β) • _)
  · exact (Game.advantage_self _).trans_le zero_le

private theorem advantage_realKeyUniformCoins_idealCPAGame_le {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    Game.advantage
      (realKeyUniformCoinsGame F valid encodeMsg d adversary bit n)
      (idealCPAGame F valid encodeMsg d adversary bit n) ≤
      3 / 2 ^ n := by
  have hU := F.closeTo_sampleNonzeroExp_units n (d n)
  have h3 := (hU.bind fun x _ => hU.bind fun y _ => hU.map fun z => keyExpTriple x y z).mono
    (show (((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + (((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) +
        ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞))) ≤ ((3 / 2 ^ n : ℝ≥0) : ℝ≥0∞) by
      rw [← ENNReal.coe_add, ← ENNReal.coe_add]
      exact ENNReal.coe_le_coe.mpr (le_of_eq (by ring)))
  simpa only [realKeyUniformCoinsGame, idealCPAGame, keyExpTriplePMF,
    ← PMF.uniformOfFintype_prod, pmf_norm] using
    Game.advantage_bind_le_of_closeTo h3 (cpaKeyBody F valid encodeMsg d adversary bit n)

private theorem advantage_idealCPAGame_dlinReal_le {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    Game.advantage (idealCPAGame F valid encodeMsg d adversary bit n)
      (dlinRealGame F (fun m => PMF.pure (d m))
        (cpaToDLINDistinguisher F valid encodeMsg adversary bit) n) ≤
      3 / (F.order (d n) : ℝ≥0) := by
  have hR : dlinRealGame F (fun m => PMF.pure (d m))
      (cpaToDLINDistinguisher F valid encodeMsg adversary bit) n =
      (PMF.uniformOfFintype (ZMod (F.order (d n)) × ZMod (F.order (d n)) ×
        ZMod (F.order (d n)))).bind (cpaKeyBody F valid encodeMsg d adversary bit n) := by
    rw [← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod]
    simp only [dlinRealGame, Game.withSetup, dlinRealExperiment, cpaToDLINDistinguisher,
      cpaKeyBody, cpaGuess, ProbComp.eval_uniform, pmf_norm, apply_ite ProbComp.eval]
    peel_binds xu xv xh
    pmf_swap with choice
    cases valid n (encodeLinearPublicKey F (d n) (xu • F.generator (d n))
        (xv • F.generator (d n)) (xh • F.generator (d n))) choice.msg₀ choice.msg₁ <;>
      simp [mul_smul, PMF.bind_const]
  rw [idealCPAGame, hR]
  exact Game.advantage_bind_le_of_closeTo (closeTo_keyExpTriple_uniform (F.order (d n))).symm _

private noncomputable def dlinRandomBranch {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (n : ℕ)
    (xh : ZMod (F.order (d n))) (bit : Bool) : Game :=
  let q := F.order (d n)
  let g := F.generator (d n)
  (PMF.uniformOfFintype (ZMod q)).bind fun xu =>
    (PMF.uniformOfFintype (ZMod q)).bind fun xv =>
      (PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun b =>
          let pk := encodeLinearPublicKey F (d n) (xu • g) (xv • g) (xh • g)
          (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
            if valid n pk choice.msg₀ choice.msg₁ then
              let m := if bit then choice.msg₁ else choice.msg₀
              (PMF.uniformOfFintype (ZMod q)).bind fun c =>
                let ct := encProd encBits (encProd encBits encBits)
                  (F.encode (d n) ((a * xu) • g), F.encode (d n) ((b * xv) • g),
                    F.add (d n, encodeMsg (d n) m, F.encode (d n) ((c * xh) • g)))
                ProbComp.eval (adversary.guess n choice.state ct)
            else PMF.pure false

private theorem dlinRandomGame_eq_bind_branch {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (n : ℕ) (bit : Bool) :
    dlinRandomGame F (fun m => PMF.pure (d m))
      (cpaToDLINDistinguisher F valid encodeMsg adversary bit) n =
    (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind
      fun xh => dlinRandomBranch F valid encodeMsg d adversary n xh bit := by
  dsimp only [dlinRandomGame, Game.withSetup, dlinRandomExperiment, cpaToDLINDistinguisher,
    dlinRandomBranch]
  simp only [PMF.pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform]
  pmf_hoist (occ := 3) (PMF.uniformOfFintype (ZMod (F.order (d n))))
  peel_binds xh xu xv a b choice
  split_ifs <;> simp [PMF.bind_const]

private theorem dlinRandomBranch_nz_eq {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (n : ℕ)
    (hsound : ∀ (u v h : F.Carrier (d n)) m₀ m₁,
      valid n (encodeLinearPublicKey F (d n) u v h) m₀ m₁ = true →
        (∃ x₀ : F.Carrier (d n), encodeMsg (d n) m₀ = F.encode (d n) x₀) ∧
          (∃ x₁ : F.Carrier (d n), encodeMsg (d n) m₁ = F.encode (d n) x₁))
    (xh : ZMod (F.order (d n))) (hxh : xh ≠ 0) :
    dlinRandomBranch F valid encodeMsg d adversary n xh false =
      dlinRandomBranch F valid encodeMsg d adversary n xh true := by
  dsimp only [dlinRandomBranch]
  peel_binds xu xv a b choice
  by_cases hv : valid n (encodeLinearPublicKey F (d n) (xu • F.generator (d n))
      (xv • F.generator (d n)) (xh • F.generator (d n))) choice.msg₀ choice.msg₁ = true
  · obtain ⟨⟨m₀, hm₀⟩, ⟨m₁, hm₁⟩⟩ := hsound _ _ _ _ _ hv
    obtain ⟨α, hα⟩ := F.smul_generator_surjective (d n) (m₀ - m₁)
    dsimp only at hα
    simp only [hv, ↓reduceIte, Bool.false_eq_true, hm₀, hm₁, F.add_encode]
    relabel_uniform (Equiv.addRight (α * xh⁻¹)) with c
    rw [show m₁ + ((Equiv.addRight (α * xh⁻¹) c) * xh) • F.generator (d n) =
        m₀ + (c * xh) • F.generator (d n) by
      rw [Equiv.coe_addRight, add_mul, mul_assoc, inv_mul_cancel₀ hxh, mul_one, add_smul, hα]
      abel]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]

/-- **Quantitative `DLIN → INDCPAOn` bound**: the chosen-plaintext distinguishing advantage of
`adversary` against `(linearKeyGenProb F d, linearEncryptGroupProb F isElem encodeMsg d)` at
parameter `n` is at most the sum of the two `DLIN` advantages of `cpaToDLINDistinguisher`
(`bit = false` and `bit = true`) plus `10 / 2 ^ n + 13 / F.order (d n)`. -/
theorem advantage_cpa_dlin_le {Msg : Type}
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (n : ℕ)
    (hsound : ∀ (u v h : F.Carrier (d n)) m₀ m₁,
      valid n (encodeLinearPublicKey F (d n) u v h) m₀ m₁ = true →
        (∃ x₀ : F.Carrier (d n), encodeMsg (d n) m₀ = F.encode (d n) x₀) ∧
          (∃ x₁ : F.Carrier (d n), encodeMsg (d n) m₁ = F.encode (d n) x₁)) :
    Encryption.advantage
      (Encryption.gameOn valid (linearKeyGenProb F d)
        (linearEncryptGroupProb F isElem encodeMsg d) adversary) n ≤
      Game.advantage
        (dlinRealGame F (fun m => PMF.pure (d m))
          (cpaToDLINDistinguisher F valid encodeMsg adversary false) n)
        (dlinRandomGame F (fun m => PMF.pure (d m))
          (cpaToDLINDistinguisher F valid encodeMsg adversary false) n) +
      Game.advantage
        (dlinRealGame F (fun m => PMF.pure (d m))
          (cpaToDLINDistinguisher F valid encodeMsg adversary true) n)
        (dlinRandomGame F (fun m => PMF.pure (d m))
          (cpaToDLINDistinguisher F valid encodeMsg adversary true) n) +
      10 / 2 ^ n + 13 / (F.order (d n) : ℝ≥0) := by
  let U (b : Bool) := realKeyUniformCoinsGame F valid encodeMsg d adversary b n
  let I (b : Bool) := idealCPAGame F valid encodeMsg d adversary b n
  let D (b : Bool) := dlinRealGame F (fun m => PMF.pure (d m))
    (cpaToDLINDistinguisher F valid encodeMsg adversary b) n
  let R (b : Bool) := dlinRandomGame F (fun m => PMF.pure (d m))
    (cpaToDLINDistinguisher F valid encodeMsg adversary b) n
  have h34 : Game.advantage (R false) (R true) ≤ 1 / (F.order (d n) : ℝ≥0) := by
    dsimp only [R]
    rw [dlinRandomGame_eq_bind_branch, dlinRandomGame_eq_bind_branch]
    exact Game.advantage_uniform_bind_of_eq_of_ne 0 _ _
      (dlinRandomBranch_nz_eq F valid encodeMsg d adversary n hsound)
  game_trans [U false, I false, D false, R false, R true, D true, I true, U true]
    using [
      advantage_gameOn_realKeyUniformCoins_le F hmem valid encodeMsg d adversary false n hsound,
      advantage_realKeyUniformCoins_idealCPAGame_le F valid encodeMsg d adversary false n,
      advantage_idealCPAGame_dlinReal_le F valid encodeMsg d adversary false n,
      le_rfl, h34, le_rfl,
      advantage_idealCPAGame_dlinReal_le F valid encodeMsg d adversary true n,
      advantage_realKeyUniformCoins_idealCPAGame_le F valid encodeMsg d adversary true n,
      advantage_gameOn_realKeyUniformCoins_le F hmem valid encodeMsg d adversary true n hsound]

/-- **Semantic security of Boneh–Boyen–Shacham Linear Encryption under `DLIN`**
([BonehBoyenShacham2004], Section 3.2.1, p. 4 of the authors' copy): uniform strict-PPT reduction
from `DLIN` to `Encryption.INDCPAOn` for group-element Linear Encryption
`(linearKeyGenProb F d, linearEncryptGroupProb F isElem encodeMsg d)` over deterministic group
schedule `d : ℕ → F.Desc`. -/
theorem DLIN.indcpaOn_linearEncryptGroupProb {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {isElem : F.Desc × List Bool → Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encodeMsg : F.Desc → Msg → List Bool} {d : ℕ → F.Desc}
    (hDLIN : DLIN F (fun n => PMF.pure (d n)))
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encMsg) encBool)
    (hsound : ∀ n (u v h : F.Carrier (d n)) m₀ m₁,
      valid n (encodeLinearPublicKey F (d n) u v h) m₀ m₁ = true →
        (∃ x₀ : F.Carrier (d n), encodeMsg (d n) m₀ = F.encode (d n) x₀) ∧
          (∃ x₁ : F.Carrier (d n), encodeMsg (d n) m₁ = F.encode (d n) x₁))
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) :
    INDCPAOn valid encMsg (linearKeyGenProb F d)
      (linearEncryptGroupProb F isElem encodeMsg d) := by
  intro adversary hA
  have _ := hDLIN _ (isPPT_cpaToDLINDistinguisher F hvalid hencMsg hA false)
  have _ := hDLIN _ (isPPT_cpaToDLINDistinguisher F hvalid hencMsg hA true)
  have _ : Negligible fun n => (13 : ℝ≥0) / (F.order (d n) : ℝ≥0) := by
    simpa [div_eq_mul_inv] using (DLIN.negligible_inv_order_pure hDLIN).const_mul 13
  negligible using fun n => advantage_cpa_dlin_le F hmem valid encodeMsg d adversary n (hsound n)

/-- Uniform strict-PPT reduction from `DLIN` to single-bit `Encryption.INDCPA` for Linear
Encryption `(linearKeyGenProb F d, linearBitEncryptProb F isElem d)`. -/
theorem DLIN.indcpa_linearBitEncryptProb {F : PrimeOrderGroupFamily}
    {isElem : F.Desc × List Bool → Bool} {d : ℕ → F.Desc}
    (hDLIN : DLIN F (fun n => PMF.pure (d n)))
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d)) :
    INDCPA (linearKeyGenProb F d) (linearBitEncryptProb F isElem d) :=
  hDLIN.indcpaOn_linearEncryptGroupProb hmem (ComputableInPolyTime.const true)
    (fun _ _ _ _ m₀ m₁ _ =>
      ⟨⟨F.bitElement _ m₀, F.encodeBit_eq_encode_bitElement _ m₀⟩,
       ⟨F.bitElement _ m₁, F.encodeBit_eq_encode_bitElement _ m₁⟩⟩)
    F.computableInPolyTime_encodeBit

/-- Uniform strict-PPT reduction from `DLIN` to multi-bit `Encryption.WordINDCPA` for bitwise
Linear Encryption `(linearKeyGenProb F d, linearWordEncryptProb F isElem d)` whenever `isElem` and
`d` are computable in polynomial time. -/
theorem DLIN.wordINDCPA_linearWordEncryptProb {F : PrimeOrderGroupFamily}
    {isElem : F.Desc × List Bool → Bool} {d : ℕ → F.Desc}
    (hDLIN : DLIN F (fun n => PMF.pure (d n)))
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    WordINDCPA (linearKeyGenProb F d) (linearWordEncryptProb F isElem d) :=
  (hDLIN.indcpa_linearBitEncryptProb hmem).wordINDCPA_bitwiseEncrypt
    (isPPTOn_linearKeyGenProb F hd) (isPPTOn_linearBitEncryptProb F hisElem hd)

/-- Uniform strict-PPT reduction from `DLIN` to chosen-plaintext oracle security
`Encryption.WordINDCPAOracle` for bitwise Linear Encryption
`(linearKeyGenProb F d, linearWordEncryptProb F isElem d)` whenever `isElem` and `d` are computable
in polynomial time. -/
theorem DLIN.wordINDCPAOracle_linearWordEncryptProb {F : PrimeOrderGroupFamily}
    {isElem : F.Desc × List Bool → Bool} {d : ℕ → F.Desc}
    (hDLIN : DLIN F (fun n => PMF.pure (d n)))
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    WordINDCPAOracle (linearKeyGenProb F d) (linearWordEncryptProb F isElem d) :=
  (hDLIN.wordINDCPA_linearWordEncryptProb hmem hisElem hd).wordINDCPAOracle
    (isPPTOn_linearWordEncryptProb F hisElem hd)

end CPAToDLIN

end Cslib.Crypto.LinearEncryption
