/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Crypto.Computational.BlumGoldwasser
public import CslibFrontier.Crypto.Computational.RabinFactoring
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.RejectionSampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.RejectionSampling
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.StatisticalDistance.Filter
import CslibFrontier.Tactic.RealizePPT

/-!
# Goldreich-Levin Blum-Goldwasser encryption variant on binary words

This module instantiates the Goldreich-Levin inner-product variant of Blum-Goldwasser public-key
encryption (`CslibFrontier/Crypto/Computational/BlumGoldwasser.lean`) on binary words over a
Blum-modulus generator `gen : ℕ → ProbComp BlumDesc`:

* `keyGen gen` draws `d ← gen n` and outputs public key `N = d.p * d.q` and secret key
  `⟨d.p, d.q⟩`.
* `encrypt n pk m` validates canonical public-key framing and Blum-modulus bounds
  (`isValidBlumPublicKey pk`), draws a genuine non-degenerate unit seed `s₀` (`s₀ < N`,
  `Nat.Coprime s₀ N`, `powMod N s₀ 2 ≠ 1`) via capped fair-coin block rejection (`sampleSeed`,
  built on `natPredRejectionSpec` and `ProbComp.sampleSeededTrials`) and a non-zero `|N|`-bit
  Goldreich-Levin mask `mask` via `sampleMask` (failing closed to `[]` if validation fails or all
  trials reject, never clamping non-units to `1`), runs `bgStream N mask (powMod N s₀ 2) m` to
  produce `(finalState, ctBits)`, and encodes `(mask, finalState, ctBits)` as a single bit word.
* `decrypt sk ct` validates canonical `encProd` framing on both `sk` and `ct`, Blum congruence and
  coprimality checks (`p % 4 = 3`, `q % 4 = 3`, `Nat.Coprime p q`), canonical mask length `|N|`
  and non-zeroness, canonical range `1 < finalState < N`, coprimality `Nat.Coprime finalState N`,
  and quadratic residuosity modulo `p` and `q` (`isQuadResidueNat`), returning `none` on any
  failure and otherwise recovering `s₁ = finalState ^ (u ^ k % t) mod N` and re-running
  `bgStream`.

## Main definitions

* `Cslib.Crypto.BlumGoldwasser.encBlumDesc`: binary encoding of `BlumDesc` as `(p, q)`.
* `Cslib.Crypto.BlumGoldwasser.isValidBlumPublicKey`, `Cslib.Crypto.BlumGoldwasser.isValidSeed`:
  canonical public-key and non-degenerate unit-seed predicates.
* `Cslib.Crypto.BlumGoldwasser.sampleSeed`, `Cslib.Crypto.BlumGoldwasser.sampleMask`: capped
  fair-coin block-rejection samplers (via `ProbComp.sampleSeededTrials` and
  `natPredRejectionSpec`) for non-degenerate unit seeds and non-zero masks.
* `Cslib.Crypto.BlumGoldwasser.bgStream`, `Cslib.Crypto.BlumGoldwasser.decryptNat`: elementary
  stream encryption and validated decryption on natural numbers and bit lists.
* `Cslib.Crypto.BlumGoldwasser.keyGen`, `Cslib.Crypto.BlumGoldwasser.encrypt`,
  `Cslib.Crypto.BlumGoldwasser.decrypt`: the word-level Goldreich-Levin Blum-Goldwasser variant.

## Main results

* `Cslib.Crypto.BlumGoldwasser.isValidBlumPublicKey_encNat_modulus`,
  `Cslib.Crypto.BlumGoldwasser.closeTo_sampleSeed_uniformUnits`,
  `Cslib.Crypto.BlumGoldwasser.closeTo_sampleMask_uniformList`: honest public-key validation and
  statistical-closeness (`CloseTo`) bounds for `sampleSeed` and `sampleMask`.
* `Cslib.Crypto.BlumGoldwasser.bgStream_fst_ne_one`,
  `Cslib.Crypto.BlumGoldwasser.decrypt_eq_none_iff`: non-degenerate final-state preservation and
  exact validation/rejection characterization for decryption.
* `Cslib.Crypto.BlumGoldwasser.computableInPolyTime_bgStream`,
  `Cslib.Crypto.BlumGoldwasser.isPPTOn_keyGen`, `Cslib.Crypto.BlumGoldwasser.isPPTOn_encrypt`,
  `Cslib.Crypto.BlumGoldwasser.computableInPolyTime_decrypt`: strict-PPT and polynomial-time
  certificates for the word-level scheme.
* `Cslib.Crypto.BlumGoldwasser.decrypt_encrypt`,
  `Cslib.Crypto.BlumGoldwasser.encrypt_abort_prob_le`: exact correctness on every non-aborted
  ciphertext and exponential bound `≤ 1 / 2 ^ (n + 2)` on encryption abort probability.

## References

* [O. Goldreich, L. Levin, *A Hard-Core Predicate for All One-Way Functions*][GoldreichLevin1989]
  (inner-product hard-core bit used here in place of Blum-Goldwasser's LSB extraction).
* Context: Goldreich-Levin inner-product mask variant of M. Blum and S. Goldwasser, *An Efficient
  Probabilistic Public-Key Encryption Scheme Which Hides All Partial Information*, CRYPTO 1984 (as
  in `CslibFrontier/Crypto/Computational/BlumGoldwasser.lean`).
-/

public section

namespace Cslib.Crypto.BlumGoldwasser

open Probability BitString Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Encoding of Blum modulus descriptions -/

/-- Binary encoding of a `BlumDesc` as its prime-factor pair `(p, q)`. -/
@[expose] def encBlumDesc : BlumDesc ↪ List Bool where
  toFun d := encProd encNat encNat (d.p, d.q)
  inj' d₁ d₂ h := by
    have hpair := (encProd encNat encNat).injective h
    exact BlumDesc.ext (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)

private theorem computableInPolyTime_blumDesc_pair :
    ComputableInPolyTime (fun d : BlumDesc => (d.p, d.q)) encBlumDesc (encProd encNat encNat) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-! ### Public-key validation and capped block-rejection samplers -/

/-- Canonical public-key validation for Blum-Goldwasser encryption: `pk` is the canonical
`encNat` encoding of an integer `N ≥ 21` satisfying `N ≡ 1 [MOD 4]`. -/
@[expose] def isValidBlumPublicKey (pk : List Bool) : Bool :=
  let N := ofBits pk
  (encNat N == pk) && decide (21 ≤ N ∧ N % 4 = 1)

/-- Every honest Blum modulus `d : BlumDesc` passes `isValidBlumPublicKey`. -/
theorem isValidBlumPublicKey_encNat_modulus (d : BlumDesc) :
    isValidBlumPublicKey (encNat d.modulus) = true := by
  have hmod : d.modulus % 4 = 1 := by
    change (d.p * d.q) % 4 = 1
    rw [Nat.mul_mod, d.hp3, d.hq3]
  simp only [isValidBlumPublicKey, ofBits_encNat, beq_self_eq_true, Bool.true_and,
    decide_eq_true_eq]
  exact ⟨d.twentyOne_le_modulus, hmod⟩

/-- Predicate selecting canonical non-degenerate Blum-Goldwasser seed residues modulo `N`:
`r < N`, `Nat.Coprime r N`, and `r ^ 2 % N ≠ 1`. -/
@[expose] def isValidSeed (N r : ℕ) : Bool :=
  decide (r < N) && (Nat.gcd r N == 1) && (powMod N r 2 != 1)

/-- Capped strict-PPT sampler for a non-degenerate unit seed modulo `N`: runs `4 * (n + 3)`
fair-coin blocks of `natPredRejectionSpec (encNat N).length (isValidSeed N)` and returns the
first accepted residue, or `none` if all trials reject (never clamping non-units to `1`). -/
@[expose] noncomputable def sampleSeed (n N : ℕ) : ProbComp (Option ℕ) :=
  ProbComp.sampleSeededTrials
    (natPredRejectionSpec (encNat N).length (isValidSeed N)) (4 * (n + 3))

/-- Capped strict-PPT sampler for a non-zero `L`-bit Goldreich-Levin mask: runs `n + 2`
independent `L`-bit fair-coin blocks and returns the first block with at least one `true` bit,
or `none` if all trials reject. -/
@[expose] noncomputable def sampleMask (n L : ℕ) : ProbComp (Option (List Bool)) :=
  ProbComp.sampleSeededTrials
    { width := L, attempt := fun bs => if bs.any id then some bs else none }
    (n + 2)

private def maskSpec (L : ℕ) : BlockRejectionSpec (List Bool) where
  width := L
  attempt bs := if bs.any id then some bs else none

private def nontrivialUnits (d : BlumDesc) : Finset (ZMod d.modulus)ˣ :=
  letI : NeZero d.modulus := ⟨d.modulus_pos.ne'⟩
  Finset.univ.filter fun u : (ZMod d.modulus)ˣ => u ^ 2 ≠ 1

private theorem isValidSeed_iff_mem_nontrivialUnits (d : BlumDesc) (r : ℕ) :
    letI : NeZero d.modulus := ⟨d.modulus_pos.ne'⟩
    isValidSeed d.modulus r = true ↔
      ∃ u ∈ nontrivialUnits d, (u : ZMod d.modulus).val = r := by
  have : NeZero d.modulus := ⟨d.modulus_pos.ne'⟩
  have : Fact (1 < d.modulus) := ⟨lt_of_lt_of_le (by decide) d.twentyOne_le_modulus⟩
  simp only [isValidSeed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq,
    nontrivialUnits, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hlt, hcop⟩, hsq⟩
    let u : (ZMod d.modulus)ˣ := ZMod.unitOfCoprime r hcop
    have hval : (u : ZMod d.modulus).val = r := by
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    refine ⟨u, fun hu => hsq ?_, hval⟩
    rw [powMod_of_ne_zero d.modulus_pos.ne', ← hval, ← ZMod.val_natCast, Nat.cast_pow,
      ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val, hu, Units.val_one, ZMod.val_one]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨u.val.val_lt, ZMod.val_coe_unit_coprime u⟩, fun h1 => hu ?_⟩
    apply Units.ext
    apply ZMod.val_injective
    rw [Units.val_pow_eq_pow_val, ← ZMod.natCast_zmod_val u.val, ← Nat.cast_pow, ZMod.val_natCast,
      ← powMod_of_ne_zero d.modulus_pos.ne', h1, Units.val_one, ZMod.val_one]

private theorem nontrivialUnits_nonempty (d : BlumDesc) : (nontrivialUnits d).Nonempty := by
  have : NeZero d.modulus := ⟨d.modulus_pos.ne'⟩
  have : Fact (1 < d.modulus) := ⟨lt_of_lt_of_le (by decide) d.twentyOne_le_modulus⟩
  have hmod : d.modulus % 4 = 1 := by
    change (d.p * d.q) % 4 = 1
    rw [Nat.mul_mod, d.hp3, d.hq3]
  have hcop2 : Nat.Coprime 2 d.modulus :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by omega
  refine ⟨ZMod.unitOfCoprime 2 hcop2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => ?_⟩⟩
  have hval := congrArg (fun x : (ZMod d.modulus)ˣ => x.val.val) h
  have h4lt : 4 < d.modulus := lt_of_lt_of_le (by decide) d.twentyOne_le_modulus
  simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one, ZMod.val_one,
    ← Nat.cast_pow, ZMod.val_natCast, show 2 ^ 2 = 4 by decide, Nat.mod_eq_of_lt h4lt] at hval
  omega

private theorem card_units_sub_nontrivialUnits_le (d : BlumDesc) :
    letI : NeZero d.modulus := ⟨d.modulus_pos.ne'⟩
    Fintype.card (ZMod d.modulus)ˣ - (nontrivialUnits d).card ≤ 4 := by
  have : NeZero d.modulus := ⟨d.modulus_pos.ne'⟩
  have : Fact d.p.Prime := ⟨d.hp⟩
  have : Fact d.q.Prime := ⟨d.hq⟩
  have hcop : Nat.Coprime d.p d.q := (Nat.coprime_primes d.hp d.hq).mpr d.hpq
  let bad := Finset.univ.filter fun u : (ZMod d.modulus)ˣ => u ^ 2 = 1
  have hsum : (nontrivialUnits d).card + bad.card = Fintype.card (ZMod d.modulus)ˣ := by
    simpa [nontrivialUnits, bad, add_comm] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod d.modulus)ˣ))
        (fun u => u ^ 2 = 1)
  have hbad_le : bad.card ≤ 4 := by
    let e := Cslib.ForMathlib.ZMod.unitsChineseRemainder hcop
    let f : (ZMod d.modulus)ˣ → Bool × Bool :=
      fun u => (decide ((e u).1 = 1), decide ((e u).2 = 1))
    have hsq_cases : ∀ {r : ℕ} [Fact r.Prime] (x : (ZMod r)ˣ), x ^ 2 = 1 → x = 1 ∨ x = -1 := by
      intro r _ x hx
      have hval : (x : ZMod r) ^ 2 = 1 := by
        rw [← Units.val_pow_eq_pow_val, hx, Units.val_one]
      rcases sq_eq_one_iff.mp hval with h1 | h1
      · exact Or.inl (Units.ext h1)
      · exact Or.inr (Units.ext h1)
    have hinj : Set.InjOn f bad := by
      intro u hu v hv huv
      have hu1 : (e u).1 ^ 2 = 1 ∧ (e u).2 ^ 2 = 1 := by
        have hsq : (e u) ^ 2 = 1 := by rw [← map_pow, (Finset.mem_filter.mp hu).2, map_one]
        exact ⟨congrArg Prod.fst hsq, congrArg Prod.snd hsq⟩
      have hv1 : (e v).1 ^ 2 = 1 ∧ (e v).2 ^ 2 = 1 := by
        have hsq : (e v) ^ 2 = 1 := by rw [← map_pow, (Finset.mem_filter.mp hv).2, map_one]
        exact ⟨congrArg Prod.fst hsq, congrArg Prod.snd hsq⟩
      have heq1 : (e u).1 = (e v).1 := by
        have h1 : decide ((e u).1 = 1) = decide ((e v).1 = 1) := congrArg Prod.fst huv
        rcases hsq_cases _ hu1.1 with hu' | hu' <;> rcases hsq_cases _ hv1.1 with hv' | hv' <;>
          simp_all
      have heq2 : (e u).2 = (e v).2 := by
        have h2 : decide ((e u).2 = 1) = decide ((e v).2 = 1) := congrArg Prod.snd huv
        rcases hsq_cases _ hu1.2 with hu' | hu' <;> rcases hsq_cases _ hv1.2 with hv' | hv' <;>
          simp_all
      exact e.injective (Prod.ext heq1 heq2)
    simpa [Fintype.card_prod, Fintype.card_bool] using
      Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  omega

private theorem card_zmod_units_blum (d : BlumDesc) :
    letI : NeZero d.modulus := ⟨d.modulus_pos.ne'⟩
    Fintype.card (ZMod d.modulus)ˣ = (d.p - 1) * (d.q - 1) := by
  have : NeZero d.modulus := ⟨d.modulus_pos.ne'⟩
  rw [ZMod.card_units_eq_totient, Nat.totient_mul ((Nat.coprime_primes d.hp d.hq).mpr d.hpq),
    Nat.totient_prime d.hp, Nat.totient_prime d.hq]

private theorem nontrivialUnits_injOn_lt (d : BlumDesc) :
    letI : NeZero d.modulus := ⟨d.modulus_pos.ne'⟩
    Set.InjOn (fun u : (ZMod d.modulus)ˣ => u.val.val) (nontrivialUnits d) ∧
      ∀ u ∈ nontrivialUnits d, u.val.val < 2 ^ (encNat d.modulus).length := by
  have : NeZero d.modulus := ⟨d.modulus_pos.ne'⟩
  refine ⟨fun _ _ _ _ h => Units.ext (ZMod.val_injective _ h), fun u _ => ?_⟩
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact lt_trans u.val.val_lt (Nat.lt_size_self d.modulus)

private theorem rejectProb_seedSpec_pow_le (d : BlumDesc) (n : ℕ) :
    (natPredRejectionSpec (encNat d.modulus).length (isValidSeed d.modulus)).rejectProb ^
      (4 * (n + 3)) ≤ ((1 / 2 ^ (n + 3) : ℝ≥0) : ℝ≥0∞) := by
  have : NeZero d.modulus := ⟨d.modulus_pos.ne'⟩
  obtain ⟨hinj, hlt⟩ := nontrivialUnits_injOn_lt d
  have hsub := card_units_sub_nontrivialUnits_le d
  rw [card_zmod_units_blum d] at hsub
  have h3N : d.modulus + 12 ≤ 3 * ((d.p - 1) * (d.q - 1)) := by
    have hp3 := d.three_le_p
    have hq3 := d.three_le_q
    have hcase : (d.p = 3 ∧ 7 ≤ d.q) ∨ (7 ≤ d.p ∧ d.q = 3) ∨ (7 ≤ d.p ∧ 7 ≤ d.q) := by
      have := d.hp3
      have := d.hq3
      have := d.hpq
      omega
    change d.p * d.q + 12 ≤ _
    rcases hcase with ⟨hp, _⟩ | ⟨_, hq⟩ | ⟨_, _⟩
    · rw [hp]
      omega
    · rw [hq]
      omega
    · zify [show 1 ≤ d.p by omega, show 1 ≤ d.q by omega]
      nlinarith
  have h2W : 2 ^ (encNat d.modulus).length ≤ 6 * (nontrivialUnits d).card := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    have hpos : 1 ≤ d.modulus.size := Nat.size_pos.mpr d.modulus_pos
    have hle : 2 ^ (d.modulus.size - 1) ≤ d.modulus := Nat.lt_size.mp (by omega)
    have hpow : 2 ^ d.modulus.size = 2 * 2 ^ (d.modulus.size - 1) := by
      conv_lhs => rw [show d.modulus.size = (d.modulus.size - 1) + 1 by omega, pow_succ']
    omega
  have hrej : (natPredRejectionSpec (encNat d.modulus).length
      (isValidSeed d.modulus)).rejectProb ≤ ((5 / 6 : ℝ≥0) : ℝ≥0∞) := by
    simpa using rejectProb_natPredRejectionSpec_le hinj hlt
      (isValidSeed_iff_mem_nontrivialUnits d) (k := 6) (by norm_num) h2W
  have h4 : ((5 / 6 : ℝ≥0) : ℝ≥0∞) ^ 4 ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_pow]
    exact ENNReal.coe_le_coe.mpr (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)
  calc _ ≤ ((5 / 6 : ℝ≥0) : ℝ≥0∞) ^ (4 * (n + 3)) := pow_le_pow_left hrej _
    _ = (((5 / 6 : ℝ≥0) : ℝ≥0∞) ^ 4) ^ (n + 3) := pow_mul _ 4 (n + 3)
    _ ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ (n + 3) := pow_le_pow_left h4 _
    _ = ((1 / 2 ^ (n + 3) : ℝ≥0) : ℝ≥0∞) := by rw [← ENNReal.coe_pow, one_div_pow]

private theorem rejectProb_maskSpec_pow_le {L : ℕ} (hL : 5 ≤ L) (n : ℕ) :
    (maskSpec L).rejectProb ^ (n + 2) ≤ ((1 / 2 ^ (n + 3) : ℝ≥0) : ℝ≥0∞) := by
  have hrej : (maskSpec L).rejectProb = ((2 ^ L : ℕ) : ℝ≥0∞)⁻¹ := by
    change ((BitString.uniformList L).map fun bs => if bs.any id then some bs else none) none = _
    rw [BitString.uniformList, PMF.map_comp,
      Probability.PMF.map_apply_eq_of_unique _ (a₀ := fun _ : Fin L => false)
        (by simp [List.ofFn_const]) fun w _ hw => by
          simp only [Function.comp_apply] at hw
          split_ifs at hw with hnz
          funext i
          exact Bool.eq_false_iff.mpr fun hwi =>
            hnz (List.any_eq_true.mpr ⟨true, List.mem_ofFn.mpr ⟨i, hwi⟩, rfl⟩)]
    simp [PMF.uniformOfFintype_apply]
  rw [hrej, ← ENNReal.inv_pow, ← Nat.cast_pow, ← pow_mul, one_div,
    ENNReal.coe_inv (by positivity), ENNReal.coe_pow, ENNReal.coe_ofNat]
  exact ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.pow_le_pow_right (by omega) (by nlinarith))

/-- `sampleSeed n d.modulus` is within `1 / 2 ^ (n + 3) + 2 / 2 ^ n` statistical distance
(`CloseTo`) of the `some`-embedded uniform draw from `(ZMod d.modulus)ˣ` whenever `n ≤ d.p.size`
and `n ≤ d.q.size`. -/
theorem closeTo_sampleSeed_uniformUnits (d : BlumDesc) {n : ℕ}
    (hps : n ≤ d.p.size) (hqs : n ≤ d.q.size) :
    letI : NeZero d.modulus := ⟨d.modulus_pos.ne'⟩
    CloseTo (ProbComp.eval (sampleSeed n d.modulus))
      ((PMF.uniformOfFintype (ZMod d.modulus)ˣ).map
        fun u : (ZMod d.modulus)ˣ => some (u : ZMod d.modulus).val)
      ((1 / 2 ^ (n + 3) + 2 / 2 ^ n : ℝ≥0)) := by
  have : NeZero d.modulus := ⟨d.modulus_pos.ne'⟩
  have hne : Nonempty (nontrivialUnits d) := (nontrivialUnits_nonempty d).coe_sort
  obtain ⟨hinj, hlt⟩ := nontrivialUnits_injOn_lt d
  have h1 : CloseTo (ProbComp.eval (sampleSeed n d.modulus))
      (((PMF.uniformOfFintype (nontrivialUnits d)).map Subtype.val).map
        fun u : (ZMod d.modulus)ˣ => some (u : ZMod d.modulus).val)
      ((1 / 2 ^ (n + 3) : ℝ≥0) : ℝ≥0∞) := by
    rw [sampleSeed, ProbComp.eval_sampleSeededTrials, PMF.map_comp,
      show ((fun u : (ZMod d.modulus)ˣ => some (u : ZMod d.modulus).val) ∘ Subtype.val) =
        some ∘ fun u : nontrivialUnits d => (u.val : ZMod d.modulus).val from rfl, ← PMF.map_comp]
    exact (BlockRejectionSpec.closeTo_runTrials_map_some
      (singleLaw_natPredRejectionSpec_eq_mul hinj hlt (isValidSeed_iff_mem_nontrivialUnits d))
      (4 * (n + 3))).mono (rejectProb_seedSpec_pow_le d n)
  have h2n_le : 2 * 2 ^ n ≤ (d.p - 1) * (d.q - 1) := by
    have hp3 := d.three_le_p
    have hq3 := d.three_le_q
    by_cases hn2 : n ≤ 2
    · have hpow : 2 ^ n ≤ 4 := Nat.pow_le_pow_right (by omega) hn2
      have hcase : 7 ≤ d.p ∨ 7 ≤ d.q := by grind [d.hp3, d.hq3, d.hpq]
      rcases hcase with h | h
      · exact (by omega : 2 * 2 ^ n ≤ 6 * 2).trans (Nat.mul_le_mul (by omega) (by omega))
      · exact (by omega : 2 * 2 ^ n ≤ 2 * 6).trans (Nat.mul_le_mul (by omega) (by omega))
    · have hexp : 2 * 2 ^ n ≤ 2 ^ (n - 1) * 2 ^ (n - 1) := by
        rw [← pow_succ', ← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      exact hexp.trans (Nat.mul_le_mul
        (Cslib.ForMathlib.ZMod.two_pow_pred_le_prime_sub_one d.hp (by omega) hps)
        (Cslib.ForMathlib.ZMod.two_pow_pred_le_prime_sub_one d.hq (by omega) hqs))
  have hsub4 := card_units_sub_nontrivialUnits_le d
  have h2le : (((Fintype.card (ZMod d.modulus)ˣ - Fintype.card (nontrivialUnits d) : ℕ) : ℝ≥0∞) /
      Fintype.card (ZMod d.modulus)ˣ) ≤ ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [Fintype.card_coe, ← ENNReal.coe_natCast, ← ENNReal.coe_natCast,
      ← ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_le_coe]
    have hphi_pos : (0 : ℝ≥0) < (((d.p - 1) * (d.q - 1) : ℕ) : ℝ≥0) := by
      exact_mod_cast lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.two_pow_pos n)) h2n_le
    rw [card_zmod_units_blum d] at hsub4 ⊢
    rw [div_le_div_iff₀ hphi_pos (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_right (2 ^ n) hsub4).trans (by omega : 4 * 2 ^ n ≤
      2 * ((d.p - 1) * (d.q - 1)))
  have h2 := ((Probability.PMF.closeTo_uniformOfFintype_map_of_injective
    (α := nontrivialUnits d) (β := (ZMod d.modulus)ˣ) Subtype.val_injective).symm.map
      fun u : (ZMod d.modulus)ˣ => some (u : ZMod d.modulus).val).mono h2le
  simpa only [ENNReal.coe_add] using h1.trans h2

/-- `sampleMask n L` lies within `1 / 2 ^ L` statistical distance (`CloseTo`) of the
`some`-embedded uniform `L`-bit word `(BitString.uniformList L).map some`. -/
theorem closeTo_sampleMask_uniformList (L n : ℕ) :
    CloseTo (ProbComp.eval (sampleMask n L))
      ((BitString.uniformList L).map some)
      ((1 / 2 ^ L : ℝ≥0)) := by
  have hle : ∀ o ∉ ({some (List.replicate L false)} : Set (Option (List Bool))),
      ((BitString.uniformList L).map some) o ≤ ProbComp.eval (sampleMask n L) o := by
    intro o ho
    cases o with
    | none => simp [PMF.map_apply]
    | some bs =>
      by_cases hlen : bs.length = L
      · have hne : bs ≠ List.replicate L false := fun h => ho (by simp [h])
        have hnz : bs.any id = true := by
          by_contra h
          apply hne
          refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
          simp only [List.getElem_replicate]
          exact Bool.eq_false_iff.mpr fun hbi =>
            h (List.any_eq_true.mpr ⟨true, List.mem_iff_getElem.mpr ⟨i, hi, hbi⟩, rfl⟩)
        rw [Probability.PMF.map_apply_eq_of_unique _ (a₀ := bs) rfl
            fun _ _ h => Option.some.inj h,
          sampleMask, ProbComp.eval_sampleSeededTrials, BlockRejectionSpec.runTrials_some]
        have hsingle : (maskSpec L).singleLaw (some bs) = BitString.uniformList L bs := by
          rw [BlockRejectionSpec.singleLaw,
            Probability.PMF.map_apply_eq_of_unique _ (a₀ := bs)
              (by simp only [maskSpec, hnz, ↓reduceIte])]
          · rfl
          · intro w _ hw
            dsimp only [maskSpec] at hw
            split_ifs at hw
            exact Option.some.inj hw
        have hgeom : (1 : ℝ≥0∞) ≤ ∑ j ∈ Finset.range (n + 2), (maskSpec L).rejectProb ^ j := by
          calc (1 : ℝ≥0∞) = (maskSpec L).rejectProb ^ 0 := (pow_zero _).symm
            _ ≤ _ := Finset.single_le_sum (f := fun j => (maskSpec L).rejectProb ^ j)
                (fun _ _ => zero_le) (Finset.mem_range.mpr (Nat.succ_pos _))
        change BitString.uniformList L bs ≤
          (maskSpec L).singleLaw (some bs) * ∑ j ∈ Finset.range (n + 2), (maskSpec L).rejectProb ^ j
        simpa only [hsingle, mul_one] using mul_le_mul_right hgeom (BitString.uniformList L bs)
      · have h0 : BitString.uniformList L bs = 0 := by
          by_contra hne
          exact hlen (BitString.length_of_mem_support_uniformList
            ((PMF.mem_support_iff _ _).mpr hne))
        rw [Probability.PMF.map_apply_eq_of_unique _ (a₀ := bs) rfl
            fun _ _ h => Option.some.inj h, h0]
        exact zero_le
  have hbad : ((BitString.uniformList L).map some).toOuterMeasure {some (List.replicate L false)} =
      ((1 / 2 ^ L : ℝ≥0) : ℝ≥0∞) := by
    rw [PMF.toOuterMeasure_apply_singleton,
      Probability.PMF.map_apply_eq_of_unique _ (a₀ := List.replicate L false) rfl
        fun _ _ h => Option.some.inj h,
      BitString.uniformList,
      Probability.PMF.map_apply_eq_of_unique _ (a₀ := fun _ : Fin L => false) (by simp)
        fun _ _ h => List.ofFn_injective (by simpa using h)]
    simp [PMF.uniformOfFintype_apply, one_div]
  exact (hbad ▸ CloseTo.of_le_off_event {some (List.replicate L false)} hle).symm

/-! ### Elementary stream arithmetic -/

/-- One step of the Blum-Goldwasser stream: emit `bit ^^ listDot mask s.bits` onto the reversed
output accumulator and square `s` modulo `N` via `powMod N s 2`. -/
@[expose] def bgStreamStep (par : ℕ × List Bool) (acc : ℕ × List Bool) (bit : Bool) :
    ℕ × List Bool :=
  (powMod par.1 acc.1 2, (bit ^^ listDot par.2 acc.1.bits) :: acc.2)

/-- Iterated Blum-Goldwasser stream: starting from state `s` and message `m`, returns
`(finalState, maskedBits)` where `finalState` is `s` squared `m.length` times modulo `N` and
`maskedBits[i] = m[i] ^^ listDot mask (s_i.bits)`. -/
@[expose] def bgStream (N : ℕ) (mask : List Bool) (s : ℕ) (m : List Bool) : ℕ × List Bool :=
  let res := m.foldl (bgStreamStep (N, mask)) (s, [])
  (res.1, res.2.reverse)

/-- Validated natural-number Blum-Goldwasser decryption given secret factors `(p, q)` and
ciphertext components `(mask, finalState, ctBits)`: enforces Blum congruence and coprimality
checks (`p % 4 = 3`, `q % 4 = 3`, `Nat.Coprime p q`), canonical mask length `|p * q|` and
non-zeroness, canonical range `1 < finalState < p * q`, coprimality
`Nat.Coprime finalState (p * q)`, and quadratic residuosity modulo `p` and `q`
(`isQuadResidueNat`), returning `none` if any check fails. -/
@[expose] def decryptNat (p q : ℕ) (mask : List Bool) (finalState : ℕ)
    (ctBits : List Bool) : Option (List Bool) :=
  let N := p * q
  if p % 4 == 3 && q % 4 == 3 && Nat.gcd p q == 1 &&
      mask.length == (encNat N).length && mask.any id &&
      decide (1 < finalState ∧ finalState < N) &&
      Nat.gcd finalState N == 1 &&
      isQuadResidueNat p q finalState then
    let t := blumOrder p q
    let u := blumSqrtExp p q
    let v := powMod t u ctBits.length
    let s₁ := powMod N finalState v
    some (bgStream N mask s₁ ctBits).2
  else
    none

private theorem decryptNat_eq_none_iff (p q : ℕ) (mask : List Bool) (finalState : ℕ)
    (ctBits : List Bool) :
    decryptNat p q mask finalState ctBits = none ↔
      ¬ (p % 4 = 3 ∧ q % 4 = 3 ∧ Nat.Coprime p q ∧
        mask.length = (encNat (p * q)).length ∧ mask.any id = true ∧
        1 < finalState ∧ finalState < p * q ∧ Nat.Coprime finalState (p * q) ∧
        isQuadResidueNat p q finalState = true) := by
  dsimp only [decryptNat]
  split_ifs with h
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨hp, hq⟩, hcop⟩, hmlen⟩, hmnz⟩, ⟨h1, hlt⟩⟩, hfcop⟩, hqr⟩
    simp only [false_iff, not_not]
    exact ⟨hp, hq, hcop, hmlen, hmnz, h1, hlt, hfcop, hqr⟩
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    refine ⟨fun _ h' => h ?_, fun _ => rfl⟩
    exact ⟨⟨⟨⟨⟨⟨⟨h'.1, h'.2.1⟩, h'.2.2.1⟩, h'.2.2.2.1⟩, h'.2.2.2.2.1⟩,
      ⟨h'.2.2.2.2.2.1, h'.2.2.2.2.2.2.1⟩⟩, h'.2.2.2.2.2.2.2.1⟩, h'.2.2.2.2.2.2.2.2⟩

/-- `bgStream` on the empty message leaves the state unchanged and outputs `[]`. -/
@[simp]
theorem bgStream_nil (N : ℕ) (mask : List Bool) (s : ℕ) :
    bgStream N mask s [] = (s, []) := by
  rfl

/-- Cons recurrence for `bgStream`. -/
theorem bgStream_cons (N : ℕ) (mask : List Bool) (s : ℕ) (b : Bool) (m : List Bool) :
    bgStream N mask s (b :: m) =
      let rest := bgStream N mask (powMod N s 2) m
      (rest.1, (b ^^ listDot mask s.bits) :: rest.2) := by
  have hfold : ∀ (l : List Bool) (st : ℕ) (acc : List Bool),
      l.foldl (bgStreamStep (N, mask)) (st, acc) =
        let res := l.foldl (bgStreamStep (N, mask)) (st, [])
        (res.1, res.2 ++ acc) := by
    intro l
    induction l with
    | nil =>
      intro st acc
      simp
    | cons x xs ih =>
      intro st acc
      simp only [List.foldl_cons, bgStreamStep]
      rw [ih, ih (powMod N st 2) [x ^^ listDot mask st.bits], List.append_assoc,
        List.singleton_append]
  simp only [bgStream, List.foldl_cons, bgStreamStep]
  rw [hfold m (powMod N s 2) [b ^^ listDot mask s.bits]]
  simp

/-- Length of the output bit list of `bgStream` equals the message length. -/
@[simp]
theorem bgStream_snd_length (N : ℕ) (mask : List Bool) (s : ℕ) (m : List Bool) :
    (bgStream N mask s m).2.length = m.length := by
  induction m generalizing s with
  | nil => rfl
  | cons b m ih =>
    simp only [bgStream_cons, List.length_cons, ih]

/-- `bgStream` on a unit state `s : (ZMod N)ˣ` tracks `bgState N s` and `bgPadBit N mask`. -/
theorem bgStream_eq_bgState {N : ℕ} [NeZero N] (mask : List Bool) (s : (ZMod N)ˣ)
    (m : List Bool) :
    bgStream N mask (s : ZMod N).val m =
      ((bgState N s m.length : ZMod N).val,
        List.ofFn fun i : Fin m.length =>
          xor (m.get i) (bgPadBit N mask (bgState N s i.val))) := by
  have hN0 : N ≠ 0 := NeZero.ne N
  induction m generalizing s with
  | nil =>
    simp [bgStream, bgState]
  | cons b m ih =>
    have hsq : powMod N (s : ZMod N).val 2 = ((s ^ 2 : (ZMod N)ˣ) : ZMod N).val := by
      rw [powMod_of_ne_zero hN0, Units.val_pow_eq_pow_val, ← ZMod.val_natCast, Nat.cast_pow,
        ZMod.natCast_zmod_val]
    have hstep : ∀ j : ℕ, bgState N (s ^ 2) j = bgState N s (j + 1) := fun j => by
      induction j with
      | zero => rfl
      | succ j ihj => simp only [bgState, ihj]
    rw [bgStream_cons, hsq, ih (s ^ 2)]
    refine Prod.ext (by simp only [List.length_cons, hstep]) ?_
    refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_ofFn, bgState, bgPadBit,
        List.get_eq_getElem]
    | succ j =>
      simp only [List.getElem_cons_succ, List.getElem_ofFn, List.get_eq_getElem, hstep]

private theorem bgState_one_shift {N : ℕ} (hN0 : N ≠ 0) [NeZero N] (s₀ : (ZMod N)ˣ) :
    powMod N (s₀ : ZMod N).val 2 = ((bgState N s₀ 1 : (ZMod N)ˣ) : ZMod N).val ∧
      ∀ j : ℕ, bgState N (bgState N s₀ 1) j = bgState N s₀ (j + 1) := by
  refine ⟨?_, fun j => ?_⟩
  · rw [powMod_of_ne_zero hN0, bgState, bgState, Units.val_pow_eq_pow_val, ← ZMod.val_natCast,
      Nat.cast_pow, ZMod.natCast_zmod_val]
  · induction j with
    | zero => rfl
    | succ j ih => exact congrArg (· ^ 2) ih

/-- Under any Blum modulus `N = p * q`, running `bgStream` from `powMod (p * q) r 2` whenever
`powMod (p * q) r 2 ≠ 1` never terminates at `finalState = 1`. -/
theorem bgStream_fst_ne_one {p q : ℕ} (h : IsBlumModulus p q) (mask : List Bool) {r : ℕ}
    (hsq : powMod (p * q) r 2 ≠ 1) (m : List Bool) :
    (bgStream (p * q) mask (powMod (p * q) r 2) m).1 ≠ 1 := by
  have hN0 : p * q ≠ 0 := Nat.mul_ne_zero h.1.1.ne_zero h.2.1.1.ne_zero
  have : NeZero (p * q) := ⟨hN0⟩
  have : Fact (1 < p * q) := ⟨Nat.mul_lt_mul_of_lt_of_lt h.1.1.one_lt h.2.1.1.one_lt⟩
  intro h1
  have hcop : r.Coprime (p * q) := by
    let g := Nat.gcd r (p * q)
    have hgN : g ∣ p * q := Nat.gcd_dvd_right r (p * q)
    have hpow_dvd : ∀ s, g ∣ s → g ∣ powMod (p * q) s 2 := fun s hs => by
      rw [powMod_of_ne_zero hN0]
      exact (Nat.dvd_mod_iff hgN).mpr (dvd_pow hs (by decide))
    have hbg_dvd : ∀ l s, g ∣ s → g ∣ (bgStream (p * q) mask s l).1 := fun l => by
      induction l with
      | nil =>
        intro s hs
        simpa using hs
      | cons b l ih =>
        intro s hs
        rw [bgStream_cons]
        exact ih _ (hpow_dvd s hs)
    exact Nat.eq_one_of_dvd_one (h1 ▸ hbg_dvd m _ (hpow_dvd r (Nat.gcd_dvd_left r (p * q))))
  let u₀ : (ZMod (p * q))ˣ := ZMod.unitOfCoprime r hcop
  have hpow_eq : powMod (p * q) r 2 = powMod (p * q) (u₀ : ZMod (p * q)).val 2 := by
    rw [powMod_of_ne_zero hN0, powMod_of_ne_zero hN0, ZMod.coe_unitOfCoprime, ZMod.val_natCast,
      Nat.pow_mod]
  obtain ⟨hs1, hst⟩ := bgState_one_shift hN0 u₀
  rw [hpow_eq, hs1, bgStream_eq_bgState, hst] at h1
  dsimp only at h1
  have huf : bgState (p * q) u₀ (m.length + 1) = 1 :=
    Units.ext (ZMod.val_injective _ (by rw [h1, Units.val_one, ZMod.val_one]))
  have hrec := bgState_recover_s1 (k := m.length) h u₀
  rw [huf, one_pow] at hrec
  have hval1 := hpow_eq.trans hs1
  rw [← hrec, Units.val_one, ZMod.val_one] at hval1
  exact hsq hval1

/-- Correctness of `decryptNat`: for any Blum modulus `N = p * q`, valid non-zero `|N|`-bit mask,
non-degenerate unit seed `s₀ : (ZMod (p * q))ˣ` (`s₀ ^ 2 ≠ 1`), and message `m : List Bool`,
`decryptNat` returns `some m`. -/
theorem decryptNat_bgStream {p q : ℕ} (h : IsBlumModulus p q) {mask : List Bool}
    (hmask_len : mask.length = (encNat (p * q)).length) (hmask_nz : mask.any id = true)
    {s₀ : (ZMod (p * q))ˣ} (hs₀ : s₀ ^ 2 ≠ 1) (m : List Bool) :
    let res := bgStream (p * q) mask (powMod (p * q) (s₀ : ZMod (p * q)).val 2) m
    decryptNat p q mask res.1 res.2 = some m := by
  have hN0 : p * q ≠ 0 := Nat.mul_ne_zero h.1.1.ne_zero h.2.1.1.ne_zero
  have : NeZero (p * q) := ⟨hN0⟩
  have : Fact (1 < p * q) := ⟨Nat.mul_lt_mul_of_lt_of_lt h.1.1.one_lt h.2.1.1.one_lt⟩
  obtain ⟨hs1, hst⟩ := bgState_one_shift hN0 s₀
  intro res
  set sf : (ZMod (p * q))ˣ := bgState (p * q) s₀ (m.length + 1)
  have hres : res = ((sf : ZMod (p * q)).val,
      List.ofFn fun i : Fin m.length =>
        xor (m.get i) (bgPadBit (p * q) mask (bgState (p * q) s₀ (i.val + 1)))) := by
    simp only [res, hs1, bgStream_eq_bgState, hst, sf]
  have hsf_gt1 : 1 < (sf : ZMod (p * q)).val := by
    have hne0 : (sf : ZMod (p * q)).val ≠ 0 := fun h0 => by
      have hcop := ZMod.val_coe_unit_coprime sf
      rw [h0, Nat.coprime_zero_left] at hcop
      have := h.1.1.one_lt
      have := h.2.1.1.one_lt
      nlinarith
    have hne1 : (sf : ZMod (p * q)).val ≠ 1 := fun h1 => hs₀ (by
      have hrec : sf ^ (blumSqrtExp p q ^ m.length % blumOrder p q) = bgState (p * q) s₀ 1 :=
        bgState_recover_s1 (k := m.length) h s₀
      have hsf1 : sf = 1 :=
        Units.ext (ZMod.val_injective _ (by rw [h1, Units.val_one, ZMod.val_one]))
      rw [hsf1, one_pow] at hrec
      simpa [bgState] using hrec.symm)
    omega
  let hmd : ModulusDesc := ⟨p, q, h.1.1, h.2.1.1, h.2.2,
    by grind [h.1.1.two_le, h.1.2], by grind [h.2.1.1.two_le, h.2.1.2]⟩
  have hqr : isQuadResidueNat p q (sf : ZMod (p * q)).val = true := by
    have hsq : IsSquare sf := ⟨bgState (p * q) s₀ m.length, by simp [sf, bgState, sq]⟩
    simpa [hmd, hsq] using isQuadResidueNat_unit_eq hmd sf
  have hrec : powMod (p * q) (sf : ZMod (p * q)).val
      (powMod (blumOrder p q) (blumSqrtExp p q) m.length) =
      ((bgState (p * q) s₀ 1 : (ZMod (p * q))ˣ) : ZMod (p * q)).val := by
    rw [powMod_of_ne_zero (blum_sq_inv_explicit h).1.pos.ne', powMod_of_ne_zero hN0,
      ← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val,
      bgState_recover_s1 h s₀]
  have hguard : (p % 4 == 3 && q % 4 == 3 && Nat.gcd p q == 1 &&
      mask.length == (encNat (p * q)).length && mask.any id &&
      decide (1 < (sf : ZMod (p * q)).val ∧ (sf : ZMod (p * q)).val < p * q) &&
      Nat.gcd (sf : ZMod (p * q)).val (p * q) == 1 &&
      isQuadResidueNat p q (sf : ZMod (p * q)).val) = true := by
    simp [h.1.2, h.2.1.2, (Nat.coprime_primes h.1.1 h.2.1.1).mpr h.2.2, hmask_len, hmask_nz,
      hsf_gt1, sf.val.val_lt, ZMod.val_coe_unit_coprime sf, hqr]
  simp only [decryptNat, hres, hguard, ↓reduceIte, List.length_ofFn, hrec, bgStream_eq_bgState, hst]
  refine congrArg some (List.ext_getElem (by simp) fun j hj1 hj2 => ?_)
  simp only [List.getElem_ofFn, List.get_eq_getElem, Fin.val_cast]
  cases m[j] <;> cases bgPadBit (p * q) mask (bgState (p * q) s₀ (j + 1)) <;> rfl

/-! ### The scheme on binary words -/

/-- Key generation for the Goldreich-Levin Blum-Goldwasser variant over a Blum-modulus generator
`gen`: draw `d ← gen n` and output public key `N = d.p * d.q` and secret key `⟨d.p, d.q⟩`. -/
@[expose] noncomputable def keyGen (gen : ℕ → ProbComp BlumDesc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let d ← gen n
  return (encNat d.modulus, encProd encNat encNat (d.p, d.q))

/-- Validated encryption for the Goldreich-Levin Blum-Goldwasser variant of `m : List Bool` under
public key `pk = encNat N`: validate `isValidBlumPublicKey pk`, sample a genuine non-degenerate unit
seed `s₀ ← sampleSeed n N` and non-zero `|N|`-bit mask `mask ← sampleMask n |N|` (failing closed
to `[]` on invalid public key or exhausted trials), run `bgStream N mask (powMod N s₀ 2) m`, and
encode `(mask, finalState, ctBits)`. -/
@[expose] noncomputable def encrypt (n : ℕ) (pk : List Bool) (m : List Bool) :
    ProbComp (List Bool) := do
  if isValidBlumPublicKey pk then
    let N := ofBits pk
    let seed? ← sampleSeed n N
    let mask? ← sampleMask n (encNat N).length
    match seed? with
    | none => return []
    | some s₀ =>
      match mask? with
      | none => return []
      | some mask =>
        let res := bgStream N mask (powMod N s₀ 2) m
        return encProd encBits (encProd encNat encBits) (mask, res.1, res.2)
  else
    return []

/-- Validated decryption for the Goldreich-Levin Blum-Goldwasser variant of
`ct = ⟨mask, ⟨finalState, ctBits⟩⟩` under secret key `sk = ⟨p, q⟩`: enforces canonical `encProd`
framing on `sk` and `ct` before delegating to `decryptNat`. -/
@[expose] def decrypt (sk ct : List Bool) : Option (List Bool) :=
  let p := ofBits (undelimit sk)
  let q := ofBits (dropDelimited sk)
  let mask := undelimit ct
  let rest := dropDelimited ct
  let finalState := ofBits (undelimit rest)
  let ctBits := dropDelimited rest
  if (encProd encNat encNat (p, q) == sk) &&
      (encProd encBits (encProd encNat encBits) (mask, finalState, ctBits) == ct) then
    decryptNat p q mask finalState ctBits
  else
    none

/-- Malformed public keys always fail closed to `pure []` under `encrypt`. -/
@[simp]
theorem encrypt_eq_pure_nil_of_not_isValidBlumPublicKey {n : ℕ} {pk : List Bool}
    (hpk : isValidBlumPublicKey pk = false) (m : List Bool) :
    encrypt n pk m = pure [] := by
  simp [encrypt, hpk]

/-- Exact rejection characterization for word-level `decrypt`. -/
theorem decrypt_eq_none_iff (sk ct : List Bool) :
    decrypt sk ct = none ↔
      let p := ofBits (undelimit sk)
      let q := ofBits (dropDelimited sk)
      let mask := undelimit ct
      let rest := dropDelimited ct
      let finalState := ofBits (undelimit rest)
      let ctBits := dropDelimited rest
      ¬ (encProd encNat encNat (p, q) = sk ∧
        encProd encBits (encProd encNat encBits) (mask, finalState, ctBits) = ct ∧
        p % 4 = 3 ∧ q % 4 = 3 ∧ Nat.Coprime p q ∧
        mask.length = (encNat (p * q)).length ∧ mask.any id = true ∧
        1 < finalState ∧ finalState < p * q ∧ Nat.Coprime finalState (p * q) ∧
        isQuadResidueNat p q finalState = true) := by
  dsimp only [decrypt]
  split_ifs with h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [decryptNat_eq_none_iff]
    simp only [h.1, h.2, true_and]
  · simp only [Bool.and_eq_true, beq_iff_eq, not_and] at h
    exact ⟨fun _ h' => h h'.1 h'.2.1, fun _ => rfl⟩

/-- Decryption rejects the empty ciphertext `[]`. -/
@[simp]
theorem decrypt_nil (sk : List Bool) : decrypt sk [] = none := by
  rw [decrypt_eq_none_iff]
  dsimp only
  intro h
  have hlen := congrArg List.length h.2.1
  rw [length_encProd] at hlen
  simp at hlen

/-! ### Polynomial-time and strict-PPT certificates -/

/-- Length bound on the accumulator of `bgStream`: the state stays below `max s N` and the
accumulated bit list grows by one bit per iteration. -/
private theorem bgStream_foldl_length_le (N : ℕ) (mask : List Bool) (s : ℕ) (m : List Bool) :
    ∀ i ≤ m.length,
      (encProd encNat encBits ((m.take i).foldl (bgStreamStep (N, mask)) (s, []))).length ≤
        2 * ((encNat s).length + (encNat N).length + 1) + 2 + m.length := by
  intro i hi
  have hval : ∀ (l : List Bool),
      (encNat (l.foldl (bgStreamStep (N, mask)) (s, [])).1).length ≤
        (encNat s).length + (encNat N).length + 1 := by
    intro l
    cases l using List.reverseRecOn with
    | nil =>
      simp
      omega
    | append_singleton l b =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, bgStreamStep]
      by_cases hN : N = 0
      · simp [powMod, hN, encNat_apply]
      · have hle : powMod N (l.foldl (bgStreamStep (N, mask)) (s, [])).1 2 ≤ N := by
          rw [powMod_of_ne_zero hN]
          exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hN)).le
        have hsz : (encNat (powMod N (l.foldl (bgStreamStep (N, mask)) (s, [])).1 2)).length ≤
            (encNat N).length := by
          simp only [encNat_apply, Nat.size_eq_bits_len]
          exact Nat.size_le_size hle
        dsimp only
        omega
  have hlen : ((m.take i).foldl (bgStreamStep (N, mask)) (s, [])).2.length = i := by
    have haux : ∀ (l : List Bool),
        (l.foldl (bgStreamStep (N, mask)) (s, [])).2.length = l.length := by
      intro l
      induction l using List.reverseRecOn with
      | nil => rfl
      | append_singleton l b ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, bgStreamStep]
        simp [ih]
    rw [haux, List.length_take, Nat.min_eq_left hi]
  rw [length_encProd, encBits_apply, hlen]
  have hv := hval (m.take i)
  omega

attribute [local fun_prop] computableInPolyTime_powMod computableInPolyTime_isQuadResidueNat
  ComputableInPolyTime.binary_sub' ComputableInPolyTime.binary_mul'
  ComputableInPolyTime.binary_gcd'

/-- `bgStream` is computable in polynomial time for arbitrary message bit lists. -/
theorem computableInPolyTime_bgStream {α : Type} {input : α ↪ List Bool}
    {N s : α → ℕ} {mask m : α → List Bool}
    (hN : ComputableInPolyTime N input encNat)
    (hmask : ComputableInPolyTime mask input encBits)
    (hs : ComputableInPolyTime s input encNat)
    (hm : ComputableInPolyTime m input encBits) :
    ComputableInPolyTime (fun a => bgStream (N a) (mask a) (s a) (m a))
      input (encProd encNat encBits) := by
  let EP := encProd encNat encBits
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (ℕ × List Bool)) × Bool =>
        bgStreamStep q.1.1 q.1.2 q.2) (encProd (encProd EP EP) encBool) EP := by
    have _ := ComputableInPolyTime.bool_xor
    realize_ppt [bgStreamStep]
  have hfold := ComputableInPolyTime.foldlWith (encP := EP) (encA := encBool) (encL := encBits)
    (encB := EP) (hN.prod hmask) hm (hs.prod (.const [])) hstep
    (B := fun a => 2 * ((encNat (s a)).length + (encNat (N a)).length + 1) + 2 + (m a).length)
    (by growth_poly)
    (fun a i hi => bgStream_foldl_length_le (N a) (mask a) (s a) (m a) i hi)
  exact hfold.fst'.prod (ComputableInPolyTime.bitsReverse.comp hfold.snd')

private theorem isPPTOn_sampleSeed {α : Type} {input : α ↪ List Bool} {n N : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hN : ComputableInPolyTime N input encNat) :
    IsPPTOn input (encSilentOption encNat) (fun a => sampleSeed (n a) (N a)) := by
  have _ : ComputableInPolyTime (fun a => (encNat (N a) : List Bool)) input encBits :=
    hN.encoding_comp
  refine isPPTOn_sampleSeededTrials (by realize_ppt) (by realize_ppt [natPredRejectionSpec]) ?_
  refine ComputableInPolyTime.ite (by realize_ppt) ?_ (.const none)
  exact ComputableInPolyTime.ite (by realize_ppt [isValidSeed])
    ((ComputableInPolyTime.optionSome encNat).comp (by realize_ppt)) (.const none)

private theorem isPPTOn_sampleMask {α : Type} {input : α ↪ List Bool} {n L : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hL : ComputableInPolyTime L input encUnary) :
    IsPPTOn input (encSilentOption encBits) (fun a => sampleMask (n a) (L a)) := by
  refine isPPTOn_sampleSeededTrials (by realize_ppt) hL ?_
  exact ComputableInPolyTime.ite (by realize_ppt)
    ((ComputableInPolyTime.optionSome encBits).comp (by realize_ppt)) (.const none)

attribute [local fun_prop] computableInPolyTime_bgStream isPPTOn_sampleSeed isPPTOn_sampleMask

private theorem computableInPolyTime_decryptNat {α : Type} {input : α ↪ List Bool}
    {p q finalState : α → ℕ} {mask ctBits : α → List Bool}
    (hp : ComputableInPolyTime p input encNat) (hq : ComputableInPolyTime q input encNat)
    (hmask : ComputableInPolyTime mask input encBits)
    (hfs : ComputableInPolyTime finalState input encNat)
    (hct : ComputableInPolyTime ctBits input encBits) :
    ComputableInPolyTime (fun a => decryptNat (p a) (q a) (mask a) (finalState a) (ctBits a))
      input (encSilentOption encBits) := by
  have _ : ComputableInPolyTime (fun p : ℕ × ℕ => blumOrder p.1 p.2)
      (encProd encNat encNat) encNat := by realize_ppt [blumOrder]
  have _ : ComputableInPolyTime (fun p : ℕ × ℕ => blumSqrtExp p.1 p.2)
      (encProd encNat encNat) encNat := by realize_ppt [blumSqrtExp]
  have hmul : ComputableInPolyTime (fun a => p a * q a) input encNat := by realize_ppt
  have _ : ComputableInPolyTime (fun a => (encNat (p a * q a) : List Bool)) input encBits :=
    hmul.encoding_comp
  have hcond : ComputableInPolyTime (fun a =>
      (p a % 4 == 3 && q a % 4 == 3 && Nat.gcd (p a) (q a) == 1 &&
        (mask a).length == (encNat (p a * q a)).length && (mask a).any id &&
        decide (1 < finalState a ∧ finalState a < p a * q a) &&
        Nat.gcd (finalState a) (p a * q a) == 1 &&
        isQuadResidueNat (p a) (q a) (finalState a))) input encBool := by
    realize_ppt
  have hbody : ComputableInPolyTime (fun a =>
      some (bgStream (p a * q a) (mask a)
        (powMod (p a * q a) (finalState a)
          (powMod (blumOrder (p a) (q a)) (blumSqrtExp (p a) (q a)) (ctBits a).length))
        (ctBits a)).2) input (encSilentOption encBits) := by
    realize_ppt
  exact ComputableInPolyTime.ite hcond hbody (.const none)

/-- `keyGen gen` is uniform strict PPT whenever `gen` is. -/
theorem isPPTOn_keyGen {gen : ℕ → ProbComp BlumDesc}
    (hgen : IsPPTOn encUnary encBlumDesc gen) :
    IsPPTOn encUnary (encProd encBits encBits) (keyGen gen) := by
  have := computableInPolyTime_blumDesc_pair
  realize_ppt [keyGen, BlumDesc.modulus]

/-- `encrypt` is uniform strict PPT over arbitrary bit-word messages. -/
theorem isPPTOn_encrypt :
    IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun ⟨n, pk, m⟩ => encrypt n pk m) := by
  have _ := ComputableInPolyTime.bitsToNat
  have hof : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => ofBits x.2.1)
      (encProd encUnary (encProd encBits encBits)) encNat := by realize_ppt
  have _ : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => (encNat (ofBits x.2.1) : List Bool))
      (encProd encUnary (encProd encBits encBits)) encBits := hof.encoding_comp
  realize_ppt [encrypt, isValidBlumPublicKey]

/-- `decrypt` is computable in polynomial time. -/
theorem computableInPolyTime_decrypt :
    ComputableInPolyTime (fun ⟨sk, ct⟩ => decrypt sk ct)
      (encProd encBits encBits) (encSilentOption encBits) := by
  have _ := ComputableInPolyTime.bitsToNat
  have hp : ComputableInPolyTime (fun x : List Bool × List Bool => ofBits (undelimit x.1))
      (encProd encBits encBits) encNat := by realize_ppt
  have hq : ComputableInPolyTime (fun x : List Bool × List Bool => ofBits (dropDelimited x.1))
      (encProd encBits encBits) encNat := by realize_ppt
  have hmask : ComputableInPolyTime (fun x : List Bool × List Bool => undelimit x.2)
      (encProd encBits encBits) encBits := by realize_ppt
  have hfs : ComputableInPolyTime
      (fun x : List Bool × List Bool => ofBits (undelimit (dropDelimited x.2)))
      (encProd encBits encBits) encNat := by realize_ppt
  have hctb : ComputableInPolyTime
      (fun x : List Bool × List Bool => dropDelimited (dropDelimited x.2))
      (encProd encBits encBits) encBits := by realize_ppt
  have hsk : ComputableInPolyTime
      (fun x : List Bool × List Bool =>
        (encProd encNat encNat (ofBits (undelimit x.1), ofBits (dropDelimited x.1)) : List Bool))
      (encProd encBits encBits) encBits := (hp.prod hq).encoding_comp
  have hct : ComputableInPolyTime
      (fun x : List Bool × List Bool =>
        (encProd encBits (encProd encNat encBits)
          (undelimit x.2, ofBits (undelimit (dropDelimited x.2)),
            dropDelimited (dropDelimited x.2)) : List Bool))
      (encProd encBits encBits) encBits := (hmask.prod (hfs.prod hctb)).encoding_comp
  have hcond : ComputableInPolyTime
      (fun x : List Bool × List Bool =>
        (encProd encNat encNat (ofBits (undelimit x.1), ofBits (dropDelimited x.1)) == x.1) &&
        (encProd encBits (encProd encNat encBits)
          (undelimit x.2, ofBits (undelimit (dropDelimited x.2)),
            dropDelimited (dropDelimited x.2)) == x.2))
      (encProd encBits encBits) encBool :=
    (hsk.beq (ComputableInPolyTime.fst encBits encBits)).bool_and'
      (hct.beq (ComputableInPolyTime.snd encBits encBits))
  exact ComputableInPolyTime.ite hcond (computableInPolyTime_decryptNat hp hq hmask hfs hctb)
    (.const none)

/-! ### Correctness and exponential abort bound -/

/-- Key pairs in the support of `keyGen gen n` come from a valid `BlumDesc`. -/
theorem exists_of_mem_support_keyGen {gen : ℕ → ProbComp BlumDesc} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) :
    ∃ d : BlumDesc, keys = (encNat d.modulus, encProd encNat encNat (d.p, d.q)) := by
  simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hkeys
  obtain ⟨d, _, rfl⟩ := hkeys
  exact ⟨d, rfl⟩

/-- Non-empty ciphertexts in the support of `encrypt n (encNat N) m` arise from a genuine
non-degenerate unit seed `r` (`r < N`, `r.Coprime N`, `powMod N r 2 ≠ 1`) and a non-zero `|N|`-bit
mask `mask`. -/
theorem exists_of_mem_support_encrypt {n N : ℕ} {m ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n (encNat N) m)).support) (hne : ct ≠ []) :
    ∃ (r : ℕ) (mask : List Bool),
      r < N ∧ r.Coprime N ∧ powMod N r 2 ≠ 1 ∧
      mask.length = (encNat N).length ∧ mask.any id = true ∧
      let res := bgStream N mask (powMod N r 2) m
      ct = encProd encBits (encProd encNat encBits) (mask, res.1, res.2) := by
  unfold encrypt at hct
  by_cases hpk : isValidBlumPublicKey (encNat N) = true
  · simp only [hpk, ↓reduceIte, ofBits_encNat, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hct
    obtain ⟨seed?, hseed, mask?, hmask, hct⟩ := hct
    cases seed? with
    | none =>
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
      exact absurd hct hne
    | some r =>
      cases mask? with
      | none =>
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
        exact absurd hct hne
      | some mask =>
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
        rw [sampleSeed, ProbComp.eval_sampleSeededTrials, BlockRejectionSpec.runTrials,
          PMF.mem_support_map_iff] at hseed
        obtain ⟨bits, _, hbits⟩ := hseed
        have hvs := pred_of_decodeTrials_natPredRejectionSpec_eq_some hbits
        simp only [isValidSeed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
          ne_eq] at hvs
        rw [sampleMask, ProbComp.eval_sampleSeededTrials, PMF.mem_support_iff,
          BlockRejectionSpec.runTrials_some] at hmask
        have hsingle : (maskSpec (encNat N).length).singleLaw (some mask) ≠ 0 :=
          left_ne_zero_of_mul hmask
        rw [← PMF.mem_support_iff, BlockRejectionSpec.singleLaw, PMF.mem_support_map_iff] at hsingle
        obtain ⟨bs, hbs, hbe⟩ := hsingle
        dsimp only [maskSpec] at hbe
        split_ifs at hbe with hnz
        cases hbe
        exact ⟨r, mask, hvs.1.1, hvs.1.2, hvs.2,
          BitString.length_of_mem_support_uniformList hbs, hnz, hct⟩
  · simp only [hpk, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hct
    exact absurd hct hne

/-- Correctness of the word-level Goldreich-Levin Blum-Goldwasser variant: for every key pair in
the support of `keyGen gen n`, every bit-word message `m`, and every non-aborted ciphertext
`ct ≠ []` in the support of `encrypt n pk m`, decryption returns `some m`. -/
theorem decrypt_encrypt {gen : ℕ → ProbComp BlumDesc} {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) (m : List Bool)
    {ct : List Bool} (hct : ct ∈ (ProbComp.eval (encrypt n keys.1 m)).support) (hne : ct ≠ []) :
    decrypt keys.2 ct = some m := by
  obtain ⟨d, hk⟩ := exists_of_mem_support_keyGen hkeys
  simp only [hk] at hct ⊢
  obtain ⟨r, mask, hr_lt, hr_cop, hr_sq, hmlen, hmnz, hct_eq⟩ :=
    exists_of_mem_support_encrypt hct hne
  have hblum : IsBlumModulus d.p d.q := ⟨⟨d.hp, d.hp3⟩, ⟨d.hq, d.hq3⟩, d.hpq⟩
  have hN0 : d.modulus ≠ 0 := d.modulus_pos.ne'
  have : NeZero (d.p * d.q) := ⟨hN0⟩
  have : Fact (1 < d.p * d.q) := ⟨lt_of_lt_of_le (by decide) d.twentyOne_le_modulus⟩
  let s₀ : (ZMod (d.p * d.q))ˣ := ZMod.unitOfCoprime r hr_cop
  have hs₀_val : (s₀ : ZMod (d.p * d.q)).val = r := by
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt]
  have hs₀_sq : s₀ ^ 2 ≠ 1 := fun h1 => hr_sq (by
    rw [powMod_of_ne_zero hN0, ← hs₀_val, ← ZMod.val_natCast, Nat.cast_pow,
      ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val, h1, Units.val_one, ZMod.val_one])
  rw [hct_eq]
  dsimp only [decrypt]
  simp only [undelimit_encProd, dropDelimited_encProd, ofBits_encNat, encBits_apply,
    beq_self_eq_true, Bool.and_self, ↓reduceIte, ← hs₀_val]
  exact decryptNat_bgStream hblum hmlen hmnz hs₀_sq m

/-- Encryption under any honest Blum modulus `d : BlumDesc` aborts (`[]`) with probability at most
`1 / 2 ^ (n + 2)`. -/
theorem encrypt_abort_prob_le (d : BlumDesc) (n : ℕ) (m : List Bool) :
    Game.succProbability ((ProbComp.eval (encrypt n (encNat d.modulus) m)).map (· == [])) ≤
      1 / 2 ^ (n + 2) := by
  have hW5 : 5 ≤ (encNat d.modulus).length := by
    have h21 := d.twentyOne_le_modulus
    simp only [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.lt_size.mpr (by omega : 2 ^ 4 ≤ d.modulus)
  have hsplit : (ProbComp.eval (encrypt n (encNat d.modulus) m)).map (· == []) =
      (ProbComp.eval (sampleSeed n d.modulus)).bind fun seed? =>
        (ProbComp.eval (sampleMask n (encNat d.modulus).length)).bind fun mask? =>
          PMF.pure (seed?.isNone || mask?.isNone) := by
    simp only [encrypt, isValidBlumPublicKey_encNat_modulus, ↓reduceIte, ofBits_encNat,
      ProbComp.eval_bind, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun seed? =>
      congrArg (PMF.bind _) (funext fun mask? => ?_))
    cases seed? with
    | none => simp
    | some s₀ =>
      cases mask? with
      | none => simp
      | some mask =>
        simp only [ProbComp.eval_pure, PMF.pure_map, Option.isNone_some, Bool.or_self]
        exact congrArg PMF.pure (beq_false_of_ne (by cases mask <;> simp [encProd_apply, delimit]))
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, hsplit, PMF.bind_apply,
    tsum_option_eq]
  have hnone : ((ProbComp.eval (sampleMask n (encNat d.modulus).length)).bind fun mask? =>
      PMF.pure (Option.isNone (none : Option ℕ) || mask?.isNone)) true = 1 := by
    simp [PMF.bind_const]
  have hsome (s₀ : ℕ) : ((ProbComp.eval (sampleMask n (encNat d.modulus).length)).bind
      fun mask? => PMF.pure (Option.isNone (some s₀) || mask?.isNone)) true =
      ProbComp.eval (sampleMask n (encNat d.modulus).length) none := by
    rw [PMF.bind_apply, tsum_option_eq]
    simp
  simp_rw [hnone, hsome, mul_one, ENNReal.tsum_mul_right]
  have hle1 : (∑' s₀ : ℕ, ProbComp.eval (sampleSeed n d.modulus) (some s₀)) ≤ 1 := by
    have hsum := (ProbComp.eval (sampleSeed n d.modulus)).tsum_coe
    rw [tsum_option_eq] at hsum
    exact (le_add_of_nonneg_left zero_le).trans_eq hsum
  have hseed : ProbComp.eval (sampleSeed n d.modulus) none ≤
      ((1 / 2 ^ (n + 3) : ℝ≥0) : ℝ≥0∞) := by
    rw [sampleSeed, ProbComp.eval_sampleSeededTrials, BlockRejectionSpec.runTrials_none]
    exact rejectProb_seedSpec_pow_le d n
  have hmask : ProbComp.eval (sampleMask n (encNat d.modulus).length) none ≤
      ((1 / 2 ^ (n + 3) : ℝ≥0) : ℝ≥0∞) := by
    rw [sampleMask, ProbComp.eval_sampleSeededTrials, BlockRejectionSpec.runTrials_none]
    exact rejectProb_maskSpec_pow_le hW5 n
  calc _ ≤ ProbComp.eval (sampleSeed n d.modulus) none +
        1 * ProbComp.eval (sampleMask n (encNat d.modulus).length) none := by gcongr
    _ ≤ ((1 / 2 ^ (n + 3) : ℝ≥0) : ℝ≥0∞) + ((1 / 2 ^ (n + 3) : ℝ≥0) : ℝ≥0∞) := by
        rw [one_mul]
        exact add_le_add hseed hmask
    _ = ((1 / 2 ^ (n + 2) : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.coe_add]
        exact congrArg ENNReal.ofNNReal (by
          rw [show n + 3 = (n + 2) + 1 by omega, pow_succ]
          ring)

end Cslib.Crypto.BlumGoldwasser
