/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Computational.HigherResiduosity
public import CslibFrontier.Languages.Probabilistic.RejectionSampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.RejectionSampling
import CslibFrontier.Crypto.Computational.NaccacheStern.Concrete
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.Filter
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT

/-!
# Naccache–Stern encryption on binary words and IND-CPA security step

The probabilistic Naccache–Stern public-key encryption scheme on binary words (after Naccache and
Stern, CCS 1998), built over valid key descriptors (`NaccacheStern.KeyDesc`), together with an
asymptotic IND-CPA security step (`Encryption.INDCPAOn`) under the library's novel decisional
higher-residuosity assumption (`HigherResiduosityHard`).

On every valid key tuple `(modulus, sigma, genVal)` and coprime challenge `challenge`, the
certified word distinguisher `hrDistinguisher A bit n` directly invokes the fixed-modulus typed
reduction `nsCpaToSigmaRes` of `CslibFrontier/Crypto/Computational/NaccacheStern/Concrete.lean`,
so `eval_nsSigmaResRandomGame_nsCpaToSigmaRes` discharges the random-world hop directly.

## Scope and honest caveats

* `keyGen` wraps an abstract caller-supplied descriptor generator `gen : ℕ → ProbComp KeyDesc`;
  exhibiting a concrete PPT generator meeting the prime-size hypothesis `hsize` of
  `HigherResiduosityHard.indcpaOn`, certifying polynomial-time decryption (`decryptDesc`), and
  primary-source theorem-level registration remain tracked in `#5293`.
* `HigherResiduosityHard` is a novel assumption in this library (no local cited source states this
  exact `(N, σ, gVal)` distinguishing game over an arbitrary `setup : ℕ → PMF KeyDesc`).
* Encryption validates canonical public-key framing and bounds (`isValidNaccacheSternPK`) plus
  message range (`m < pkSigma pk`), samples nontrivial unit randomness (`1 < r < N` coprime to `N`)
  via capped block rejection (`sampleNontrivialUnit`, failing closed to `[]` with probability at
  most `1 / 2 ^ (n + 1)` rather than clamping non-units to `1`), and `decryptDesc` enforces
  canonical binary encoding, modulus range, and coprimality on ciphertexts.

## Main definitions

* `Cslib.Crypto.NaccacheStern.isValidNaccacheSternPK`: canonical public-key framing and parameter
  validator.
* `Cslib.Crypto.NaccacheStern.validMessages`: message-pair admissibility
  (`isValidNaccacheSternPK pk` and `m₀ < σ ∧ m₁ < σ`).
* `Cslib.Crypto.NaccacheStern.isValidNontrivialUnit`,
  `Cslib.Crypto.NaccacheStern.sampleNontrivialUnit`: acceptance predicate and `6 * (n + 1)`-trial
  capped strict-PPT rejection sampler for nontrivial units modulo `N`.
* `Cslib.Crypto.NaccacheStern.keyGen`, `Cslib.Crypto.NaccacheStern.encrypt`,
  `Cslib.Crypto.NaccacheStern.decryptDesc`: key generation, encryption, and validated decryption
  over words.
* `Cslib.Crypto.NaccacheStern.hrDistinguisher`: explicit uniform strict PPT reduction from
  IND-CPA distinguishing to `HigherResiduosityHard`.

## Main results

* `Cslib.Crypto.NaccacheStern.isPPTOn_keyGen`, `Cslib.Crypto.NaccacheStern.isPPTOn_encrypt`,
  `Cslib.Crypto.NaccacheStern.isPPTOn_hrDistinguisher`: uniform strict PPT certificates.
* `Cslib.Crypto.NaccacheStern.isValidNaccacheSternPK_encPK`,
  `Cslib.Crypto.NaccacheStern.encrypt_eq_pure_nil_of_invalid`,
  `Cslib.Crypto.NaccacheStern.decryptDesc_eq_none_of_not_canonical`: key/message fail-closed and
  canonical ciphertext rejection properties.
* `Cslib.Crypto.NaccacheStern.decryptDesc_encrypt`,
  `Cslib.Crypto.NaccacheStern.encrypt_abort_prob_le`,
  `Cslib.Crypto.NaccacheStern.closeTo_sampleNontrivialUnit`: decryption correctness on non-aborting
  ciphertexts, exponential abort bound, and statistical closeness of `sampleNontrivialUnit` to
  uniform units.
* `Cslib.Crypto.NaccacheStern.HigherResiduosityHard.indcpaOn`: asymptotic IND-CPA security step for
  Naccache–Stern encryption under `HigherResiduosityHard` when key primes eventually have at least
  `n` bits.
-/

public section

namespace Cslib.Crypto.NaccacheStern

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Crypto.Encryption

/-! ### Public-key projections, validation, and scheme algorithms -/

/-- Modulus `N` extracted from an encoded Naccache–Stern public key `pk`. -/
@[expose] def pkModulus (pk : List Bool) : ℕ := ofBits (undelimit pk)

/-- Message modulus `σ` extracted from an encoded Naccache–Stern public key `pk`. -/
@[expose] def pkSigma (pk : List Bool) : ℕ := ofBits (undelimit (dropDelimited pk))

/-- Generator `gVal` extracted from an encoded Naccache–Stern public key `pk`. -/
@[expose] def pkGen (pk : List Bool) : ℕ := ofBits (dropDelimited (dropDelimited pk))

theorem pkModulus_encPK (N σ gVal : ℕ) : pkModulus (encPK (N, σ, gVal)) = N := by
  simp [pkModulus, encPK]

theorem pkSigma_encPK (N σ gVal : ℕ) : pkSigma (encPK (N, σ, gVal)) = σ := by
  simp [pkSigma, encPK]

theorem pkGen_encPK (N σ gVal : ℕ) : pkGen (encPK (N, σ, gVal)) = gVal := by
  simp [pkGen, encPK]

/-- Canonical public-key validator for Naccache–Stern encryption: enforces canonical `encPK`
round-trip framing, `2 < N`, `0 < σ < N`, `gVal < N`, and `Nat.gcd gVal N = 1` (which together
with `2 < N` implies `0 < gVal`). -/
@[expose] def isValidNaccacheSternPK (pk : List Bool) : Bool :=
  let N := pkModulus pk
  let σ := pkSigma pk
  let gVal := pkGen pk
  (encPK (N, σ, gVal) == pk) &&
    decide (2 < N ∧ 0 < σ ∧ σ < N ∧ gVal < N ∧ Nat.gcd gVal N = 1)

/-- Every valid key descriptor `d : KeyDesc` produces a canonically valid encoded public key. -/
theorem isValidNaccacheSternPK_encPK (d : KeyDesc) :
    isValidNaccacheSternPK (encPK (d.modulus, d.sigma, d.gVal)) = true := by
  have hk := d.validKey
  have hp := hk.p_prime.two_le
  have hq := hk.q_prime.two_le
  have hne := hk.p_ne_q
  have h2N : 2 < d.modulus := by
    unfold KeyDesc.modulus
    nlinarith
  have hσ_pos : 0 < d.sigma := msgModulus_pos fun i => (hk.s_prime i).pos
  have htot_pos : 0 < d.totient := Nat.mul_pos (by omega) (by omega)
  have hσ_lt : d.sigma < d.modulus := by
    have hle : d.sigma ≤ d.totient := Nat.le_of_dvd htot_pos hk.sigma_dvd_totient
    unfold KeyDesc.totient totientVal at hle
    unfold KeyDesc.modulus
    exact lt_of_le_of_lt hle (Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega))
  simp only [isValidNaccacheSternPK, pkModulus_encPK, pkSigma_encPK, pkGen_encPK,
    beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
  exact ⟨h2N, hσ_pos, hσ_lt, d.g_lt, d.g_coprime⟩

/-- Challenge-pair admissibility for Naccache–Stern IND-CPA: `pk` is canonically valid and both
messages lie below `pkSigma pk`. -/
@[expose] def validMessages (_ : ℕ) (pk : List Bool) (m₀ m₁ : ℕ) : Bool :=
  isValidNaccacheSternPK pk && decide (m₀ < pkSigma pk ∧ m₁ < pkSigma pk)

/-- Naccache–Stern ciphertext formula `g ^ m * r ^ σ mod N` computed with `powMod`. -/
@[expose] def ciphertext (N σ gVal m r : ℕ) : ℕ :=
  powMod N gVal m * powMod N r σ % N

/-- Acceptance predicate for nontrivial unit randomness modulo `N`: accepts `1 < r < N` coprime
to `N` (rejecting `0`, `1`, out-of-range residues, and non-units). -/
@[expose] def isValidNontrivialUnit (N r : ℕ) : Bool :=
  decide (1 < r ∧ r < N ∧ Nat.gcd r N = 1)

/-- Capped strict-PPT rejection sampler for nontrivial units modulo `N`: runs `6 * (n + 1)`
independent `(encNat N).length`-bit fair-coin trials of `natPredRejectionSpec`, returning `some r`
on acceptance and `none` on exhaustion. -/
@[expose] noncomputable def sampleNontrivialUnit (n N : ℕ) : ProbComp (Option ℕ) :=
  ProbComp.sampleSeededTrials
    (natPredRejectionSpec (encNat N).length (isValidNontrivialUnit N)) (6 * (n + 1))

/-- Naccache–Stern key generation over a descriptor generator `gen`: draw `d ← gen n` and output
`pk = encPK (d.modulus, d.sigma, d.gVal)` and `sk = encKeyDesc d`. -/
@[expose] noncomputable def keyGen (gen : ℕ → ProbComp KeyDesc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let d ← gen n
  return (encPK (d.modulus, d.sigma, d.gVal), encKeyDesc d)

/-- Naccache–Stern probabilistic encryption of `m` under `pk`: validates `isValidNaccacheSternPK pk`
and `m < pkSigma pk` (failing closed to `pure []` otherwise), samples a nontrivial unit
`r ← sampleNontrivialUnit n N` (failing closed to `pure []` on trial exhaustion), and outputs
`encNat (ciphertext N σ gVal m r)`. -/
@[expose] noncomputable def encrypt (n : ℕ) (pk : List Bool) (m : ℕ) : ProbComp (List Bool) :=
  if isValidNaccacheSternPK pk && decide (m < pkSigma pk) then do
    let N := pkModulus pk
    let r? ← sampleNontrivialUnit n N
    if r?.isSome then
      return encNat (ciphertext N (pkSigma pk) (pkGen pk) m (r?.getD 0))
    else
      return []
  else
    pure []

/-- Decryption of a binary ciphertext word `ct` using a key descriptor `d`: enforces canonical
binary encoding `encNat (ofBits ct) = ct`, canonical range `ofBits ct < d.modulus`, and coprimality
`Nat.Coprime (ofBits ct) d.modulus`, returning `none` otherwise. -/
@[expose] def decryptDesc (d : KeyDesc) (ct : List Bool) : Option ℕ :=
  let c := ofBits ct
  if hc : encNat c = ct ∧ c < d.modulus ∧ Nat.Coprime c d.modulus then
    dec d.p d.q (listFactors d.s) d.gen (ZMod.unitOfCoprime c hc.2.2)
  else
    none

/-! ### Efficiency certificates -/

private theorem computableInPolyTime_encPK :
    ComputableInPolyTime (fun t => encPK t)
      (encProd encNat (encProd encNat encNat)) encBits :=
  ComputableInPolyTime.id'.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_isValidNaccacheSternPK :
    ComputableInPolyTime isValidNaccacheSternPK encBits encBool := by
  have _ := ComputableInPolyTime.binary_gcd
  have _ := computableInPolyTime_encPK
  realize_ppt [isValidNaccacheSternPK, pkModulus, pkSigma, pkGen]

private theorem computableInPolyTime_isValidNontrivialUnit {α : Type} {input : α ↪ List Bool}
    {N r : α → ℕ}
    (hN : ComputableInPolyTime N input encNat)
    (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun x => isValidNontrivialUnit (N x) (r x)) input encBool := by
  have _ := @ComputableInPolyTime.binary_gcd'
  realize_ppt [isValidNontrivialUnit]

attribute [local fun_prop] computableInPolyTime_powMod computableInPolyTime_isValidNaccacheSternPK
  computableInPolyTime_isValidNontrivialUnit

private theorem isPPTOn_sampleNontrivialUnit {α : Type} {input : α ↪ List Bool}
    {n N : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hN : ComputableInPolyTime N input encNat) :
    IsPPTOn input (encSilentOption encNat) (fun x => sampleNontrivialUnit (n x) (N x)) := by
  have hattempt : ComputableInPolyTime
      (fun p : α × List Bool =>
        (natPredRejectionSpec (encNat (N p.1)).length (isValidNontrivialUnit (N p.1))).attempt p.2)
      (encProd input encBits) (encSilentOption encNat) := by
    refine ComputableInPolyTime.ite (by realize_ppt) ?_ (.const none)
    exact ComputableInPolyTime.ite (by realize_ppt)
      ((ComputableInPolyTime.optionSome encNat).comp (by realize_ppt)) (.const none)
  exact isPPTOn_sampleSeededTrials (by realize_ppt) (by realize_ppt [natPredRejectionSpec]) hattempt

attribute [local fun_prop] isPPTOn_sampleNontrivialUnit

/-- `keyGen gen` is uniformly strict PPT whenever `gen` is. -/
theorem isPPTOn_keyGen {gen : ℕ → ProbComp KeyDesc} (hgen : IsPPTOn encUnary encKeyDesc gen) :
    IsPPTOn encUnary (encProd encBits encBits) (keyGen gen) := by
  have hd : ComputableInPolyTime KeyDesc.toTuple encKeyDesc
      (encProd encNat (encProd encNat (encProd (encList encNat) encNat))) :=
    .of_eq fun _ => rfl
  have hp : ComputableInPolyTime KeyDesc.p encKeyDesc encNat := hd.fst'
  have hq : ComputableInPolyTime KeyDesc.q encKeyDesc encNat := hd.snd'.fst'
  have hs : ComputableInPolyTime KeyDesc.s encKeyDesc (encList encNat) := hd.snd'.snd'.fst'
  have hg : ComputableInPolyTime KeyDesc.gVal encKeyDesc encNat := hd.snd'.snd'.snd'
  unfold keyGen
  simp only [KeyDesc.modulus, KeyDesc.sigma_eq_prod]
  realize_ppt

/-- `encrypt` is uniformly strict PPT. -/
theorem isPPTOn_encrypt :
    IsPPTOn (encProd encUnary (encProd encBits encNat)) encBits
      (fun ⟨n, pk, m⟩ => encrypt n pk m) := by
  have _ := @ComputableInPolyTime.optionIsSome
  have _ := @ComputableInPolyTime.optionGetD
  have hcond : ComputableInPolyTime
      (fun x : ℕ × List Bool × ℕ =>
        decide ((isValidNaccacheSternPK x.2.1 && decide (x.2.2 < pkSigma x.2.1)) = true))
      (encProd encUnary (encProd encBits encNat)) encBool := by
    simp only [Bool.decide_eq_true]
    realize_ppt [pkSigma]
  refine IsPPTOn.ite hcond ?_ (by realize_ppt)
  realize_ppt [pkModulus, pkSigma, pkGen, ciphertext]

/-! ### Correctness, fail-closed rejection, and rejection-sampling bounds -/

/-- `encrypt` fails closed to `pure []` whenever `pk` is invalid or `m ≥ pkSigma pk`. -/
theorem encrypt_eq_pure_nil_of_invalid (n : ℕ) {pk : List Bool} {m : ℕ}
    (h : isValidNaccacheSternPK pk = false ∨ pkSigma pk ≤ m) :
    encrypt n pk m = pure [] := by
  rcases h with hpk | hm
  · simp [encrypt, hpk]
  · have hlt : decide (m < pkSigma pk) = false := decide_eq_false (by omega)
    simp [encrypt, hlt]

/-- `decryptDesc` rejects any ciphertext word that is non-canonical, out of range, or not coprime
to `d.modulus`. -/
theorem decryptDesc_eq_none_of_not_canonical (d : KeyDesc) {ct : List Bool}
    (h : encNat (ofBits ct) ≠ ct ∨ d.modulus ≤ ofBits ct ∨ ¬ Nat.Coprime (ofBits ct) d.modulus) :
    decryptDesc d ct = none := by
  refine dite_eq_right fun hc => ?_
  rcases h with hcan | hge | hcop
  · exact hcan hc.1
  · exact absurd hc.2.1 (Nat.not_lt.mpr hge)
  · exact hcop hc.2.2

/-- Every accepted randomness draw `some r` in `(ProbComp.eval (sampleNontrivialUnit n N)).support`
satisfies `isValidNontrivialUnit N r = true` (`1 < r < N` and `r.Coprime N`). -/
theorem isValidNontrivialUnit_of_some_mem_support {n N r : ℕ}
    (hr : some r ∈ (ProbComp.eval (sampleNontrivialUnit n N)).support) :
    isValidNontrivialUnit N r = true := by
  rw [sampleNontrivialUnit, ProbComp.eval_sampleSeededTrials, BlockRejectionSpec.runTrials,
    PMF.mem_support_map_iff] at hr
  obtain ⟨bits, _, hbits⟩ := hr
  exact pred_of_decodeTrials_natPredRejectionSpec_eq_some hbits

private theorem coprime_ciphertext (d : KeyDesc) (m : ℕ) {r : ℕ} (hr : r.Coprime d.modulus) :
    (ciphertext d.modulus d.sigma d.gVal m r).Coprime d.modulus := by
  rw [ciphertext, Nat.Coprime, (Nat.mod_modEq _ d.modulus).gcd_eq]
  exact (coprime_powMod d.g_coprime m).mul_left (coprime_powMod hr d.sigma)

/-- **Decryption correctness of Naccache–Stern word encryption**: for any non-aborting ciphertext
`ct ≠ []` in the support of `encrypt n (encPK (d.modulus, d.sigma, d.gVal)) m`, decrypting with `d`
returns `some m`. -/
theorem decryptDesc_encrypt {d : KeyDesc} {n m : ℕ} {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n (encPK (d.modulus, d.sigma, d.gVal)) m)).support)
    (hne : ct ≠ []) :
    decryptDesc d ct = some m := by
  have hm : m < d.sigma := by
    by_contra hm
    have hge : pkSigma (encPK (d.modulus, d.sigma, d.gVal)) ≤ m := by
      rw [pkSigma_encPK]
      omega
    have henc := encrypt_eq_pure_nil_of_invalid n (Or.inr hge)
    rw [henc, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hct
    exact hne hct
  simp only [encrypt, isValidNaccacheSternPK_encPK, pkModulus_encPK, pkSigma_encPK, pkGen_encPK,
    hm, decide_true, Bool.and_self, ↓reduceIte, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hct
  obtain ⟨r?, hr?, hct⟩ := hct
  cases r? with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.support_pure, Set.mem_singleton_iff] at hct
    exact absurd hct hne
  | some r =>
    simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, ProbComp.eval_pure,
      PMF.support_pure, Set.mem_singleton_iff] at hct
    subst hct
    have hr_valid := isValidNontrivialUnit_of_some_mem_support hr?
    have hr : r.Coprime d.modulus := by
      simp only [isValidNontrivialUnit, decide_eq_true_eq] at hr_valid
      exact hr_valid.2.2
    have hcop_ct : (ciphertext d.modulus d.sigma d.gVal m r).Coprime d.modulus :=
      coprime_ciphertext d m hr
    have hlt_ct : ciphertext d.modulus d.sigma d.gVal m r < d.modulus :=
      Nat.mod_lt _ (lt_trans Nat.zero_lt_one d.one_lt_modulus)
    have hcond : encNat (ofBits (encNat (ciphertext d.modulus d.sigma d.gVal m r))) =
          encNat (ciphertext d.modulus d.sigma d.gVal m r) ∧
        ofBits (encNat (ciphertext d.modulus d.sigma d.gVal m r)) < d.modulus ∧
        Nat.Coprime (ofBits (encNat (ciphertext d.modulus d.sigma d.gVal m r))) d.modulus := by
      rw [ofBits_encNat]
      exact ⟨rfl, hlt_ct, hcop_ct⟩
    have hc_eq : ZMod.unitOfCoprime
          (ofBits (encNat (ciphertext d.modulus d.sigma d.gVal m r))) hcond.2.2 =
        enc d.p d.q (listFactors d.s) d.gen m (ZMod.unitOfCoprime r hr) := by
      simp only [Units.ext_iff, ZMod.coe_unitOfCoprime, ofBits_encNat, ciphertext,
        powMod_of_ne_zero (NeZero.ne _), ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, enc,
        Units.val_mul, Units.val_pow_eq_pow_val, ← d.gen_val, ZMod.natCast_zmod_val]
    rw [decryptDesc, dite_eq_left hcond, hc_eq]
    exact dec_enc d.validKey hm (ZMod.unitOfCoprime r hr)

private def nontrivialUnits (d : KeyDesc) : Finset (ZMod d.modulus)ˣ :=
  Finset.univ.erase 1

private theorem card_nontrivialUnits (d : KeyDesc) :
    (nontrivialUnits d).card = d.totient - 1 := by
  rw [nontrivialUnits, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ZMod.card_units_eq_totient, d.totient_eq]

private theorem two_le_totient (d : KeyDesc) : 2 ≤ d.totient := by
  have hk := d.validKey
  have hp := hk.p_prime.two_le
  have hq := hk.q_prime.two_le
  have hne := hk.p_ne_q
  unfold KeyDesc.totient totientVal
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact Nat.mul_le_mul (by omega : 1 ≤ d.p - 1) (by omega : 2 ≤ d.q - 1)
  · exact Nat.mul_le_mul (by omega : 2 ≤ d.p - 1) (by omega : 1 ≤ d.q - 1)

private theorem isValidNontrivialUnit_eq_true_iff (d : KeyDesc) (r : ℕ) :
    isValidNontrivialUnit d.modulus r = true ↔
      ∃ u ∈ nontrivialUnits d, u.val.val = r := by
  constructor
  · intro hr
    simp only [isValidNontrivialUnit, decide_eq_true_eq] at hr
    have hcop : r.Coprime d.modulus := hr.2.2
    let u : (ZMod d.modulus)ˣ := ZMod.unitOfCoprime r hcop
    have hu_val : u.val.val = r := by
      have hcoe : (u : ZMod d.modulus) = r := ZMod.coe_unitOfCoprime r hcop
      rw [hcoe, ZMod.val_natCast_of_lt hr.2.1]
    have hu_ne : u ≠ 1 := by
      intro h1
      have hval1 : (1 : (ZMod d.modulus)ˣ).val.val = 1 := by simp [ZMod.val_one]
      rw [h1, hval1] at hu_val
      omega
    exact ⟨u, Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ u⟩, hu_val⟩
  · rintro ⟨u, hu, rfl⟩
    have hu_ne : u ≠ 1 := (Finset.mem_erase.mp hu).1
    have hcop : u.val.val.Coprime d.modulus := ZMod.val_coe_unit_coprime u
    have h0 : u.val.val ≠ 0 := by
      intro hz
      rw [hz, Nat.coprime_zero_left] at hcop
      exact absurd hcop (Nat.ne_of_gt d.one_lt_modulus)
    have h1 : u.val.val ≠ 1 := by
      intro ho
      apply hu_ne
      apply Units.ext
      rw [Units.val_one, ← ZMod.natCast_zmod_val u.val, ho, Nat.cast_one]
    simp only [isValidNontrivialUnit, decide_eq_true_eq]
    exact ⟨by omega, u.val.val_lt, hcop⟩

private theorem nontrivialUnits_injOn (d : KeyDesc) :
    Set.InjOn (fun u : (ZMod d.modulus)ˣ => u.val.val) (nontrivialUnits d) := by
  intro u _ v _ huv
  dsimp only at huv
  ext
  rw [← ZMod.natCast_zmod_val u.val, ← ZMod.natCast_zmod_val v.val, huv]

private theorem nontrivialUnits_lt_two_pow (d : KeyDesc) :
    ∀ u ∈ nontrivialUnits d, u.val.val < 2 ^ (encNat d.modulus).length := fun u _ => by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact lt_trans u.val.val_lt (Nat.lt_size_self d.modulus)

private theorem rejectProb_nontrivialUnit_pow_le (d : KeyDesc) (n : ℕ) :
    (natPredRejectionSpec (encNat d.modulus).length
        (isValidNontrivialUnit d.modulus)).rejectProb ^ (6 * (n + 1)) ≤
      ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
  have hk := d.validKey
  have hp := hk.p_prime.two_le
  have hq := hk.q_prime.two_le
  have hne := hk.p_ne_q
  have height : 2 ^ (encNat d.modulus).length ≤ 8 * (nontrivialUnits d).card := by
    rw [card_nontrivialUnits, encNat_apply, Nat.size_eq_bits_len]
    by_cases h6 : (d.p = 2 ∧ d.q = 3) ∨ (d.p = 3 ∧ d.q = 2)
    · rcases h6 with ⟨hp2, hq3⟩ | ⟨hp3, hq2⟩
      · simp only [KeyDesc.modulus, KeyDesc.totient, totientVal, hp2, hq3]
        decide
      · simp only [KeyDesc.modulus, KeyDesc.totient, totientVal, hp3, hq2]
        decide
    · have h1N : 1 < d.modulus := d.one_lt_modulus
      have hsize : 1 ≤ d.modulus.size := Nat.lt_size.mpr (by omega)
      have hpow_le : 2 ^ (d.modulus.size - 1) ≤ d.modulus :=
        Nat.lt_size.mp (by omega : d.modulus.size - 1 < d.modulus.size)
      have hsplit : 2 ^ d.modulus.size = 2 * 2 ^ (d.modulus.size - 1) := by
        conv_lhs => rw [show d.modulus.size = (d.modulus.size - 1) + 1 by omega, pow_succ']
      have hbound : 2 * d.modulus ≤ 8 * (d.totient - 1) := by
        have htot2 : 2 ≤ d.totient := two_le_totient d
        have htot1 : 1 ≤ d.totient := by omega
        unfold KeyDesc.modulus KeyDesc.totient totientVal at htot1 ⊢
        have hcases : (d.p = 2 ∧ 4 ≤ d.q) ∨ (4 ≤ d.p ∧ d.q = 2) ∨
            (3 ≤ d.p ∧ 4 ≤ d.q) ∨ (4 ≤ d.p ∧ 3 ≤ d.q) := by omega
        have hp1 : 1 ≤ d.p := by omega
        have hq1 : 1 ≤ d.q := by omega
        zify [hp1, hq1, htot1]
        rcases hcases with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith
      omega
  have hrej : (natPredRejectionSpec (encNat d.modulus).length
        (isValidNontrivialUnit d.modulus)).rejectProb ≤ ((7 / 8 : ℝ≥0) : ℝ≥0∞) := by
    simpa using rejectProb_natPredRejectionSpec_le (nontrivialUnits_injOn d)
      (nontrivialUnits_lt_two_pow d) (isValidNontrivialUnit_eq_true_iff d) (k := 8)
      (by norm_num) height
  have hsix : ((7 / 8 : ℝ≥0) : ℝ≥0∞) ^ 6 ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_pow]
    refine ENNReal.coe_le_coe.mpr ?_
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  calc
    _ ≤ ((7 / 8 : ℝ≥0) : ℝ≥0∞) ^ (6 * (n + 1)) := pow_le_pow_left hrej _
    _ = (((7 / 8 : ℝ≥0) : ℝ≥0∞) ^ 6) ^ (n + 1) := pow_mul _ 6 (n + 1)
    _ ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ (n + 1) := pow_le_pow_left hsix (n + 1)
    _ = ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by rw [← ENNReal.coe_pow, one_div_pow]

/-- `sampleNontrivialUnit n d.modulus` lies within `1 / 2 ^ (n + 1) + 1 / d.totient` statistical
distance (`CloseTo`) of the exact `some`-embedded uniform unit law on `(ZMod d.modulus)ˣ`. -/
theorem closeTo_sampleNontrivialUnit (d : KeyDesc) (n : ℕ) :
    CloseTo (ProbComp.eval (sampleNontrivialUnit n d.modulus))
      ((PMF.uniformOfFintype (ZMod d.modulus)ˣ).map fun u => some u.val.val)
      ((1 / 2 ^ (n + 1) + 1 / (d.totient : ℝ≥0) : ℝ≥0)) := by
  have htot2 : 2 ≤ d.totient := two_le_totient d
  have hne : (nontrivialUnits d).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [card_nontrivialUnits]
    omega
  have : Nonempty (nontrivialUnits d) := hne.coe_sort
  have hrej : CloseTo (ProbComp.eval (sampleNontrivialUnit n d.modulus))
      (((PMF.uniformOfFintype (nontrivialUnits d)).map Subtype.val).map fun u => some u.val.val)
      ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
    rw [sampleNontrivialUnit, ProbComp.eval_sampleSeededTrials]
    have hbase := (BlockRejectionSpec.closeTo_runTrials_map_some
      (singleLaw_natPredRejectionSpec_eq_mul (nontrivialUnits_injOn d)
        (nontrivialUnits_lt_two_pow d) (isValidNontrivialUnit_eq_true_iff d))
      (6 * (n + 1))).mono (rejectProb_nontrivialUnit_pow_le d n)
    simpa only [PMF.map_comp, Function.comp_def] using hbase
  have hsub := (Probability.PMF.closeTo_uniformOfFintype_map_of_injective
    (f := (Subtype.val : nontrivialUnits d → (ZMod d.modulus)ˣ)) Subtype.val_injective).symm
  rw [Fintype.card_coe, card_nontrivialUnits, ZMod.card_units_eq_totient, ← d.totient_eq,
    Nat.sub_sub_self (by omega)] at hsub
  have htot_ne : (d.totient : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub' : CloseTo ((PMF.uniformOfFintype (nontrivialUnits d)).map Subtype.val)
      (PMF.uniformOfFintype (ZMod d.modulus)ˣ)
      (((1 : ℝ≥0) / (d.totient : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    simpa only [ENNReal.coe_div htot_ne, ENNReal.coe_one, ENNReal.coe_natCast,
      Nat.cast_one] using hsub
  simpa only [ENNReal.coe_add] using hrej.trans (hsub'.map fun u => some u.val.val)

/-- On any valid key descriptor `d` and message `m < d.sigma`, `encrypt` aborts (outputs `[]`)
with probability at most `1 / 2 ^ (n + 1)`. -/
theorem encrypt_abort_prob_le (d : KeyDesc) (n : ℕ) {m : ℕ} (hm : m < d.sigma) :
    ProbComp.eval (encrypt n (encPK (d.modulus, d.sigma, d.gVal)) m) [] ≤
      ((1 / 2 ^ (n + 1) : ℝ≥0)) := by
  simp only [encrypt, isValidNaccacheSternPK_encPK, pkModulus_encPK, pkSigma_encPK, pkGen_encPK,
    hm, decide_true, Bool.and_self, ↓reduceIte, ProbComp.eval_bind, PMF.bind_apply]
  have hne : ∀ r, isValidNontrivialUnit d.modulus r = true →
      ciphertext d.modulus d.sigma d.gVal m r ≠ 0 := by
    intro r hr h0
    have hcop : r.Coprime d.modulus := by
      simp only [isValidNontrivialUnit, decide_eq_true_eq] at hr
      exact hr.2.2
    have hct_cop : (ciphertext d.modulus d.sigma d.gVal m r).Coprime d.modulus :=
      coprime_ciphertext d m hcop
    rw [h0, Nat.coprime_zero_left] at hct_cop
    exact absurd hct_cop (Nat.ne_of_gt d.one_lt_modulus)
  rw [tsum_eq_single none]
  · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.pure_apply_self, mul_one]
    rw [sampleNontrivialUnit, ProbComp.eval_sampleSeededTrials, BlockRejectionSpec.runTrials_none]
    exact rejectProb_nontrivialUnit_pow_le d n
  · intro r? hr?
    cases r? with
    | none => exact absurd rfl hr?
    | some r =>
      by_cases hmem : ProbComp.eval (sampleNontrivialUnit n d.modulus) (some r) = 0
      · simp [hmem]
      · have hval := isValidNontrivialUnit_of_some_mem_support hmem
        simp [ProbComp.eval_pure, PMF.pure_apply, hne r hval]

/-! ### Higher-residuosity reduction to IND-CPA -/

/-- The word adversary `A` read at raw public-key tuple `(modulus, sigma, genVal)` as a
fixed-modulus `NsCpaAdversary` modulo `modulus * 1`. -/
private noncomputable def wordNsAdversary (A : Encryption.AdversaryOf ℕ)
    (modulus sigma genVal : ℕ) :
    NsCpaAdversary (fun _ => modulus) (fun _ => 1) (List Bool) where
  choose n := do
    let choice ← A.choose n (encPK (modulus, sigma, genVal))
    return ⟨choice.msg₀, choice.msg₁, choice.state⟩
  guess n st c := A.guess n st (encNat (c : ZMod (modulus * 1)).val)

/-- Explicit uniform strict PPT higher-residuosity distinguisher built from an IND-CPA adversary
`A` and fixed challenge bit `bit`, invoking the typed reduction `nsCpaToSigmaRes` on valid
coprime inputs. -/
noncomputable def hrDistinguisher (A : Encryption.AdversaryOf ℕ) (bit : Bool) (n : ℕ)
    (input : (ℕ × ℕ × ℕ) × ℕ) : ProbComp Bool :=
  let ((modulus, sigma, genVal), challenge) := input
  if h : isValidNaccacheSternPK (encPK (modulus, sigma, genVal)) = true ∧
      challenge.Coprime modulus then
    have hcop : genVal.Coprime modulus := by
      have hv := h.1
      simp only [isValidNaccacheSternPK, pkModulus_encPK, pkSigma_encPK, pkGen_encPK,
        beq_self_eq_true, Bool.true_and, decide_eq_true_eq] at hv
      exact hv.2.2.2.2
    nsCpaToSigmaRes (fun _ => modulus) (fun _ => 1) (fun _ (_ : Fin 1) => sigma)
      (fun _ => ZMod.unitOfCoprime genVal (by simpa only [mul_one] using hcop)) bit
      (wordNsAdversary A modulus sigma genVal) n
      (ZMod.unitOfCoprime challenge (by simpa only [mul_one] using h.2))
  else
    return false

private theorem powMod_mul_eq_val {N gVal challenge : ℕ} (hN : N ≠ 0)
    (hg : gVal.Coprime N) (hc : challenge.Coprime N) (m : ℕ) :
    powMod N gVal m * challenge % N =
      ((ZMod.unitOfCoprime gVal (by rwa [mul_one]) ^ m *
          ZMod.unitOfCoprime challenge (by rwa [mul_one]) :
        (ZMod (N * 1))ˣ) : ZMod (N * 1)).val := by
  have : NeZero N := ⟨hN⟩
  have hcast : ∀ a : ℕ, ((a : ZMod (N * 1))).val = a % N := fun a => by
    rw [ZMod.val_natCast, mul_one]
  rw [← hcast (powMod N gVal m * challenge)]
  congr 1
  simp only [powMod_of_ne_zero hN, Nat.cast_mul, Units.val_mul, Units.val_pow_eq_pow_val,
    ZMod.coe_unitOfCoprime]
  have hmod : ((gVal ^ m % N : ℕ) : ZMod (N * 1)) = (gVal : ZMod (N * 1)) ^ m := by
    simpa only [mul_one, Nat.cast_pow] using ZMod.natCast_mod (gVal ^ m) (N * 1)
  rw [hmod]

private theorem hrDistinguisher_eq_word (A : Encryption.AdversaryOf ℕ) (bit : Bool) (n : ℕ)
    (input : (ℕ × ℕ × ℕ) × ℕ) :
    hrDistinguisher A bit n input =
      let ((modulus, sigma, genVal), challenge) := input
      if isValidNaccacheSternPK (encPK (modulus, sigma, genVal)) = true ∧
          Nat.gcd challenge modulus = 1 then do
        let pk := encPK (modulus, sigma, genVal)
        let choice ← A.choose n pk
        if validMessages n pk choice.msg₀ choice.msg₁ then
          let m := if bit then choice.msg₁ else choice.msg₀
          let ct := encNat (powMod modulus genVal m * challenge % modulus)
          A.guess n choice.state ct
        else
          return false
      else
        return false := by
  rcases input with ⟨⟨modulus, sigma, genVal⟩, challenge⟩
  dsimp only [hrDistinguisher]
  by_cases h : isValidNaccacheSternPK (encPK (modulus, sigma, genVal)) = true ∧
      challenge.Coprime modulus
  · have hg : isValidNaccacheSternPK (encPK (modulus, sigma, genVal)) = true ∧
        Nat.gcd challenge modulus = 1 := h
    have hvpk := h.1
    simp only [isValidNaccacheSternPK, pkModulus_encPK, pkSigma_encPK, pkGen_encPK,
      beq_self_eq_true, Bool.true_and, decide_eq_true_eq] at hvpk
    have hN0 : modulus ≠ 0 := by omega
    have hgcop : genVal.Coprime modulus := hvpk.2.2.2.2
    rw [dite_eq_left h, ite_eq_left hg]
    have hsig : msgModulus (fun _ : Fin 1 => sigma) = sigma := by
      simp [msgModulus]
    simp only [nsCpaToSigmaRes, wordNsAdversary, validMessages, h.1, Bool.true_and, pkSigma_encPK,
      hsig, bind_assoc, pure_bind]
    refine congrArg _ (funext fun choice => ?_)
    by_cases hv : choice.msg₀ < sigma ∧ choice.msg₁ < sigma
    · cases bit <;> simp only [hv, and_self, decide_true, Bool.and_self, ↓reduceIte,
        Bool.cond_false, Bool.cond_true, Bool.false_eq_true, powMod_mul_eq_val hN0 hgcop h.2]
    · have hband : (decide (choice.msg₀ < sigma) && decide (choice.msg₁ < sigma)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact not_and_or.mp hv
      simp only [hv, decide_false, hband, Bool.false_eq_true, ↓reduceIte]
  · have hg : ¬ (isValidNaccacheSternPK (encPK (modulus, sigma, genVal)) = true ∧
        Nat.gcd challenge modulus = 1) := h
    rw [dite_eq_right h, ite_eq_right hg]

/-- `hrDistinguisher A bit` is uniform strict PPT whenever `A` is uniform strict PPT over
`encNat`. -/
theorem isPPTOn_hrDistinguisher {A : Encryption.AdversaryOf ℕ} (hA : A.IsPPT encNat)
    (bit : Bool) :
    IsPPTOn encHigherResiduosityInput encBool
      (fun input => hrDistinguisher A bit input.1 input.2) := by
  have _ := computableInPolyTime_encPK
  refine IsPPTOn.congr (program := fun input =>
      let ((modulus, sigma, genVal), challenge) := input.2
      if isValidNaccacheSternPK (encPK (modulus, sigma, genVal)) = true ∧
          Nat.gcd challenge modulus = 1 then do
        let pk := encPK (modulus, sigma, genVal)
        let choice ← A.choose input.1 pk
        if decide (choice.msg₀ < sigma ∧ choice.msg₁ < sigma) then
          let m := if bit then choice.msg₁ else choice.msg₀
          let ct := encNat (powMod modulus genVal m * challenge % modulus)
          A.guess input.1 choice.state ct
        else
          return false
      else
        return false)
      (by realize_ppt [encHigherResiduosityInput]) fun x => congrArg ProbComp.eval ?_
  rcases x with ⟨n, ⟨modulus, sigma, genVal⟩, challenge⟩
  rw [hrDistinguisher_eq_word]
  dsimp only
  by_cases h : isValidNaccacheSternPK (encPK (modulus, sigma, genVal)) = true ∧
      Nat.gcd challenge modulus = 1
  · rw [ite_eq_left h, ite_eq_left h]
    simp only [validMessages, h.1, Bool.true_and, pkSigma_encPK]
  · rw [ite_eq_right h, ite_eq_right h]

private theorem ciphertext_val_coe_unit (d : KeyDesc) (m : ℕ) (u : (ZMod d.modulus)ˣ) :
    ciphertext d.modulus d.sigma d.gVal m (u : ZMod d.modulus).val =
      powMod d.modulus d.gVal m * (u ^ d.sigma : (ZMod d.modulus)ˣ).val.val % d.modulus := by
  simp only [ciphertext, powMod_of_ne_zero (NeZero.ne _)]
  exact (ZMod.natCast_eq_natCast_iff' _ _ d.modulus).mp (by
    simp only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val,
      Units.val_pow_eq_pow_val])

private theorem advantage_gameOn_hrRealGame_le (gen : ℕ → ProbComp KeyDesc)
    (A : Encryption.AdversaryOf ℕ) (bit : Bool) (n : ℕ)
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size) :
    Game.advantage (ProbComp.eval (Encryption.gameOn validMessages (keyGen gen) encrypt A bit n))
      (higherResiduosityRealGame (fun k => ProbComp.eval (gen k))
        (hrDistinguisher A bit) n) ≤ 5 / 2 ^ n := by
  simp only [Encryption.eval_gameOn, keyGen, higherResiduosityRealGame, Game.withSetup,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_map, PMF.pure_bind]
  refine Game.advantage_bind_le_of_support _ _ _ fun d hd => ?_
  obtain ⟨hpn, hqn⟩ := hsize d hd
  set pk := encPK (d.modulus, d.sigma, d.gVal)
  let cont : Option ℕ → Game := fun r? => do
    let choice ← ProbComp.eval (A.choose n pk)
    if validMessages n pk choice.msg₀ choice.msg₁ then
      let m := if bit then choice.msg₁ else choice.msg₀
      let ct := if r?.isSome then encNat (ciphertext d.modulus d.sigma d.gVal m (r?.getD 0)) else []
      ProbComp.eval (A.guess n choice.state ct)
    else pure false
  refine (le_of_eq (congrArg₂ Game.advantage ?_ ?_)).trans
    ((Game.advantage_bind_le_of_closeTo (closeTo_sampleNontrivialUnit d n) cont).trans ?_)
  · simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, pk, cont]
    peel_binds choice
    by_cases hv : validMessages n (encPK (d.modulus, d.sigma, d.gVal)) choice.msg₀ choice.msg₁
    · have hm : (if bit then choice.msg₁ else choice.msg₀) < d.sigma := by
        simp only [validMessages, isValidNaccacheSternPK_encPK, Bool.true_and, pkSigma_encPK,
          decide_eq_true_eq] at hv
        cases bit <;> simp [hv.1, hv.2]
      simp only [hv, ↓reduceIte, encrypt, isValidNaccacheSternPK_encPK, pkModulus_encPK,
        pkSigma_encPK, pkGen_encPK, hm, decide_true, Bool.and_self, ProbComp.eval_bind,
        PMF.bind_bind]
      exact congrArg _ (funext fun r? => by cases r? <;> simp [ProbComp.eval_pure, PMF.pure_bind])
    · simp only [eq_false hv, ↓reduceIte, PMF.bind_const]
  · simp only [PMF.bind_map, hrRealExperiment, hrDistinguisher_eq_word, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    peel_binds u
    have hu : isValidNaccacheSternPK (encPK (d.modulus, d.sigma, d.gVal)) = true ∧
        Nat.gcd ((u ^ d.sigma : (ZMod d.modulus)ˣ) : ZMod d.modulus).val d.modulus = 1 :=
      ⟨isValidNaccacheSternPK_encPK d, ZMod.val_coe_unit_coprime _⟩
    simp only [ite_eq_left hu, ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, apply_ite ProbComp.eval, pk, cont, Function.comp_apply,
      Option.isSome_some, ↓reduceIte, Option.getD_some]
    peel_binds choice
    by_cases hv : validMessages n (encPK (d.modulus, d.sigma, d.gVal)) choice.msg₀ choice.msg₁
    · simp only [hv, ↓reduceIte, ciphertext_val_coe_unit]
    · simp only [eq_false hv, ↓reduceIte]
  · have htot2 := two_le_totient d
    have hnat : 2 ^ n ≤ 4 * d.totient := by
      by_cases hn : n ≤ 2
      · exact (Nat.pow_le_pow_right (by decide) hn).trans (by omega)
      · have hsub {p : ℕ} (h2 : 2 ≤ p) (hps : n ≤ p.size) : 2 ^ (n - 1) ≤ 2 * (p - 1) :=
          (Nat.lt_size.mp (by omega : n - 1 < p.size)).trans (by omega)
        have hpow : 2 ^ n ≤ 2 ^ (n - 1) * 2 ^ (n - 1) :=
          (Nat.pow_le_pow_right (by decide) (by omega)).trans_eq (pow_add 2 (n - 1) (n - 1))
        exact hpow.trans ((Nat.mul_le_mul (hsub d.validKey.p_prime.two_le hpn)
          (hsub d.validKey.q_prime.two_le hqn)).trans_eq
            (mul_mul_mul_comm 2 (d.p - 1) 2 (d.q - 1)))
    have h2 : (1 : ℝ≥0) / (d.totient : ℝ≥0) ≤ 4 / 2 ^ n :=
      (div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by positivity)).mpr <| by
        simpa only [one_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using
          (Nat.cast_le (α := ℝ≥0)).mpr hnat
    have h1 : (1 : ℝ≥0) / 2 ^ (n + 1) ≤ 1 / 2 ^ n :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
    exact (add_le_add h1 h2).trans_eq ((add_div (1 : ℝ≥0) 4 (2 ^ n)).symm.trans (by norm_num))

private theorem hrRandomGame_hrDistinguisher_false_eq_true (setup : ℕ → PMF KeyDesc)
    (A : Encryption.AdversaryOf ℕ) (n : ℕ) :
    higherResiduosityRandomGame setup (hrDistinguisher A false) n =
      higherResiduosityRandomGame setup (hrDistinguisher A true) n := by
  simp only [higherResiduosityRandomGame, Game.withSetup, hrRandomExperiment]
  refine congrArg (PMF.bind _) (funext fun d => ?_)
  have : ∀ _ : ℕ, NeZero (d.modulus * 1) := fun _ => ⟨by simpa only [mul_one] using NeZero.ne _⟩
  let e : (ZMod d.modulus)ˣ ≃ (ZMod (d.modulus * 1))ˣ :=
    Equiv.cast (congrArg (fun k => (ZMod k)ˣ) (mul_one d.modulus).symm)
  have he (y : (ZMod d.modulus)ˣ) :
      ZMod.unitOfCoprime (y : ZMod d.modulus).val
          (by simpa only [mul_one] using ZMod.val_coe_unit_coprime y) = e y := by
    have haux : ∀ (m : ℕ) (hm : d.modulus = m) (hcop : (y : ZMod d.modulus).val.Coprime m),
        ZMod.unitOfCoprime (y : ZMod d.modulus).val hcop =
          Equiv.cast (congrArg (fun k => (ZMod k)ˣ) hm) y := by
      rintro m rfl hcop
      exact Units.ext (by simp)
    exact haux (d.modulus * 1) (mul_one d.modulus).symm _
  have hworld (bit : Bool) :
      ProbComp.eval (do
          let y ← ProbComp.uniform (ZMod d.modulus)ˣ
          hrDistinguisher A bit n ((d.modulus, d.sigma, d.gVal), (y : ZMod d.modulus).val)) =
        nsSigmaResRandomGame (fun _ => d.modulus) (fun _ => 1)
          (nsCpaToSigmaRes (fun _ => d.modulus) (fun _ => 1) (fun _ (_ : Fin 1) => d.sigma)
            (fun _ => ZMod.unitOfCoprime d.gVal (by simpa only [mul_one] using d.g_coprime)) bit
            (wordNsAdversary A d.modulus d.sigma d.gVal)) n := by
    simp only [nsSigmaResRandomGame, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine Probability.PMF.uniformOfFintype_bind_bijective e.bijective fun y => ?_
    have hy : isValidNaccacheSternPK (encPK (d.modulus, d.sigma, d.gVal)) = true ∧
        (y : ZMod d.modulus).val.Coprime d.modulus :=
      ⟨isValidNaccacheSternPK_encPK d, ZMod.val_coe_unit_coprime y⟩
    simp only [hrDistinguisher, dite_eq_left hy, he]
  rw [hworld false, hworld true]
  exact eval_nsSigmaResRandomGame_nsCpaToSigmaRes (fun _ => d.modulus) (fun _ => 1)
    (fun _ (_ : Fin 1) => d.sigma)
    (fun _ => ZMod.unitOfCoprime d.gVal (by simpa only [mul_one] using d.g_coprime))
    (wordNsAdversary A d.modulus d.sigma d.gVal) n

/-- **Step toward Naccache–Stern IND-CPA security** (after Naccache and Stern, CCS 1998; closing the
remaining concrete key-generator, decryption-efficiency, and primary-source registration gaps is
tracked in `#5293`): under the library's novel `HigherResiduosityHard` assumption, when both key
primes eventually have at least `n` bits, `(keyGen gen, encrypt)` satisfies
`Encryption.INDCPAOn validMessages encNat`. -/
theorem HigherResiduosityHard.indcpaOn {gen : ℕ → ProbComp KeyDesc}
    (hhr : HigherResiduosityHard (fun n => ProbComp.eval (gen n)))
    (hsize : ∀ᶠ n in Filter.atTop,
      ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size) :
    Encryption.INDCPAOn validMessages encNat (keyGen gen) encrypt := by
  intro A hA
  have _ := hhr (hrDistinguisher A false) (isPPTOn_hrDistinguisher hA false)
  have h1 := hhr (hrDistinguisher A true) (isPPTOn_hrDistinguisher hA true)
  simp_rw [Game.advantage_comm (higherResiduosityRealGame _ _ _)] at h1
  negligible eventually (hsize.mono fun n hn => by
    game_trans using [advantage_gameOn_hrRealGame_le gen A false n hn, le_rfl,
      hrRandomGame_hrDistinguisher_false_eq_true (fun k => ProbComp.eval (gen k)) A n, le_rfl,
      advantage_gameOn_hrRealGame_le gen A true n hn]
    exact le_rfl)

end Cslib.Crypto.NaccacheStern
