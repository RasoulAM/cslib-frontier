/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.BGN.Security
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests and nonvacuity for word-level BGN encryption and IND-CPA privacy step

This module instantiates `Cslib.Crypto.BGN.GroupFamily` with the additive cyclic groups `ZMod n`
and multiplication pairing (`zmodGroupFamily`) and a cofactor-2 composite-order pairing family
(`cofactor2BGN`), constructs concrete key descriptors for `15 = 3 * 5`, checks support-level
correctness and homomorphisms, verifies fail-closed rejection of zero blinding keys, malformed key
framing, and non-subgroup words, and proves nonvacuity of `Cslib.Crypto.BGN.SubgroupDecisionHard`
(`not_subgroupDecisionHard_const`, `not_subgroupDecisionHard_kd15`).
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BGNSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.BGN Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Concrete `ZMod` composite-order pairing group family -/

/-- Modulus `max 1 q` for a natural-number group parameter `q`. -/
def zmodOrder (q : ℕ) : ℕ := max 1 q

theorem zmodOrder_ne_zero (q : ℕ) : zmodOrder q ≠ 0 := by
  simp only [zmodOrder]
  omega

/-- Polynomial-time certificate for `zmodOrder`. -/
theorem computableInPolyTime_zmodOrder :
    ComputableInPolyTime zmodOrder encNat encNat := by
  have hle : ComputableInPolyTime (fun q : ℕ => decide (1 ≤ q)) encNat encBool :=
    ComputableInPolyTime.binary_le.comp
      ((ComputableInPolyTime.const 1).prod ComputableInPolyTime.id')
  convert hle.ite' ComputableInPolyTime.id' (ComputableInPolyTime.const 1) using 1
  funext q
  simp only [zmodOrder, Nat.max_def, decide_eq_true_eq]

private theorem computableInPolyTime_toBits {α : Type} {encIn : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun x => encNat (f x)) encIn encBits :=
  (ComputableInPolyTime.of_eq (f := encNat) (encOut := encBits) fun _ => rfl).comp hf

private theorem computableInPolyTime_binaryMod {α : Type} {encIn : α ↪ List Bool}
    {a m : α → ℕ} (ha : ComputableInPolyTime a encIn encNat)
    (hm : ComputableInPolyTime m encIn encNat) :
    ComputableInPolyTime (fun x => encNat (a x % m x)) encIn encBits :=
  computableInPolyTime_toBits (ComputableInPolyTime.binary_divMod.comp (ha.prod hm)).snd'

/-- Word-level addition in `ZMod (zmodOrder q)`. -/
def zmodAdd : ℕ × List Bool × List Bool → List Bool
  | (q, x, y) => encNat ((ofBits x + ofBits y) % zmodOrder q)

/-- Word-level scalar multiplication in `ZMod (zmodOrder q)`. -/
def zmodSMul : ℕ × ℕ × List Bool → List Bool
  | (q, a, x) => encNat (a * ofBits x % zmodOrder q)

/-- Word-level bilinear pairing in `ZMod (zmodOrder q)`. -/
def zmodPair : ℕ × List Bool × List Bool → List Bool
  | (q, x, y) => encNat (ofBits x * ofBits y % zmodOrder q)

/-- Concrete `CyclicGroupFamily` of additive groups `ZMod (zmodOrder q)` with generator `1`. -/
@[reducible] def zmodCyclicFamily : CyclicGroupFamily where
  Desc := ℕ
  encDesc := encNat
  order := zmodOrder
  order_ne_zero := zmodOrder_ne_zero
  Carrier q := ZMod (zmodOrder q)
  generator _ := 1
  card_carrier q := Nat.card_zmod (zmodOrder q)
  smul_generator_injective _ a b h := by simpa only [smul_eq_mul, mul_one] using h
  encode _ x := encNat x.val
  encode_injective q x y h := by
    have : NeZero (zmodOrder q) := ⟨zmodOrder_ne_zero q⟩
    exact ZMod.val_injective _ (encNat.injective h)
  add := zmodAdd
  add_encode q x y := by
    have : NeZero (zmodOrder q) := ⟨zmodOrder_ne_zero q⟩
    simp only [zmodAdd, ofBits_encNat, ZMod.val_add]
  smul := zmodSMul
  smul_encode q a x := by
    have : NeZero (zmodOrder q) := ⟨zmodOrder_ne_zero q⟩
    simp only [zmodSMul, ofBits_encNat, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast,
      Nat.mod_mul_mod]
  computableInPolyTime_order := computableInPolyTime_zmodOrder
  computableInPolyTime_generator := by
    simp only [ZMod.val_one_eq_one_mod]
    exact computableInPolyTime_binaryMod (.const 1) computableInPolyTime_zmodOrder
  computableInPolyTime_add := by
    have hp := ComputableInPolyTime.id'
      (encIn := encProd encNat (encProd encBits encBits))
    exact computableInPolyTime_binaryMod
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.bitsToNat.comp hp.snd'.fst')
        (ComputableInPolyTime.bitsToNat.comp hp.snd'.snd'))
      (computableInPolyTime_zmodOrder.comp hp.fst')
  computableInPolyTime_smul := by
    have hp := ComputableInPolyTime.id'
      (encIn := encProd encNat (encProd encNat encBits))
    exact computableInPolyTime_binaryMod
      (ComputableInPolyTime.binary_mul' hp.snd'.fst'
        (ComputableInPolyTime.bitsToNat.comp hp.snd'.snd'))
      (computableInPolyTime_zmodOrder.comp hp.fst')

/-- Canonical word decoder for `ZMod (zmodOrder q)`. -/
def zmodDecode (q : ℕ) (w : List Bool) : Option (ZMod (zmodOrder q)) :=
  if encNat (ofBits w) = w ∧ ofBits w < zmodOrder q then
    some ((ofBits w : ℕ) : ZMod (zmodOrder q))
  else none

private theorem zmodDecode_encode (q : ℕ) (x : ZMod (zmodOrder q)) :
    zmodDecode q (encNat x.val) = some x := by
  have : NeZero (zmodOrder q) := ⟨zmodOrder_ne_zero q⟩
  simp only [zmodDecode, ofBits_encNat, ZMod.val_lt, and_self, ↓reduceIte, ZMod.natCast_zmod_val]

private theorem encode_eq_of_zmodDecode_eq_some {q : ℕ} {w : List Bool} {x : ZMod (zmodOrder q)}
    (h : zmodDecode q w = some x) : w = encNat x.val := by
  have : NeZero (zmodOrder q) := ⟨zmodOrder_ne_zero q⟩
  unfold zmodDecode at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  rw [ZMod.val_natCast_of_lt hc.2, hc.1]

private theorem computableInPolyTime_zmodDecode_isSome :
    ComputableInPolyTime (fun p : ℕ × List Bool => (zmodDecode p.1 p.2).isSome)
      (encProd encNat encBits) encBool := by
  have heq : (fun p : ℕ × List Bool => (zmodDecode p.1 p.2).isSome) =
      fun p => ((ofBits p.2).bits == p.2) && decide (ofBits p.2 < zmodOrder p.1) := by
    funext p
    unfold zmodDecode
    split_ifs with h <;> simp_all [encNat_apply]
  rw [heq]
  have _ := computableInPolyTime_zmodOrder
  realize_ppt

/-- Concrete composite-order pairing group family with `G = GT = ZMod (zmodOrder q)` and
multiplication pairing. -/
def zmodGroupFamily : GroupFamily where
  G := zmodCyclicFamily
  decodeDesc := ofBits
  decodeDesc_enc := ofBits_encNat
  computableInPolyTime_decodeDesc := ComputableInPolyTime.bitsToNat
  CarrierT q := ZMod (zmodCyclicFamily.order q)
  generatorT _ := 1
  smul_generatorT_injective _ a b h := by simpa only [smul_eq_mul, mul_one] using h
  encodeT _ x := encNat x.val
  encodeT_injective q x y h := by
    have : NeZero (zmodCyclicFamily.order q) := ⟨zmodCyclicFamily.order_ne_zero q⟩
    exact ZMod.val_injective _ (encNat.injective h)
  addT := zmodAdd
  addT_encode q x y := by
    have : NeZero (zmodCyclicFamily.order q) := ⟨zmodCyclicFamily.order_ne_zero q⟩
    simp only [zmodAdd, ofBits_encNat, ZMod.val_add]
  smulT := zmodSMul
  smulT_encode q a x := by
    have : NeZero (zmodCyclicFamily.order q) := ⟨zmodCyclicFamily.order_ne_zero q⟩
    simp only [zmodSMul, ofBits_encNat, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast,
      Nat.mod_mul_mod]
  pair q := LinearMap.mul (ZMod (zmodCyclicFamily.order q)) (ZMod (zmodCyclicFamily.order q))
  pair_generator q := by
    change LinearMap.mul (ZMod (zmodOrder q)) (ZMod (zmodOrder q)) 1 1 = 1
    simp only [LinearMap.mul_apply', mul_one]
  pairEncoded := zmodPair
  pairEncoded_encode q u v := by
    have : NeZero (zmodOrder q) := ⟨zmodOrder_ne_zero q⟩
    simp only [zmodPair, ofBits_encNat, LinearMap.mul_apply', ZMod.val_mul]
  computableInPolyTime_addT := zmodCyclicFamily.computableInPolyTime_add
  computableInPolyTime_smulT := zmodCyclicFamily.computableInPolyTime_smul
  computableInPolyTime_pairEncoded := by
    have hp := ComputableInPolyTime.id'
      (encIn := encProd encNat (encProd encBits encBits))
    exact computableInPolyTime_binaryMod
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.bitsToNat.comp hp.snd'.fst')
        (ComputableInPolyTime.bitsToNat.comp hp.snd'.snd'))
      (computableInPolyTime_zmodOrder.comp hp.fst')
  decodeG := zmodDecode
  decodeG_encode := zmodDecode_encode
  encode_eq_of_decodeG_eq_some := encode_eq_of_zmodDecode_eq_some
  computableInPolyTime_isElemG := computableInPolyTime_zmodDecode_isSome
  decodeT := zmodDecode
  decodeT_encode := zmodDecode_encode
  encodeT_eq_of_decodeT_eq_some := encode_eq_of_zmodDecode_eq_some

/-! ### Positive checks on `n = 15 = 3 * 5` -/

/-- Key descriptor for `n = 15 = 3 * 5`. -/
def kd15 : KeyDesc zmodGroupFamily where
  pub := (15 : ℕ)
  q₁ := 3
  q₂ := 5
  prime_q₁ := by norm_num
  prime_q₂ := by norm_num
  q₁_ne_q₂ := by decide
  mul_eq := rfl

/-- Constant descriptor generator returning `kd15`. -/
def constGen15 : ℕ → ProbComp (KeyDesc zmodGroupFamily) :=
  fun _ => pure kd15

private theorem keyGen_constGen15_kd {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen zmodGroupFamily constGen15 n)).support)
    {kd : KeyDesc zmodGroupFamily} (hkd : keys.2 = encKeyDesc zmodGroupFamily kd) :
    kd = kd15 := by
  simp only [keyGen, constGen15, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hkeys
  obtain ⟨_, rfl, _, _, h⟩ := hkeys
  exact (encKeyDesc zmodGroupFamily).injective (hkd.symm.trans (congrArg Prod.snd h))

/-- Support-level decryption correctness for `constGen15` on `m = 4 < 5`. -/
example (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen zmodGroupFamily constGen15 n)).support)
    {ct : List Bool} (hct : ct ∈ (ProbComp.eval (encrypt zmodGroupFamily n keys.1 4)).support) :
    decrypt zmodGroupFamily keys.2 ct = some 4 := by
  obtain ⟨kd, hkd, hdec⟩ := decrypt_encrypt hkeys hct
  rw [keyGen_constGen15_kd hkeys hkd] at hdec
  simpa only [kd15] using hdec

/-- Support-level additive homomorphism for `constGen15` on `3 + 4 ≡ 2 [MOD 5]`. -/
example (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen zmodGroupFamily constGen15 n)).support)
    {ct₁ ct₂ : List Bool}
    (hct₁ : ct₁ ∈ (ProbComp.eval (encrypt zmodGroupFamily n keys.1 3)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (encrypt zmodGroupFamily n keys.1 4)).support) :
    ∃ ctSum : List Bool, addCiphertexts zmodGroupFamily keys.1 ct₁ ct₂ = some ctSum ∧
      decrypt zmodGroupFamily keys.2 ctSum = some 2 := by
  obtain ⟨kd, ctSum, hkd, hadd, hdec⟩ := decrypt_addCiphertexts hkeys hct₁ hct₂
  rw [keyGen_constGen15_kd hkeys hkd] at hdec
  exact ⟨ctSum, hadd, by simpa only [kd15] using hdec⟩

/-- Support-level multiplicative homomorphism for `constGen15` on `2 * 3 ≡ 1 [MOD 5]`. -/
example (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen zmodGroupFamily constGen15 n)).support)
    {ct₁ ct₂ : List Bool} {ctProd : Option (List Bool)}
    (hct₁ : ct₁ ∈ (ProbComp.eval (encrypt zmodGroupFamily n keys.1 2)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (encrypt zmodGroupFamily n keys.1 3)).support)
    (hprod : ctProd ∈ (ProbComp.eval (mulCiphertexts zmodGroupFamily n keys.1 ct₁ ct₂)).support) :
    ∃ ctT : List Bool, ctProd = some ctT ∧ decryptT zmodGroupFamily keys.2 ctT = some 1 := by
  obtain ⟨kd, ctT, hkd, hsome, hdec⟩ := decryptT_mulCiphertexts hkeys hct₁ hct₂ hprod
  rw [keyGen_constGen15_kd hkeys hkd] at hdec
  exact ⟨ctT, hsome, by simpa only [kd15] using hdec⟩

/-! ### Nonvacuity of `SubgroupDecisionHard` -/

/-- Distinguisher that tests whether `q₁ • x = 0` on encoded elements. -/
def subgroupOrderTest (F : GroupFamily) (q₁ : ℕ) : SubgroupDecisionDistinguisher F :=
  fun _ d x => pure (decide (F.G.smul (d, q₁, F.G.encode d x) = F.G.encode d 0))

theorem subgroupOrderTest_isPPT (F : GroupFamily) (q₁ : ℕ) :
    (subgroupOrderTest F q₁).IsPPT := by
  unfold SubgroupDecisionDistinguisher.IsPPT subgroupOrderTest
  have hid : ComputableInPolyTime id (encSubgroupDecisionInput F) (encSubgroupDecisionInput F) :=
    ComputableInPolyTime.id'
  have hd := encSubgroupDecisionInput_groupParameters_polyTime F hid
  have hx := encSubgroupDecisionInput_challenge_polyTime F hid
  have hlhs := F.G.computableInPolyTime_smul_comp hd (ComputableInPolyTime.const q₁) hx
  have hrhs := F.G.computableInPolyTime_encode_zero hd
  exact (hlhs.beq hrhs).isPPTOn.congr fun x => by
    simp only [id_eq, ProbComp.eval_pure, Bool.beq_eq_decide_eq]

private theorem succProbability_sdSubgroupGame_test (F : GroupFamily) (kd : KeyDesc F) (n : ℕ) :
    Game.succProbability
      (sdSubgroupGame F (fun _ => PMF.pure kd) (subgroupOrderTest F kd.q₁) n) = 1 := by
  have hpure : sdSubgroupGame F (fun _ => PMF.pure kd) (subgroupOrderTest F kd.q₁) n =
      PMF.pure true := by
    simp only [sdSubgroupGame, Game.withSetup_pure, sdSubgroupExperiment, subgroupOrderTest,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, F.G.smul_encode]
    have hzero : ∀ a : ZMod kd.q₁,
        ((kd.q₁ : ZMod (F.G.order kd.pub)) •
          (a.val • ((kd.q₂ : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub))) = 0 := fun a => by
      rw [← Nat.cast_smul_eq_nsmul (ZMod (F.G.order kd.pub)) a.val, smul_smul, smul_smul,
        ← Nat.cast_mul, ← Nat.cast_mul, Nat.mul_right_comm, kd.mul_eq, Nat.cast_mul,
        ZMod.natCast_self, zero_mul, zero_smul]
    simp only [hzero, decide_true, PMF.bind_const]
  rw [hpure, Game.succProbability, PMF.pure_apply]
  simp only [↓reduceIte, ENNReal.toNNReal_one]

private theorem succProbability_sdFullGame_test (F : GroupFamily) (kd : KeyDesc F) (n : ℕ) :
    Game.succProbability
      (sdFullGame F (fun _ => PMF.pure kd) (subgroupOrderTest F kd.q₁) n) = (kd.q₂ : ℝ≥0)⁻¹ := by
  have hdvd : kd.q₂ ∣ F.G.order kd.pub := ⟨kd.q₁, by rw [← kd.mul_eq, Nat.mul_comm]⟩
  let φ : ZMod (F.G.order kd.pub) →+ ZMod kd.q₂ := (ZMod.castHom hdvd (ZMod kd.q₂)).toAddMonoidHom
  have hsurj : Function.Surjective φ := ZMod.castHom_surjective hdvd
  have hiff : ∀ a : ZMod (F.G.order kd.pub),
      ((kd.q₁ : ZMod (F.G.order kd.pub)) • (a • F.G.generator kd.pub) = 0) ↔ φ a = 0 := by
    intro a
    rw [smul_smul, ← zero_smul (ZMod (F.G.order kd.pub)) (F.G.generator kd.pub),
      (F.G.smul_generator_injective kd.pub).eq_iff]
    conv_lhs =>
      rw [← ZMod.natCast_zmod_val a, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    conv_lhs =>
      lhs
      rw [← kd.mul_eq]
    rw [Nat.mul_dvd_mul_iff_left kd.prime_q₁.pos]
    change kd.q₂ ∣ a.val ↔ ZMod.castHom hdvd (ZMod kd.q₂) a = 0
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  simp only [sdFullGame, Game.withSetup_pure, sdFullExperiment, subgroupOrderTest,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, F.G.smul_encode,
    (F.G.encode_injective kd.pub).eq_iff]
  have hcond : (fun a : ZMod (F.G.order kd.pub) =>
      PMF.pure (decide ((kd.q₁ : ZMod (F.G.order kd.pub)) • (a • F.G.generator kd.pub) = 0))) =
      fun a => PMF.pure (decide (φ a = 0)) :=
    funext fun a => congrArg PMF.pure (decide_eq_decide.mpr (hiff a))
  have hmap :
      ((PMF.uniformOfFintype (ZMod (F.G.order kd.pub))).bind fun a =>
          PMF.pure (decide (φ a = 0))) =
        (PMF.uniformOfFintype (ZMod kd.q₂)).bind fun b => PMF.pure (decide (b = 0)) := by
    rw [← Cslib.Probability.PMF.uniformOfFintype_map_addHom φ hsurj, PMF.bind_map]
    rfl
  rw [hcond, hmap, Game.succProbability, PMF.bind_apply]
  have htsum : (∑' b : ZMod kd.q₂,
      PMF.uniformOfFintype (ZMod kd.q₂) b * PMF.pure (decide (b = 0)) true) =
      (kd.q₂ : ℝ≥0∞)⁻¹ := by
    rw [tsum_eq_single (0 : ZMod kd.q₂)]
    · simp [PMF.uniformOfFintype_apply, ZMod.card]
    · intro b hb
      simp [PMF.pure_apply, hb]
  rw [htsum, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- **Nonvacuity of `SubgroupDecisionHard`**: Subgroup Decision fails for every fixed descriptor
`kd`, since `subgroupOrderTest F kd.q₁` accepts every subgroup challenge and accepts full-group
challenges only with probability `1 / kd.q₂ ≤ 1 / 2`. -/
theorem not_subgroupDecisionHard_const (F : GroupFamily) (kd : KeyDesc F) :
    ¬ SubgroupDecisionHard F (fun _ => PMF.pure kd) := by
  intro hsd
  have hneg := hsd (subgroupOrderTest F kd.q₁) (subgroupOrderTest_isPPT F kd.q₁)
  simp only [Game.advantage, succProbability_sdSubgroupGame_test,
    succProbability_sdFullGame_test] at hneg
  refine not_negligible_const ?_ hneg
  rw [ne_eq, nnDist_eq_zero]
  intro heq
  have hmul := congrArg (fun x : ℝ≥0 => x * kd.q₂) heq
  have hne : (kd.q₂ : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr kd.prime_q₂.ne_zero
  rw [one_mul, inv_mul_cancel₀ hne] at hmul
  exact kd.prime_q₂.ne_one (Nat.cast_injective (hmul.trans Nat.cast_one.symm))

/-- Concrete nonvacuity instance on `zmodGroupFamily` at `kd15`. -/
theorem not_subgroupDecisionHard_kd15 :
    ¬ SubgroupDecisionHard zmodGroupFamily (fun _ => PMF.pure kd15) :=
  not_subgroupDecisionHard_const zmodGroupFamily kd15

/-! ### Nonzero blinding, framing validation, and cofactor-2 subgroup regressions -/

/-- No output of `keyGen` carries the identity blinding element `0`. -/
theorem zero_blinding_not_mem_support_keyGen (F : GroupFamily) (gen : ℕ → ProbComp (KeyDesc F))
    (n : ℕ) (kd : KeyDesc F) :
    (encPK F (kd.pub, F.G.encode kd.pub 0), encKeyDesc F kd) ∉
      (ProbComp.eval (keyGen F gen n)).support := by
  intro hmem
  obtain ⟨kd', _, a, hh, hk⟩ := mem_support_keyGen hmem
  obtain rfl : kd = kd' := (encKeyDesc F).injective (congrArg Prod.snd hk)
  have hpk := (encPK F).injective (congrArg Prod.fst hk)
  exact hh (F.G.encode_injective kd.pub (congrArg Prod.snd hpk).symm)

/-- A zero-blinding public key fails `isValidPK` and fails closed across `encrypt`,
`addCiphertexts`, and `mulCiphertexts`. -/
theorem zero_blinding_pk_fails_closed (F : GroupFamily) (d : F.G.Desc) (n m : ℕ)
    (ct₁ ct₂ : List Bool) :
    let pk0 := encPK F (d, F.G.encode d 0)
    isValidPK F pk0 = false ∧ encrypt F n pk0 m = pure [] ∧
      addCiphertexts F pk0 ct₁ ct₂ = none ∧ mulCiphertexts F n pk0 ct₁ ct₂ = pure none := by
  have hv : isValidPK F (encPK F (d, F.G.encode d 0)) = false := by
    simp only [isValidPK_encPK, ne_eq, not_true_eq_false, decide_false]
  exact ⟨hv, by simp only [encrypt, hv, Bool.false_eq_true, ↓reduceIte],
    by simp only [addCiphertexts, hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte],
    by simp only [mulCiphertexts, hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte]⟩

/-- Every secret-key word shorter than two bits (including `[]`, `[true]`, `[false]`) fails
`isValidSK` and causes `decrypt` and `decryptT` to fail closed to `none`. -/
theorem short_sk_fails_closed (F : GroupFamily) {sk : List Bool} (hlen : sk.length < 2)
    (ct ctT : List Bool) :
    isValidSK F sk = false ∧ decrypt F sk ct = none ∧ decryptT F sk ctT = none := by
  have hv : isValidSK F sk = false := by
    unfold isValidSK
    have hne : encProd F.G.encDesc (encProd encNat encNat) (decodeKeyTriple F sk) ≠ sk := by
      intro heq
      have hlen' := congrArg List.length heq
      simp only [encProd_apply, List.length_append, length_delimit] at hlen'
      omega
    simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_and]
  exact ⟨hv, decrypt_eq_none_of_invalid (Or.inl hv), decryptT_eq_none_of_invalid (Or.inl hv)⟩

/-- Trailing-zero padded secret keys `encKeyDesc F kd ++ [false]` fail canonical `isValidSK`
framing and fail closed to `none` in both `decrypt` and `decryptT`. -/
theorem trailing_zero_sk_fails_closed (F : GroupFamily) (kd : KeyDesc F) (ct ctT : List Bool) :
    let skBad := encKeyDesc F kd ++ [false]
    isValidSK F skBad = false ∧ decrypt F skBad ct = none ∧ decryptT F skBad ctT = none := by
  have hdec : decodeKeyTriple F (encKeyDesc F kd ++ [false]) = (kd.pub, kd.q₁, kd.q₂) := by
    have hof : ofBits (encNat kd.q₂ ++ [false]) = kd.q₂ := by
      simpa only [ofBits, List.foldr_append, List.foldr_cons, List.foldr_nil, Nat.bit_false] using
        ofBits_encNat kd.q₂
    simp only [decodeKeyTriple, encKeyDesc, Function.Embedding.coeFn_mk, encProd_apply,
      List.append_assoc, undelimit_delimit_append, dropDelimited_delimit_append,
      F.decodeDesc_enc, ofBits_encNat, hof]
  have hv : isValidSK F (encKeyDesc F kd ++ [false]) = false := by
    unfold isValidSK
    rw [hdec]
    have hne : encProd F.G.encDesc (encProd encNat encNat) (kd.pub, kd.q₁, kd.q₂) ≠
        encKeyDesc F kd ++ [false] := by
      intro heq
      have hlen := congrArg List.length heq
      simp only [encKeyDesc, Function.Embedding.coeFn_mk, List.length_append, List.length_cons,
        List.length_nil] at hlen
      omega
    simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_and]
  exact ⟨hv, decrypt_eq_none_of_invalid (Or.inl hv), decryptT_eq_none_of_invalid (Or.inl hv)⟩

/-- Cofactor-2 source-group encoding injectivity. -/
theorem cofactor2_encode_injective (d : ℕ) {x y : ZMod (2 * d + 3)}
    (h : encNat (2 * x.val) = encNat (2 * y.val)) : x = y := by
  have : NeZero (2 * d + 3) := ⟨by omega⟩
  have hnat : 2 * x.val = 2 * y.val := encNat.injective h
  exact ZMod.val_injective _ (by omega)

/-- Cofactor-2 source-group word addition agrees with `ZMod (2 * d + 3)` addition. -/
theorem cofactor2_add_encode (d : ℕ) (x y : ZMod (2 * d + 3)) :
    encNat ((ofBits (encNat (2 * x.val)) + ofBits (encNat (2 * y.val))) % (2 * (2 * d + 3))) =
      encNat (2 * (x + y).val) := by
  have : NeZero (2 * d + 3) := ⟨by omega⟩
  simp only [ofBits_encNat, ZMod.val_add, ← Nat.mul_add, Nat.mul_mod_mul_left]

/-- Cofactor-2 source-group word scalar multiplication agrees with `ZMod (2 * d + 3)` scaling. -/
theorem cofactor2_smul_encode (d a : ℕ) (x : ZMod (2 * d + 3)) :
    encNat ((a * ofBits (encNat (2 * x.val))) % (2 * (2 * d + 3))) =
      encNat (2 * ((a : ZMod (2 * d + 3)) • x).val) := by
  have : NeZero (2 * d + 3) := ⟨by omega⟩
  simp only [ofBits_encNat, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast]
  congr 1
  rw [show a * (2 * x.val) = 2 * (a * x.val) by ring, Nat.mul_mod_mul_left,
    Nat.mul_mod a x.val (2 * d + 3), Nat.mod_eq_of_lt (ZMod.val_lt x)]

/-- Cofactor-2 source generator word is computable in polynomial time. -/
theorem computableInPolyTime_cofactor2_generator :
    ComputableInPolyTime (fun d : ℕ => encNat (2 * (1 : ZMod (2 * d + 3)).val)) encNat encBits := by
  have hgen : (fun d : ℕ => encNat (2 * (1 : ZMod (2 * d + 3)).val)) = fun _ => encNat 2 := by
    funext d
    have : Fact (1 < 2 * d + 3) := ⟨by omega⟩
    rw [ZMod.val_one, mul_one]
  rw [hgen]
  exact ComputableInPolyTime.const _

/-- Cofactor-2 cyclic group family `ZMod (2 * d + 3)` embedded into even residues mod
`2 * (2 * d + 3)`, exposing non-subgroup odd torsion words in the ambient bit-string space. -/
@[reducible] def cofactor2Cyclic : CyclicGroupFamily where
  Desc := ℕ
  encDesc := encNat
  order d := 2 * d + 3
  order_ne_zero d := Nat.succ_ne_zero _
  Carrier d := ZMod (2 * d + 3)
  generator _ := 1
  card_carrier d := Nat.card_zmod (2 * d + 3)
  smul_generator_injective _ a b h := by simpa only [smul_eq_mul, mul_one] using h
  encode _ x := encNat (2 * x.val)
  encode_injective d _ _ h := cofactor2_encode_injective d h
  add p := encNat ((ofBits p.2.1 + ofBits p.2.2) % (2 * (2 * p.1 + 3)))
  add_encode := cofactor2_add_encode
  smul p := encNat ((p.2.1 * ofBits p.2.2) % (2 * (2 * p.1 + 3)))
  smul_encode := cofactor2_smul_encode
  computableInPolyTime_order := by realize_ppt
  computableInPolyTime_generator := computableInPolyTime_cofactor2_generator
  computableInPolyTime_add := by realize_ppt
  computableInPolyTime_smul := by realize_ppt

/-- Target generator `4` has full order `2 * d + 3` in `ZMod (2 * d + 3)`. -/
theorem cofactor2_smul_generatorT_injective (d : ℕ) :
    Function.Injective fun α : ZMod (2 * d + 3) => α • (4 : ZMod (2 * d + 3)) := by
  intro a b h
  have : NeZero (2 * d + 3) := ⟨by omega⟩
  have h2 : Nat.Coprime 2 (2 * d + 3) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  have h4 : Nat.Coprime 4 (2 * d + 3) := by
    simpa only [show (4 : ℕ) = 2 * 2 by rfl] using h2.mul_left h2
  have hu : IsUnit (4 : ZMod (2 * d + 3)) := (ZMod.isUnit_iff_coprime 4 (2 * d + 3)).mpr h4
  simpa only [smul_eq_mul] using hu.mul_right_cancel (by simpa only [smul_eq_mul] using h)

/-- Cofactor-2 word-level pairing agrees with `4 * u * v` in `ZMod (2 * d + 3)`. -/
theorem cofactor2_pairEncoded_encode (d : ℕ) (u v : ZMod (2 * d + 3)) :
    encNat ((ofBits (encNat (2 * u.val)) * ofBits (encNat (2 * v.val))) % (2 * d + 3)) =
      encNat ((4 * (u * v)).val) := by
  have : NeZero (2 * d + 3) := ⟨by omega⟩
  simp only [ofBits_encNat]
  congr 1
  have hcast : ((2 * u.val * (2 * v.val) : ℕ) : ZMod (2 * d + 3)) = 4 * (u * v) := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
    ring
  rw [← ZMod.val_natCast, hcast]

/-- Canonical source decoder for `cofactor2BGN`. -/
def cofactor2DecodeG (d : ℕ) (w : List Bool) : Option (ZMod (2 * d + 3)) :=
  if encNat (ofBits w) = w ∧ ofBits w % 2 = 0 ∧ ofBits w < 2 * (2 * d + 3) then
    some (((ofBits w / 2 : ℕ) : ZMod (2 * d + 3)))
  else none

/-- Decoding a canonically encoded `cofactor2BGN` source element recovers it. -/
theorem cofactor2DecodeG_encode (d : ℕ) (x : ZMod (2 * d + 3)) :
    cofactor2DecodeG d (encNat (2 * x.val)) = some x := by
  have : NeZero (2 * d + 3) := ⟨by omega⟩
  have hlt : x.val < 2 * d + 3 := ZMod.val_lt x
  have hcond : encNat (2 * x.val) = encNat (2 * x.val) ∧ (2 * x.val) % 2 = 0 ∧
      2 * x.val < 2 * (2 * d + 3) := ⟨rfl, by omega, by omega⟩
  simp only [cofactor2DecodeG, ofBits_encNat, hcond, and_self, ↓reduceIte,
    Nat.mul_div_right _ (by omega : 0 < 2), ZMod.natCast_zmod_val]

/-- `cofactor2DecodeG` accepts only canonical even source encodings. -/
theorem cofactor2_encode_eq_of_decodeG_eq_some {d : ℕ} {w : List Bool} {x : ZMod (2 * d + 3)}
    (h : cofactor2DecodeG d w = some x) : w = encNat (2 * x.val) := by
  have : NeZero (2 * d + 3) := ⟨by omega⟩
  unfold cofactor2DecodeG at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  rw [ZMod.val_natCast_of_lt (by omega : ofBits w / 2 < 2 * d + 3),
    show 2 * (ofBits w / 2) = ofBits w by omega, hc.1]

/-- Polynomial-time certificate for `cofactor2DecodeG` membership. -/
theorem computableInPolyTime_cofactor2DecodeG_isSome :
    ComputableInPolyTime (fun p : ℕ × List Bool => (cofactor2DecodeG p.1 p.2).isSome)
      (encProd encNat encBits) encBool := by
  have heq : (fun p : ℕ × List Bool => (cofactor2DecodeG p.1 p.2).isSome) =
      fun p => ((ofBits p.2).bits == p.2) && (ofBits p.2 % 2 == 0) &&
        decide (ofBits p.2 < 2 * (2 * p.1 + 3)) := by
    funext p
    unfold cofactor2DecodeG
    split_ifs with h <;> simp_all [encNat_apply]
  rw [heq]
  realize_ppt

/-- Canonical target decoder for `cofactor2BGN`. -/
def cofactor2DecodeT (d : ℕ) (w : List Bool) : Option (ZMod (2 * d + 3)) :=
  if encNat (ofBits w) = w ∧ ofBits w < 2 * d + 3 then
    some ((ofBits w : ℕ) : ZMod (2 * d + 3))
  else none

/-- Decoding a canonically encoded `cofactor2BGN` target element recovers it. -/
theorem cofactor2DecodeT_encode (d : ℕ) (x : ZMod (2 * d + 3)) :
    cofactor2DecodeT d (encNat x.val) = some x := by
  have : NeZero (2 * d + 3) := ⟨by omega⟩
  simp only [cofactor2DecodeT, ofBits_encNat, ZMod.val_lt, and_self, ↓reduceIte,
    ZMod.natCast_zmod_val]

/-- `cofactor2DecodeT` accepts only canonical target encodings. -/
theorem cofactor2_encodeT_eq_of_decodeT_eq_some {d : ℕ} {w : List Bool} {x : ZMod (2 * d + 3)}
    (h : cofactor2DecodeT d w = some x) : w = encNat x.val := by
  have : NeZero (2 * d + 3) := ⟨by omega⟩
  unfold cofactor2DecodeT at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  rw [ZMod.val_natCast_of_lt hc.2, hc.1]

/-- Cofactor-2 composite-order pairing group family with canonical polynomial-time `decodeG` and
canonical `decodeT` rejecting odd torsion words and out-of-range target words. -/
def cofactor2BGN : GroupFamily where
  G := cofactor2Cyclic
  decodeDesc := ofBits
  decodeDesc_enc := ofBits_encNat
  computableInPolyTime_decodeDesc := ComputableInPolyTime.bitsToNat
  CarrierT d := ZMod (cofactor2Cyclic.order d)
  generatorT _ := 4
  smul_generatorT_injective := cofactor2_smul_generatorT_injective
  encodeT _ z := encNat z.val
  encodeT_injective d x y h :=
    have : NeZero (2 * (d : ℕ) + 3) := ⟨Nat.succ_ne_zero _⟩
    ZMod.val_injective _ (encNat.injective h)
  addT p := encNat ((ofBits p.2.1 + ofBits p.2.2) % cofactor2Cyclic.order p.1)
  addT_encode d x y := by
    have : NeZero (2 * (d : ℕ) + 3) := ⟨Nat.succ_ne_zero _⟩
    simp only [ofBits_encNat, ZMod.val_add]
  smulT p := encNat ((p.2.1 * ofBits p.2.2) % cofactor2Cyclic.order p.1)
  smulT_encode d a x := by
    have : NeZero (2 * (d : ℕ) + 3) := ⟨Nat.succ_ne_zero _⟩
    simp only [ofBits_encNat, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  pair d := (4 : ZMod (cofactor2Cyclic.order d)) •
    LinearMap.mul (ZMod (cofactor2Cyclic.order d)) (ZMod (cofactor2Cyclic.order d))
  pair_generator d := by
    change (4 : ZMod (2 * (d : ℕ) + 3)) * ((1 : ZMod (2 * (d : ℕ) + 3)) * 1) = 4
    ring
  pairEncoded p := encNat ((ofBits p.2.1 * ofBits p.2.2) % cofactor2Cyclic.order p.1)
  pairEncoded_encode d u v := cofactor2_pairEncoded_encode d u v
  computableInPolyTime_addT := by realize_ppt [cofactor2Cyclic]
  computableInPolyTime_smulT := by realize_ppt [cofactor2Cyclic]
  computableInPolyTime_pairEncoded := by realize_ppt [cofactor2Cyclic]
  decodeG := cofactor2DecodeG
  decodeG_encode := cofactor2DecodeG_encode
  encode_eq_of_decodeG_eq_some := cofactor2_encode_eq_of_decodeG_eq_some
  computableInPolyTime_isElemG := computableInPolyTime_cofactor2DecodeG_isSome
  decodeT := cofactor2DecodeT
  decodeT_encode := cofactor2DecodeT_encode
  encodeT_eq_of_decodeT_eq_some := cofactor2_encodeT_eq_of_decodeT_eq_some

/-- Concrete `KeyDesc cofactor2BGN` at `order 6 = 15 = 3 * 5`. -/
def cofactor2Kd15 : KeyDesc cofactor2BGN where
  pub := (6 : ℕ)
  q₁ := 3
  q₂ := 5
  prime_q₁ := by norm_num
  prime_q₂ := by norm_num
  q₁_ne_q₂ := by decide
  mul_eq := rfl

/-- Non-subgroup order-2 torsion word in `cofactor2BGN`. -/
def torsionWord (d : cofactor2BGN.G.Desc) : List Bool := encNat (cofactor2BGN.G.order d)

/-- Non-subgroup shifted ciphertext word in `cofactor2BGN`. -/
def shiftedWord (d : cofactor2BGN.G.Desc) (x : ZMod (cofactor2BGN.G.order d)) : List Bool :=
  encNat ((2 * x.val + cofactor2BGN.G.order d) % (2 * cofactor2BGN.G.order d))

/-- Positive round-trip check on `cofactor2BGN` at `cofactor2Kd15`: honest encryptions, additions,
and re-randomized multiplications all decrypt as expected. -/
example (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen cofactor2BGN (fun _ => pure cofactor2Kd15) n)).support)
    {ct₁ ct₂ : List Bool} {ctProd : Option (List Bool)}
    (hct₁ : ct₁ ∈ (ProbComp.eval (encrypt cofactor2BGN n keys.1 2)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (encrypt cofactor2BGN n keys.1 3)).support)
    (hprod : ctProd ∈ (ProbComp.eval (mulCiphertexts cofactor2BGN n keys.1 ct₁ ct₂)).support) :
    decrypt cofactor2BGN keys.2 ct₁ = some 2 ∧
      (∃ ctSum, addCiphertexts cofactor2BGN keys.1 ct₁ ct₂ = some ctSum ∧
        decrypt cofactor2BGN keys.2 ctSum = some 0) ∧
      (∃ ctT, ctProd = some ctT ∧ decryptT cofactor2BGN keys.2 ctT = some 1) := by
  have hkd : ∀ kd : KeyDesc cofactor2BGN, keys.2 = encKeyDesc cofactor2BGN kd →
      kd = cofactor2Kd15 := fun kd heq => by
    simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff] at hkeys
    obtain ⟨_, rfl, _, _, h⟩ := hkeys
    exact (encKeyDesc cofactor2BGN).injective (heq.symm.trans (congrArg Prod.snd h))
  obtain ⟨kd₁, hk₁, hd₁⟩ := decrypt_encrypt hkeys hct₁
  obtain ⟨kd₂, ctSum, hk₂, hadd, hd₂⟩ := decrypt_addCiphertexts hkeys hct₁ hct₂
  obtain ⟨kd₃, ctT, hk₃, hsome, hd₃⟩ := decryptT_mulCiphertexts hkeys hct₁ hct₂ hprod
  rw [hkd kd₁ hk₁] at hd₁
  rw [hkd kd₂ hk₂] at hd₂
  rw [hkd kd₃ hk₃] at hd₃
  exact ⟨by simpa only [cofactor2Kd15] using hd₁,
    ⟨ctSum, hadd, by simpa only [cofactor2Kd15] using hd₂⟩,
    ⟨ctT, hsome, by simpa only [cofactor2Kd15] using hd₃⟩⟩

/-- On `cofactor2BGN`, a torsion word fails `isElemG`, so `decrypt`, `addCiphertexts`, and
`mulCiphertexts` fail closed to `none` / `pure none`, and a torsion public key fails closed across
`encrypt`, `addCiphertexts`, and `mulCiphertexts`. -/
theorem cofactor2_torsion_fails_closed (kd : KeyDesc cofactor2BGN) (n m : ℕ)
    (hWord ct₁ ct₂ : List Bool) :
    let pk := encPK cofactor2BGN (kd.pub, hWord)
    let pkBad := encPK cofactor2BGN (kd.pub, torsionWord kd.pub)
    cofactor2BGN.isElemG (kd.pub, torsionWord kd.pub) = false ∧
      torsionWord kd.pub ∉ Set.range (cofactor2BGN.G.encode kd.pub) ∧
      decrypt cofactor2BGN (encKeyDesc cofactor2BGN kd) (torsionWord kd.pub) = none ∧
      addCiphertexts cofactor2BGN pk (torsionWord kd.pub) ct₂ = none ∧
      mulCiphertexts cofactor2BGN n pk (torsionWord kd.pub) ct₂ = pure none ∧
      isValidPK cofactor2BGN pkBad = false ∧
      encrypt cofactor2BGN n pkBad m = pure [] ∧
      addCiphertexts cofactor2BGN pkBad ct₁ ct₂ = none ∧
      mulCiphertexts cofactor2BGN n pkBad ct₁ ct₂ = pure none := by
  let d : ℕ := kd.pub
  have hodd : (2 * d + 3) % 2 = 1 := by omega
  have ht : cofactor2BGN.isElemG (kd.pub, torsionWord kd.pub) = false := by
    change (if encNat (ofBits (encNat (2 * d + 3))) = encNat (2 * d + 3) ∧
        ofBits (encNat (2 * d + 3)) % 2 = 0 ∧
        ofBits (encNat (2 * d + 3)) < 2 * (2 * d + 3) then
      some (((ofBits (encNat (2 * d + 3)) / 2 : ℕ) : ZMod (2 * d + 3))) else none).isSome = false
    simp only [ofBits_encNat, hodd, one_ne_zero, false_and, and_false, ↓reduceIte,
      Option.isSome_none]
  have hnotMem : torsionWord kd.pub ∉ Set.range (cofactor2BGN.G.encode kd.pub) := fun hmem => by
    have htrue := (cofactor2BGN.isElemG_eq_true_iff kd.pub (torsionWord kd.pub)).mpr hmem
    simp [ht] at htrue
  have hv : isValidPK cofactor2BGN (encPK cofactor2BGN (kd.pub, torsionWord kd.pub)) = false := by
    unfold isValidPK
    dsimp only
    rw [pkDesc_encPK, pkH_encPK, ht, Bool.and_false, Bool.false_and]
  refine ⟨ht, hnotMem,
    decrypt_eq_none_of_invalid (Or.inr (by simpa only [decodeKeyTriple_encKeyDesc] using ht)),
    by simp only [addCiphertexts, pkDesc_encPK, ht, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte],
    by simp only [mulCiphertexts, pkDesc_encPK, ht, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte],
    hv, by simp only [encrypt, hv, Bool.false_eq_true, ↓reduceIte],
    by simp only [addCiphertexts, hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte],
    by simp only [mulCiphertexts, hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte]⟩

/-- On `cofactor2BGN`, a non-subgroup shifted ciphertext fails `isElemG` (failing closed in
`decrypt`, `addCiphertexts`, and `mulCiphertexts`), and an out-of-range target word fails
`isElemGT` (failing closed in `decryptT`). -/
theorem cofactor2_shifted_and_target_fail_closed (kd : KeyDesc cofactor2BGN) (n : ℕ)
    (x : ZMod (cofactor2BGN.G.order kd.pub)) (hWord ct₂ : List Bool) :
    let pk := encPK cofactor2BGN (kd.pub, hWord)
    let ctBad := shiftedWord kd.pub x
    let ctTBad := encNat (cofactor2BGN.G.order kd.pub)
    cofactor2BGN.isElemG (kd.pub, ctBad) = false ∧
      ctBad ∉ Set.range (cofactor2BGN.G.encode kd.pub) ∧
      decrypt cofactor2BGN (encKeyDesc cofactor2BGN kd) ctBad = none ∧
      addCiphertexts cofactor2BGN pk ctBad ct₂ = none ∧
      mulCiphertexts cofactor2BGN n pk ctBad ct₂ = pure none ∧
      cofactor2BGN.isElemGT (kd.pub, ctTBad) = false ∧
      ctTBad ∉ Set.range (cofactor2BGN.encodeT kd.pub) ∧
      decryptT cofactor2BGN (encKeyDesc cofactor2BGN kd) ctTBad = none := by
  let d : ℕ := kd.pub
  have hmod2 : ((2 * x.val + cofactor2BGN.G.order kd.pub) %
      (2 * cofactor2BGN.G.order kd.pub)) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _)]
    change (2 * x.val + (2 * d + 3)) % 2 = 1
    omega
  have hs : cofactor2BGN.isElemG (kd.pub, shiftedWord kd.pub x) = false := by
    change (if encNat (ofBits (shiftedWord kd.pub x)) = shiftedWord kd.pub x ∧
        ofBits (shiftedWord kd.pub x) % 2 = 0 ∧
        ofBits (shiftedWord kd.pub x) < 2 * (2 * d + 3) then
      some (((ofBits (shiftedWord kd.pub x) / 2 : ℕ) : ZMod (2 * d + 3))) else none).isSome = false
    simp only [shiftedWord, ofBits_encNat, hmod2, one_ne_zero, false_and, and_false, ↓reduceIte,
      Option.isSome_none]
  have hsNotMem : shiftedWord kd.pub x ∉ Set.range (cofactor2BGN.G.encode kd.pub) := fun hmem => by
    have htrue := (cofactor2BGN.isElemG_eq_true_iff kd.pub (shiftedWord kd.pub x)).mpr hmem
    simp [hs] at htrue
  have htT : cofactor2BGN.isElemGT (kd.pub, encNat (cofactor2BGN.G.order kd.pub)) = false := by
    change (if encNat (ofBits (encNat (2 * d + 3))) = encNat (2 * d + 3) ∧
        ofBits (encNat (2 * d + 3)) < 2 * d + 3 then
      some ((ofBits (encNat (2 * d + 3)) : ℕ) : ZMod (2 * d + 3)) else none).isSome = false
    simp only [ofBits_encNat, lt_self_iff_false, and_false, ↓reduceIte, Option.isSome_none]
  have htTNotMem : encNat (cofactor2BGN.G.order kd.pub) ∉ Set.range (cofactor2BGN.encodeT kd.pub) :=
    fun hmem => by
      have htrue :=
        (cofactor2BGN.isElemGT_eq_true_iff kd.pub (encNat (cofactor2BGN.G.order kd.pub))).mpr hmem
      simp only [htT, Bool.false_eq_true] at htrue
  refine ⟨hs, hsNotMem,
    decrypt_eq_none_of_invalid (Or.inr (by simpa only [decodeKeyTriple_encKeyDesc] using hs)),
    by simp only [addCiphertexts, pkDesc_encPK, hs, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte],
    by simp only [mulCiphertexts, pkDesc_encPK, hs, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte],
    htT, htTNotMem,
    decryptT_eq_none_of_invalid (Or.inr (by simpa only [decodeKeyTriple_encKeyDesc] using htT))⟩

/-- A non-canonically framed public key whose decoded `(d, hWord)` is a valid non-identity element
still fails `isValidPK` and fails closed across `encrypt`, `addCiphertexts`, and
`mulCiphertexts`. -/
theorem malformed_pk_framing_fails_closed (n m : ℕ) (ct₁ ct₂ : List Bool) :
    let d15 : zmodGroupFamily.G.Desc := (15 : ℕ)
    let pkBad := delimit (encNat 15 ++ [false]) ++
      zmodGroupFamily.G.encode d15 (zmodGroupFamily.G.generator d15)
    zmodGroupFamily.isElemG (pkDesc zmodGroupFamily pkBad, pkH pkBad) = true ∧
      pkH pkBad ≠ zmodGroupFamily.G.encode (pkDesc zmodGroupFamily pkBad) 0 ∧
      isValidPK zmodGroupFamily pkBad = false ∧
      encrypt zmodGroupFamily n pkBad m = pure [] ∧
      addCiphertexts zmodGroupFamily pkBad ct₁ ct₂ = none ∧
      mulCiphertexts zmodGroupFamily n pkBad ct₁ ct₂ = pure none := by
  have hv : isValidPK zmodGroupFamily
      (delimit (encNat 15 ++ [false]) ++
        zmodGroupFamily.G.encode (15 : ℕ) (zmodGroupFamily.G.generator (15 : ℕ))) = false := by
    decide
  refine ⟨by decide, by decide, hv,
    by simp only [encrypt, hv, Bool.false_eq_true, ↓reduceIte],
    by simp only [addCiphertexts, hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte],
    by simp only [mulCiphertexts, hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte]⟩

/-- Canonically framed secret keys violating each individual factor guard of `isValidSK`
(`q₁ = 1`, `q₂ = 1`, non-coprime `(3, 3)`, and wrong product `(3, 7)` for order `15`) fail
`isValidSK` and fail closed to `none` in both `decrypt` and `decryptT`. -/
theorem bad_factor_sk_fails_closed (ct ctT : List Bool) :
    let encSK := encProd zmodGroupFamily.G.encDesc (encProd encNat encNat)
    let skQ1 := encSK ((15 : ℕ), 1, 15)
    let skQ2 := encSK ((15 : ℕ), 15, 1)
    let skNonCop := encSK ((9 : ℕ), 3, 3)
    let skBadProd := encSK ((15 : ℕ), 3, 7)
    (isValidSK zmodGroupFamily skQ1 = false ∧
      decrypt zmodGroupFamily skQ1 ct = none ∧ decryptT zmodGroupFamily skQ1 ctT = none) ∧
    (isValidSK zmodGroupFamily skQ2 = false ∧
      decrypt zmodGroupFamily skQ2 ct = none ∧ decryptT zmodGroupFamily skQ2 ctT = none) ∧
    (isValidSK zmodGroupFamily skNonCop = false ∧
      decrypt zmodGroupFamily skNonCop ct = none ∧ decryptT zmodGroupFamily skNonCop ctT = none) ∧
    (isValidSK zmodGroupFamily skBadProd = false ∧
      decrypt zmodGroupFamily skBadProd ct = none ∧
      decryptT zmodGroupFamily skBadProd ctT = none) := by
  let encSK := encProd zmodGroupFamily.G.encDesc (encProd encNat encNat)
  have h1 : isValidSK zmodGroupFamily (encSK ((15 : ℕ), 1, 15)) = false := by decide
  have h2 : isValidSK zmodGroupFamily (encSK ((15 : ℕ), 15, 1)) = false := by decide
  have h3 : isValidSK zmodGroupFamily (encSK ((9 : ℕ), 3, 3)) = false := by decide
  have h4 : isValidSK zmodGroupFamily (encSK ((15 : ℕ), 3, 7)) = false := by decide
  exact ⟨⟨h1, decrypt_eq_none_of_invalid (Or.inl h1), decryptT_eq_none_of_invalid (Or.inl h1)⟩,
    ⟨h2, decrypt_eq_none_of_invalid (Or.inl h2), decryptT_eq_none_of_invalid (Or.inl h2)⟩,
    ⟨h3, decrypt_eq_none_of_invalid (Or.inl h3), decryptT_eq_none_of_invalid (Or.inl h3)⟩,
    ⟨h4, decrypt_eq_none_of_invalid (Or.inl h4), decryptT_eq_none_of_invalid (Or.inl h4)⟩⟩

/-- On `cofactor2BGN`, a non-subgroup second ciphertext `ct₂ = torsionWord kd.pub` fails closed in
`addCiphertexts` and `mulCiphertexts` even when both `pk` and `ct₁` are valid. -/
theorem cofactor2_torsion_second_ct_fails_closed (kd : KeyDesc cofactor2BGN) (n : ℕ) :
    let gWord := cofactor2BGN.G.encode kd.pub (cofactor2BGN.G.generator kd.pub)
    let pk := encPK cofactor2BGN (kd.pub, gWord)
    let ct₂ := torsionWord kd.pub
    isValidPK cofactor2BGN pk = true ∧ cofactor2BGN.isElemG (kd.pub, gWord) = true ∧
      cofactor2BGN.isElemG (kd.pub, ct₂) = false ∧
      addCiphertexts cofactor2BGN pk gWord ct₂ = none ∧
      mulCiphertexts cofactor2BGN n pk gWord ct₂ = pure none := by
  have hgne : cofactor2BGN.G.generator kd.pub ≠ 0 := by
    let d : ℕ := kd.pub
    have : Nontrivial (ZMod (2 * d + 3)) := ZMod.nontrivial_iff.mpr (by omega)
    exact one_ne_zero (α := ZMod (2 * d + 3))
  have hvpk : isValidPK cofactor2BGN
      (encPK cofactor2BGN (kd.pub, cofactor2BGN.G.encode kd.pub
        (cofactor2BGN.G.generator kd.pub))) = true := by
    rw [isValidPK_encPK, decide_eq_true hgne]
  have hct₁ : cofactor2BGN.isElemG (kd.pub, cofactor2BGN.G.encode kd.pub
      (cofactor2BGN.G.generator kd.pub)) = true :=
    cofactor2BGN.isElemG_encode kd.pub (cofactor2BGN.G.generator kd.pub)
  have hct₂ := (cofactor2_torsion_fails_closed kd n 0 [] [] []).1
  refine ⟨hvpk, hct₁, hct₂,
    by simp only [addCiphertexts, pkDesc_encPK, hvpk, hct₁, hct₂, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte],
    by simp only [mulCiphertexts, pkDesc_encPK, hvpk, hct₁, hct₂, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]⟩

end CslibFrontierTests.Crypto.BGNSecurity
