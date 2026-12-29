/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Obfuscation.Basic
public import CslibFrontier.Crypto.Computational.Obfuscation.SPRG.Defs
public import CslibFrontier.Crypto.Computational.AdvancedEnc.PHFE.Defs
public import CslibFrontier.Crypto.Computational.Obfuscation.FE.CompactFE
import CslibFrontier.Computability.Circuit.Boolean.Decoding
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.NormNum

/-!
# Non-vacuity and boundary tests for `iO`, `sPRG`, `DeltaRG`, `PHFE`, and `CompactFE`

Exercises `Obfuscation.Basic`, `Obfuscation.SPRG.Defs`, `PHFE.Defs`, and `Obfuscation.FE.CompactFE`
on `n = 0` circuits, input-reading `IsPPT` and `Correct` obfuscator / `sPRG` / `DeltaRG` / `SKPHFE`
/ `PHFESimulator` / `CompactPKFE` / `CompactSKFE` witnesses, non-empty `SparseTerm` (`pubDeg > 0`)
`HasArithNC0Deg2` certificates, positive `SKPHFE` SIM security (exercising `encUnary nPriv` in
`encPHFESimInput`) alongside cleartext refutations, multi-output (`m = 2`) `CompactPKFE`/
`CompactSKFE` refutations, a 1-time-pad `CompactSKFE` separating 1-CT from multi-CT security, and
positive `constPKFE` compactness and multi-CT `toCompactSKFE` witnesses.
-/

public section
namespace CslibFrontierTests.Crypto.ObfuscationInterfaces

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Crypto.Obfuscation
open Cslib.Crypto.Obfuscation.SPRG Cslib.Crypto.PHFE Cslib.Crypto.Obfuscation.FE
open Cslib.Probability Turing.MultiTapeTM Filter
open scoped NNReal

/-! ### Shared refutation helpers -/

private theorem at_m_of_subExp {d : ℕ} {P : ℕ → ℕ → Prop} (m : ℕ)
    (h : ∀ᶠ κ in atTop, ∀ m' : ℕ, m' ^ d ≤ κ → P κ m') : ∃ N, P N m := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h
  refine ⟨max N₀ (m ^ d), hN₀ (max N₀ (m ^ d)) (le_max_left _ _) m (le_max_right _ _)⟩

private theorem not_circuitIndistinguishableAt_pure_ne {u v : List Bool} (hne : u ≠ v)
    {w sizeBound : ℕ} {err : ℝ≥0} (herr : err < 1) :
    ¬ CircuitIndistinguishableAt w sizeBound err (PMF.pure u) (PMF.pure v) := by
  rintro ⟨hX, hY, hsec⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp fun heq =>
    hne (toFixedBitString_injective_on (hX u (by simp)) (hY v (by simp)) heq)
  let D : Circuit signature (2 * w + 1) 1 := Circuit.wiring signature fun _ => i
  have hadv : circuitDistinguishingAdvantage D (PMF.pure u) (PMF.pure v) = 1 := by
    apply NNReal.eq
    rw [coe_circuitDistinguishingAdvantage]
    simp only [PMF.pure_map, D, Circuit.eval_wiring, Function.comp_apply]
    cases hu : toFixedBitString w u i <;> cases hv : toFixedBitString w v i <;>
      first | exact absurd (hu.trans hv.symm) hi | simp
  exact not_lt_of_ge (hadv ▸ hsec D (by simp [D])) herr

private theorem not_circuitIndistinguishableAt_pure_vs_bool {f : Bool → List Bool}
    (hne : f false ≠ f true) {w sizeBound : ℕ} {err : ℝ≥0} (herr : err < 1 / 2) :
    ¬ CircuitIndistinguishableAt w sizeBound err
        (PMF.pure (f false)) ((PMF.uniformOfFintype Bool).map f) := by
  rintro ⟨hX, hY, hsec⟩
  have h1 : (f true).length ≤ w :=
    hY (f true) ((PMF.mem_support_map_iff _ _ _).mpr ⟨true, by simp, rfl⟩)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp fun heq =>
    hne (toFixedBitString_injective_on (hX (f false) (by simp)) h1 heq)
  let D : Circuit signature (2 * w + 1) 1 := Circuit.wiring signature fun _ => i
  have hmap : ((PMF.uniformOfFintype Bool).map f).map
      (fun bs => D.eval interpretation (toFixedBitString w bs) 0) = PMF.uniformOfFintype Bool := by
    rw [PMF.map_comp]
    have hbij : Function.Bijective (fun b => toFixedBitString w (f b) i) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab => by
        cases a <;> cases b <;> first | rfl | exact absurd hab hi | exact absurd hab.symm hi, rfl⟩
    ext x
    simp only [PMF.map_apply, D, Circuit.eval_wiring, Function.comp_apply,
      PMF.uniformOfFintype_apply, Fintype.card_bool, tsum_bool]
    obtain ⟨b, rfl⟩ := hbij.2 x
    cases b <;> simp [hi, Ne.symm hi]
  have hadv : circuitDistinguishingAdvantage D
      (PMF.pure (f false)) ((PMF.uniformOfFintype Bool).map f) = 1 / 2 := by
    apply NNReal.eq
    rw [coe_circuitDistinguishingAdvantage, hmap]
    simp only [PMF.pure_map, D, Circuit.eval_wiring, Function.comp_apply,
      PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    cases toFixedBitString w (f false) i <;> norm_num
  exact not_lt_of_ge (hadv ▸ hsec D (by simp [D])) herr

/-! ### 1. `n = 0` Boolean circuits and verbatim-leaking obfuscator refutations -/

/-- First 0-input, 2-gate De Morgan circuit outputting `false`. -/
def zeroCircuitA : BoolCircuit :=
  ⟨0, ⟨.gate (.gate .empty ⟨.const false, Fin.elim0⟩) ⟨.const false, Fin.elim0⟩,
    fun _ => .gate ⟨0, by omega⟩⟩⟩

/-- Second 0-input, 2-gate De Morgan circuit outputting `false` (second gate `const true`). -/
def zeroCircuitB : BoolCircuit :=
  ⟨0, ⟨.gate (.gate .empty ⟨.const false, Fin.elim0⟩) ⟨.const true, Fin.elim0⟩,
    fun _ => .gate ⟨0, by omega⟩⟩⟩

/-- `zeroCircuitA` and `zeroCircuitB` are same-shape, functionally equivalent, and distinct. -/
theorem zeroCircuit_sameShape_funcEquiv_ne :
    zeroCircuitA.SameShape zeroCircuitB ∧ zeroCircuitA.FuncEquiv zeroCircuitB ∧
      encCircuit 1 zeroCircuitA ≠ encCircuit 1 zeroCircuitB := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, fun _ => rfl⟩, fun h => ?_⟩
  have heq := (encCircuit 1).injective h
  simp [zeroCircuitA, zeroCircuitB] at heq

/-- Any obfuscator outputting `encCircuit 1 C` verbatim fails `IsUniformIO`. -/
theorem not_isUniformIO_of_leak {O : IndistinguishabilityObfuscator}
    (hleak : ∀ κ C, O.obf κ C = pure (encCircuit 1 C)) : ¬ O.IsUniformIO := by
  rintro ⟨-, -, hsec⟩
  obtain ⟨hShape, hEq, hne⟩ := zeroCircuit_sameShape_funcEquiv_ne
  let D : ℕ → List Bool → ProbComp Bool := fun _ w => pure (decide (w = encCircuit 1 zeroCircuitA))
  have hD : IsPPTOn (encProd encUnary encBits) encBool (fun p => D p.1 p.2) :=
    (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd encUnary encBits)
      (ComputableInPolyTime.const _)).isPPTOn
  have h0 : Tendsto (fun κ => Game.advantage
      (distinguishingGame (ProbComp.eval (O.obf κ zeroCircuitA)) (D κ))
      (distinguishingGame (ProbComp.eval (O.obf κ zeroCircuitB)) (D κ))) atTop (nhds 0) := by
    simpa only [pow_zero, one_mul] using hsec (fun _ => zeroCircuitA) (fun _ => zeroCircuitB)
      (by fun_prop) (fun _ => hShape) (fun _ => hEq) D hD 0
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h0.eventually (Iio_mem_nhds (one_pos : (0 : ℝ≥0) < 1)))
  have hlt := hN N le_rfl
  rw [← NNReal.coe_lt_coe, Game.coe_advantage] at hlt
  simp [hleak, D, distinguishingGame_eq_bind, Ne.symm hne, Game.succProbability] at hlt

/-- Any obfuscator outputting `encCircuit 1 C` verbatim fails `IsNonuniformIO`. -/
theorem not_isNonuniformIO_of_leak {O : IndistinguishabilityObfuscator}
    (hleak : ∀ κ C, O.obf κ C = pure (encCircuit 1 C)) : ¬ O.IsNonuniformIO :=
  fun h => not_isUniformIO_of_leak hleak h.toUniformIO

/-- Any obfuscator outputting `encCircuit 1 C` verbatim fails `IsSubExpIO`. -/
theorem not_isSubExpIO_of_leak {O : IndistinguishabilityObfuscator}
    (hleak : ∀ κ C, O.obf κ C = pure (encCircuit 1 C)) : ¬ O.IsSubExpIO :=
  fun h => not_isUniformIO_of_leak hleak h.toUniformIO

/-- Concrete verbatim obfuscator refuting `IsSubExpIO` and `IsNonuniformIO`. -/
def verbatimObfuscator : IndistinguishabilityObfuscator :=
  ⟨fun _ C => pure (encCircuit 1 C), fun _ _ => false⟩

/-- `verbatimObfuscator` fails `IsSubExpIO` and `IsNonuniformIO`. -/
theorem verbatimObfuscator_not_io :
    ¬ verbatimObfuscator.IsSubExpIO ∧ ¬ verbatimObfuscator.IsNonuniformIO :=
  ⟨not_isSubExpIO_of_leak (fun _ _ => rfl), not_isNonuniformIO_of_leak (fun _ _ => rfl)⟩

/-- Total polynomial-time decoder for De Morgan circuit codes `encCode`. -/
private def decCircuitCode : Decoder encCode :=
  Decoder.pair (Decoder.list (Decoder.pair decOp (Decoder.list Decoder.nat)))
    (Decoder.list Decoder.nat)

/-- Input-reading, functionally correct obfuscator encoding `C` via `encCircuit 1` and evaluating
the decoded De Morgan circuit in polynomial time on input bits. -/
def evalObfuscator : IndistinguishabilityObfuscator where
  obf _ C := pure (encCircuit 1 C)
  eval P x :=
    let code := decCircuitCode.decode (Cslib.Encoding.dropDelimited P)
    evalOutput x code.1 (code.2.getD 0 0)

/-- `evalObfuscator` witnesses input-reading `IndistinguishabilityObfuscator.IsPPT` and
`IndistinguishabilityObfuscator.Correct` while refuting `IsUniformIO`. -/
theorem evalObfuscator_isPPT_and_correct :
    evalObfuscator.IsPPT ∧ evalObfuscator.Correct ∧ ¬ evalObfuscator.IsUniformIO := by
  have hPPT : evalObfuscator.IsPPT := by
    refine ⟨(ComputableInPolyTime.of_enc_eq (encD := encBits)
      (encObfInput_circuit_polyTime ComputableInPolyTime.id') fun _ => rfl).isPPTOn, ?_⟩
    have hcode := decCircuitCode.computableInPolyTime.comp
      (ComputableInPolyTime.dropDelimited.comp
        (encEvalInput_program_polyTime ComputableInPolyTime.id'))
    have hout := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hcode.snd'
      (ComputableInPolyTime.const 0)
    exact computableInPolyTime_evalOutput
      (encEvalInput_inputBits_polyTime ComputableInPolyTime.id') hcode.fst' hout
  have hCorr : evalObfuscator.Correct := by
    intro κ C P hP x
    simp only [evalObfuscator, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hP
    subst hP
    dsimp only [evalObfuscator]
    rw [encCircuit_apply, encProd_apply, Cslib.Encoding.dropDelimited_delimit_append,
      decCircuitCode.decode_enc, Circuit.eval_eq_evalOutput]
    simp [Circuit.code, List.getD_eq_getElem?_getD]
  exact ⟨hPPT, hCorr, not_isUniformIO_of_leak fun _ _ => rfl⟩

/-! ### 2. `SPRGScheme` and `DeltaRGScheme` non-vacuity and stretch-guard witnesses -/

/-- `HasPolyStretch` rejects constant `1 → 1` schedules (verifying genuine stretch in `n`). -/
theorem not_hasPolyStretch_const : ¬ HasPolyStretch (fun (_ : ℕ) (_ : ℕ) => 1) := by
  rintro ⟨num, den, N₀, hden, hlt, hbound⟩
  have h := hbound 0 (max N₀ 2) (le_max_left _ _)
  have h2 : 2 ≤ max N₀ 2 := le_max_right _ _
  have hpow : 4 ≤ max N₀ 2 ^ num :=
    (show 4 = 2 ^ 2 by rfl).trans_le
      ((Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ num)).trans
        (Nat.pow_le_pow_left h2 num))
  simp only [one_pow] at h
  omega

private theorem computable_replicate_terms {Param : Type} {encParam : Param ↪ List Bool}
    {Index : Param → Type} {encIndex : ∀ p, Index p ↪ List Bool}
    {seedParam : Param → ℕ} (hSeed : ComputableInPolyTime seedParam encParam encUnary)
    {p : ℕ} (terms : List (SparseTerm p)) :
    ComputableInPolyTime
      (fun x : ParamIndex Param Index =>
        (⟨x.param, List.replicate (seedParam x.param ^ 2 + 1) terms⟩ :
          SparsePolyList Param (fun _ => p)))
      (encParamIndex Param encParam Index encIndex)
      (encSparsePolyList Param encParam (fun _ => p)) := by
  have hParam := encParamIndex_param_polyTime Param encParam Index encIndex
    ComputableInPolyTime.id'
  have hCount : ComputableInPolyTime
      (fun x : ParamIndex Param Index => seedParam x.param ^ 2 + 1)
      (encParamIndex Param encParam Index encIndex) encUnary :=
    ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.unary_pow 2).comp (hSeed.comp hParam))
      (ComputableInPolyTime.const 1)
  have hRep : ComputableInPolyTime
      (fun x : ParamIndex Param Index =>
        List.replicate (seedParam x.param ^ 2 + 1) terms)
      (encParamIndex Param encParam Index encIndex)
      (encList (encList (encSparseTerm p))) :=
    ComputableInPolyTime.replicate hCount (ComputableInPolyTime.const terms)
  exact encSparsePolyList_mk_polyTime Param encParam (fun _ => p) hParam
    (ComputableInPolyTime.of_enc_eq hRep fun _ => rfl)

private theorem encZModVec_one_undelimit (p : ℕ) (v : Fin 1 → ZMod p) :
    Cslib.Encoding.undelimit (PrimeLWE.encZModVec 1 p v) = PrimeLWE.encZMod p (v 0) := by
  simp [PrimeLWE.encZModVec]

private theorem encZModVec_const_eq_replicate (m p : ℕ) (a : ZMod p) :
    PrimeLWE.encZModVec m p (fun _ => a) =
      encList encBits (List.replicate m (PrimeLWE.encZMod p a)) := by
  rw [PrimeLWE.encZModVec, Function.Embedding.coeFn_mk, encList_eq_encList_bits_map,
    List.ofFn_const, List.map_replicate]

private theorem computable_pubRead_sdSamp {Param : Type} {encParam : Param ↪ List Bool}
    {seedParam : Param → ℕ} (hSeed : ComputableInPolyTime seedParam encParam encUnary) (p : ℕ) :
    ComputableInPolyTime
      (fun x : ParamIndex Param (fun _ => ℕ) =>
        (⟨x.param, ⟨fun _ => (1 : ZMod p), fun _ => 0⟩⟩ :
          ParamSeedPair Param (fun _ => 1) seedParam (fun _ => p)))
      (encParamIndex Param encParam (fun _ => ℕ) (fun _ => encUnary))
      (encParamSeedPair Param encParam (fun _ => 1) seedParam (fun _ => p)) := by
  have hParam := encParamIndex_param_polyTime Param encParam (fun _ => ℕ) (fun _ => encUnary)
    ComputableInPolyTime.id'
  have hPriv : ComputableInPolyTime
      (fun x : ParamIndex Param (fun _ => ℕ) =>
        List.replicate (seedParam x.param) (PrimeLWE.encZMod p 0))
      (encParamIndex Param encParam (fun _ => ℕ) (fun _ => encUnary)) (encList encBits) :=
    ComputableInPolyTime.replicate (hSeed.comp hParam)
      (ComputableInPolyTime.const (PrimeLWE.encZMod p 0))
  have hPubConst : ComputableInPolyTime
      (fun _ : ParamIndex Param (fun _ => ℕ) => PrimeLWE.encZModVec 1 p fun _ => 1)
      (encParamIndex Param encParam (fun _ => ℕ) (fun _ => encUnary)) encBits :=
    ComputableInPolyTime.const (PrimeLWE.encZModVec 1 p fun _ => 1)
  have hSeeds : ComputableInPolyTime
      (fun x : ParamIndex Param (fun _ => ℕ) =>
        encSeedPair 1 (seedParam x.param) p ⟨fun _ => (1 : ZMod p), fun _ => 0⟩)
      (encParamIndex Param encParam (fun _ => ℕ) (fun _ => encUnary)) encBits :=
    ComputableInPolyTime.of_enc_eq (hPubConst.prod hPriv) fun x => by
      simp [encSeedPair_apply, encSeedPairFields, encZModVec_const_eq_replicate]
  exact encParamSeedPair_mk_polyTime Param encParam (fun _ => 1) seedParam (fun _ => p)
    hParam hSeeds

private theorem computable_pubRead_eval {Param : Type} {encParam : Param ↪ List Bool}
    {seedParam : Param → ℕ} (hSeed : ComputableInPolyTime seedParam encParam encUnary) (p : ℕ) :
    ComputableInPolyTime
      (fun x : EvalInput Param (fun _ => 1) seedParam (fun _ => p) (fun _ => ℕ) =>
        (⟨x.param, fun _ => x.seeds.pubSeed 0⟩ :
          ParamOutput Param (fun q => seedParam q ^ 2 + 1) (fun _ => p)))
      (encEvalInput Param encParam (fun _ => 1) seedParam (fun _ => p)
        (fun _ => ℕ) (fun _ => encUnary))
      (encParamOutput Param encParam (fun q => seedParam q ^ 2 + 1) (fun _ => p)) := by
  let encIn := encEvalInput Param encParam (fun _ => 1) seedParam (fun _ => p)
    (fun _ => ℕ) (fun _ => encUnary)
  have hParam := encEvalInput_param_polyTime Param encParam (fun _ => 1) seedParam (fun _ => p)
    (fun _ => ℕ) (fun _ => encUnary) ComputableInPolyTime.id'
  have hSeeds := encEvalInput_seeds_polyTime Param encParam (fun _ => 1) seedParam (fun _ => p)
    (fun _ => ℕ) (fun _ => encUnary) ComputableInPolyTime.id'
  have hPub0 : ComputableInPolyTime
      (fun x : EvalInput Param (fun _ => 1) seedParam (fun _ => p) (fun _ => ℕ) =>
        PrimeLWE.encZMod p (x.seeds.pubSeed 0)) encIn encBits :=
    ComputableInPolyTime.of_enc_eq
      (ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.undelimit.comp hSeeds)) fun x => by
        simp [encSeedPair_apply, encSeedPairFields, encProd_apply, encZModVec_one_undelimit]
  have hCount : ComputableInPolyTime
      (fun x : EvalInput Param (fun _ => 1) seedParam (fun _ => p) (fun _ => ℕ) =>
        seedParam x.param ^ 2 + 1) encIn encUnary :=
    ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.unary_pow 2).comp (hSeed.comp hParam))
      (ComputableInPolyTime.const 1)
  have hOut : ComputableInPolyTime
      (fun x : EvalInput Param (fun _ => 1) seedParam (fun _ => p) (fun _ => ℕ) =>
        PrimeLWE.encZModVec (seedParam x.param ^ 2 + 1) p fun _ => x.seeds.pubSeed 0)
      encIn encBits :=
    ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.replicate hCount hPub0) fun x => by
      simp [encZModVec_const_eq_replicate]
  exact encParamOutput_mk_polyTime Param encParam (fun q => seedParam q ^ 2 + 1) (fun _ => p)
    hParam hOut

private theorem eval_sparse_pub0 {p nPriv : ℕ} (pub : Fin 1 → ZMod p)
    (priv : Fin nPriv → ZMod p) :
    MvPolynomial.eval (Sum.elim pub priv)
      (sparsePolyToMvPoly 1 nPriv [⟨(1 : ZMod p), [0], []⟩]) = pub 0 := by
  simp [sparsePolyToMvPoly, SparseTerm.toMvPoly]

/-- Constant-zero `SPRGScheme` over `ZMod p` with genuine stretch `outLen κ n = n ^ 2 + 1`. -/
noncomputable def zeroSPRGOf (p : ℕ) [Fact (Nat.Prime p)] : SPRGScheme where
  prime := fun _ => p
  Index := fun _ _ => Unit
  encIndex := fun _ _ => encUnit
  pubLen := fun _ _ => 0
  privLen := fun _ n => n
  outLen := fun _ n => n ^ 2 + 1
  idSamp := fun _ _ => pure ()
  sdSamp := fun _ _ _ => pure ⟨Fin.elim0, fun _ => 0⟩
  eval := fun _ _ _ _ _ _ => 0
  arithPoly :=
    { pubDeg := 0
      genPoly := fun q _ => List.replicate (q.seedParam ^ 2 + 1) []
      genPoly_poly := computable_replicate_terms
        (encSPRGParam_seedParam_polyTime ComputableInPolyTime.id') []
      genPoly_length := fun _ _ => List.length_replicate
      terms_valid := fun _ _ q hq t ht => by
        rw [List.mem_replicate.mp hq |>.2] at ht
        cases ht
      eval_eq_poly := fun q _ _ _ j => by
        have hj :
            j.val < (List.replicate (q.seedParam ^ 2 + 1) ([] : List (SparseTerm p))).length := by
          simpa using j.isLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
          List.getElem_replicate]
        simp }
  seedLen_bound := ⟨fun _ => 1, PolynomiallyBounded.const 1, fun _ n => by simp⟩
  stretch := ⟨2, 1, 0, Nat.one_pos, by omega, fun _ n _ => by simp⟩

/-- Constant-zero `SPRGScheme` over `ZMod 2`. -/
noncomputable abbrev zeroSPRG : SPRGScheme := zeroSPRGOf 2

/-- Constant-zero `DeltaRGScheme` over `ZMod 3` with genuine stretch `outLen κ n B = n ^ 2 + 1`. -/
noncomputable def zeroDeltaRG : DeltaRGScheme where
  prime := fun _ => 3
  prime_fact := fun _ => ⟨Nat.prime_three⟩
  Index := fun _ _ _ => Unit
  encIndex := fun _ _ _ => encUnit
  pubLen := fun _ _ _ => 0
  privLen := fun _ n _ => n
  outLen := fun _ n _ => n ^ 2 + 1
  setupPoly := fun _ _ _ => pure ()
  setupSeed := fun _ _ _ _ => pure ⟨Fin.elim0, fun _ => 0⟩
  eval := fun _ _ _ _ _ _ _ => 0
  arithPoly :=
    { pubDeg := 0
      genPoly := fun q _ => List.replicate (q.seedParam ^ 2 + 1) []
      genPoly_poly := computable_replicate_terms
        (encDeltaRGParam_seedParam_polyTime ComputableInPolyTime.id') []
      genPoly_length := fun _ _ => List.length_replicate
      terms_valid := fun _ _ q hq t ht => by
        rw [List.mem_replicate.mp hq |>.2] at ht
        cases ht
      eval_eq_poly := fun q _ _ _ j => by
        have hj :
            j.val < (List.replicate (q.seedParam ^ 2 + 1) ([] : List (SparseTerm 3))).length := by
          simpa using j.isLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
          List.getElem_replicate]
        simp }
  seedLen_bound := ⟨fun _ => 1, PolynomiallyBounded.const 1, fun _ n _ => by simp⟩
  stretch := ⟨2, 1, 0, Nat.one_pos, by omega, fun _ n _ => by simp⟩

/-- Input-reading `SPRGScheme` over `ZMod 2` echoing `pubSeed 0` across `n ^ 2 + 1` outputs with a
non-empty `SparseTerm` (`pubDeg = 1`) `HasArithNC0Deg2` certificate. -/
noncomputable def pubReadSPRG : SPRGScheme where
  prime := fun _ => 2
  prime_fact := fun _ => ⟨Nat.prime_two⟩
  Index := fun _ _ => ℕ
  encIndex := fun _ _ => encUnary
  pubLen := fun _ _ => 1
  privLen := fun _ n => n
  outLen := fun _ n => n ^ 2 + 1
  idSamp := fun _ n => pure n
  sdSamp := fun _ _ _ => pure ⟨fun _ => 1, fun _ => 0⟩
  eval := fun _ _ _ pub _ _ => pub 0
  arithPoly :=
    { pubDeg := 1
      genPoly := fun q _ => List.replicate (q.seedParam ^ 2 + 1) [⟨1, [0], []⟩]
      genPoly_poly := computable_replicate_terms
        (encSPRGParam_seedParam_polyTime ComputableInPolyTime.id') [⟨1, [0], []⟩]
      genPoly_length := fun _ _ => List.length_replicate
      terms_valid := fun _ _ q hq t ht => by
        rw [List.mem_replicate.mp hq |>.2] at ht
        obtain rfl := List.mem_singleton.mp ht
        simp
      eval_eq_poly := fun q _ pub priv j => by
        have hj : j.val < (List.replicate (q.seedParam ^ 2 + 1)
            ([⟨(1 : ZMod 2), [0], []⟩] : List (SparseTerm 2))).length := by simpa using j.isLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
          List.getElem_replicate, eval_sparse_pub0] }
  seedLen_bound := ⟨fun _ => 1, PolynomiallyBounded.const 1, fun _ n => by dsimp only; omega⟩
  stretch := ⟨2, 1, 0, Nat.one_pos, by omega, fun _ n _ => by simp⟩

/-- Input-reading `DeltaRGScheme` over `ZMod 3` echoing `pubSeed 0` across `n ^ 2 + 1` outputs with
a non-empty `SparseTerm` (`pubDeg = 1`) `HasArithNC0Deg2` certificate. -/
noncomputable def pubReadDeltaRG : DeltaRGScheme where
  prime := fun _ => 3
  prime_fact := fun _ => ⟨Nat.prime_three⟩
  Index := fun _ _ _ => ℕ
  encIndex := fun _ _ _ => encUnary
  pubLen := fun _ _ _ => 1
  privLen := fun _ n _ => n
  outLen := fun _ n _ => n ^ 2 + 1
  setupPoly := fun _ n _ => pure n
  setupSeed := fun _ _ _ _ => pure ⟨fun _ => 1, fun _ => 0⟩
  eval := fun _ _ _ _ pub _ _ => pub 0
  arithPoly :=
    { pubDeg := 1
      genPoly := fun q _ => List.replicate (q.seedParam ^ 2 + 1) [⟨1, [0], []⟩]
      genPoly_poly := computable_replicate_terms
        (encDeltaRGParam_seedParam_polyTime ComputableInPolyTime.id') [⟨1, [0], []⟩]
      genPoly_length := fun _ _ => List.length_replicate
      terms_valid := fun _ _ q hq t ht => by
        rw [List.mem_replicate.mp hq |>.2] at ht
        obtain rfl := List.mem_singleton.mp ht
        simp
      eval_eq_poly := fun q _ pub priv j => by
        have hj : j.val < (List.replicate (q.seedParam ^ 2 + 1)
            ([⟨(1 : ZMod 3), [0], []⟩] : List (SparseTerm 3))).length := by simpa using j.isLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
          List.getElem_replicate, eval_sparse_pub0] }
  seedLen_bound := ⟨fun _ => 1, PolynomiallyBounded.const 1, fun _ n _ => by dsimp only; omega⟩
  stretch := ⟨2, 1, 0, Nat.one_pos, by omega, fun _ n _ => by simp⟩

/-- `pubReadSPRG` and `pubReadDeltaRG` witness input-reading `SPRGScheme.IsPPT`,
`DeltaRGScheme.IsPPT`, and non-empty `SparseTerm` (`pubDeg = 1`) `HasArithNC0Deg2` certificates
with `HasBidegree` and `HasBidegree.totalDegree_le` bounds. -/
theorem pubRead_sprg_and_deltaRG_isPPT :
    pubReadSPRG.IsPPT ∧ pubReadDeltaRG.IsPPT ∧
      0 < pubReadSPRG.arithPoly.pubDeg ∧ 0 < pubReadDeltaRG.arithPoly.pubDeg ∧
      (∀ κ n idx, ∀ q ∈ pubReadSPRG.arithPoly.genPoly ⟨κ, n⟩ idx, q ≠ []) ∧
      (∀ κ n B idx, ∀ q ∈ pubReadDeltaRG.arithPoly.genPoly ⟨κ, n, B⟩ idx, q ≠ []) ∧
      (∀ κ n idx j, HasBidegree (pubReadSPRG.arithPoly.poly ⟨κ, n⟩ idx j) 1 2 ∧
        (pubReadSPRG.arithPoly.poly ⟨κ, n⟩ idx j).totalDegree ≤ 3) ∧
      (∀ κ n B idx j, HasBidegree (pubReadDeltaRG.arithPoly.poly ⟨κ, n, B⟩ idx j) 1 2 ∧
        (pubReadDeltaRG.arithPoly.poly ⟨κ, n, B⟩ idx j).totalDegree ≤ 3) := by
  have hSprgId : ComputableInPolyTime
      (fun p : SPRGParam => (⟨p, p.seedParam⟩ : ParamIndex SPRGParam fun _ => ℕ))
      encSPRGParam (encParamIndex SPRGParam encSPRGParam (fun _ => ℕ) (fun _ => encUnary)) :=
    encParamIndex_mk_polyTime SPRGParam encSPRGParam (fun _ => ℕ) (fun _ => encUnary)
      ComputableInPolyTime.id'
      (ComputableInPolyTime.of_enc_eq (encD := encBits)
        (encSPRGParam_seedParam_polyTime ComputableInPolyTime.id') fun _ => rfl)
  have hDeltaId : ComputableInPolyTime
      (fun p : DeltaRGParam => (⟨p, p.seedParam⟩ : ParamIndex DeltaRGParam fun _ => ℕ))
      encDeltaRGParam
      (encParamIndex DeltaRGParam encDeltaRGParam (fun _ => ℕ) (fun _ => encUnary)) :=
    encParamIndex_mk_polyTime DeltaRGParam encDeltaRGParam (fun _ => ℕ) (fun _ => encUnary)
      ComputableInPolyTime.id'
      (ComputableInPolyTime.of_enc_eq (encD := encBits)
        (encDeltaRGParam_seedParam_polyTime ComputableInPolyTime.id') fun _ => rfl)
  refine ⟨⟨hSprgId.isPPTOn,
      (computable_pubRead_sdSamp (encSPRGParam_seedParam_polyTime ComputableInPolyTime.id')
        2).isPPTOn,
      computable_pubRead_eval (encSPRGParam_seedParam_polyTime ComputableInPolyTime.id') 2⟩,
    ⟨hDeltaId.isPPTOn,
      (computable_pubRead_sdSamp (encDeltaRGParam_seedParam_polyTime ComputableInPolyTime.id')
        3).isPPTOn,
      computable_pubRead_eval (encDeltaRGParam_seedParam_polyTime ComputableInPolyTime.id') 3⟩,
    Nat.one_pos, Nat.one_pos,
    fun _ _ _ q hq => by rw [(List.mem_replicate.mp hq).2]; exact List.cons_ne_nil _ _,
    fun _ _ _ _ q hq => by rw [(List.mem_replicate.mp hq).2]; exact List.cons_ne_nil _ _,
    fun κ n idx j => ⟨pubReadSPRG.arithPoly.bidegree ⟨κ, n⟩ idx j,
      (pubReadSPRG.arithPoly.bidegree ⟨κ, n⟩ idx j).totalDegree_le⟩,
    fun κ n B idx j => ⟨pubReadDeltaRG.arithPoly.bidegree ⟨κ, n, B⟩ idx j,
      (pubReadDeltaRG.arithPoly.bidegree ⟨κ, n, B⟩ idx j).totalDegree_le⟩⟩

/-- `zeroSPRG` fails concrete `(sizeBound, err)`-pseudorandomness at `n = 0` (`outLen = 1`)
whenever `err < 1 / 2`. -/
theorem not_isPseudorandom_zeroSPRG (κ w sizeBound : ℕ) {err : ℝ≥0} (herr : err < 1 / 2) :
    ¬ zeroSPRG.IsPseudorandom κ 0 w sizeBound err := by
  let f : Bool → List Bool := fun b =>
    encIndexSeedOutput Unit encUnit 0 1 2 ⟨(), Fin.elim0, fun _ => boolToZMod 2 b⟩
  have hreal : zeroSPRG.realDist κ 0 = PMF.pure (f false) := by
    change (ProbComp.eval (pure () >>= fun idx =>
      (pure (⟨Fin.elim0, fun _ => 0⟩ : SeedPair 0 0 2)) >>= fun sd =>
        pure (⟨idx, sd.pubSeed, fun _ => (0 : ZMod 2)⟩ :
          IndexSeedOutput Unit 0 1 2))).map (encIndexSeedOutput Unit encUnit 0 1 2) = _
    simp [f]
  have hideal : zeroSPRG.idealDist κ 0 = (PMF.uniformOfFintype Bool).map f := by
    have hmap : (PMF.uniformOfFintype (BitString 1)).map (fun bits : BitString 1 => bits 0) =
        PMF.uniformOfFintype Bool := by
      ext b
      simp only [PMF.map_apply, PMF.uniformOfFintype_apply, Fintype.card_bool]
      rw [tsum_eq_single (fun _ : Fin 1 => b)]
      · simp [BitString]
      · intro x hx
        have : b ≠ x 0 := fun h => hx (funext fun i => (Fin.eq_zero i).symm ▸ h.symm)
        simp [this]
    have heq : (fun bits : BitString 1 =>
        encIndexSeedOutput Unit encUnit 0 1 2 ⟨(), Fin.elim0, fun j => boolToZMod 2 (bits j)⟩) =
        f ∘ (fun bits : BitString 1 => bits 0) :=
      funext fun bits => congrArg (encIndexSeedOutput Unit encUnit 0 1 2)
        (congrArg (IndexSeedOutput.mk () Fin.elim0) (funext fun j => by fin_cases j; rfl))
    change (ProbComp.eval (pure () >>= fun idx =>
      (pure (⟨Fin.elim0, fun _ => 0⟩ : SeedPair 0 0 2)) >>= fun sd =>
        pure (idx, sd.pubSeed))).bind (fun p =>
      (PMF.uniformOfFintype (BitString 1)).map fun bits =>
        encIndexSeedOutput Unit encUnit 0 1 2 ⟨p.1, p.2, fun j => boolToZMod 2 (bits j)⟩) = _
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    rw [heq, ← PMF.map_comp, hmap]
  have hne : f false ≠ f true := fun h =>
    absurd (congrFun (congrArg IndexSeedOutput.output
      ((encIndexSeedOutput Unit encUnit 0 1 2).injective h)) 0) (by decide)
  rw [SPRGScheme.IsPseudorandom, hreal, hideal]
  exact not_circuitIndistinguishableAt_pure_vs_bool hne herr

/-- `zeroSPRG` fails `IsSubExpPseudorandomWithError` (`γ < 1 / 2`) and `IsSubExpPseudorandom`. -/
theorem not_subExp_zeroSPRG (d : ℕ) {γ : ℝ≥0} (hγ : γ < 1 / 2) :
    ¬ zeroSPRG.IsSubExpPseudorandomWithError d (fun _ => γ) ∧
      ¬ zeroSPRG.IsSubExpPseudorandom d := by
  have h1 : ∀ {e : ℝ≥0}, e < 1 / 2 →
      ¬ zeroSPRG.IsSubExpPseudorandomWithError d (fun _ => e) := fun he ⟨_, hsec⟩ => by
    obtain ⟨w, -, hS⟩ := hsec (fun _ => 0) (PolynomiallyBounded.const 0)
    obtain ⟨N, hN⟩ := at_m_of_subExp 0 hS
    exact not_isPseudorandom_zeroSPRG N (w N) (2 ^ 0) he hN
  exact ⟨h1 hγ, fun h => h1 (e := 1 / 4) (by norm_num) (h.toSubExpWithError_const (by norm_num))⟩

/-- `zeroDeltaRG` refutes concrete and sub-exponential perturbation resilience (`B ≥ 1, err < 1`)
while witnessing `HasBoundedOutputs.mono`. -/
theorem zeroDeltaRG_refutation_and_boundary (κ w sizeBound B d : ℕ) {err : ℝ≥0}
    (hB : 1 ≤ B) (herr : err < 1) :
    ¬ zeroDeltaRG.IsPerturbationResilient κ 0 B w sizeBound err ∧
      ¬ zeroDeltaRG.IsSubExpPerturbationResilient d (fun _ => err) ∧
      zeroDeltaRG.HasBoundedOutputs (fun _ _ _ => 1) := by
  have hconc : ∀ κ' B' w' s, 1 ≤ B' → ¬ zeroDeltaRG.IsPerturbationResilient κ' 0 B' w' s err :=
      fun κ' B' w' s hB' h => by
    have h1 := h (fun _ => 1) (fun _ => by simpa using hB')
    have hreal : zeroDeltaRG.realDist κ' 0 B' =
        PMF.pure (encIndexSeedOutput Unit encUnit 0 1 3 ⟨(), Fin.elim0, fun _ => 0⟩) := by
      change (ProbComp.eval (pure () >>= fun idx =>
        (pure (⟨Fin.elim0, fun _ => 0⟩ : SeedPair 0 0 3)) >>= fun sd =>
          pure (⟨idx, sd.pubSeed, fun _ => (0 : ZMod 3)⟩ :
            IndexSeedOutput Unit 0 1 3))).map (encIndexSeedOutput Unit encUnit 0 1 3) = _
      simp
    have hpert : zeroDeltaRG.perturbedDist κ' 0 B' (fun _ => 1) =
        PMF.pure (encIndexSeedOutput Unit encUnit 0 1 3 ⟨(), Fin.elim0, fun _ => 1⟩) := by
      change (ProbComp.eval (pure () >>= fun idx =>
        (pure (⟨Fin.elim0, fun _ => 0⟩ : SeedPair 0 0 3)) >>= fun sd =>
          pure (⟨idx, sd.pubSeed, fun _ => (0 : ZMod 3) + (1 : ℤ)⟩ :
            IndexSeedOutput Unit 0 1 3))).map (encIndexSeedOutput Unit encUnit 0 1 3) = _
      simp
    have hne : encIndexSeedOutput Unit encUnit 0 1 3 ⟨(), Fin.elim0, fun _ => 0⟩ ≠
        encIndexSeedOutput Unit encUnit 0 1 3 ⟨(), Fin.elim0, fun _ => 1⟩ := fun heq =>
      absurd (congrFun (congrArg IndexSeedOutput.output
        ((encIndexSeedOutput Unit encUnit 0 1 3).injective heq)) 0) (by decide)
    rw [hreal, hpert] at h1
    exact not_circuitIndistinguishableAt_pure_ne hne herr h1
  refine ⟨hconc κ B w sizeBound hB, ?_,
    DeltaRGScheme.HasBoundedOutputs.mono (fun _ _ _ _ _ _ _ _ => by simp [zeroDeltaRG])
      (fun _ _ _ => Nat.zero_le 1)⟩
  rintro ⟨_, hsec⟩
  obtain ⟨w', -, hS⟩ := hsec (fun _ => 0) (fun _ => 1) (PolynomiallyBounded.const 0)
    (PolynomiallyBounded.const 1)
  obtain ⟨N, hN⟩ := at_m_of_subExp 0 hS
  exact hconc N 1 (w' N) (2 ^ 0) le_rfl hN

/-! ### 3. `SKPHFE` non-vacuity, linear ciphertext size, and monotonicity witnesses -/

/-- Constant-zero 0-output PHFE functionality over `ZMod 2`. -/
@[expose] def constZeroPHFEFunc : PHFEFunctionality :=
  { prime := fun _ => 2, prime_fact := fun _ => ⟨Nat.prime_two⟩, Fn := fun _ => Unit,
    encFn := fun _ => encUnit, pubLen := fun _ _ => 0, privLen := fun _ _ => 1,
    outLen := fun _ _ => 0, eval := fun _ _ _ _ => Fin.elim0 }

/-- Cleartext-leaking `SKPHFE` exposing `Y` directly in `ct`. -/
def cleartextPHFE : SKPHFE constZeroPHFEFunc :=
  ⟨fun _ _ _ => pure [], fun _ _ => pure [], fun _ _ _ _ => pure [],
    fun _ _ _ _ nPriv _ Y => pure (PrimeLWE.encZModVec nPriv 2 Y),
    fun _ _ _ _ _ _ _ _ => some fun _ => 0⟩

private theorem length_encZModVec_two_le {n : ℕ} (Y : Fin n → ZMod 2) :
    (PrimeLWE.encZModVec n 2 Y).length ≤ 5 * n := by
  have hlist : ∀ l : List (ZMod 2), (encList (PrimeLWE.encZMod 2) l).length ≤ 5 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      have ha : (PrimeLWE.encZMod 2 a).length ≤ 2 := by
        fin_cases a <;> decide
      simp only [encList_cons, List.length_append, Cslib.Encoding.length_delimit, List.length_cons]
      omega
  simpa [PrimeLWE.encZModVec] using hlist (List.ofFn Y)

/-- `cleartextPHFE` is correct, satisfies `HasLinearCiphertext`, and refutes `IsSimSecureAt`
(`err < 1 / 2` across same-eval private inputs) and `IsSubExpSimSecure`. -/
theorem cleartextPHFE_refutation (Sim : PHFESimulator constZeroPHFEFunc)
    (κ w sizeBound : ℕ) {err : ℝ≥0} (herr : err < 1 / 2) :
    cleartextPHFE.Correct ∧ cleartextPHFE.HasLinearCiphertext ∧
      ¬ (cleartextPHFE.IsSimSecureAt Sim κ w sizeBound err () Fin.elim0 (fun _ => 0) [] ∧
         cleartextPHFE.IsSimSecureAt Sim κ w sizeBound err () Fin.elim0 (fun _ => 1) []) ∧
      ¬ cleartextPHFE.IsSubExpSimSecure := by
  let Y₀ : Fin 1 → ZMod 2 := fun _ => 0
  let Y₁ : Fin 1 → ZMod 2 := fun _ => 1
  have hne : encPHFEView ⟨[], [], PrimeLWE.encZModVec 1 2 Y₀, []⟩ ≠
      encPHFEView ⟨[], [], PrimeLWE.encZModVec 1 2 Y₁, []⟩ := fun h =>
    absurd (congrFun ((PrimeLWE.encZModVec 1 2).injective (congrArg PHFEView.ct
      (encPHFEView.injective h))) 0) (by decide)
  have hdist (κ' : ℕ) (Y : constZeroPHFEFunc.PrivVec κ' ()) :
      cleartextPHFE.realViewDist κ' () Fin.elim0 Y [] =
        PMF.pure (encPHFEView ⟨[], [], PrimeLWE.encZModVec 1 2 Y, []⟩) := by
    simp [SKPHFE.realViewDist, cleartextPHFE, constZeroPHFEFunc]
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => congrArg some (funext fun j => Fin.elim0 j),
    ⟨fun _ => 5, PolynomiallyBounded.const 5, fun _ nPub nPriv _ Y _ _ _ _ ct hct => by
      simp only [cleartextPHFE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
      subst hct
      exact (length_encZModVec_two_le Y).trans (Nat.mul_le_mul_left 5 (by omega))⟩, ?_, ?_⟩
  · rintro ⟨hSim₀, hSim₁⟩
    have hind := hSim₀.ind_of_same_eval hSim₁ rfl
    rw [hdist κ (fun _ => 0), hdist κ (fun _ => 1)] at hind
    have h2e : 2 * err < 1 := by
      rw [← NNReal.coe_lt_coe] at herr ⊢
      push_cast at herr ⊢
      linarith
    exact not_circuitIndistinguishableAt_pure_ne hne h2e hind
  · intro hSub
    obtain ⟨w', -, d, -, -, -, hsec⟩ := hSub.subExpIND_of_same_eval
      (fun _ => ()) (fun _ => Fin.elim0) (fun _ => Y₀) (fun _ => Y₁) (fun _ => [])
      (PolynomiallyBounded.const (Nat.log 2 2 + (encUnit ()).length + 0 + 1 + 0 + 0))
      (fun _ => rfl)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hsec
    have h1 := hN (max N 1) (le_max_left _ _) 1 (by rw [one_pow]; exact le_max_right _ _)
    dsimp only at h1
    rw [hdist (max N 1) Y₀, hdist (max N 1) Y₁] at h1
    exact not_circuitIndistinguishableAt_pure_ne hne (by norm_num) h1

/-- PHFE functionality over `ZMod 2` with binary function descriptors `f : ℕ` (`encNat`),
function-dependent private length `privLen κ f = f`, and public echo `eval κ f X Y = X`. Because
`encNat f` has logarithmic length in `f`, a strict-PPT simulator producing `|pp| = f` genuinely
relies on `encUnary (F.privLen x.secParam x.fn)` inside `encPHFESimInput`. -/
@[expose] def privLenPHFEFunc : PHFEFunctionality where
  prime := fun _ => 2
  prime_fact := fun _ => ⟨Nat.prime_two⟩
  Fn := fun _ => ℕ
  encFn := fun _ => encNat
  pubLen := fun _ _ => 1
  privLen := fun _ f => f
  outLen := fun _ _ => 1
  eval := fun _ _ X _ => X

/-- Information-theoretically hiding, input-reading `SKPHFE` for `privLenPHFEFunc` whose public
parameter length grows with `nPriv = F.privLen κ f`. -/
def hidingPHFE : SKPHFE privLenPHFEFunc where
  ppGen _ _ nPriv := pure (encUnary nPriv)
  setup _ pp := pure pp
  keyGen _ _ _ f := pure (encNat f)
  enc _ _ _ nPub _ X _ := pure (PrimeLWE.encZModVec nPub 2 X)
  dec _ _ _ _ _ _ _ ct :=
    some fun _ => if Cslib.Encoding.undelimit ct = PrimeLWE.encZMod 2 1 then 1 else 0

/-- Matching strict-PPT simulator for `hidingPHFE`, reading `encUnary (privLen κ f)` from
`encPHFESimInput`. -/
def hidingPHFESim : PHFESimulator privLenPHFEFunc where
  simChallenge _ f X _ :=
    pure ⟨encUnary f, encUnary f, encNat f, PrimeLWE.encZModVec 1 2 X⟩
  encSim2 _ _ nPub _ X _ := pure (PrimeLWE.encZModVec nPub 2 X)

private theorem eval_mapM_pure {α β : Type*} (g : α → β) (l : List α) :
    ProbComp.eval (l.mapM fun a => (pure (g a) : ProbComp β)) = PMF.pure (l.map g) := by
  induction l with
  | nil => simp
  | cons a as _ => simp [List.mapM_cons]

private theorem hidingPHFE_real_eq_ideal (κ : ℕ) (f : privLenPHFEFunc.Fn κ)
    (X : privLenPHFEFunc.PubVec κ f) (Y : privLenPHFEFunc.PrivVec κ f)
    (auxInputs : List (PHFEInputPair privLenPHFEFunc κ f)) :
    hidingPHFE.realViewDist κ f X Y auxInputs = hidingPHFESim.idealViewDist κ f X Y auxInputs := by
  simp only [SKPHFE.realViewDist, PHFESimulator.idealViewDist, hidingPHFE, hidingPHFESim,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  rfl

/-- `hidingPHFE` and `hidingPHFESim` witness input-reading `SKPHFE.IsPPT`, `SKPHFE.Correct`,
`SKPHFE.HasLinearCiphertext`, `PHFESimulator.IsPPT` (using `encUnary nPriv` in `encPHFESimInput`),
positive concrete `SKPHFE.IsSimSecureAt`, and positive asymptotic `SKPHFE.IsSubExpSimSecure`
(alongside `IsSubExpSimSecure.eventually_isSimSecureAt`). -/
theorem hidingPHFE_positive_witness :
    hidingPHFE.IsPPT ∧ hidingPHFE.Correct ∧ hidingPHFE.HasLinearCiphertext ∧
      hidingPHFESim.IsPPT ∧
      (∀ κ w sizeBound (f : privLenPHFEFunc.Fn κ) (X : privLenPHFEFunc.PubVec κ f)
          (Y : privLenPHFEFunc.PrivVec κ f) (auxInputs : List (PHFEInputPair privLenPHFEFunc κ f)),
        (encPHFEView ⟨encUnary f, encNat f, PrimeLWE.encZModVec 1 2 X,
          auxInputs.map fun p => PrimeLWE.encZModVec 1 2 p.pubIn⟩).length ≤ w →
        hidingPHFE.IsSimSecureAt hidingPHFESim κ w sizeBound 0 f X Y auxInputs) ∧
      hidingPHFE.IsSubExpSimSecure := by
  have hPHFE_ppt : hidingPHFE.IsPPT := by
    refine ⟨(ComputableInPolyTime.of_enc_eq (encD := encBits)
        (encPHFEPPGenInput_nPriv_polyTime ComputableInPolyTime.id') fun _ => rfl).isPPTOn,
      (encPHFESetupInput_pp_polyTime ComputableInPolyTime.id').isPPTOn,
      (encPHFEKeyGenInput_fn_polyTime privLenPHFEFunc ComputableInPolyTime.id').isPPTOn,
      (encPHFEEncInput_pubIn_polyTime privLenPHFEFunc ComputableInPolyTime.id').isPPTOn, ?_⟩
    have hsec := encPHFEDecInput_secParam_polyTime privLenPHFEFunc ComputableInPolyTime.id'
    have houtLen := encPHFEDecInput_outLen_polyTime privLenPHFEFunc ComputableInPolyTime.id'
    have hct := encPHFEDecInput_ct_polyTime privLenPHFEFunc ComputableInPolyTime.id'
    have hbit := ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.undelimit.comp hct) (ComputableInPolyTime.const (PrimeLWE.encZMod 2 1))
    have helem : ComputableInPolyTime (fun x : PHFEDecInput privLenPHFEFunc =>
        cond (decide (Cslib.Encoding.undelimit x.ct = PrimeLWE.encZMod 2 1))
          (PrimeLWE.encZMod 2 1) (PrimeLWE.encZMod 2 0))
        (encPHFEDecInput privLenPHFEFunc) encBits :=
      ComputableInPolyTime.cond' hbit
        (ComputableInPolyTime.const (PrimeLWE.encZMod 2 1))
        (ComputableInPolyTime.const (PrimeLWE.encZMod 2 0))
    have hopt := (ComputableInPolyTime.const [true]).bitsAppend
      (ComputableInPolyTime.of_enc_eq (encD := encBits)
        (ComputableInPolyTime.replicate houtLen helem) fun _ => rfl)
    refine encPHFEOutput_mk_polyTime privLenPHFEFunc hsec houtLen
      (ComputableInPolyTime.of_enc_eq (encD := encBits) hopt fun x => ?_)
    simp only [hidingPHFE, encSilentOption_some, List.singleton_append,
      encZModVec_const_eq_replicate, encBits_apply]
    split_ifs with h
    · simp only [h, decide_true, Bool.cond_true, privLenPHFEFunc, encList, List.flatMap_def]
      rfl
    · simp only [h, decide_false, Bool.cond_false, privLenPHFEFunc, encList, List.flatMap_def]
      rfl
  have hCorr : hidingPHFE.Correct := by
    intro κ outBound f X Y _ pp hpp msk hmsk sk hsk ct hct
    simp only [hidingPHFE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    let X' : Fin 1 → ZMod 2 := X
    change (some fun _ : Fin 1 =>
        if Cslib.Encoding.undelimit (PrimeLWE.encZModVec 1 2 X') = PrimeLWE.encZMod 2 1 then
          (1 : ZMod 2)
        else 0) = some X'
    have hbit (a : ZMod 2) :
        (if PrimeLWE.encZMod 2 a = PrimeLWE.encZMod 2 1 then (1 : ZMod 2) else 0) = a := by
      split_ifs with h
      · exact ((PrimeLWE.encZMod 2).injective h).symm
      · have hne : a ≠ 1 := fun ha => h (congrArg (PrimeLWE.encZMod 2) ha)
        fin_cases a
        · rfl
        · exact absurd rfl hne
    rw [encZModVec_one_undelimit, hbit]
    congr 1
    funext j
    fin_cases j
    rfl
  have hLin : hidingPHFE.HasLinearCiphertext :=
    ⟨fun _ => 5, PolynomiallyBounded.const 5, fun _ nPub nPriv X _ _ _ _ _ ct hct => by
      simp only [hidingPHFE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
      subst hct
      exact (length_encZModVec_two_le X).trans (Nat.mul_le_mul_left 5 (by omega))⟩
  have hSim_ppt : hidingPHFESim.IsPPT := by
    have hf := encPHFESimInput_fields_polyTime privLenPHFEFunc
    have hpp : ComputableInPolyTime
        (fun x : PHFESimInput privLenPHFEFunc => encUnary x.fn)
        (encPHFESimInput privLenPHFEFunc) encBits :=
      ComputableInPolyTime.of_enc_eq (encD := encBits) hf.snd'.fst' fun _ => rfl
    exact ⟨(encPHFESimState_mk_polyTime hpp hpp hf.snd'.snd'.fst'
        hf.snd'.snd'.snd'.fst').isPPTOn,
      (encPHFESimEncInput_pubIn_polyTime privLenPHFEFunc ComputableInPolyTime.id').isPPTOn⟩
  have hViewSupp : ∀ κ (f : privLenPHFEFunc.Fn κ) (X : privLenPHFEFunc.PubVec κ f)
      (Y : privLenPHFEFunc.PrivVec κ f) (auxInputs : List (PHFEInputPair privLenPHFEFunc κ f)) bs,
      bs ∈ (hidingPHFE.realViewDist κ f X Y auxInputs).support →
      bs = encPHFEView ⟨encUnary f, encNat f, PrimeLWE.encZModVec 1 2 X,
        auxInputs.map fun p => PrimeLWE.encZModVec 1 2 p.pubIn⟩ := by
    intro κ f X Y auxInputs bs hbs
    simp only [SKPHFE.realViewDist, hidingPHFE, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind] at hbs
    rw [eval_mapM_pure] at hbs
    simp only [PMF.pure_bind, PMF.pure_map, PMF.mem_support_pure_iff] at hbs
    exact hbs
  have hSimAt : ∀ κ w sizeBound (f : privLenPHFEFunc.Fn κ) (X : privLenPHFEFunc.PubVec κ f)
      (Y : privLenPHFEFunc.PrivVec κ f) (auxInputs : List (PHFEInputPair privLenPHFEFunc κ f)),
      (encPHFEView ⟨encUnary f, encNat f, PrimeLWE.encZModVec 1 2 X,
        auxInputs.map fun p => PrimeLWE.encZModVec 1 2 p.pubIn⟩).length ≤ w →
      hidingPHFE.IsSimSecureAt hidingPHFESim κ w sizeBound 0 f X Y auxInputs := by
    intro κ w sizeBound f X Y auxInputs hw
    dsimp only [SKPHFE.IsSimSecureAt]
    rw [hidingPHFE_real_eq_ideal]
    refine CircuitIndistinguishableAt.refl fun bs hbs => ?_
    rw [← hidingPHFE_real_eq_ideal] at hbs
    exact (hViewSupp κ f X Y auxInputs bs hbs) ▸ hw
  have hSubSim : hidingPHFE.IsSubExpSimSecure := by
    refine ⟨hidingPHFESim, hSim_ppt, 1, Nat.one_pos, fun f X Y auxInputs hV => ?_⟩
    have hlenF : PolynomiallyBounded fun κ => (encNat (f κ)).length :=
      hV.mono (Eventually.of_forall fun κ => by dsimp only [privLenPHFEFunc]; omega)
    have hpriv : PolynomiallyBounded fun κ => privLenPHFEFunc.privLen κ (f κ) :=
      hV.mono (Eventually.of_forall fun κ => by dsimp only [privLenPHFEFunc]; omega)
    have haux : PolynomiallyBounded fun κ => (auxInputs κ).length :=
      hV.mono (Eventually.of_forall fun κ => by dsimp only [privLenPHFEFunc]; omega)
    refine ⟨fun κ => 2 * privLenPHFEFunc.privLen κ (f κ) + 1 + (2 * (encNat (f κ)).length + 1 +
        (2 * 5 + 1 + (auxInputs κ).length * 11)), by fun_prop, ?_⟩
    have hreal_eq : (fun κ => hidingPHFE.realViewDist κ (f κ) (X κ) (Y κ) (auxInputs κ)) =
        (fun κ => hidingPHFESim.idealViewDist κ (f κ) (X κ) (Y κ) (auxInputs κ)) :=
      funext fun κ => hidingPHFE_real_eq_ideal κ (f κ) (X κ) (Y κ) (auxInputs κ)
    rw [hreal_eq]
    refine SubExpCircuitIndistinguishableWithExp.refl Nat.one_pos fun κ bs hbs => ?_
    rw [← hidingPHFE_real_eq_ideal] at hbs
    rw [hViewSupp κ (f κ) (X κ) (Y κ) (auxInputs κ) bs hbs]
    have hct : (PrimeLWE.encZModVec 1 2 (X κ)).length ≤ 5 := length_encZModVec_two_le (X κ)
    have hauxL : (encList encBits
        ((auxInputs κ).map fun p => PrimeLWE.encZModVec 1 2 p.pubIn)).length ≤
        (auxInputs κ).length * (2 * 5 + 1) :=
      length_encList_le_mul encBits (b := 5) (List.length_map _).le fun ct hct' => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.mp hct'
        exact length_encZModVec_two_le (n := 1) p.pubIn
    have hppLen : (encUnary (f κ)).length = privLenPHFEFunc.privLen κ (f κ) :=
      List.length_replicate
    simp only [encPHFEView_apply, encPHFEViewFields, encProd_apply, encBits_apply,
      List.length_append, Cslib.Encoding.length_delimit, hppLen]
    omega
  have _ := hSubSim.eventually_isSimSecureAt
  exact ⟨hPHFE_ppt, hCorr, hLin, hSim_ppt, hSimAt, hSubSim⟩

/-! ### 4. Multi-output `CompactSKFE`/`CompactPKFE` non-vacuity and multi-CT separation -/

/-- Single-input, 2-output, 1-gate constant-false De Morgan circuit (`MultiBoolCircuit`). -/
def constFalse1x2 : MultiBoolCircuit :=
  ⟨1, 2, ⟨.gate .empty ⟨.const false, Fin.elim0⟩, fun _ => .gate ⟨0, by omega⟩⟩⟩

/-- Admissible 1-key FE challenge on `constFalse1x2` with messages `[false]` and `[true]`. -/
def chBool : FEChallenge := ⟨constFalse1x2, [false], [true]⟩

/-- `chBool` is admissible at size bound `1` and exercises `Admissible.mono` and `.symm`. -/
theorem chBool_admissible : chBool.Admissible 1 ∧ chBool.Admissible 2 :=
  ⟨⟨le_rfl, rfl, rfl, rfl⟩,
    FEChallenge.Admissible.mono (S₁ := 1) (S₂ := 2) ⟨le_rfl, rfl, rfl, rfl⟩ (by omega)⟩

/-- Cleartext-leaking `CompactPKFE` exposing `msg` directly as `ct`. -/
def cleartextPKFE : CompactPKFE :=
  ⟨fun _ _ _ => pure ⟨[], []⟩, fun _ _ _ => pure [], fun _ _ msg => pure msg,
    fun _ _ _ => [false, false]⟩

/-- `cleartextPKFE` and `cleartextPKFE.toCompactSKFE` refute all 6 FE IND predicates. -/
theorem cleartextFE_refutations (κ w T : ℕ) {err : ℝ≥0} (herr : err < 1) :
    ¬ cleartextPKFE.IsINDAt κ 1 w T err chBool ∧
    ¬ cleartextPKFE.IsWeakIND (fun _ => err) ∧ ¬ cleartextPKFE.IsSubExpIND ∧
    ¬ cleartextPKFE.toCompactSKFE.IsINDAt κ 1 w T err chBool [] ∧
    ¬ cleartextPKFE.toCompactSKFE.IsWeakIND (fun _ => err) ∧
    ¬ cleartextPKFE.toCompactSKFE.IsSubExpIND := by
  have hpkNe : encPKFEView ⟨[], [], [false]⟩ ≠ encPKFEView ⟨[], [], [true]⟩ :=
    fun h => by simpa using congrArg PKFEView.ct (encPKFEView.injective h)
  have hskNe : encSKFEView ⟨[], [false], []⟩ ≠ encSKFEView ⟨[], [true], []⟩ :=
    fun h => by simpa using congrArg SKFEView.ct (encSKFEView.injective h)
  have hpkV (κ' : ℕ) (m : List Bool) :
      cleartextPKFE.viewDist κ' 1 constFalse1x2 m = PMF.pure (encPKFEView ⟨[], [], m⟩) := by
    simp [CompactPKFE.viewDist, cleartextPKFE]
  have hskV (κ' : ℕ) (m : List Bool) :
      cleartextPKFE.toCompactSKFE.viewDist κ' 1 constFalse1x2 m [] =
        PMF.pure (encSKFEView ⟨[], m, []⟩) := by
    simp [CompactSKFE.viewDist, CompactPKFE.toCompactSKFE, cleartextPKFE]
  have hpkW : ∀ {e : ℝ≥0}, e < 1 → ¬ cleartextPKFE.IsWeakIND (fun _ => e) :=
      fun he ⟨_, _, hS⟩ => by
    obtain ⟨w', -, hEv⟩ := hS (fun _ => 1) (fun _ => chBool) (by fun_prop)
      (fun _ => chBool_admissible.1)
    obtain ⟨N, hN⟩ := at_m_of_subExp 0 hEv
    rw [CompactPKFE.IsINDAt, chBool, hpkV, hpkV] at hN
    exact not_circuitIndistinguishableAt_pure_ne hpkNe he hN
  have hskW : ∀ {e : ℝ≥0}, e < 1 → ¬ cleartextPKFE.toCompactSKFE.IsWeakIND (fun _ => e) :=
      fun he ⟨_, _, hS⟩ => by
    obtain ⟨w', -, hEv⟩ := hS (fun _ => 1) (fun _ => chBool) (fun _ => []) (by fun_prop)
      (fun _ => chBool_admissible.1) (fun _ _ hm => by cases hm)
    obtain ⟨N, hN⟩ := at_m_of_subExp 0 hEv
    rw [CompactSKFE.IsINDAt, chBool, hskV, hskV] at hN
    exact not_circuitIndistinguishableAt_pure_ne hskNe he hN
  refine ⟨fun h => ?_, hpkW herr, fun h => hpkW (e := 1 / 2) (by norm_num)
      (h.toWeakIND_const (by norm_num)), fun h => ?_, hskW herr,
    fun h => hskW (e := 1 / 2) (by norm_num) (h.toWeakIND_const (by norm_num))⟩
  · rw [CompactPKFE.IsINDAt, chBool, hpkV, hpkV] at h
    exact not_circuitIndistinguishableAt_pure_ne hpkNe herr h
  · rw [CompactSKFE.IsINDAt, chBool, hskV, hskV] at h
    exact not_circuitIndistinguishableAt_pure_ne hskNe herr h

/-- 1-time-pad `CompactSKFE`: 1-CT information-theoretically secure (`auxMsgs = []`, `err = 0`),
yet broken at `Q_ct = 1` additional honest ciphertext (`auxMsgs = [[false]]`). -/
noncomputable def oneTimePadSKFE : CompactSKFE :=
  ⟨fun _ _ _ => (fun k => [k]) <$> ProbComp.uniform Bool,
   fun _ _ _ => pure [],
   fun _ msk msg => pure [xor (msg.headD false) (msk.headD false)],
   fun _ _ _ => [false, false]⟩

/-- 5-gate De Morgan XOR circuit on 2 input wires. -/
private def xor2Circuit : Circuit signature 2 1 :=
  let p0 : Program signature 2 0 := .empty
  let p1 := p0.gate ⟨.not, fun _ => .input 0⟩
  let p2 := p1.gate ⟨.not, fun _ => .input 1⟩
  let p3 := p2.gate ⟨.and, ![.input 0, .gate ⟨1, by omega⟩]⟩
  let p4 := p3.gate ⟨.and, ![.gate ⟨0, by omega⟩, .input 1]⟩
  let p5 := p4.gate ⟨.or, ![.gate ⟨2, by omega⟩, .gate ⟨3, by omega⟩]⟩
  ⟨p5, fun _ => .gate ⟨4, by omega⟩⟩

private theorem eval_xor2Circuit (a b : Bool) :
    xor2Circuit.eval interpretation ![a, b] 0 = xor a b := by
  cases a <;> cases b <;> decide

private theorem eval_xorWiresCircuit (n : ℕ) (i j : Fin n) (x : BitString n) :
    (xor2Circuit.mapInputs ![i, j]).eval interpretation x 0 = xor (x i) (x j) := by
  rw [Circuit.eval_mapInputs]
  have hcomp : x ∘ ![i, j] = ![x i, x j] := by
    funext k
    fin_cases k <;> rfl
  rw [hcomp, eval_xor2Circuit]

/-- `oneTimePadSKFE` is 1-CT information-theoretically secure (`auxMsgs = []`, `err = 0`). -/
theorem oneTimePadSKFE_isINDAt_1CT (κ w T : ℕ) (hw : 5 ≤ w) :
    oneTimePadSKFE.IsINDAt κ 1 w T 0 chBool [] := by
  have h1CT : oneTimePadSKFE.viewDist κ 1 constFalse1x2 [false] [] =
      oneTimePadSKFE.viewDist κ 1 constFalse1x2 [true] [] := by
    simp only [CompactSKFE.viewDist, oneTimePadSKFE, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_map, PMF.map_bind, PMF.pure_bind,
      PMF.pure_map, List.mapM_nil, Function.comp_def, List.headD_cons, Bool.false_xor,
      Bool.true_xor]
    ext bs
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_bool,
      Bool.not_false, Bool.not_true]
    rw [add_comm]
  rw [CompactSKFE.IsINDAt, chBool, h1CT]
  refine CircuitIndistinguishableAt.refl fun bs hbs => ?_
  simp only [CompactSKFE.viewDist, oneTimePadSKFE, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_map, PMF.map_bind, PMF.pure_bind,
    PMF.pure_map, List.mapM_nil, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
    Function.comp_def] at hbs
  obtain ⟨k, -, rfl⟩ := hbs
  cases k <;> simp [encSKFEView_apply, encSKFEViewFields, Cslib.Encoding.delimit] <;> omega

/-- `oneTimePadSKFE` fails multi-CT security at `auxMsgs = [[false]]` for any `T ≥ 5, err < 1`. -/
theorem oneTimePadSKFE_not_isINDAt_2CT (κ w T : ℕ) {err : ℝ≥0} (hT : 5 ≤ T) (herr : err < 1) :
    ¬ oneTimePadSKFE.IsINDAt κ 1 w T err chBool [[false]] := by
  rintro ⟨hX, -, hsec⟩
  have hw7 : 7 ≤ w := by
    have h0 : encSKFEView ⟨[], [false], [[false]]⟩ ∈
        (oneTimePadSKFE.viewDist κ 1 constFalse1x2 [false] [[false]]).support := by
      simp only [CompactSKFE.viewDist, oneTimePadSKFE, ProbComp.eval_bind, ProbComp.eval_map,
        ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_map, PMF.map_bind, PMF.pure_bind,
        PMF.pure_map, List.mapM_cons, List.mapM_nil, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff, Function.comp_def]
      exact ⟨false, by simp, rfl⟩
    have hlen := hX _ h0
    have h7 : (encSKFEView ⟨[], [false], [[false]]⟩).length = 7 := by decide
    omega
  let D := xor2Circuit.mapInputs (![⟨5, by omega⟩, ⟨11, by omega⟩] : Fin 2 → Fin (2 * w + 1))
  have hD_eval (m : Bool) :
      (oneTimePadSKFE.viewDist κ 1 constFalse1x2 [m] [[false]]).map
        (fun bs => D.eval interpretation (toFixedBitString w bs) 0) = PMF.pure m := by
    simp only [CompactSKFE.viewDist, oneTimePadSKFE, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_map, PMF.map_bind, PMF.pure_bind,
      PMF.pure_map, List.mapM_cons, List.mapM_nil, Function.comp_def,
      List.headD_cons, Bool.false_xor]
    have hfn : (fun k : Bool => PMF.pure (D.eval interpretation
        (toFixedBitString w (encSKFEView ⟨[], [xor m k], [[k]]⟩)) 0)) = fun _ => PMF.pure m := by
      funext k
      congr 1
      rw [eval_xorWiresCircuit]
      have h2 : toFixedBitString w (encSKFEView ⟨[], [xor m k], [[k]]⟩) ⟨5, by omega⟩ =
          (encSKFEView ⟨[], [xor m k], [[k]]⟩).getD 2 false :=
        toFixedBitString_odd (w := w) (i := 2) (encSKFEView ⟨[], [xor m k], [[k]]⟩) (by omega)
      have h5 : toFixedBitString w (encSKFEView ⟨[], [xor m k], [[k]]⟩) ⟨11, by omega⟩ =
          (encSKFEView ⟨[], [xor m k], [[k]]⟩).getD 5 false :=
        toFixedBitString_odd (w := w) (i := 5) (encSKFEView ⟨[], [xor m k], [[k]]⟩) (by omega)
      rw [h2, h5]
      cases m <;> cases k <;> decide
    simpa only [hfn] using PMF.bind_const (PMF.uniformOfFintype Bool) (PMF.pure m)
  have hadv : circuitDistinguishingAdvantage D
      (oneTimePadSKFE.viewDist κ 1 constFalse1x2 [false] [[false]])
      (oneTimePadSKFE.viewDist κ 1 constFalse1x2 [true] [[false]]) = 1 := by
    apply NNReal.eq
    rw [coe_circuitDistinguishingAdvantage, hD_eval false, hD_eval true]
    simp
  exact not_lt_of_ge (hadv ▸ hsec D (by change 5 ≤ T; exact hT)) herr

/-- `oneTimePadSKFE` separates 1-CT security (`auxMsgs = []`, `err = 0`) from multi-CT
`IsINDAt` (`T ≥ 5`), `IsWeakIND`, and `IsSubExpIND` (ruling out 1-time garbled circuits). -/
theorem oneTimePadSKFE_separates_multiCT (κ w T : ℕ) {err : ℝ≥0}
    (hw1 : 5 ≤ w) (hT : 5 ≤ T) (herr : err < 1) :
    oneTimePadSKFE.IsINDAt κ 1 w T 0 chBool [] ∧
      ¬ oneTimePadSKFE.IsINDAt κ 1 w T err chBool [[false]] ∧
      ¬ oneTimePadSKFE.IsWeakIND (fun _ => err) ∧
      ¬ oneTimePadSKFE.IsSubExpIND := by
  have hWeak : ∀ (e : ℝ≥0), e < 1 → ¬ oneTimePadSKFE.IsWeakIND (fun _ => e) :=
      fun e he ⟨_, _, hS⟩ => by
    obtain ⟨w', -, hEv⟩ := hS (fun _ => 1) (fun _ => chBool) (fun _ => [[false]]) (by fun_prop)
      (fun _ => chBool_admissible.1) (fun _ m hm => by simp at hm; simp [hm, chBool, constFalse1x2])
    obtain ⟨N, hN⟩ := at_m_of_subExp 3 hEv
    exact oneTimePadSKFE_not_isINDAt_2CT N (w' N) (2 ^ 3) (by norm_num) he hN
  exact ⟨oneTimePadSKFE_isINDAt_1CT κ w T hw1, oneTimePadSKFE_not_isINDAt_2CT κ w T hT herr,
    hWeak err herr,
    fun h => hWeak (1 / 2) (by norm_num) (h.toWeakIND_const (by norm_num))⟩

/-- Constant-empty `CompactPKFE` witnessing `IsPPT`, `HasSublinearEncTime`, and multi-CT
`toCompactSKFE`. -/
def constPKFE : CompactPKFE :=
  ⟨fun _ _ _ => pure ⟨[], []⟩, fun _ _ _ => pure [], fun _ _ _ => pure [], fun _ _ _ => []⟩

/-- `constPKFE` witnesses `toCompactSKFE_isPPT`, `HasSublinearEncTime.toSublinearCiphertext`,
and multi-CT `toCompactSKFE_isSubExpIND`. -/
theorem constPKFE_positive_witness :
    constPKFE.toCompactSKFE.IsPPT ∧ constPKFE.HasSublinearEncTime ∧
      constPKFE.toCompactSKFE.HasSublinearCiphertext ∧
      constPKFE.toCompactSKFE.IsSubExpIND := by
  have hPPT : constPKFE.IsPPT :=
    ⟨(ComputableInPolyTime.const (⟨[], []⟩ : MasterKeyPair)).isPPTOn,
     (ComputableInPolyTime.const ([] : List Bool)).isPPTOn,
     (ComputableInPolyTime.const ([] : List Bool)).isPPTOn,
     ComputableInPolyTime.const ([] : List Bool)⟩
  obtain ⟨k, State, hfin, machine, c, d, hrun⟩ :=
    hPPT.enc_ppt.exists_halting_polyClock
  have hEncTime : constPKFE.HasSublinearEncTime := by
    refine ⟨0, 1, fun n => c * (2 * n + 2 + 1) ^ d, fun x => c * ((encFEEncInput x).length + 1) ^ d,
      Nat.one_pos, Nat.one_pos, by fun_prop, ⟨k, State, hfin, machine, hrun⟩,
      fun κ msgLen _ msg hmsg key hkey => ?_⟩
    simp only [constPKFE, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map,
      PMF.mem_support_pure_iff] at hkey
    subst hkey
    have hlen : (encFEEncInput ⟨κ, [], msg⟩).length = 2 * κ + 2 + msgLen := by
      simp [encFEEncInput_apply, encFEEncInputFields, hmsg]
      omega
    simp only [IsSublinearBound, pow_one, pow_zero, mul_one, hlen]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
  have hPKInd : constPKFE.IsSubExpIND := by
    refine ⟨1, Nat.one_pos, fun _ _ _ _ =>
      ⟨fun _ => (encPKFEView ⟨[], [], []⟩).length, by fun_prop,
        SubExpCircuitIndistinguishableWithExp.refl Nat.one_pos fun _ bs hbs => ?_⟩⟩
    simp only [CompactPKFE.viewDist, constPKFE, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, PMF.pure_map, PMF.mem_support_pure_iff] at hbs
    exact hbs ▸ le_rfl
  exact ⟨CompactPKFE.toCompactSKFE_isPPT hPPT, hEncTime,
    CompactPKFE.toCompactSKFE_hasSublinearCiphertext hEncTime.toSublinearCiphertext,
    CompactPKFE.toCompactSKFE_isSubExpIND hPPT.enc_ppt hPKInd⟩

/-- Input-reading, functionally correct cleartext `CompactPKFE` storing `encMultiBoolCircuit C` in
`sk_C`, `msg` in `ct`, and evaluating `C` in polynomial time during decryption. -/
def evalPKFE : CompactPKFE where
  setup κ msgLen _ := pure ⟨encUnary κ, encUnary msgLen⟩
  keyGen _ _ C := pure (encMultiBoolCircuit C)
  enc _ _ msg := pure msg
  dec _ sk ct :=
    Cslib.Complexity.evalCircuitOutputs
      (decCircuitCode.decode (Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited sk))) ct

/-- `evalPKFE` and `evalPKFE.toCompactSKFE` witness input-reading `CompactPKFE.IsPPT`,
`CompactPKFE.Correct`, `CompactSKFE.IsPPT`, and `CompactSKFE.Correct`. -/
theorem evalPKFE_inputReading_isPPT_and_correct :
    evalPKFE.IsPPT ∧ evalPKFE.Correct ∧
      evalPKFE.toCompactSKFE.IsPPT ∧ evalPKFE.toCompactSKFE.Correct := by
  have hPPT : evalPKFE.IsPPT := by
    refine ⟨(encMasterKeyPair_mk_polyTime
        (ComputableInPolyTime.of_enc_eq (encD := encBits)
          (encFESetupInput_secParam_polyTime ComputableInPolyTime.id') fun _ => rfl)
        (ComputableInPolyTime.of_enc_eq (encD := encBits)
          (encFESetupInput_msgLen_polyTime ComputableInPolyTime.id') fun _ => rfl)).isPPTOn,
      (ComputableInPolyTime.of_enc_eq (encD := encBits)
        (encFEKeyGenInput_circuit_polyTime ComputableInPolyTime.id') fun _ => rfl).isPPTOn,
      (encFEEncInput_msg_polyTime ComputableInPolyTime.id').isPPTOn,
      Cslib.Complexity.computableInPolyTime_evalCircuitOutputs
        (decCircuitCode.computableInPolyTime.comp (ComputableInPolyTime.dropDelimited.comp
          (ComputableInPolyTime.dropDelimited.comp
            (encFEDecInput_sk_polyTime ComputableInPolyTime.id'))))
        (encFEDecInput_ct_polyTime ComputableInPolyTime.id')⟩
  have hCorr : evalPKFE.Correct := by
    intro κ sizeBound C hC msg hmsg kp hkp sk hsk ct hct
    simp only [evalPKFE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsk hct
    subst hsk
    subst hct
    dsimp only [evalPKFE, encMultiBoolCircuit]
    rw [Function.Embedding.coeFn_mk, encProd_apply, Cslib.Encoding.dropDelimited_delimit_append,
      encBits_apply, encCircuit_apply, encProd_apply, Cslib.Encoding.dropDelimited_delimit_append,
      decCircuitCode.decode_enc]
    conv_lhs => rw [← Cslib.BitString.ofFn_ofList hmsg]
    rw [Cslib.Complexity.evalCircuitOutputs_code, MultiBoolCircuit.evalList]
  exact ⟨hPPT, hCorr, CompactPKFE.toCompactSKFE_isPPT hPPT,
    CompactPKFE.toCompactSKFE_correct hCorr⟩

end CslibFrontierTests.Crypto.ObfuscationInterfaces
