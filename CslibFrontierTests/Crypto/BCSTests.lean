/-
Copyright (c) 2026 Mayank Rathee, Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
meta import CslibFrontier.Crypto.Protocols.BCS.Basic
import CslibFrontier.Crypto.Protocols.BCS.HeapMerkle.Proto
meta import CslibFrontier.Crypto.Protocols.BCS.HeapMerkle.Proto
import CslibFrontier.Crypto.Protocols.BCS.Interactive
import CslibFrontier.Crypto.Protocols.BCS.ROM.Concrete
import CslibFrontier.Crypto.Protocols.BCS.SpecCompiler
meta import CslibFrontier.Crypto.Protocols.BCS.SpecCompiler
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontierTests.Crypto.MerkleTestHash

/-!
# BCS interactive IOP, transform, state-restoration, and ROM tests

Consolidated executable checks, state-restoration soundness, trace extraction, and ROM
security witnesses for the Ben-Sasson–Chiesa–Spooner transform.
-/

set_option linter.privateModule false

/-! ## BCSInteractive -/

section BCSInteractiveSection

namespace CslibFrontierTests.Crypto.BCSInteractive

open scoped BigOperators NNReal ENNReal
open Cslib.Crypto.Protocols.BCS Cslib.Probability

/-- A 2-round, depth-1 public-coin IOP over `Bool` with 4-value challenges `Fin 4`:
* Round `0` commits to a 2-bit table; round `1` commits to a second 2-bit table after seeing `c₀`.
* On statement `x : Bool`, the verifier checks `π₀ (c₀ % 2) == x` and
  `π₁ (c₁ % 2) == xor x (c₀ == 0)`. -/
def bitPairIOP : PublicCoinIOP 2 1 Bool Bool Bool (Fin 4) where
  proveRound j _ w prev :=
    if h : j.val = 0 then
      fun _ => w
    else
      fun _ => xor w (prev ⟨0, Nat.pos_of_ne_zero h⟩ == 0)
  queries _ chals :=
    [(⟨0, by decide⟩, ⟨(chals ⟨0, by decide⟩).val % 2, Nat.mod_lt _ (by decide)⟩),
     (⟨1, by decide⟩, ⟨(chals ⟨1, by decide⟩).val % 2, Nat.mod_lt _ (by decide)⟩)]
  decide x chals answers :=
    answers == [x, xor x (chals ⟨0, by decide⟩ == 0)]

theorem bitPairIOP_complete : IOPCompleteness bitPairIOP (fun x w => x = w) := by
  intro x w hxw chals
  subst hxw
  simp [iopVerify, iopAnswers, iopProverOracles, prefixChallenges, bitPairIOP]

/-- Honest causal prover accepts with probability `1` (`PMF.pure true`) in `iopInteractiveGame`. -/
theorem bitPairIOP_honestCausal_eq_pure_true (x : Bool) :
    iopInteractiveGame bitPairIOP x
      (InteractiveIOPProver.ofCausal fun j prev => bitPairIOP.proveRound j x x prev) =
      PMF.pure true := by
  refine (iopInteractiveGame_ofCausal_eq bitPairIOP x _).trans ?_
  have hacc :
      (fun chals : Fin 2 → Fin 4 =>
        iopVerify bitPairIOP x chals
          (fun j => bitPairIOP.proveRound j x x fun i => chals ⟨i.val, lt_trans i.isLt j.isLt⟩)) =
      Function.const _ true := by
    funext chals
    exact bitPairIOP_complete x x rfl chals
  rw [hacc, PMF.map_const]

/-- A 2-round public-coin IOP accepting `x = true` unconditionally and accepting `x = false` only
when `c₀ = 0`, `c₁ = c₀`, and the two round tables disagree at `0`. -/
def checkZeroIOP : PublicCoinIOP 2 1 Bool Unit Bool (Fin 4) where
  proveRound _ _ _ _ := fun _ => true
  queries _ _ :=
    [(⟨0, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩)]
  decide x chals answers :=
    x || ((chals ⟨0, by decide⟩ == 0) && (chals ⟨1, by decide⟩ == chals ⟨0, by decide⟩) &&
      (answers == [true, false]))

def checkZeroDoomed (x : Bool) (pref : List (OracleTable 1 Bool × Fin 4)) : Prop :=
  x = false ∧
    match pref with
    | [] => True
    | (_, c₀) :: [] => c₀ ≠ 0
    | (_, c₀) :: (_, c₁) :: _ => c₀ ≠ 0 ∨ c₁ ≠ c₀

def checkZeroGoodStep (_ : Bool) (pref : List (OracleTable 1 Bool × Fin 4))
    (_ : OracleTable 1 Bool) (c : Fin 4) : Prop :=
  match pref with
  | [] => c ≠ 0
  | (_, c₀) :: [] => c₀ ≠ 0 ∨ c ≠ c₀
  | _ :: _ :: _ => True

theorem checkZeroIOP_rbrSound :
    IOPRoundByRoundSoundness checkZeroIOP {true} checkZeroDoomed checkZeroGoodStep where
  init_doomed x hx := by
    cases x
    · exact ⟨rfl, trivial⟩
    · exact absurd rfl hx
  step_doomed x pref _ c hd hg := by
    rcases hd with ⟨hx, hd'⟩
    refine ⟨hx, ?_⟩
    rcases pref with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩
    · exact hg
    · exact hg
    · exact hd'
  reject_of_doomed x oracles chals hd := by
    rcases hd with ⟨hx, hd'⟩
    subst hx
    dsimp only [List.ofFn, Fin.foldr, Fin.foldr.loop, checkZeroDoomed] at hd'
    simp only [iopVerify, checkZeroIOP, Bool.false_or, Bool.and_eq_false_imp]
    intro h01
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h01
    rcases hd' with hne0 | hne1
    · exact absurd h01.1 hne0
    · exact absurd h01.2 hne1

private theorem checkZero_perRound_escape :
    ∀ x ∉ ({true} : Set Bool), ∀ (j : Fin 2) pref π,
      pref.length = j.val → checkZeroDoomed x pref →
      (PMF.uniformOfFintype (Fin 4)).toOuterMeasure
        {c : Fin 4 | ¬ checkZeroGoodStep x pref π c} ≤ (1 : ℝ≥0∞) / 4 := by
  intro x _ j pref π hlen hd
  fin_cases j
  · rcases pref with _ | ⟨_, _⟩
    · have hcard : 4 * (Finset.univ.filter fun c : Fin 4 => ¬ (c ≠ 0)).card ≤ 1 * 4 := by
        decide
      simpa only [checkZeroGoodStep, Set.mem_ofPred_eq, Fintype.card_fin, Nat.cast_one,
        Nat.cast_ofNat] using
        Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_div (α := Fin 4)
          (P := fun c : Fin 4 => ¬ (c ≠ 0)) (by decide) hcard
    · simp at hlen
  · rcases pref with _ | ⟨⟨π₀, c₀⟩, _ | ⟨_, _⟩⟩
    · simp at hlen
    · have hc₀ : c₀ ≠ 0 := hd.2
      have hempty : {c : Fin 4 | ¬ checkZeroGoodStep x [(π₀, c₀)] π c} = ∅ := by
        ext c
        simp [checkZeroGoodStep, hc₀]
      rw [hempty]
      exact (MeasureTheory.OuterMeasure.empty _).trans_le zero_le
    · simp at hlen

/-- Adaptive prefix-dependent randomized cheating prover on `checkZeroIOP`: in round `0`
(`pref = []`), samples a uniform constant table; after round `0` (`pref = (_, c₀) :: _`), replies
deterministically with the all-`false` table when `c₀ = 0` and mixes constant tables uniformly
otherwise. -/
noncomputable def adaptiveBitProver : InteractiveIOPProver 1 Bool (Fin 4)
  | [] => (PMF.uniformOfFintype Bool).map fun b _ => b
  | (_, c₀) :: _ =>
    if c₀ = 0 then
      PMF.pure (fun _ => false)
    else
      (PMF.uniformOfFintype Bool).map fun b _ => b

/-- Witness that `adaptiveBitProver` genuinely changes its conditional output distribution across
prefixes (both between round `0` and round `1`, and between two round-`1` prefixes with `c₀ = 0`
vs. `c₀ = 1`): `(fun _ => true)` has positive mass at `[]` and at `[(fun _ => false, 1)]`, but zero
mass at `[(fun _ => false, 0)]`. -/
theorem adaptiveBitProver_prefix_dependent :
    adaptiveBitProver [] ≠ adaptiveBitProver [(fun _ => false, 0)] ∧
      adaptiveBitProver [(fun _ => false, 0)] ≠ adaptiveBitProver [(fun _ => false, 1)] := by
  have hnot_zero : (fun _ : Fin 2 => true) ∉
      (adaptiveBitProver [(fun _ => false, 0)]).support := by
    rw [adaptiveBitProver, ite_eq_left rfl, PMF.support_pure, Set.mem_singleton_iff]
    intro h
    exact Bool.false_ne_true (congrFun h 0).symm
  refine ⟨fun heq => hnot_zero (heq ▸ ?_), fun heq => hnot_zero (heq.symm ▸ ?_)⟩
  · rw [adaptiveBitProver, PMF.mem_support_map_iff]
    exact ⟨true, PMF.mem_support_uniformOfFintype true, rfl⟩
  · rw [adaptiveBitProver, ite_eq_right (by decide : (1 : Fin 4) ≠ 0), PMF.mem_support_map_iff]
    exact ⟨true, PMF.mem_support_uniformOfFintype true, rfl⟩

/-- Standalone `iopInteractiveGame_le_sum` test (`≤ 1 / 4 + 1 / 4 = 1 / 2`) with zero FRI imports.
-/
theorem checkZeroIOP_adaptive_le_half :
    iopInteractiveGame checkZeroIOP false adaptiveBitProver true ≤ 1 / 2 := by
  refine (iopInteractiveGame_le_sum checkZeroIOP_rbrSound (fun _ => (1 : ℝ≥0∞) / 4)
    checkZero_perRound_escape (by simp) adaptiveBitProver).trans_eq ?_
  rw [Fin.sum_univ_two]
  have hnn : ((1 / 4 + 1 / 4 : ℝ≥0) : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) :=
    congrArg _ (by norm_num)
  simpa only [ENNReal.coe_add, ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0),
    ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_one, ENNReal.coe_ofNat] using hnn

/-- Standalone `iopCommitPhase_map_true_le_sum` test (`≤ 1 / 4`) after round `0`. -/
example :
    (((iopRunRounds adaptiveBitProver 1 []).bind fun pref =>
      (adaptiveBitProver pref).map fun _ =>
        match pref with
        | (_, c₀) :: [] => decide (c₀ = 0)
        | _ => false) true) ≤ 1 / 4 := by
  have hrbr := checkZeroIOP_rbrSound
  have hx : false ∉ ({true} : Set Bool) := by simp
  refine (iopCommitPhase_map_true_le_sum (hrbr.init_doomed false hx) (hrbr.step_doomed false)
    1 (fun _ => (1 : ℝ≥0∞) / 4)
    (fun j pref π hlen hd =>
      checkZero_perRound_escape false hx ⟨j.val, by omega⟩ pref π hlen hd)
    adaptiveBitProver _ ?_).trans_eq (by simp)
  intro pref _ hlen hd
  rcases pref with _ | ⟨⟨_, c₀⟩, _ | _⟩
  · simp at hlen
  · exact decide_eq_false hd.2
  · simp at hlen

/-- Standalone `iopEscape_le_sup_of_perRound` test. -/
example :
    ∀ x ∉ ({true} : Set Bool), ∀ pref π, checkZeroDoomed x pref →
      (PMF.uniformOfFintype (Fin 4)).toOuterMeasure
        {c : Fin 4 | ¬ checkZeroGoodStep x pref π c} ≤
      Finset.univ.sup (fun _ : Fin 2 => (1 : ℝ≥0∞) / 4) :=
  iopEscape_le_sup_of_perRound (fun _ : Fin 2 => (1 : ℝ≥0∞) / 4) checkZero_perRound_escape
    fun _ _ pref _ _ hge => by
      rcases pref with _ | ⟨_, _ | ⟨_, _⟩⟩
      · simp at hge
      · simp at hge
      · trivial

end CslibFrontierTests.Crypto.BCSInteractive

end BCSInteractiveSection

/-! ## BCSTransform -/

section BCSTransformSection

namespace CslibFrontierTests.Crypto.BCSTransform

open Cslib.Crypto Cslib.Crypto.Protocols.BCS

/-- Encode a single-bit oracle symbol as a one-bit leaf. -/
def encSym (b : Bool) : List Bool := [b]

theorem encSym_injective : Function.Injective encSym := by
  intro a b h
  simpa [encSym] using h

/-- A constant-digest hash used to exercise collision extraction on conflicting Merkle openings. -/
def constHash (k _ : List Bool) : List Bool := k

/-- A toy Fiat–Shamir oracle returning whether the number of roots seen so far is odd. -/
def toyFS (_ : Bool) (roots : List (List Bool)) : Bool :=
  roots.length % 2 == 1

/-- Witness relation for `toyIOP`: the witness bit equals the statement bit. -/
def toyRel (x w : Bool) : Prop := x = w

local instance (x w : Bool) : Decidable (toyRel x w) :=
  inferInstanceAs (Decidable (x = w))

/-- A concrete 2-round, depth-1 public-coin IOP:
* In round `0`, the honest prover writes `w` to both entries of the table.
* In round `1`, given challenge `c₀`, the honest prover writes `xor w c₀` to both entries.
* The verifier queries one entry from round `0` (selected by `c₀`) and one entry from round `1`
  (selected by `c₁`), and checks that the two answers equal `x` and `xor x c₀`. -/
def toyIOP : PublicCoinIOP 2 1 Bool Bool Bool Bool where
  proveRound j _ w prevChals :=
    if h : j.val = 0 then
      fun _ => w
    else
      have h0 : 0 < j.val := Nat.pos_of_ne_zero h
      fun _ => xor w (prevChals ⟨0, h0⟩)
  queries _ chals :=
    [(⟨0, by decide⟩, if chals ⟨0, by decide⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩),
     (⟨1, by decide⟩, if chals ⟨1, by decide⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩)]
  decide x chals answers :=
    answers == [x, xor x (chals ⟨0, by decide⟩)]

/-- `toyIOP` is perfectly complete for `toyRel`. -/
theorem toyIOP_complete : IOPCompleteness toyIOP toyRel := by
  intro x w hrel chals
  subst hrel
  simp [iopVerify, iopAnswers, iopProverOracles, prefixChallenges, toyIOP]

/-- Round-by-round doomed predicate for `toyIOP`: either no rounds have elapsed yet, or the first
round's oracle table disagrees with `x` at the position selected by `c₀`. -/
def toyDoomed (x : Bool) (tr : List (OracleTable 1 Bool × Bool)) : Prop :=
  match tr with
  | [] => True
  | (π₀, c₀) :: _ => π₀ (if c₀ then 1 else 0) ≠ x

/-- Round-by-round good-step relation for `toyIOP`: in round `0` (`tr = []`), challenge `c` selects
an entry of `π` that disagrees with `x`; later rounds preserve the round-`0` disagreement. -/
def toyGoodStep (x : Bool) (tr : List (OracleTable 1 Bool × Bool))
    (π : OracleTable 1 Bool) (c : Bool) : Prop :=
  tr = [] → π (if c then 1 else 0) ≠ x

/-- `toyIOP` satisfies `IOPRoundByRoundSoundness` with `toyDoomed` and `toyGoodStep`. -/
theorem toyIOP_rbrSound :
    IOPRoundByRoundSoundness toyIOP {false} toyDoomed toyGoodStep where
  init_doomed _ _ := trivial
  step_doomed x tr π c hdoomed hgood := by
    cases tr with
    | nil => exact hgood rfl
    | cons hd tl => exact hdoomed
  reject_of_doomed x oracles chals hdoomed := by
    change oracles 0 (if chals 0 then 1 else 0) ≠ x at hdoomed
    simp only [iopVerify, iopAnswers, toyIOP, List.map_cons, List.map_nil, beq_eq_false_iff_ne,
      ne_eq, List.cons.injEq]
    exact fun h => hdoomed h.1

-- Round-by-round soundness applied to `toyIOP`: when `x = true ∉ {false}` and the round-0 oracle
-- table is constant `false`, every challenge vector is rejected via `iopVerify_eq_false`.
example (chals : Fin 2 → Bool) :
    let oracles := bcsHonestTables toyIOP constHash [false, true] encSym toyFS true false
    iopVerify toyIOP true chals oracles = false := by
  intro oracles
  refine toyIOP_rbrSound.iopVerify_eq_false (by simp) oracles chals ?_
  intro ⟨j, hj⟩
  rcases j with _ | j
  · intro _
    decide +revert
  · intro hnil
    nomatch hnil

/-- Straight-line knowledge extractor for `toyIOP`: read entry `0` of the round-`0` oracle table. -/
def toyExtract (_ : Bool) (oracles : Fin 2 → OracleTable 1 Bool) : Bool :=
  oracles ⟨0, by decide⟩ ⟨0, by decide⟩

-- 1. Perfect completeness applied to `toyIOP`, for a hash whose digests have one length.
example (H : List Bool → List Bool → List Bool) (k : List Bool) {ℓ : ℕ}
    (hlen : ∀ y, (H k y).length = ℓ) (hFS : Bool → List (List Bool) → Bool) (x : Bool) :
    bcsVerify toyIOP H k encSym hFS x (bcsProve toyIOP H k encSym hFS x x) = true :=
  bcsVerify_bcsProve_eq_true toyIOP_complete H k hlen encSym hFS rfl

-- 2. Concrete evaluation of `bcsProve` and `bcsVerify`.
example :
    bcsVerify toyIOP constHash [false, true] encSym toyFS true
      (bcsProve toyIOP constHash [false, true] encSym toyFS true true) = true := by
  decide

-- 3. Concrete collision extraction when a cheating proof opens a committed table inconsistently.
/-- A cheating proof for statement `true` that commits to the `w = false` tables under `constHash`
but claims the round-`0` and round-`1` answers for `w = true`. -/
def forgedProof : BCSProof 2 Bool where
  roots := bcsHonestRoots toyIOP constHash [false, true] encSym toyFS true false
  openings :=
    let tables := bcsHonestTables toyIOP constHash [false, true] encSym toyFS true false
    let chals := bcsHonestChallenges toyIOP constHash [false, true] encSym toyFS true false
    [⟨true, merklePath constHash [false, true] (oracleLeaves encSym 1 (tables ⟨0, by decide⟩))
        (if chals ⟨0, by decide⟩ then 1 else 0)⟩,
     ⟨xor true (chals ⟨0, by decide⟩),
        merklePath constHash [false, true] (oracleLeaves encSym 1 (tables ⟨1, by decide⟩))
          (if chals ⟨1, by decide⟩ then 1 else 0)⟩]

-- Under `constHash`, the forged proof passes `bcsVerify` for `x = true`, while `iopVerify` rejects
-- the committed `w = false` tables, so `bcsExtractTableCollision` extracts an explicit collision.
example :
    bcsVerify toyIOP constHash [false, true] encSym toyFS true forgedProof = true := by
  decide

example :
    let oracles := bcsHonestTables toyIOP constHash [false, true] encSym toyFS true false
    iopVerify toyIOP true (bcsChallenge toyFS true forgedProof.roots) oracles = false := by
  decide

example :
    let oracles := bcsHonestTables toyIOP constHash [false, true] encSym toyFS true false
    let col := bcsExtractTableCollision toyIOP constHash [false, true] encSym toyFS true
      oracles forgedProof
    isCollision constHash (fun _ _ => true) 2 [false, true] col.1 col.2 = true :=
  isCollision_of_bcsVerify_of_iopVerify_eq_false encSym_injective (fun _ => rfl) (by decide)
    (by decide) 2

-- 4. Concrete knowledge extraction on the honest tables and via `bcs_knowledge_or_merkleCollision`.
example :
    let oracles := bcsHonestTables toyIOP constHash [false, true] encSym toyFS true true
    toyRel true (toyExtract true oracles) := by
  decide

example :
    let oracles := bcsHonestTables toyIOP constHash [false, true] encSym toyFS true false
    toyRel true (toyExtract true oracles) ∨
      let col := bcsExtractTableCollision toyIOP constHash [false, true] encSym toyFS true
        oracles forgedProof
      isCollision constHash (fun _ _ => true) 2 [false, true] col.1 col.2 = true :=
  bcs_knowledge_or_merkleCollision encSym_injective (fun _ => rfl) (by decide)
    (fun h => by revert h; decide) 2

/-! ### Polynomial-time collision extraction and standard-model `CollisionResistant` reductions -/

open Cslib Cslib.Probability Turing.MultiTapeTM

/-- Constant Fiat–Shamir oracle used to exercise uniform polynomial-time reductions. -/
def constFS (_ : Bool) (_ : List (List Bool)) : Bool := false

/-- Single-round, depth-one IOP querying entry `0` of round `0` and checking equality with `x`. -/
def ksIOP : PublicCoinIOP 1 1 Bool Bool Bool Bool where
  proveRound _ _ w _ := fun _ => w
  queries _ _ := [(⟨0, by decide⟩, ⟨0, by decide⟩)]
  decide x _ answers := answers == [x]

/-- Straight-line knowledge extractor for `ksIOP` reading entry `0` of round `0`. -/
def ksExtract (_ : Bool) (oracles : Fin 1 → OracleTable 1 Bool) : Bool :=
  oracles ⟨0, by decide⟩ ⟨0, by decide⟩

theorem computableInPolyTime_constHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => constHash p.1 p.2)
      (encProd encBits encBits) encBits :=
  ComputableInPolyTime.fst encBits encBits

theorem computableInPolyTime_ksIOP_queries :
    ComputableInPolyTime (fun p : Bool × (Fin 1 → Bool) => ksIOP.queries p.1 p.2)
      (encProd encBool (encFinFn 1 encBool))
      (encList (encProd (encFinEnum (Fin 1)) (encFinEnum (Fin 2)))) :=
  ComputableInPolyTime.const _

theorem computableInPolyTime_constFS :
    ComputableInPolyTime (fun p : Bool × List (List Bool) => constFS p.1 p.2)
      (encProd encBool (encList encBits)) encBool :=
  ComputableInPolyTime.const false

/-- Input-dependent conflicting table-committing output for `ksIOP` under `constHash`: commits to
the `w = false` table (whose depth-1 root under `constHash k` is `k`), claims statement `true`, and
opens position `0` to `true` with sibling path `[k]`. -/
def cheatingTableOutput (k : List Bool) : BCSTableCommitOutput 1 1 Bool Bool where
  stmt := true
  oracles := fun _ _ => false
  proof := { roots := fun _ => k, openings := [⟨true, [k]⟩] }

/-- Input-dependent strict-PPT table-committing BCS adversary returning `cheatingTableOutput k`. -/
def cheatingTableAdversary : BCSTableCommitAdversary 1 1 Bool Bool :=
  fun _ k => pure (cheatingTableOutput k)

theorem computableInPolyTime_cheatingTableOutput :
    ComputableInPolyTime cheatingTableOutput encBits
      (encBCSTableCommitOutput 1 1 Bool Bool encBool encBool) :=
  encBCSTableCommitOutput_mk_polyTime 1 1 Bool Bool encBool encBool
    (ComputableInPolyTime.const true)
    (ComputableInPolyTime.const (fun _ _ => false))
    (encBCSProof_mk_polyTime 1 Bool encBool
      (ComputableInPolyTime.finFn fun _ => ComputableInPolyTime.id')
      ((encMerkleOpeningOf_mk_polyTime Bool encBool
        (ComputableInPolyTime.const true)
        ((ComputableInPolyTime.id').cons' (ComputableInPolyTime.const []))).cons'
        (ComputableInPolyTime.const [])))

theorem isPPTOn_cheatingTableAdversary :
    IsPPTOn (encProd encUnary encBits) (encBCSTableCommitOutput 1 1 Bool Bool encBool encBool)
      (fun ⟨n, k⟩ => cheatingTableAdversary n k) :=
  (computableInPolyTime_cheatingTableOutput.comp
    (ComputableInPolyTime.snd encUnary encBits)).isPPTOn

-- 5. Poly-time certificate for `bcsExtractTableCollision`, concrete extraction and edge case, and
-- `isPPT_bcsTableCollisionFinder`.
-- Edge case: when the opening agrees with the committed table, `bcsExtractTableCollision` returns
-- the default empty pair `([], [])`.
example :
    bcsExtractTableCollision ksIOP constHash [false, true] (fun b => encBool b) constFS false
      (fun _ _ => false)
      { roots := fun _ => [false, true], openings := [⟨false, [[false, true]]⟩] } =
      ([], []) := by decide

-- On `cheatingTableOutput [false, true]`, `bcsBreaksTableBinding` holds under `constHash`, the
-- committed table violates `toyRel`, and `bcsExtractTableCollision` extracts a valid collision.
example :
    let out := cheatingTableOutput [false, true]
    bcsBreaksTableBinding ksIOP constHash [false, true] (fun b => encBool b) constFS out = true ∧
      decide (¬ toyRel out.stmt (ksExtract out.stmt out.oracles)) = true ∧
      let col := bcsExtractTableCollision ksIOP constHash [false, true] (fun b => encBool b)
        constFS out.stmt out.oracles out.proof
      isCollision constHash (fun _ _ => true) 2 [false, true] col.1 col.2 = true := by
  decide

example :
    ComputableInPolyTime
      (fun p : List Bool × BCSTableCommitOutput 1 1 Bool Bool =>
        bcsExtractTableCollision ksIOP constHash p.1 (fun b => encBool b) constFS
          p.2.stmt p.2.oracles p.2.proof)
      (encProd encBits (encBCSTableCommitOutput 1 1 Bool Bool encBool encBool))
      (encProd encBits encBits) :=
  computableInPolyTime_bcsExtractTableCollision computableInPolyTime_constHash (fun _ _ => rfl)
    computableInPolyTime_ksIOP_queries computableInPolyTime_constFS
    (ComputableInPolyTime.fst encBits _)
    ((encBCSTableCommitOutput_stmt_polyTime 1 1 Bool Bool encBool encBool
      (ComputableInPolyTime.snd encBits _)))
    ((encBCSTableCommitOutput_oracles_polyTime 1 1 Bool Bool encBool encBool
      (ComputableInPolyTime.snd encBits _)))
    ((encBCSTableCommitOutput_proof_polyTime 1 1 Bool Bool encBool encBool
      (ComputableInPolyTime.snd encBits _)))

example :
    IsPPT (encProd encBits encBits)
      (bcsTableCollisionFinder ksIOP constHash (fun b => encBool b) constFS
        cheatingTableAdversary) :=
  isPPT_bcsTableCollisionFinder computableInPolyTime_constHash (fun _ _ => rfl)
    computableInPolyTime_ksIOP_queries computableInPolyTime_constFS isPPTOn_cheatingTableAdversary

-- Concrete probability reduction under the colliding toy hash `constHash` (without assuming
-- `CollisionResistant constHash`).
example (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (bcsTableBindingGame ksIOP constHash (fun b => encBool b) constFS
        cheatingTableAdversary n)) ≤
    Game.succProbability (ProbComp.eval
      (collisionGame constHash (fun _ _ => true)
        (bcsTableCollisionFinder ksIOP constHash (fun b => encBool b) constFS
          cheatingTableAdversary) n)) :=
  succProbability_bcsTableBindingGame_le ksIOP constHash encBool.injective constFS
    cheatingTableAdversary n

-- 6. Standard-model reductions from BCS table binding to `CollisionResistant H` and
-- `HashFamily H` for any efficient length-preserving keyed hash `H` and uniform strict-PPT
-- `adversary`.
example (H : List Bool → List Bool → List Bool) (hCR : CollisionResistant H)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = k.length)
    (adversary : BCSTableCommitAdversary 1 1 Bool Bool)
    (hadv : IsPPTOn (encProd encUnary encBits)
      (encBCSTableCommitOutput 1 1 Bool Bool encBool encBool)
      (fun ⟨n, k⟩ => adversary n k)) :
    Negligible (fun n => Game.succProbability (ProbComp.eval
      (bcsTableBindingGame ksIOP H (fun b => encBool b) constFS adversary n))) :=
  CollisionResistant.bcsTableBinding_negligible hCR hH hlen
    computableInPolyTime_ksIOP_queries computableInPolyTime_constFS hadv

example (H : List Bool → List Bool → List Bool) (hf : HashFamily H)
    (adversary : BCSTableCommitAdversary 1 1 Bool Bool)
    (hadv : IsPPTOn (encProd encUnary encBits)
      (encBCSTableCommitOutput 1 1 Bool Bool encBool encBool)
      (fun ⟨n, k⟩ => adversary n k)) :
    Negligible (fun n => Game.succProbability (ProbComp.eval
      (bcsTableBindingGame ksIOP H (fun b => encBool b) constFS adversary n))) :=
  HashFamily.bcsTableBinding_negligible hf computableInPolyTime_ksIOP_queries
    computableInPolyTime_constFS hadv

end CslibFrontierTests.Crypto.BCSTransform

end BCSTransformSection

/-! ## BCSStateRestoration -/

section BCSStateRestorationSection

namespace CslibFrontierTests.Crypto.BCSStateRestoration

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.BCS Cslib.Probability Cslib.OracleComp
open scoped NNReal ENNReal

/-- Encode a single-bit IOP symbol as a one-bit Merkle leaf. -/
def encSym (b : Bool) : List Bool := [b]

/-- Decode a Merkle leaf bitstring back to a single-bit IOP symbol. -/
def decSym (bs : List Bool) : Bool := bs.headD false

theorem decSym_encSym : Function.LeftInverse decSym encSym := fun _ => rfl

/-- Witness relation: statement `x` must be `true` and witness `w` must be `true`. -/
def srRel (x w : Bool) : Prop := x = true ∧ w = true

/-- Straight-line IOP extractor reading index `0` of the single prover oracle table. -/
def srExtract (_ : Bool) (oracles : Fin 1 → OracleTable 1 Bool) : Bool :=
  oracles ⟨0, by decide⟩ ⟨0, by decide⟩

/-- Concrete 1-round, depth-1 IOP over `Chal = Fin 16` that accepts on false witness `false` iff
the challenge hits `0` (per-round escape probability `1 / 16 > 0`). -/
def srIOP : PublicCoinIOP 1 1 Bool Bool Bool (Fin 16) where
  proveRound _ _ w _ := fun _ => w
  queries _ _ := [(⟨0, by decide⟩, ⟨0, by decide⟩)]
  decide x chals ans :=
    match ans with
    | [a₀] => x && (a₀ || decide (chals ⟨0, by decide⟩ = 0))
    | _ => false

theorem srIOP_complete : IOPCompleteness srIOP srRel := by
  intro x w ⟨hx, hw⟩ chals
  subst hx hw
  simp [iopVerify, iopAnswers, iopProverOracles, srIOP]

theorem srIOP_fails_zeroError_knowledgeAt :
    ¬ IOPKnowledgeSoundnessAt srIOP srRel srExtract true (fun _ => 0) (fun _ _ => false) := by
  intro h
  have hrel := h (by simp [iopVerify, iopAnswers, srIOP])
  simp [srRel, srExtract] at hrel

def srDoomed (_ : Bool) (tr : List (OracleTable 1 Bool × Fin 16)) : Prop :=
  match tr with
  | [] => True
  | (_, c₀) :: _ => c₀ ≠ 0

def srGoodStep (_ : Bool) (tr : List (OracleTable 1 Bool × Fin 16))
    (_ : OracleTable 1 Bool) (c : Fin 16) : Prop :=
  tr = [] → c ≠ 0

theorem srIOP_rbrKS :
    IOPDeterministicRoundByRoundKnowledgeSoundness srIOP srRel srExtract srDoomed srGoodStep where
  init_doomed _ := trivial
  step_doomed _ pref _ _ hd hgood := by
    cases pref with
    | nil => exact hgood rfl
    | cons _ _ => exact hd
  extract_of_doomed x oracles chals hd hver := by
    change chals ⟨0, by decide⟩ ≠ 0 at hd
    simp only [iopVerify, iopAnswers, srIOP, List.map_cons, List.map_nil, hd, decide_false,
      Bool.or_false, Bool.and_eq_true] at hver
    exact hver

theorem srIOP_escape (x : Bool) (pref : List (OracleTable 1 Bool × Fin 16))
    (π : OracleTable 1 Bool) (_ : srDoomed x pref) :
    (PMF.uniformOfFintype (Fin 16)).toOuterMeasure {c | ¬ srGoodStep x pref π c} ≤ 1 / 16 := by
  cases pref with
  | cons hd tl =>
    have hempty : {c : Fin 16 | ¬ srGoodStep x (hd :: tl) π c} = ∅ := by
      ext c
      simp [srGoodStep]
    simp [hempty]
  | nil =>
    calc (PMF.uniformOfFintype (Fin 16)).toOuterMeasure {c | ¬ srGoodStep x [] π c}
        ≤ (PMF.uniformOfFintype (Fin 16)).toOuterMeasure {c | c ∈ ([0] : List (Fin 16))} := by
          refine (PMF.uniformOfFintype (Fin 16)).toOuterMeasure.mono fun c hc => ?_
          simpa [srGoodStep] using hc
      _ ≤ ((([0] : List (Fin 16)).length : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / Fintype.card (Fin 16)) :=
          PMF.toOuterMeasure_uniformOfFintype_mem_list_le [0]
      _ = 1 / 16 := by simp [Fintype.card_fin]

theorem srIOP_stateRestorationSoundness :
    IOPStateRestorationSoundness srIOP {x | ∃ w, srRel x w} (fun b => (b : ℝ≥0∞) * (1 / 16)) :=
  stateRestorationSoundness_of_roundByRound srIOP_rbrKS.toRoundByRoundSoundness
    fun x _ pref π hd => srIOP_escape x pref π hd.2

theorem srIOP_stateRestorationKnowledgeSoundness :
    IOPStateRestorationKnowledgeSoundness srIOP srRel srExtract
      (fun b => (b : ℝ≥0∞) * (1 / 16)) :=
  stateRestorationKnowledgeSoundness_of_deterministicRoundByRound srIOP_rbrKS srIOP_escape

/-! ### Explicit 1-Query Negative Witness for `IOPStateRestorationKnowledgeSoundness` -/

/-- Deterministic 1-query state-restoration prover committing to an all-`false` table and winning
whenever the challenge lands on `0` (exact probability `1 / 16`). -/
def srLuckyCheater :
    OracleComp (SRIOPSpec 1 1 Bool Bool (Fin 16)) (Bool × SRIOPTranscript 1 1 Bool (Fin 16)) := do
  let π : OracleTable 1 Bool := fun _ => false
  let c ← query ⟨true, [], π⟩
  return (true, { oracles := fun _ => π, chals := fun _ => c })

theorem isQueryBounded_srLuckyCheater : OracleComp.IsQueryBounded srLuckyCheater 1 :=
  IsCostBounded.liftBind (cost := fun _ => 1)
    ({ stmt := true, pref := [], table := fun _ => false } : SRIOPQuery 1 1 Bool Bool (Fin 16))
    _ 0 fun _ => IsCostBounded.pure _ 0

theorem sriopKnowledgeGame_srLuckyCheater_eq :
    sriopKnowledgeGame srIOP srRel srExtract srLuckyCheater true = 1 / 16 := by
  have hrun :
      (OracleComp.interpret (sriopHandler 1 1 Bool Bool (Fin 16)) srLuckyCheater).run [] =
        (PMF.uniformOfFintype (Fin 16)).map fun c =>
          ((true, SRIOPTranscript.mk (fun _ _ => false) (fun _ => c)),
            [(true, [(fun _ => false, c)])]) := by
    rw [srLuckyCheater, OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
    simp [sriopHandler, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure, PMF.map, Function.comp_def]
  have hgame :
      sriopKnowledgeGame srIOP srRel srExtract srLuckyCheater =
        (PMF.uniformOfFintype (Fin 16)).map fun c : Fin 16 => decide (c = 0) := by
    rw [sriopKnowledgeGame, hrun, PMF.map_comp]
    refine congrArg (PMF.map · (PMF.uniformOfFintype (Fin 16))) (funext fun c => ?_)
    dsimp only [Function.comp_def]
    have hunl :
        SRTranscriptUnlocked [(true, [((fun _ => false : OracleTable 1 Bool), c)])] true
          (SRIOPTranscript.mk (r := 1) (d := 1) (fun _ _ => false) (fun _ => c)) := by
      right
      simp [SRIOPTranscript.toList]
    have hvis :
        iopVerify srIOP true (fun _ => c) (fun _ _ => false) = decide (c = 0) := by
      simp [iopVerify, iopAnswers, srIOP]
    have hnrel : ¬ srRel true (srExtract true (fun _ _ => false)) := by
      simp [srRel, srExtract]
    classical
    by_cases hc : c = 0
    · subst hc
      rw [decide_eq_true ⟨hunl, by rw [hvis]; rfl, hnrel⟩]
      rfl
    · rw [decide_eq_false]
      · exact (decide_eq_false hc).symm
      · intro ⟨_, hv, _⟩
        rw [hvis] at hv
        exact hc (of_decide_eq_true hv)
  rw [hgame, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  have hset : ((fun c : Fin 16 => decide (c = 0)) ⁻¹' {true}) = {0} := by
    ext c
    simp
  rw [hset, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fin]
  norm_num

theorem srIOP_not_zeroError_stateRestoration :
    ¬ IOPStateRestorationKnowledgeSoundness srIOP srRel srExtract (fun _ => 0) := by
  intro hks
  have hle := hks 1 srLuckyCheater isQueryBounded_srLuckyCheater
  rw [sriopKnowledgeGame_srLuckyCheater_eq] at hle
  norm_num at hle

/-! ### BCS ROM Soundness and Straight-Line Knowledge Soundness from State Restoration -/

/-- Adaptive cheating prover against BCS(`srIOP`) with `t_FS = 1` and `t_MT = 2`. -/
def bcsSRCheater : OracleComp (BCSROMSpec Bool (Fin 16)) (Bool × BCSProof 1 Bool) := do
  let d₀ ← query (spec := BCSROMSpec Bool (Fin 16)) (.inl [false])
  let c₀ ← query (spec := BCSROMSpec Bool (Fin 16)) (.inr (true, [d₀], []))
  let sib ← query (spec := BCSROMSpec Bool (Fin 16)) (.inl [decide (c₀ = 0)])
  return (true, { roots := fun _ => d₀, openings := [⟨false, [sib]⟩] })

theorem isCostBounded_FS_bcsSRCheater :
    IsCostBounded bcsFSCost bcsSRCheater 1 :=
  IsCostBounded.liftBind (cost := bcsFSCost) (Sum.inl [false]) _ 1 fun d₀ =>
    IsCostBounded.liftBind (cost := bcsFSCost) (Sum.inr (true, [d₀], [])) _ 0 fun c₀ =>
      IsCostBounded.liftBind (cost := bcsFSCost) (Sum.inl [decide (c₀ = 0)]) _ 0 fun _ =>
        IsCostBounded.pure (cost := bcsFSCost) _ 0

theorem isCostBounded_MT_bcsSRCheater :
    IsCostBounded bcsMTCost bcsSRCheater 2 :=
  IsCostBounded.liftBind (cost := bcsMTCost) (Sum.inl [false]) _ 1 fun d₀ =>
    IsCostBounded.liftBind (cost := bcsMTCost) (Sum.inr (true, [d₀], [])) _ 1 fun c₀ =>
      IsCostBounded.liftBind (cost := bcsMTCost) (Sum.inl [decide (c₀ = 0)]) _ 0 fun _ =>
        IsCostBounded.pure (cost := bcsMTCost) _ 0

theorem isCostBounded_MT_verifier_bcsSRCheater
    (x : Bool) (prf : BCSProof 1 Bool) (hmem : (x, prf) ∈ bcsSRCheater.support) :
    IsCostBounded bcsMTCost (bcsVerifyROM srIOP encSym x prf) 2 := by
  simp only [bcsSRCheater, mem_supportWith_bind_iff, supportWith_query, Set.mem_univ,
    true_and, supportWith_pure, Set.mem_singleton_iff] at hmem
  obtain ⟨d₀, c₀, sib, h⟩ := hmem
  cases h
  exact isCostBounded_bcsMTCost_bcsVerifyROM_of_queries_le srIOP encSym true _
    (q_iop := 1) (L_path := 1) (fun _ => le_rfl) fun o ho => by
      simp only [List.mem_singleton] at ho
      subst ho
      exact le_rfl

private theorem bcsSR_bound_lt_half :
    ((1 + 1 : ℕ) : ℝ≥0∞) * (1 / 16) +
        ((1 + 1 : ℕ) : ℝ≥0∞) * (((1 + 1 : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card (Fin 16))) +
      ((2 + 2 : ℕ) : ℝ≥0∞) *
        (((3 * (2 + 2) + 1 * (1 + 1) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ 16)) < 1 / 2 := by
  have hnn : (2 * (16⁻¹) + 2 * (2 * 16⁻¹) + 4 * (14 * 65536⁻¹) : ℝ≥0) < 2⁻¹ := by norm_num
  have hcast :
      ((2 * (16⁻¹) + 2 * (2 * 16⁻¹) + 4 * (14 * 65536⁻¹) : ℝ≥0) : ℝ≥0∞) <
        ((2⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.coe_lt_coe.mpr hnn
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat,
    ENNReal.coe_inv (by norm_num : (16 : ℝ≥0) ≠ 0),
    ENNReal.coe_inv (by norm_num : (65536 : ℝ≥0) ≠ 0),
    ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)] at hcast
  simpa only [Fintype.card_fin, one_div,
    (by norm_num : ((1 + 1 : ℕ) : ℝ≥0∞) = 2),
    (by norm_num : ((2 + 2 : ℕ) : ℝ≥0∞) = 4),
    (by norm_num : ((3 * (2 + 2) + 1 * (1 + 1) : ℕ) : ℝ≥0∞) = 14),
    (by norm_num : ((16 : ℕ) : ℝ≥0∞) = 16),
    (by norm_num : (2 : ℝ≥0∞) ^ 16 = 65536)] using hcast

example :
    bcsSoundnessGame srIOP encSym {x | ∃ w, srRel x w} bcsSRCheater 16 true < 1 / 2 :=
  lt_of_le_of_lt
    (bcsROMSoundness_of_stateRestoration_of_prover_verifier srIOP_stateRestorationSoundness
      decSym_encSym false 16 isCostBounded_MT_bcsSRCheater isCostBounded_FS_bcsSRCheater
      isCostBounded_MT_verifier_bcsSRCheater)
    bcsSR_bound_lt_half

example :
    bcsKnowledgeSoundnessGame srIOP srRel srExtract encSym decSym false bcsSRCheater 16 true <
      1 / 2 :=
  lt_of_le_of_lt
    (bcsROMKnowledgeSoundness_of_stateRestoration_of_prover_verifier
      srIOP_stateRestorationKnowledgeSoundness decSym_encSym false 16
      isCostBounded_MT_bcsSRCheater isCostBounded_FS_bcsSRCheater
      isCostBounded_MT_verifier_bcsSRCheater)
    bcsSR_bound_lt_half

/-! ### External-`module` Transparency and Concrete `bcsToSRProver` / Coupled-Handler Evaluations -/

example (rt : List Bool) :
    bcsToSRProver srIOP encSym decSym false 16
        (pure (true, { roots := fun _ => rt, openings := [] })) = (do
      let c ← ProbOracleComp.query
        ⟨true, [], bcsExtractTable decSym false [] 1 rt⟩
      pure (true, {
        oracles := bcsExtractOracles decSym false [] 1 (fun _ => rt),
        chals := fun _ => c })) := by
  have hwf : WellFormedFSQuery (Stmt := Bool) (Chal := Fin 16) 1 [] true [rt] [] :=
    ⟨le_rfl, le_rfl, rfl, ⟨rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩⟩
  have hrts : List.ofFn (fun _ : Fin 1 => rt) = [rt] := rfl
  have hprev : List.ofFn (Fin.elim0 : Fin 0 → Fin 16) = [] := rfl
  unfold bcsToSRProver
  simp only [OracleComp.run_interpret_pure, pure_bind, bcsChallengesProg_succ,
    bcsChallengesProg_zero, OracleComp.liftRight_bind, OracleComp.liftRight_pure,
    OracleComp.liftRight_query, OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
    bcsVerifyOpeningsProg, srIOP, List.length_nil, List.length_singleton, Nat.zero_ne_one,
    ↓reduceIte, OracleComp.liftLeft_pure, Fin.isValue]
  dsimp only [bcsToSRHandler, StateT.run, List.lookup]
  rw [hrts, hprev, dite_eq_left hwf]
  simp only [bind_assoc, pure_bind, List.length_singleton]
  refine congrArg (ProbOracleComp.query _ >>= ·) (funext fun c => ?_)
  congr 2

example (rt : List Bool) :
    (bcsToSRHandler (Stmt := Bool) (Chal := Fin 16) 1 1 decSym false 16
        (.inr (true, [rt], []))).run ([], []) = (do
      let c ← ProbOracleComp.query
        ⟨true, [], bcsExtractTable decSym false [] 1 rt⟩
      pure (c, ([], [((true, [rt], []), c)]))) := by
  have hwf : WellFormedFSQuery (Stmt := Bool) (Chal := Fin 16) 1 [] true [rt] [] :=
    ⟨le_rfl, le_rfl, rfl, ⟨rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩⟩
  dsimp only [bcsToSRHandler, StateT.run, List.lookup]
  rw [dite_eq_left hwf]
  rfl

example :
    (bcsToSRHandler (Stmt := Bool) (Chal := Fin 16) 1 1 decSym false 16
        (.inr (true, [], []))).run ([], []) = (do
      let c ← ProbOracleComp.sample (ProbComp.uniform (Fin 16))
      pure (c, ([], [((true, [], []), c)]))) := by
  have hnot : ¬ WellFormedFSQuery (Stmt := Bool) (Chal := Fin 16) 1 [] true [] [] :=
    fun h => Nat.not_succ_le_zero 0 h.roots_pos
  simp [bcsToSRHandler, StateT.run, hnot]

example (rt : List Bool) :
    bcsSRMemHandler 1 1 decSym false 16 (.inr (true, [rt], [])) (BCSSRState.empty, false) =
      (PMF.uniformOfFintype (Fin 16)).map fun c =>
        (c, (⟨[], [((true, [rt], []), c)],
          [(true, [(bcsExtractTable decSym false [] 1 rt, c)])]⟩, false)) := by
  have hinv : BCSCoupledInv 1 1 decSym false (⟨[], [], []⟩ : BCSSRState Bool Bool (Fin 16) 1) :=
    bcsCoupledInv_empty 1 1 Bool Bool (Fin 16) decSym false
  have hwf : WellFormedFSQuery (Stmt := Bool) (Chal := Fin 16) 1 [] true [rt] [] :=
    ⟨le_rfl, le_rfl, rfl, ⟨rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩⟩
  simp [bcsSRMemHandler, withBadFlag, bcsSRStepWith, BCSSRState.empty, hinv, hwf,
    fsOutOfOrderTargets, PMF.map_comp, Function.comp_def]

example (rt : List Bool) :
    bcsSRCoupledHandler 1 1 decSym false 16 (.inr (true, [rt], [])) (BCSSRState.empty, false) =
      (PMF.uniformOfFintype (Fin 16)).map fun c =>
        (c, (⟨[], [((true, [rt], []), c)],
          [(true, [(bcsExtractTable decSym false [] 1 rt, c)])]⟩, false)) := by
  have hinv : BCSCoupledInv 1 1 decSym false (⟨[], [], []⟩ : BCSSRState Bool Bool (Fin 16) 1) :=
    bcsCoupledInv_empty 1 1 Bool Bool (Fin 16) decSym false
  have hwf : WellFormedFSQuery (Stmt := Bool) (Chal := Fin 16) 1 [] true [rt] [] :=
    ⟨le_rfl, le_rfl, rfl, ⟨rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩⟩
  simp [bcsSRCoupledHandler, withBadFlag, bcsSRStepWith, sriopHandler, BCSSRState.empty, hinv,
    hwf, fsOutOfOrderTargets, PMF.map_comp, Function.comp_def]

/-! ### Subtle Boundary Witness: Zero-Round `PublicCoinIOP` (`r = 0`) -/

/-- Zero-round IOP checking whether the statement `x` equals `true`. -/
def zeroRoundIOP : PublicCoinIOP 0 0 Bool Bool Bool (Fin 4) where
  proveRound j := Fin.elim0 j
  queries _ _ := []
  decide x _ _ := x

def zeroRoundExtract (_ : Bool) (_ : Fin 0 → OracleTable 0 Bool) : Bool := true

theorem zeroRound_unlocked (x : Bool) (tr : SRIOPTranscript 0 0 Bool (Fin 4)) :
    SRTranscriptUnlocked [] x tr := by
  left
  simp [SRIOPTranscript.toList]

theorem zeroRound_rbrKS :
    IOPDeterministicRoundByRoundKnowledgeSoundness zeroRoundIOP srRel zeroRoundExtract
      (fun _ _ => True) (fun _ _ _ _ => True) where
  init_doomed _ := trivial
  step_doomed _ _ _ _ hd _ := hd
  extract_of_doomed x _ _ _ hver := by
    simp only [iopVerify, iopAnswers, zeroRoundIOP] at hver
    exact ⟨hver, rfl⟩

example :
    bcsSoundnessGame zeroRoundIOP encSym {x | ∃ w, srRel x w}
      (pure (false, { roots := Fin.elim0, openings := [] })) 8 true ≤ 0 := by
  have hsr := stateRestorationSoundness_of_roundByRound zeroRound_rbrKS.toRoundByRoundSoundness
    (ε_rbr := 0) (fun _ _ _ _ _ => by simp)
  have hbound := bcsROMSoundness_of_stateRestoration_of_prover_verifier hsr
    decSym_encSym false 8 (P := pure (false, { roots := Fin.elim0, openings := [] }))
    (IsCostBounded.pure _ 0) (IsCostBounded.pure _ 0) fun x prf hmem => by
      simp only [supportWith_pure, Set.mem_singleton_iff] at hmem
      cases hmem
      exact isCostBounded_bcsMTCost_bcsVerifyROM_of_queries_le zeroRoundIOP encSym false _
        (q_iop := 0) (L_path := 0) (fun _ => by simp [zeroRoundIOP]) (fun _ ho => by simp at ho)
  simpa using hbound

example :
    bcsKnowledgeSoundnessGame zeroRoundIOP srRel zeroRoundExtract encSym decSym false
      (pure (false, { roots := Fin.elim0, openings := [] })) 8 true ≤ 0 := by
  have hks := stateRestorationKnowledgeSoundness_of_deterministicRoundByRound zeroRound_rbrKS
    (ε_rbr := 0) (fun _ _ _ _ => by simp)
  have hbound := bcsROMKnowledgeSoundness_of_stateRestoration_of_prover_verifier hks
    decSym_encSym false 8 (P := pure (false, { roots := Fin.elim0, openings := [] }))
    (IsCostBounded.pure _ 0) (IsCostBounded.pure _ 0) fun x prf hmem => by
      simp only [supportWith_pure, Set.mem_singleton_iff] at hmem
      cases hmem
      exact isCostBounded_bcsMTCost_bcsVerifyROM_of_queries_le zeroRoundIOP encSym false _
        (q_iop := 0) (L_path := 0) (fun _ => by simp [zeroRoundIOP]) (fun _ ho => by simp at ho)
  simpa using hbound

example :
    ProbOracleComp.runWith (sriopHandler 0 0 Bool Bool (Fin 4))
      (bcsToSRProver zeroRoundIOP encSym decSym false 8
        (pure (false, { roots := Fin.elim0, openings := [] }))) [] =
      PMF.pure ((false, ⟨Fin.elim0, Fin.elim0⟩), []) := by
  rw [← map_bcsJointExec_coupled]
  have htr :
      bcsExtractOracles decSym false [] 0 (Fin.elim0 : Fin 0 → List Bool) = Fin.elim0 :=
    funext fun j => Fin.elim0 j
  simp [bcsJointExec, BCSJointOutcome.extractedTranscript, bcsChallengesProg_zero,
    bcsVerifyOpeningsProg, zeroRoundIOP, BCSSRState.empty, htr,
    Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure]

example :
    (OracleComp.interpret (bcsSRMemHandler 0 0 decSym false 8)
      (bcsExecROM zeroRoundIOP encSym
        (pure (false, { roots := Fin.elim0, openings := [] })))).run (BCSSRState.empty, false) =
      PMF.pure (((false, { roots := Fin.elim0, openings := [] }), false),
        (BCSSRState.empty, false)) := by
  rw [← bcsJointExec_map_execROM]
  simp [bcsJointExec, bcsChallengesProg_zero, bcsVerifyOpeningsProg, zeroRoundIOP,
    Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure]

end CslibFrontierTests.Crypto.BCSStateRestoration

end BCSStateRestorationSection

/-! ## BCSROM -/

section BCSROMSection

namespace CslibFrontierTests.Crypto.BCSROM

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.BCS Cslib.Probability Cslib.OracleComp
open Turing.MultiTapeTM
open CslibFrontierTests.Crypto.MerkleTestHash
open scoped NNReal ENNReal

/-! ### Protocol Setup: Concrete 2-Round, Depth-1 Public-Coin IOP -/

/-- Encode a single-bit IOP symbol as a one-bit Merkle leaf. -/
def encSym (b : Bool) : List Bool := [b]

/-- Decode a Merkle leaf bitstring back to a single-bit IOP symbol. -/
def decSym (bs : List Bool) : Bool := bs.headD false

theorem decSym_encSym : Function.LeftInverse decSym encSym := by
  intro b
  rfl

/-- Witness relation on `Stmt = Bool × Bool` and `Wit = Bool × Bool`: `s = (claimFlag, target)` is
valid (`claimFlag = true`) and both witness coordinates equal `target`. Statements `(false, target)`
have no valid witness, providing concrete false statements outside `{s | ∃ w, romRel s w}`. -/
def romRel (s w : Bool × Bool) : Prop :=
  s.1 = true ∧ w.1 = s.2 ∧ w.2 = s.2

/-- Concrete 2-round (`r = 2`), depth-1 (`d = 1`) public-coin IOP for `romRel`:
* Round `0` commits to `(w.1, w.2)` at indices `0` and `1`.
* Round `1` receives challenge `c₀` and commits to `(xor w.1 c₀, xor w.2 c₀)`.
* Verifier queries index `c₀` in round `0` and index `c₁` in round `1`, checking `s.1 = true` and
  answers `[s.2, xor s.2 c₀]`. -/
def romIOP : PublicCoinIOP 2 1 (Bool × Bool) (Bool × Bool) Bool Bool where
  proveRound j _ w prevChals :=
    if h : j.val = 0 then
      fun idx => if idx.val = 0 then w.1 else w.2
    else
      have h0 : 0 < j.val := Nat.pos_of_ne_zero h
      fun idx => xor (if idx.val = 0 then w.1 else w.2) (prevChals ⟨0, h0⟩)
  queries _ chals :=
    [(⟨0, by decide⟩, if chals ⟨0, by decide⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩),
     (⟨1, by decide⟩, if chals ⟨1, by decide⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩)]
  decide s chals answers :=
    s.1 && (answers == [s.2, xor s.2 (chals ⟨0, by decide⟩)])

theorem romIOP_complete : IOPCompleteness romIOP romRel := by
  rintro ⟨flag, target⟩ ⟨w₀, w₁⟩ ⟨hflag, hw₀, hw₁⟩ chals
  dsimp only [romRel] at hflag hw₀ hw₁
  subst hflag hw₀ hw₁
  have h0 : ∀ p : 0 < 2, chals ⟨0, p⟩ = chals 0 := fun _ => rfl
  simp only [iopVerify, iopAnswers, iopProverOracles, prefixChallenges, romIOP, h0]
  generalize chals 0 = c₀
  generalize chals ⟨1, by decide⟩ = c₁
  cases c₀ <;> cases c₁ <;> cases w₁ <;> rfl

/-! ### Part 1: Transcript-Chained Fiat–Shamir Bridge, Pure Simulation & ROM Completeness -/

/-- A deterministic Merkle hash with sixteen-bit digests and no collisions among the words below. -/
abbrev idTreeHash : List Bool → List Bool := polyHash

/-- Deterministic transcript-chained Fiat–Shamir oracle inspecting statement, root count, and
previous challenge history. -/
def xorChainedFS : BCSFSQuery (Bool × Bool) Bool → Bool
  | ((flag, target), rts, prev) =>
    xor flag (xor target (xor (rts.length % 2 == 1) (prev.headD false)))

-- Concrete transcript-chained challenge derivation across two rounds.
example : chainedFSChallenges xorChainedFS (true, true) [[true], [false]] = [true, true] :=
  rfl

-- Concrete pure simulation of `bcsProveROM` openings, roots, and `bcsHonestROMProg` via `evalPure`.
example :
    (OracleComp.evalPure (bcsOracle idTreeHash xorChainedFS)
      (bcsProveROM romIOP encSym (true, true) (true, true))).openings =
    (bcsProve romIOP (fun _ => idTreeHash) [] encSym (chainedFS xorChainedFS)
      (true, true) (true, true)).openings :=
  congrArg BCSProof.openings
    (evalPure_bcsProveROM idTreeHash xorChainedFS romIOP encSym (true, true) (true, true))

example :
    OracleComp.evalPure (bcsOracle idTreeHash xorChainedFS)
      (bcsProveROM romIOP encSym (true, true) (true, true)) =
    bcsProve romIOP (fun _ => idTreeHash) [] encSym (chainedFS xorChainedFS)
      (true, true) (true, true) :=
  evalPure_bcsProveROM idTreeHash xorChainedFS romIOP encSym (true, true) (true, true)

example :
    OracleComp.evalPure (bcsOracle idTreeHash xorChainedFS)
      (bcsHonestROMProg romIOP encSym (true, true) (true, true)) = true :=
  bcsVerifyROM_bcsProveROM_eq_true romIOP_complete idTreeHash length_polyHash xorChainedFS encSym
    ⟨rfl, rfl, rfl⟩

-- Perfect completeness in the lazy two-channel random-oracle model for every digest length `σ`.
example (σ : ℕ) :
    bcsHonestROMGame romIOP encSym (true, true) (true, true) σ = PMF.pure true :=
  bcsHonestROMGame_eq_pure_true romIOP_complete encSym ⟨rfl, rfl, rfl⟩ σ

/-! ### Part 2: Straight-Line Multi-Round Extraction, Invariance & Dual Collision Extraction -/

/-- Straight-line IOP witness extractor reading both leaves of the round-`0` oracle table. -/
def romExtract (_ : Bool × Bool) (oracles : Fin 2 → OracleTable 1 Bool) : Bool × Bool :=
  (oracles ⟨0, by decide⟩ ⟨0, by decide⟩, oracles ⟨0, by decide⟩ ⟨1, by decide⟩)

/-- Honest BCS proof for valid statement `(true, true)` and witness `(true, true)`. -/
abbrev honestProof : BCSProof 2 Bool :=
  bcsProve romIOP (fun _ => idTreeHash) [] encSym (chainedFS xorChainedFS)
    (true, true) (true, true)

/-- Record `(q, hTree q)` for all leaf-to-root hash steps of a depth-1 2-leaf table `[b₀, b₁]`. -/
def fullTableTrace (hTree : List Bool → List Bool) (b₀ b₁ : Bool) :
    List (List Bool × List Bool) :=
  let leaves := [[b₀], [b₁]]
  ((merkleInputs (fun _ => hTree) [] [b₀] 0 (merklePath (fun _ => hTree) [] leaves 0) ++
    merkleInputs (fun _ => hTree) [] [b₁] 1 (merklePath (fun _ => hTree) [] leaves 1)).map
      fun q => (q, hTree q)).eraseDups

/-- Full prover Merkle trace recording both round-`0` and round-`1` trees of `honestProof`. -/
abbrev trProver : List (List Bool × List Bool) :=
  (fullTableTrace idTreeHash true true ++ fullTableTrace idTreeHash false false).eraseDups

example : TraceConsistentWith idTreeHash trProver := by decide +kernel

example : TraceCollisionFree trProver := by decide +kernel

example : BCSOpeningsQueriedInTrace (fun _ => idTreeHash) [] romIOP encSym trProver (true, true)
    (bcsChallenge (chainedFS xorChainedFS) (true, true) honestProof.roots) honestProof := by
  decide +kernel

-- Boundary case: on the empty trace `[]`, straight-line extraction falls back to
-- `defaultSym = false`.
example :
    bcsExtractWitness romExtract decSym false [] (true, true) honestProof.roots = (false, false) :=
  rfl

-- Straight-line witness extraction recovers `(true, true)` from `trProver` even though
-- `defaultSym = false`.
example :
    bcsExtractWitness romExtract decSym false trProver (true, true) honestProof.roots =
      (true, true) := by
  decide +kernel

-- Fixed-trace consistency: `iopVerify` accepts `bcsExtractOracles` on `trProver`.
example :
    iopVerify romIOP (true, true)
      (bcsChallenge (chainedFS xorChainedFS) (true, true) honestProof.roots)
      (bcsExtractOracles decSym false trProver 1 honestProof.roots) = true :=
  iopVerify_bcsExtractOracles_of_bcsVerify (H := fun _ => idTreeHash) (k := []) decSym_encSym false
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- Trace-extension invariance: prepending a Merkle query whose digest avoids existing roots and
-- child digests leaves `bcsExtractOracles` unchanged across both rounds.
example :
    bcsExtractOracles decSym false (([true, true, false], [true, true, true, true]) :: trProver)
      1 honestProof.roots =
    bcsExtractOracles decSym false trProver 1 honestProof.roots :=
  bcsExtractOracles_cons_of_ne decSym false trProver [true, true, false]
    (by intro j; fin_cases j <;> decide +kernel) (by decide +kernel)

/-- Leaf-colliding hash hashing `[true]` as `[false]` and acting as `idTreeHash` elsewhere. -/
def collideLeafHash (msg : List Bool) : List Bool :=
  polyHash (if msg == [true] then [false] else msg)

/-- Forged BCS proof for `(true, true)` committed to the rejected `(false, false)` round-`0` table
under `collideLeafHash`, but opening round `0` as `true`. -/
def forgedROMProof : BCSProof 2 Bool :=
  let roots := bcsHonestRoots romIOP (fun _ => collideLeafHash) [] encSym
    (chainedFS xorChainedFS) (true, true) (false, false)
  let c₀ := bcsChallenge (chainedFS xorChainedFS) (true, true) roots ⟨0, by decide⟩
  let c₁ := bcsChallenge (chainedFS xorChainedFS) (true, true) roots ⟨1, by decide⟩
  let r1Bit := xor false c₀
  { roots := roots
    openings :=
      [⟨true, merklePath (fun _ => collideLeafHash) [] [[false], [false]] (if c₀ then 1 else 0)⟩,
       ⟨xor true c₀, merklePath (fun _ => collideLeafHash) [] [[r1Bit], [r1Bit]]
         (if c₁ then 1 else 0)⟩] }

/-- Trace recording the committed `(false, false)` leaves before the colliding `[true]` openings. -/
abbrev trCollide : List (List Bool × List Bool) :=
  (fullTableTrace collideLeafHash false false ++
    fullTableTrace collideLeafHash true true).eraseDups

example : bcsVerify romIOP (fun _ => collideLeafHash) [] encSym (chainedFS xorChainedFS)
    (true, true) forgedROMProof = true := by
  decide +kernel

example :
    iopVerify romIOP (true, true)
      (bcsChallenge (chainedFS xorChainedFS) (true, true) forgedROMProof.roots)
      (bcsExtractOracles decSym false trCollide 1 forgedROMProof.roots) = false := by
  decide +kernel

-- Dual collision extraction witnesses a concrete hash collision in `trCollide`.
example : ∃ q₁ ∈ trCollide.map Prod.fst, ∃ q₂ ∈ trCollide.map Prod.fst,
    q₁ ≠ q₂ ∧ collideLeafHash q₁ = collideLeafHash q₂ :=
  exists_collision_of_bcsVerify_of_iopVerify_eq_false (H := fun _ => collideLeafHash) (k := [])
    (iop := romIOP) (hFS := chainedFS xorChainedFS) (tr_MT := trCollide) (x := (true, true))
    (prf := forgedROMProof) decSym_encSym false (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-! ### Part 3: Adaptive Cheating Prover & Two-Channel ROM Soundness / Knowledge Soundness -/

/-- Round-by-round doomed predicate for `romIOP` knowledge soundness: either no rounds have elapsed,
the round-`0` table already encodes a valid witness for `s`, `s` is invalid (`s.1 = false`), or the
round-`0` challenge `c₀` caught a disagreeing entry in `π₀`. -/
def romDoomed (s : Bool × Bool) (tr : List (OracleTable 1 Bool × Bool)) : Prop :=
  match tr with
  | [] => True
  | (π₀, c₀) :: _ =>
    romRel s (π₀ ⟨0, by decide⟩, π₀ ⟨1, by decide⟩) ∨
      s.1 = false ∨
      π₀ (if c₀ then ⟨1, by decide⟩ else ⟨0, by decide⟩) ≠ s.2

/-- Non-escaping step relation for `romIOP` knowledge soundness. -/
def romGoodStep (s : Bool × Bool) (tr : List (OracleTable 1 Bool × Bool))
    (π : OracleTable 1 Bool) (c : Bool) : Prop :=
  tr = [] →
    romRel s (π ⟨0, by decide⟩, π ⟨1, by decide⟩) ∨
      s.1 = false ∨
      π (if c then ⟨1, by decide⟩ else ⟨0, by decide⟩) ≠ s.2

theorem romIOP_rbrKS :
    IOPDeterministicRoundByRoundKnowledgeSoundness romIOP romRel romExtract romDoomed
      romGoodStep where
  init_doomed _ := trivial
  step_doomed _ pref _ _ hd hgood := by
    cases pref with
    | nil => exact hgood rfl
    | cons _ _ => exact hd
  extract_of_doomed s oracles chals hd hver := by
    change romRel s (romExtract s oracles) ∨ s.1 = false ∨
      oracles ⟨0, by decide⟩ (if chals ⟨0, by decide⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩) ≠
        s.2 at hd
    simp only [iopVerify, iopAnswers, romIOP, List.map_cons, List.map_nil, Bool.and_eq_true,
      beq_iff_eq, List.cons.injEq] at hver
    rcases hd with hrel | hs_false | hne
    · exact hrel
    · rw [hs_false] at hver
      cases hver.1
    · exact False.elim (hne hver.2.1)

/-- At most one challenge `c ∈ {false, true}` escapes `romGoodStep`, giving escape bound `1 / 2`. -/
theorem romIOP_escape (s : Bool × Bool) (pref : List (OracleTable 1 Bool × Bool))
    (π : OracleTable 1 Bool) (_ : romDoomed s pref) :
    (PMF.uniformOfFintype Bool).toOuterMeasure {c | ¬ romGoodStep s pref π c} ≤ 1 / 2 := by
  cases pref with
  | cons hd tl =>
    have hempty : {c : Bool | ¬ romGoodStep s (hd :: tl) π c} = ∅ := by
      ext c
      simp [romGoodStep]
    simp [hempty]
  | nil =>
    let badChal : Bool := if π ⟨0, by decide⟩ == s.2 then false else true
    calc (PMF.uniformOfFintype Bool).toOuterMeasure {c | ¬ romGoodStep s [] π c}
        ≤ (PMF.uniformOfFintype Bool).toOuterMeasure {c | c ∈ [badChal]} := by
          refine (PMF.uniformOfFintype Bool).toOuterMeasure.mono fun c hc => ?_
          change ¬ romGoodStep s [] π c at hc
          cases c <;> simp only [romGoodStep, romRel, List.mem_singleton, badChal,
            Bool.false_eq_true, ↓reduceIte] at hc ⊢ <;>
          · rcases s with ⟨flag, target⟩
            generalize π ⟨0, by decide⟩ = a₀ at hc ⊢
            generalize π ⟨1, by decide⟩ = a₁ at hc
            cases flag <;> cases target <;> cases a₀ <;> cases a₁ <;> simp_all
      _ ≤ (([badChal].length : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Bool) :=
          PMF.toOuterMeasure_uniformOfFintype_mem_list_le [badChal]
      _ = 1 / 2 := by norm_num

-- Concrete check of `IOPDeterministicRoundByRoundKnowledgeSoundness.rel_iopExtract_of_goodSteps`.
example :
    let oracles := bcsExtractOracles decSym false trProver 1 honestProof.roots
    romRel (true, true) (romExtract (true, true) oracles) := by
  intro oracles
  refine romIOP_rbrKS.rel_iopExtract_of_goodSteps (true, true) oracles
    (bcsChallenge (chainedFS xorChainedFS) (true, true) honestProof.roots) ?_ (by decide +kernel)
  intro j
  fin_cases j
  · intro _
    exact Or.inl ⟨rfl, by decide +kernel, by decide +kernel⟩
  · intro hnil
    nomatch hnil

/-- Adaptive cheating prover over `BCSROMSpec (Bool × Bool) Bool` that:
1. Queries Merkle leaf `[false]` to obtain `d₀`,
2. Queries Fiat–Shamir on an oversized 5-root list `[d₀, d₀, d₀, d₀, d₀]` (`5 > r = 2`),
3. Queries Fiat–Shamir out-of-order at round `1` (`[d₀, d₀]`, `[false]`) before round `0`,
4. Queries Fiat–Shamir at round `0` (`[d₀]`, `[]`), and
5. Adaptively queries a second Merkle leaf `[xor c₀ c₁]` and emits a candidate proof for the false
   statement `(false, true)`. -/
def adaptiveBCSCheater :
    OracleComp (BCSROMSpec (Bool × Bool) Bool) ((Bool × Bool) × BCSProof 2 Bool) := do
  let d₀ ← query (spec := BCSROMSpec (Bool × Bool) Bool) (.inl [false])
  let _ ← query (spec := BCSROMSpec (Bool × Bool) Bool)
    (.inr ((false, true), [d₀, d₀, d₀, d₀, d₀], [true, false, true, false]))
  let c₁ ← query (spec := BCSROMSpec (Bool × Bool) Bool)
    (.inr ((false, true), [d₀, d₀], [false]))
  let c₀ ← query (spec := BCSROMSpec (Bool × Bool) Bool)
    (.inr ((false, true), [d₀], []))
  let sib ← query (spec := BCSROMSpec (Bool × Bool) Bool) (.inl [xor c₀ c₁])
  return ((false, true),
    { roots := fun _ => d₀
      openings := [⟨true, [sib]⟩, ⟨xor true c₀, [sib]⟩] })

theorem isCostBounded_FS_adaptiveBCSCheater :
    IsCostBounded bcsFSCost adaptiveBCSCheater 3 :=
  IsCostBounded.liftBind (cost := bcsFSCost) (Sum.inl [false]) _ 3 fun d₀ =>
    IsCostBounded.liftBind (cost := bcsFSCost)
      (Sum.inr ((false, true), [d₀, d₀, d₀, d₀, d₀], [true, false, true, false])) _ 2 fun _ =>
      IsCostBounded.liftBind (cost := bcsFSCost)
        (Sum.inr ((false, true), [d₀, d₀], [false])) _ 1 fun c₁ =>
        IsCostBounded.liftBind (cost := bcsFSCost)
          (Sum.inr ((false, true), [d₀], [])) _ 0 fun c₀ =>
          IsCostBounded.liftBind (cost := bcsFSCost) (Sum.inl [xor c₀ c₁]) _ 0 fun _ =>
            IsCostBounded.pure (cost := bcsFSCost) _ 0

theorem isCostBounded_MT_adaptiveBCSCheater :
    IsCostBounded bcsMTCost adaptiveBCSCheater 2 :=
  IsCostBounded.liftBind (cost := bcsMTCost) (Sum.inl [false]) _ 1 fun d₀ =>
    IsCostBounded.liftBind (cost := bcsMTCost)
      (Sum.inr ((false, true), [d₀, d₀, d₀, d₀, d₀], [true, false, true, false])) _ 1 fun _ =>
      IsCostBounded.liftBind (cost := bcsMTCost)
        (Sum.inr ((false, true), [d₀, d₀], [false])) _ 1 fun c₁ =>
        IsCostBounded.liftBind (cost := bcsMTCost)
          (Sum.inr ((false, true), [d₀], [])) _ 1 fun c₀ =>
          IsCostBounded.liftBind (cost := bcsMTCost) (Sum.inl [xor c₀ c₁]) _ 0 fun _ =>
            IsCostBounded.pure (cost := bcsMTCost) _ 0

/-- Verifier Merkle budget discharged only on `(s, prf) ∈ adaptiveBCSCheater.support`: each emitted
proof has two openings of path length `1`, so `bcsVerifyROM` makes at most `2 * (1 + 1) = 4` Merkle
queries. -/
theorem isCostBounded_MT_verifier_of_mem_support_adaptiveBCSCheater
    (s : Bool × Bool) (prf : BCSProof 2 Bool) (hmem : (s, prf) ∈ adaptiveBCSCheater.support) :
    IsCostBounded bcsMTCost (bcsVerifyROM romIOP encSym s prf) 4 := by
  simp only [adaptiveBCSCheater, mem_supportWith_bind_iff, supportWith_query, Set.mem_univ,
    true_and, supportWith_pure, Set.mem_singleton_iff] at hmem
  obtain ⟨d₀, _, c₁, c₀, sib, h⟩ := hmem
  cases h
  exact isCostBounded_bcsMTCost_bcsVerifyROM_of_queries_le romIOP encSym (false, true) _
    (q_iop := 2) (L_path := 1) (fun _ => le_rfl) (by simp)

-- Adaptive two-channel BCS ROM soundness (combined Merkle budget `Q_MT = 6` and separate
-- prover/verifier budgets `t_MT = 2`, `q_V = 4`, `t_FS = 3`, `r = 2`, `|Chal| = 2`, `ε_rbr = 1/2`,
-- independent of the 5-root garbage FS query).
example (σ : ℕ) :
    bcsSoundnessGame romIOP encSym {s | ∃ w, romRel s w} adaptiveBCSCheater σ true ≤
      ((3 + 2 : ℕ) : ℝ≥0∞) *
          (1 / 2 + ((3 + 2 : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Bool)) +
        (6 : ℝ≥0∞) *
          (((3 * 6 + 2 * (3 + 2) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  bcsROMSoundness_bound romIOP_rbrKS.toRoundByRoundSoundness
    (fun s _ pref π hd => romIOP_escape s pref π hd.2) decSym_encSym false σ
    isCostBounded_FS_adaptiveBCSCheater
    (isCostBounded_bcsMTCost_bcsSoundnessProg romIOP encSym _ isCostBounded_MT_adaptiveBCSCheater
      isCostBounded_MT_verifier_of_mem_support_adaptiveBCSCheater)

example (σ : ℕ) :
    bcsSoundnessGame romIOP encSym {s | ∃ w, romRel s w} adaptiveBCSCheater σ true ≤
      ((3 + 2 : ℕ) : ℝ≥0∞) *
          (1 / 2 + ((3 + 2 : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Bool)) +
        ((2 + 4 : ℕ) : ℝ≥0∞) *
          (((3 * (2 + 4) + 2 * (3 + 2) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  bcsROMSoundness_bound_of_prover_verifier romIOP_rbrKS.toRoundByRoundSoundness
    (fun s _ pref π hd => romIOP_escape s pref π hd.2) decSym_encSym false σ
    isCostBounded_MT_adaptiveBCSCheater isCostBounded_FS_adaptiveBCSCheater
    isCostBounded_MT_verifier_of_mem_support_adaptiveBCSCheater

-- Adaptive straight-line BCS ROM knowledge soundness (combined budget
-- `bcsROMKnowledgeSoundness_bound` and separate-budget corollary).
example (σ : ℕ) :
    bcsKnowledgeSoundnessGame romIOP romRel romExtract encSym decSym false
        adaptiveBCSCheater σ true ≤
      ((3 + 2 : ℕ) : ℝ≥0∞) *
          (1 / 2 + ((3 + 2 : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Bool)) +
        (6 : ℝ≥0∞) *
          (((3 * 6 + 2 * (3 + 2) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  bcsROMKnowledgeSoundness_bound romIOP_rbrKS romIOP_escape decSym_encSym false σ
    isCostBounded_FS_adaptiveBCSCheater
    (isCostBounded_bcsMTCost_bcsExecROM romIOP encSym isCostBounded_MT_adaptiveBCSCheater
      isCostBounded_MT_verifier_of_mem_support_adaptiveBCSCheater)

example (σ : ℕ) :
    bcsKnowledgeSoundnessGame romIOP romRel romExtract encSym decSym false
        adaptiveBCSCheater σ true ≤
      ((3 + 2 : ℕ) : ℝ≥0∞) *
          (1 / 2 + ((3 + 2 : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Bool)) +
        ((2 + 4 : ℕ) : ℝ≥0∞) *
          (((3 * (2 + 4) + 2 * (3 + 2) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  bcsROMKnowledgeSoundness_bound_of_prover_verifier romIOP_rbrKS romIOP_escape decSym_encSym
    false σ isCostBounded_MT_adaptiveBCSCheater isCostBounded_FS_adaptiveBCSCheater
    isCostBounded_MT_verifier_of_mem_support_adaptiveBCSCheater

/-! ### Part 4: Concrete `< 1 / 3` Numerical Security Bound (`Chal = Fin 64`, `σ = 16`) -/

/-- Witness relation on `Stmt = Bool`, `Wit = Bool` for the larger-challenge (`Fin 64`) test IOP. -/
def largeRel (x w : Bool) : Prop :=
  x = true ∧ w = true

/-- Straight-line IOP extractor reading leaf `0` of the round-`0` table. -/
def largeExtract (_ : Bool) (oracles : Fin 2 → OracleTable 1 Bool) : Bool :=
  oracles ⟨0, by decide⟩ ⟨0, by decide⟩

/-- Concrete 2-round, depth-1 IOP over `Chal = Fin 64` with genuine soundness/knowledge escape on
`c₀ = 0` (`ε_rbr = 1 / 64`). -/
def largeChalIOP : PublicCoinIOP 2 1 Bool Bool Bool (Fin 64) where
  proveRound _ _ w _ := fun _ => w
  queries _ _ := [(⟨0, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩)]
  decide x chals ans :=
    match ans with
    | [a₀, a₁] => (x && a₀ && a₁) || decide (chals ⟨0, by decide⟩ = 0)
    | _ => false

theorem largeChalIOP_complete : IOPCompleteness largeChalIOP largeRel := by
  intro x w ⟨hx, hw⟩ chals
  subst hx hw
  simp [iopVerify, iopAnswers, iopProverOracles, largeChalIOP]

def largeDoomed (_ : Bool) (tr : List (OracleTable 1 Bool × Fin 64)) : Prop :=
  match tr with
  | [] => True
  | (_, c₀) :: _ => c₀ ≠ 0

def largeGoodStep (_ : Bool) (tr : List (OracleTable 1 Bool × Fin 64))
    (_ : OracleTable 1 Bool) (c : Fin 64) : Prop :=
  tr = [] → c ≠ 0

theorem largeChalIOP_rbrKS :
    IOPDeterministicRoundByRoundKnowledgeSoundness largeChalIOP largeRel largeExtract
      largeDoomed largeGoodStep where
  init_doomed _ := trivial
  step_doomed _ pref _ _ hd hgood := by
    cases pref with
    | nil => exact hgood rfl
    | cons _ _ => exact hd
  extract_of_doomed x oracles chals hd hver := by
    change chals ⟨0, by decide⟩ ≠ 0 at hd
    simp only [iopVerify, iopAnswers, largeChalIOP, List.map_cons, List.map_nil, hd, decide_false,
      Bool.or_false, Bool.and_eq_true] at hver
    exact hver.1

theorem largeChalIOP_escape (x : Bool) (pref : List (OracleTable 1 Bool × Fin 64))
    (π : OracleTable 1 Bool) (_ : largeDoomed x pref) :
    (PMF.uniformOfFintype (Fin 64)).toOuterMeasure {c | ¬ largeGoodStep x pref π c} ≤ 1 / 64 := by
  cases pref with
  | cons hd tl =>
    have hempty : {c : Fin 64 | ¬ largeGoodStep x (hd :: tl) π c} = ∅ := by
      ext c
      simp [largeGoodStep]
    simp [hempty]
  | nil =>
    calc (PMF.uniformOfFintype (Fin 64)).toOuterMeasure {c | ¬ largeGoodStep x [] π c}
        ≤ (PMF.uniformOfFintype (Fin 64)).toOuterMeasure {c | c ∈ ([0] : List (Fin 64))} := by
          refine (PMF.uniformOfFintype (Fin 64)).toOuterMeasure.mono fun c hc => ?_
          simpa [largeGoodStep] using hc
      _ ≤ ((([0] : List (Fin 64)).length : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / Fintype.card (Fin 64)) :=
          PMF.toOuterMeasure_uniformOfFintype_mem_list_le [0]
      _ = 1 / 64 := by simp [Fintype.card_fin]

/-- Concrete soundness-escape witness at the false statement `x = false`
(`¬ ∃ w, largeRel false w`): every interactive prover `P` succeeds in `iopInteractiveGame` with
exact probability `1 / 64`, matching `largeChalIOP_escape`. -/
theorem largeChalIOP_interactive_false_eq (P : InteractiveIOPProver 1 Bool (Fin 64)) :
    iopInteractiveGame largeChalIOP false P true = 1 / 64 := by
  have hgame :
      iopInteractiveGame largeChalIOP false P =
        (PMF.uniformOfFintype (Fin 64)).bind fun c : Fin 64 => PMF.pure (decide (c = 0)) := by
    simp [iopInteractiveGame, iopRunRounds, PMF.map, Function.comp_def, iopVerify, iopAnswers,
      largeChalIOP]
  rw [hgame, PMF.bind_apply, tsum_eq_single (0 : Fin 64)]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_fin]
  · intro c hc
    simp [hc]

-- Concrete cheating witness at the false statement `x = false`: `false` has no `largeRel`-witness,
-- yet the causal prover `largeChalIOP.proveRound · false false` accepts with probability `1 / 64`.
example :
    ¬ (∃ w, largeRel false w) ∧
      iopInteractiveGame largeChalIOP false
        (InteractiveIOPProver.ofCausal fun j prev => largeChalIOP.proveRound j false false prev)
        true = 1 / 64 :=
  ⟨fun ⟨_, h, _⟩ => Bool.false_ne_true h, largeChalIOP_interactive_false_eq _⟩

/-- Adaptive out-of-order cheating prover over `Chal = Fin 64` (`t_FS = 2`, `t_MT = 2`). -/
def largeChalCheater :
    OracleComp (BCSROMSpec Bool (Fin 64)) (Bool × BCSProof 2 Bool) := do
  let d₀ ← query (spec := BCSROMSpec Bool (Fin 64)) (.inl [false])
  let c₁ ← query (spec := BCSROMSpec Bool (Fin 64)) (.inr (false, [d₀, d₀], [0]))
  let c₀ ← query (spec := BCSROMSpec Bool (Fin 64)) (.inr (false, [d₀], []))
  let sib ← query (spec := BCSROMSpec Bool (Fin 64)) (.inl [decide (c₀ = c₁)])
  return (false,
    { roots := fun _ => d₀
      openings := [⟨true, [sib]⟩, ⟨true, [sib]⟩] })

theorem isCostBounded_FS_largeChalCheater :
    IsCostBounded bcsFSCost largeChalCheater 2 :=
  IsCostBounded.liftBind (cost := bcsFSCost) (Sum.inl [false]) _ 2 fun d₀ =>
    IsCostBounded.liftBind (cost := bcsFSCost) (Sum.inr (false, [d₀, d₀], [0])) _ 1 fun c₁ =>
      IsCostBounded.liftBind (cost := bcsFSCost) (Sum.inr (false, [d₀], [])) _ 0 fun c₀ =>
        IsCostBounded.liftBind (cost := bcsFSCost) (Sum.inl [decide (c₀ = c₁)]) _ 0 fun _ =>
          IsCostBounded.pure (cost := bcsFSCost) _ 0

theorem isCostBounded_MT_largeChalCheater :
    IsCostBounded bcsMTCost largeChalCheater 2 :=
  IsCostBounded.liftBind (cost := bcsMTCost) (Sum.inl [false]) _ 1 fun d₀ =>
    IsCostBounded.liftBind (cost := bcsMTCost) (Sum.inr (false, [d₀, d₀], [0])) _ 1 fun c₁ =>
      IsCostBounded.liftBind (cost := bcsMTCost) (Sum.inr (false, [d₀], [])) _ 1 fun c₀ =>
        IsCostBounded.liftBind (cost := bcsMTCost) (Sum.inl [decide (c₀ = c₁)]) _ 0 fun _ =>
          IsCostBounded.pure (cost := bcsMTCost) _ 0

theorem isCostBounded_MT_verifier_largeChalCheater
    (x : Bool) (prf : BCSProof 2 Bool) (hmem : (x, prf) ∈ largeChalCheater.support) :
    IsCostBounded bcsMTCost (bcsVerifyROM largeChalIOP encSym x prf) 4 := by
  simp only [largeChalCheater, mem_supportWith_bind_iff, supportWith_query, Set.mem_univ,
    true_and, supportWith_pure, Set.mem_singleton_iff] at hmem
  obtain ⟨d₀, c₁, c₀, sib, h⟩ := hmem
  cases h
  exact isCostBounded_bcsMTCost_bcsVerifyROM_of_queries_le largeChalIOP encSym false _
    (q_iop := 2) (L_path := 1) (fun _ => le_rfl) (by simp)

private theorem largeChal_bound_lt_one_third :
    ((2 + 2 : ℕ) : ℝ≥0∞) *
        (1 / 64 + ((2 + 2 : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card (Fin 64))) +
      ((2 + 4 : ℕ) : ℝ≥0∞) *
        (((3 * (2 + 4) + 2 * (2 + 2) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ 16)) < 1 / 3 := by
  have hnn : (4 * (64⁻¹ + 4 * 64⁻¹) + 6 * (26 * 65536⁻¹) : ℝ≥0) < 3⁻¹ := by norm_num
  have hcast :
      ((4 * (64⁻¹ + 4 * 64⁻¹) + 6 * (26 * 65536⁻¹) : ℝ≥0) : ℝ≥0∞) < ((3⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.coe_lt_coe.mpr hnn
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat,
    ENNReal.coe_inv (by norm_num : (64 : ℝ≥0) ≠ 0),
    ENNReal.coe_inv (by norm_num : (65536 : ℝ≥0) ≠ 0),
    ENNReal.coe_inv (by norm_num : (3 : ℝ≥0) ≠ 0)] at hcast
  simpa only [Fintype.card_fin, one_div,
    (by norm_num : ((2 + 2 : ℕ) : ℝ≥0∞) = 4),
    (by norm_num : ((2 + 4 : ℕ) : ℝ≥0∞) = 6),
    (by norm_num : ((3 * (2 + 4) + 2 * (2 + 2) : ℕ) : ℝ≥0∞) = 26),
    (by norm_num : ((64 : ℕ) : ℝ≥0∞) = 64),
    (by norm_num : (2 : ℝ≥0∞) ^ 16 = 65536)] using hcast

-- At `σ = 16` (`2 ^ 16 = 65536`) and `|Chal| = 64`, both the adaptive ROM soundness error and
-- straight-line knowledge-soundness error are strictly `< 1 / 3 < 1` (`5159 / 16384`).
example :
    bcsSoundnessGame largeChalIOP encSym {x | ∃ w, largeRel x w} largeChalCheater 16 true <
      1 / 3 :=
  lt_of_le_of_lt
    (bcsROMSoundness_bound_of_prover_verifier largeChalIOP_rbrKS.toRoundByRoundSoundness
      (fun x _ pref π hd => largeChalIOP_escape x pref π hd.2) decSym_encSym false 16
      isCostBounded_MT_largeChalCheater isCostBounded_FS_largeChalCheater
      isCostBounded_MT_verifier_largeChalCheater)
    largeChal_bound_lt_one_third

example :
    bcsKnowledgeSoundnessGame largeChalIOP largeRel largeExtract encSym decSym false
      largeChalCheater 16 true < 1 / 3 :=
  lt_of_le_of_lt
    (bcsROMKnowledgeSoundness_bound_of_prover_verifier largeChalIOP_rbrKS largeChalIOP_escape
      decSym_encSym false 16 isCostBounded_MT_largeChalCheater isCostBounded_FS_largeChalCheater
      isCostBounded_MT_verifier_largeChalCheater)
    largeChal_bound_lt_one_third

/-! ### Part 5: Poly-time trace extraction and standard-model `CollisionResistant` reduction -/

/-- A polynomial-time length-regular keyed hash returning its key. -/
def keyProjHash (k _ : List Bool) : List Bool := k

/-- Constant Fiat–Shamir oracle used to exercise uniform polynomial-time reductions. -/
def constTraceFS (_ : Bool) (_ : List (List Bool)) : Bool := false

/-- Single-round, depth-one IOP querying entry `0` of round `0` and checking equality with `x`. -/
def traceKSIOP : PublicCoinIOP 1 1 Bool Bool Bool Bool where
  proveRound _ _ w _ := fun _ => w
  queries _ _ := [(⟨0, by decide⟩, ⟨0, by decide⟩)]
  decide x _ answers := answers == [x]

/-- Straight-line knowledge extractor for `traceKSIOP` reading entry `0` of round `0`. -/
def traceKSExtract (_ : Bool) (oracles : Fin 1 → OracleTable 1 Bool) : Bool :=
  oracles ⟨0, by decide⟩ ⟨0, by decide⟩

theorem computableInPolyTime_decSym : ComputableInPolyTime decSym encBits encBool :=
  ComputableInPolyTime.headD false

theorem computableInPolyTime_traceKSExtract :
    ComputableInPolyTime (fun p : Bool × (Fin 1 → OracleTable 1 Bool) => traceKSExtract p.1 p.2)
      (encProd encBool (encFinFn 1 (encOracleTable 1 encBool))) encBool :=
  ComputableInPolyTime.of_finite _

theorem computableInPolyTime_keyProjHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => keyProjHash p.1 p.2)
      (encProd encBits encBits) encBits :=
  ComputableInPolyTime.fst encBits encBits

theorem computableInPolyTime_traceKSIOP_queries :
    ComputableInPolyTime (fun p : Bool × (Fin 1 → Bool) => traceKSIOP.queries p.1 p.2)
      (encProd encBool (encFinFn 1 encBool))
      (encList (encProd (encFinEnum (Fin 1)) (encFinEnum (Fin 2)))) :=
  ComputableInPolyTime.const _

theorem computableInPolyTime_constTraceFS :
    ComputableInPolyTime (fun p : Bool × List (List Bool) => constTraceFS p.1 p.2)
      (encProd encBool (encList encBits)) encBool :=
  ComputableInPolyTime.const false

/-- Input-dependent conflicting trace-recording output for `traceKSIOP` under `keyProjHash`:
records the internal-node query `(encProd encBits encBits (k, k), k)` before the leaf query
`([false], k)`, claims statement `false`, and opens position `0` to `false` with sibling path `[k]`.
For any nonempty key `k`, `encProd encBits encBits (k, k)` starts with `true`, so
`bcsExtractOracles` extracts `true` at `(0, 0)` while `bcsVerify` accepts the opening `false`. -/
def cheatingTraceOutput (k : List Bool) : BCSTraceOutput 1 Bool Bool where
  trace := [(encProd encBits encBits (k, k), k), ([false], k)]
  stmt := false
  proof := { roots := fun _ => k, openings := [⟨false, [k]⟩] }

/-- Input-dependent strict-PPT trace-recording BCS adversary returning `cheatingTraceOutput k`. -/
def cheatingTraceAdversary : BCSTraceAdversary 1 Bool Bool :=
  fun _ k => pure (cheatingTraceOutput k)

theorem computableInPolyTime_cheatingTraceOutput :
    ComputableInPolyTime cheatingTraceOutput encBits
      (encBCSTraceOutput 1 Bool Bool encBool encBool) := by
  have hdup :
      ComputableInPolyTime (fun k : List Bool => (k, k)) encBits (encProd encBits encBits) :=
    ComputableInPolyTime.id'.pair ComputableInPolyTime.id'
  have hpair :
      ComputableInPolyTime (fun k : List Bool => encProd encBits encBits (k, k)) encBits encBits :=
    hdup.of_enc_eq (fun _ => rfl)
  exact encBCSTraceOutput_mk_polyTime 1 Bool Bool encBool encBool
    ((hpair.pair ComputableInPolyTime.id').cons'
      (((ComputableInPolyTime.const (encOut := encBits) [false]).pair
        ComputableInPolyTime.id').cons'
        (ComputableInPolyTime.const [])))
    (ComputableInPolyTime.const false)
    (encBCSProof_mk_polyTime 1 Bool encBool
      (ComputableInPolyTime.finFn fun _ => ComputableInPolyTime.id')
      ((encMerkleOpeningOf_mk_polyTime Bool encBool
        (ComputableInPolyTime.const false)
        ((ComputableInPolyTime.id').cons' (ComputableInPolyTime.const []))).cons'
        (ComputableInPolyTime.const [])))

theorem isPPTOn_cheatingTraceAdversary :
    IsPPTOn (encProd encUnary encBits) (encBCSTraceOutput 1 Bool Bool encBool encBool)
      (fun ⟨n, k⟩ => cheatingTraceAdversary n k) :=
  (computableInPolyTime_cheatingTraceOutput.comp
    (ComputableInPolyTime.snd encUnary encBits)).isPPTOn

-- Edge case: on `trProver` under `idTreeHash`, `honestProof` agrees with `bcsExtractOracles`, so
-- `bcsExtractTraceCollision` returns the default empty pair `([], [])`.
example :
    bcsExtractTraceCollision romIOP (fun _ => idTreeHash) [] encSym
      (chainedFS xorChainedFS) trProver (true, true) honestProof = ([], []) := by
  decide +kernel

-- On `cheatingTraceOutput [false, true]`, `bcsBreaksTraceBinding` holds under `keyProjHash`,
-- `bcsExtractWitness` fails to satisfy `Eq`, and `bcsExtractTraceCollision` extracts a valid
-- collision from the nonempty `keyProjHash [false, true]`-consistent trace.
example :
    let out := cheatingTraceOutput [false, true]
    bcsBreaksTraceBinding traceKSIOP keyProjHash [false, true] (fun b => encBool b) decSym false
        constTraceFS out = true ∧
      decide (¬ Eq out.stmt
        (bcsExtractWitness traceKSExtract decSym false out.trace out.stmt out.proof.roots)) =
        true ∧
      let col := bcsExtractTraceCollision traceKSIOP keyProjHash [false, true] (fun b => encBool b)
        constTraceFS out.trace out.stmt out.proof
      isCollision keyProjHash (fun _ _ => true) 2 [false, true] col.1 col.2 = true := by
  decide

-- Polynomial-time certificates for `bcsExtractTable`, `bcsExtractOracles`, `bcsExtractWitness`,
-- and `bcsExtractTraceCollision`.
example :
    ComputableInPolyTime
      (fun p : List (List Bool × List Bool) × List Bool =>
        bcsExtractTable decSym false p.1 1 p.2)
      (encProd encMerkleTrace encBits) (encOracleTable 1 encBool) :=
  computableInPolyTime_bcsExtractTable 1 false computableInPolyTime_decSym
    (ComputableInPolyTime.fst encMerkleTrace encBits)
    (ComputableInPolyTime.snd encMerkleTrace encBits)

example :
    ComputableInPolyTime
      (fun p : List (List Bool × List Bool) × (Fin 1 → List Bool) =>
        bcsExtractOracles decSym false p.1 1 p.2)
      (encProd encMerkleTrace (encFinFn 1 encBits)) (encFinFn 1 (encOracleTable 1 encBool)) :=
  computableInPolyTime_bcsExtractOracles 1 1 false computableInPolyTime_decSym
    (ComputableInPolyTime.fst encMerkleTrace _)
    (ComputableInPolyTime.snd encMerkleTrace _)

example :
    ComputableInPolyTime
      (fun p : (List (List Bool × List Bool) × Bool) × (Fin 1 → List Bool) =>
        bcsExtractWitness traceKSExtract decSym false p.1.1 p.1.2 p.2)
      (encProd (encProd encMerkleTrace encBool) (encFinFn 1 encBits)) encBool :=
  computableInPolyTime_bcsExtractWitness 1 1 false computableInPolyTime_traceKSExtract
    computableInPolyTime_decSym
    ((ComputableInPolyTime.fst encMerkleTrace encBool).comp
      (ComputableInPolyTime.fst (encProd encMerkleTrace encBool) (encFinFn 1 encBits)))
    ((ComputableInPolyTime.snd encMerkleTrace encBool).comp
      (ComputableInPolyTime.fst (encProd encMerkleTrace encBool) (encFinFn 1 encBits)))
    (ComputableInPolyTime.snd (encProd encMerkleTrace encBool) (encFinFn 1 encBits))

example :
    ComputableInPolyTime
      (fun p : List Bool × BCSTraceOutput 1 Bool Bool =>
        bcsExtractTraceCollision traceKSIOP keyProjHash p.1 (fun b => encBool b)
          constTraceFS p.2.trace p.2.stmt p.2.proof)
      (encProd encBits (encBCSTraceOutput 1 Bool Bool encBool encBool))
      (encProd encBits encBits) :=
  computableInPolyTime_bcsExtractTraceCollision computableInPolyTime_keyProjHash
    (fun _ _ => rfl) computableInPolyTime_traceKSIOP_queries computableInPolyTime_constTraceFS
    (ComputableInPolyTime.fst encBits _)
    (encBCSTraceOutput_trace_polyTime 1 Bool Bool encBool encBool
      (ComputableInPolyTime.snd encBits _))
    (encBCSTraceOutput_stmt_polyTime 1 Bool Bool encBool encBool
      (ComputableInPolyTime.snd encBits _))
    (encBCSTraceOutput_proof_polyTime 1 Bool Bool encBool encBool
      (ComputableInPolyTime.snd encBits _))

example :
    IsPPT (encProd encBits encBits)
      (bcsTraceCollisionFinder traceKSIOP keyProjHash (fun b => encBool b) constTraceFS
        cheatingTraceAdversary) :=
  isPPT_bcsTraceCollisionFinder computableInPolyTime_keyProjHash (fun _ _ => rfl)
    computableInPolyTime_traceKSIOP_queries computableInPolyTime_constTraceFS
    isPPTOn_cheatingTraceAdversary

-- Concrete probability reduction under the colliding toy hash `keyProjHash` (without assuming
-- `CollisionResistant keyProjHash`).
example (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (bcsTraceBindingGame traceKSIOP keyProjHash (fun b => encBool b) decSym false constTraceFS
        cheatingTraceAdversary n)) ≤
    Game.succProbability (ProbComp.eval
      (collisionGame keyProjHash (fun _ _ => true)
        (bcsTraceCollisionFinder traceKSIOP keyProjHash (fun b => encBool b) constTraceFS
          cheatingTraceAdversary) n)) :=
  succProbability_bcsTraceBindingGame_le traceKSIOP keyProjHash decSym_encSym false constTraceFS
    cheatingTraceAdversary n

-- Standard-model reductions from trace-extraction BCS binding to `CollisionResistant H` and
-- `HashFamily H` for any efficient length-preserving keyed hash `H` and uniform strict-PPT
-- `adversary`.
example (H : List Bool → List Bool → List Bool) (hCR : CollisionResistant H)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = k.length)
    (adversary : BCSTraceAdversary 1 Bool Bool)
    (hadv : IsPPTOn (encProd encUnary encBits) (encBCSTraceOutput 1 Bool Bool encBool encBool)
      (fun ⟨n, k⟩ => adversary n k)) :
    Negligible (fun n => Game.succProbability (ProbComp.eval
      (bcsTraceBindingGame traceKSIOP H (fun b => encBool b) decSym false constTraceFS
        adversary n))) :=
  CollisionResistant.bcsTraceBinding_negligible decSym_encSym false hCR hH hlen
    computableInPolyTime_traceKSIOP_queries computableInPolyTime_constTraceFS hadv

example (H : List Bool → List Bool → List Bool) (hf : HashFamily H)
    (adversary : BCSTraceAdversary 1 Bool Bool)
    (hadv : IsPPTOn (encProd encUnary encBits) (encBCSTraceOutput 1 Bool Bool encBool encBool)
      (fun ⟨n, k⟩ => adversary n k)) :
    Negligible (fun n => Game.succProbability (ProbComp.eval
      (bcsTraceBindingGame traceKSIOP H (fun b => encBool b) decSym false constTraceFS
        adversary n))) :=
  HashFamily.bcsTraceBinding_negligible decSym_encSym false hf
    computableInPolyTime_traceKSIOP_queries computableInPolyTime_constTraceFS hadv

end CslibFrontierTests.Crypto.BCSROM

end BCSROMSection

/-! ## ConcreteBCSProverQueries -/

section ConcreteBCSProverQueriesSection

namespace CslibFrontierTests.Crypto.ConcreteBCSProverQueries

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.BCS Cslib.OracleComp

private def miniIOPFam (n : ℕ) : PublicCoinIOP 1 0 Bool Bool Bool (Fin (2 ^ n)) where
  proveRound _ _ w _ := fun _ => w
  queries _ _ := [(⟨0, by decide⟩, ⟨0, by decide⟩)]
  decide x chals ans := (x && (ans == [true])) || (chals ⟨0, by decide⟩ == 0)

private def encBitSym (b : Bool) : List Bool := [b]

private noncomputable def miniCheaterFam (n : ℕ) (x leaf : Bool) :
    OracleComp (BCSROMSpec Bool (Fin (2 ^ n))) (Bool × BCSProof 1 Bool) := do
  let rt ← OracleComp.liftLeft (spec₂ := BCSFSSpec Bool (Fin (2 ^ n)))
    (OracleComp.query (spec := MerkleHashSpec) (encBitSym leaf))
  return (x, { roots := fun _ => rt, openings := [⟨leaf, []⟩] })

private theorem miniCheaterFam_queries (n : ℕ) (x leaf : Bool) :
    WithinBCSProverQueries (fun m => miniIOPFam m) (fun _ => encBitSym) n ⟨0, 1, 1⟩
      (fun m => miniCheaterFam m x leaf) := by
  refine ⟨?_, ?_, fun x' prf hmem => ?_⟩
  · exact (IsCostBounded.query (spec := BCSROMSpec Bool (Fin (2 ^ n)))
      (Sum.inl (encBitSym leaf))).bind fun _ => .pure _ 0
  · exact (IsCostBounded.query (spec := BCSROMSpec Bool (Fin (2 ^ n)))
      (Sum.inl (encBitSym leaf))).bind fun _ => .pure _ 0
  · simp only [miniCheaterFam, OracleComp.liftLeft, mem_supportWith_bind_iff] at hmem
    rcases hmem with ⟨_, _, hr⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_mem_supportWith_pure hr)
    exact isCostBounded_bcsMTCost_bcsVerifyROM (miniIOPFam n) encBitSym x' _

end CslibFrontierTests.Crypto.ConcreteBCSProverQueries

end ConcreteBCSProverQueriesSection

/-! ## Merkle and BCS Verifier Guard Regression Witnesses -/

section MerkleGuardRegressionSection

namespace CslibFrontierTests.Crypto.MerkleGuardRegression

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.BCS Cslib.OracleComp

private def oversizedPath : List (List Bool) := List.replicate 100 [true]

/-- Oversized authentication path (`path.length = 100 ≠ 2`) is rejected by `merkleVerifyProg`
with `0` Merkle hash queries. -/
example (root leaf : List Bool) :
    IsQueryBounded (merkleVerifyProg 2 root 0 leaf oversizedPath) 0 :=
  isQueryBounded_merkleVerifyProg_zero 2 root 0 leaf oversizedPath (by simp [oversizedPath])

/-- Out-of-range leaf index (`i = 4 = 2 ^ 2`) is rejected by `merkleVerifyProg` with `0` Merkle
hash queries even when `path.length = 2`. -/
example (root leaf : List Bool) :
    IsQueryBounded (merkleVerifyProg 2 root 4 leaf [[true], [false]]) 0 :=
  isQueryBounded_merkleVerifyProg_zero 2 root 4 leaf [[true], [false]] (by decide)

private def guardTestIOP : PublicCoinIOP 1 2 Bool Bool Bool (Fin 4) where
  proveRound _ _ w _ := fun _ => w
  queries _ _ := [(⟨0, by decide⟩, ⟨0, by decide⟩)]
  decide x _ ans := x && (ans == [true])

/-- Wrong opening count (`openings.length = 5 ≠ 1`) is rejected by `bcsVerifyOpeningsProg` with
`0` Merkle hash queries. -/
example (rt : List Bool) (chals : Fin 1 → Fin 4) :
    IsQueryBounded
      (bcsVerifyOpeningsProg guardTestIOP (fun b => [b]) true
        { roots := fun _ => rt, openings := List.replicate 5 ⟨true, oversizedPath⟩ } chals) 0 := by
  simp only [bcsVerifyOpeningsProg, guardTestIOP, List.length_replicate, List.length_singleton,
    OfNat.ofNat_ne_one, ↓reduceIte]
  exact .pure false 0

/-- Unconditional Merkle query bound for `bcsVerifyROM`: even on a malicious proof whose opening
carries an oversized path of length `100`, `bcsVerifyROM` makes at most `1 * (2 + 1) = 3` Merkle
hash queries without any side condition on opening path lengths. -/
example (rt : List Bool) :
    IsCostBounded bcsMTCost
      (bcsVerifyROM guardTestIOP (fun b => [b]) true
        { roots := fun _ => rt, openings := [⟨true, oversizedPath⟩] }) 3 :=
  isCostBounded_bcsMTCost_bcsVerifyROM_of_query_count guardTestIOP (fun b => [b]) true _
    (q_iop := 1) fun _ => le_rfl

end CslibFrontierTests.Crypto.MerkleGuardRegression

end MerkleGuardRegressionSection

/-! ## Linear BCS Prover, SpecCompiler, and HeapMerkle QROM Regressions -/

section LinearProverRegressionSection

namespace CslibFrontierTests.Crypto.LinearProverRegression

open Cslib.Crypto Cslib.Crypto.Protocols.BCS Cslib.Crypto.Protocols.BCS.HeapMerkle

/-- Deterministic 8-bit hash (constant output length `8`) for compiled BCS prover tests. -/
private meta def linHash (k x : List Bool) : List Bool :=
  let acc := (k ++ x).foldl (fun (a : UInt8) (b : Bool) =>
    let bit : UInt8 := if b then 1 else 0
    a * 31 + bit + 7) 0x5a
  List.ofFn fun i : Fin 8 => ((acc >>> i.val.toUInt8) &&& 1) == 1

/-- Deterministic Fiat-Shamir oracle XORing statement and all root bits. -/
private meta def linFS (x : Bool) (roots : List (List Bool)) : Bool :=
  roots.foldl (fun acc rt => rt.foldl (fun a b => xor a b) acc) x

/-- `r`-round depth-1 (`2`-leaf) public-coin IOP where round `j` reads all prior challenges
`prev 0 .. prev (j - 1)`. -/
private meta def linIOP (r : ℕ) : PublicCoinIOP r 1 Bool Bool Bool Bool where
  proveRound j _ w prev :=
    let acc := (List.finRange j.val).foldl (fun a i => xor a (prev i)) w
    fun idx => if idx.val == 0 then acc else !acc
  queries _ chals :=
    (List.finRange r).map fun j =>
      (j, if chals j then ⟨1, by decide⟩ else ⟨0, by decide⟩)
  decide x chals ans :=
    let expected := (List.finRange r).map fun j =>
      let acc := (List.finRange j.val).foldl (fun a i =>
        xor a (chals ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩)) x
      if chals j then !acc else acc
    ans == expected

private meta def linKey : List Bool := [true, false, true, true, false, false, true, false]
private meta def linEnc (b : Bool) : List Bool := [b]

/-- Independent unmemoized pure recursive reference evaluator for differential parity checks on
small `r`. -/
private meta def refHonestTablesAux {r : ℕ} (iop : PublicCoinIOP r 1 Bool Bool Bool Bool) :
    (fuel : ℕ) → (j : Fin r) → j.val ≤ fuel → OracleTable 1 Bool
  | 0, j, hj =>
    iop.proveRound j true true fun i =>
      absurd (Nat.lt_of_lt_of_le i.isLt hj) (Nat.not_lt_zero _)
  | fuel + 1, j, hj =>
    iop.proveRound j true true fun i =>
      linFS true (List.ofFn fun t : Fin (i.val + 1) =>
        have ht : t.val < j.val := Nat.lt_of_lt_of_le t.isLt i.isLt
        merkleRoot linHash linKey (oracleLeaves linEnc 1
          (refHonestTablesAux iop fuel ⟨t.val, Nat.lt_trans ht j.isLt⟩
            (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ht hj)))))

private meta def checkParity (r : ℕ) : Bool :=
  let iop := linIOP r
  let prf := bcsProve iop linHash linKey linEnc linFS true true
  let roots := bcsHonestRoots iop linHash linKey linEnc linFS true true
  let chals := bcsHonestChallenges iop linHash linKey linEnc linFS true true
  let tables := bcsHonestTables iop linHash linKey linEnc linFS true true
  let openings := bcsHonestOpenings iop linHash linKey linEnc linFS true true
  let refTables (j : Fin r) := refHonestTablesAux iop j.val j le_rfl
  let refRoots (j : Fin r) := merkleRoot linHash linKey (oracleLeaves linEnc 1 (refTables j))
  let refChals := bcsChallenge linFS true refRoots
  let refOpenings : List (MerkleOpening Bool) := (iop.queries true refChals).map fun (j, idx) =>
    ⟨refTables j idx, merklePath linHash linKey (oracleLeaves linEnc 1 (refTables j)) idx.val⟩
  let auxMatch := (List.finRange r).all fun j =>
    let a := bcsHonestTablesAux iop linHash linKey linEnc linFS true true j.val j le_rfl
    a ⟨0, by decide⟩ == refTables j ⟨0, by decide⟩ &&
      a ⟨1, by decide⟩ == refTables j ⟨1, by decide⟩
  let tabMatch := (List.finRange r).all fun j =>
    tables j ⟨0, by decide⟩ == refTables j ⟨0, by decide⟩ &&
      tables j ⟨1, by decide⟩ == refTables j ⟨1, by decide⟩
  let rootMatch := (List.finRange r).all fun j =>
    prf.roots j == refRoots j && roots j == refRoots j
  let chalMatch := (List.finRange r).all fun j => chals j == refChals j
  let openMatch := (prf.openings.zip refOpenings).all (fun (o₁, o₂) =>
      o₁.leaf == o₂.leaf && o₁.path == o₂.path) &&
    prf.openings.length == refOpenings.length &&
    (openings.zip refOpenings).all (fun (o₁, o₂) =>
      o₁.leaf == o₂.leaf && o₁.path == o₂.path) &&
    openings.length == refOpenings.length
  auxMatch && tabMatch && rootMatch && chalMatch && openMatch &&
    bcsVerify iop linHash linKey linEnc linFS true prf &&
    bcsVerifyFixedLen iop linHash linKey 8 linEnc linFS true prf

-- Differential parity across all 6 `@[csimp]` backends vs pure unmemoized reference (`r = 1..6`).
/-- info: true -/
#guard_msgs in
#eval [1, 2, 3, 4, 5, 6].all checkParity

private meta def checkHighRound (r : ℕ) : Bool :=
  let iop := linIOP r
  let prf := bcsProve iop linHash linKey linEnc linFS true true
  let okPos := bcsVerify iop linHash linKey linEnc linFS true prf &&
    bcsVerifyFixedLen iop linHash linKey 8 linEnc linFS true prf &&
    prf.openings.length == r
  let okAux := if h : 0 < r then
      let j : Fin r := ⟨r - 1, by omega⟩
      let a := bcsHonestTablesAux iop linHash linKey linEnc linFS true true j.val j le_rfl
      a ⟨0, by decide⟩ != a ⟨1, by decide⟩
    else true
  let tamperedLeaf : BCSProof r Bool :=
    { roots := prf.roots
      openings := match prf.openings with
        | o :: rest => ⟨!o.leaf, o.path⟩ :: rest
        | [] => [] }
  let tamperedRoot : BCSProof r Bool :=
    { roots := fun j => if j.val == 0 then [] else prf.roots j
      openings := prf.openings }
  okPos && okAux &&
    !bcsVerify iop linHash linKey linEnc linFS true tamperedLeaf &&
    !bcsVerifyFixedLen iop linHash linKey 8 linEnc linFS true tamperedRoot

-- Compiled high-round scaling and negative tampered-proof checks (`r = 12, 20, 40`).
/-- info: true -/
#guard_msgs in
#eval [12, 20, 40].all checkHighRound

-- Compiled `heapBcsVerifyFixedLen` regression including the `sizes = ![1, 0]` empty-round
-- boundary and unqueried wrong-length root rejection.
private meta def unqueriedBoundaryIOP : PublicCoinIOP 2 0 Bool Bool Bool Bool where
  proveRound _ _ w _ := fun _ => w
  queries _ _ := [(⟨0, by decide⟩, ⟨0, by decide⟩)]
  decide x _ ans := ans == [x]

private meta def mixedHeapIOPMeta : PublicCoinIOP 3 3 Bool Bool Bool Bool where
  proveRound _ _ w _ := fun _ => w
  queries _ _ :=
    [(⟨0, by decide⟩, ⟨0, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩),
     (⟨2, by decide⟩, ⟨4, by decide⟩)]
  decide x _ ans := ans == [x, x, x]

private meta def checkHeapBoundary : Bool :=
  let sizes0 : Fin 2 → ℕ := ![1, 0]
  let sizes1 : Fin 2 → ℕ := ![1, 1]
  let mixedSizes : Fin 3 → ℕ := ![3, 0, 5]
  let honest0 := heapBcsProve unqueriedBoundaryIOP sizes0 linHash linKey linEnc linFS true true
  let rt0 := honest0.roots ⟨0, by decide⟩
  let emptyOnNonempty : BCSProof 2 Bool :=
    { roots := ![rt0, []], openings := honest0.openings }
  let nonemptyOnEmpty : BCSProof 2 Bool :=
    { roots := ![rt0, List.replicate 8 false], openings := honest0.openings }
  let honestMixed := heapBcsProve mixedHeapIOPMeta mixedSizes linHash linKey linEnc linFS true true
  let badMixed : BCSProof 3 Bool :=
    { roots := ![honestMixed.roots ⟨0, by decide⟩, List.replicate 8 false,
        honestMixed.roots ⟨2, by decide⟩]
      openings := honestMixed.openings }
  (honest0.roots ⟨1, by decide⟩ == []) &&
    heapBcsVerifyFixedLen unqueriedBoundaryIOP sizes0 linHash linKey 8 linEnc linFS true honest0 &&
    heapBcsVerify unqueriedBoundaryIOP sizes1 linHash linKey linEnc linFS true emptyOnNonempty &&
    !heapBcsVerifyFixedLen unqueriedBoundaryIOP sizes1 linHash linKey 8 linEnc linFS true
      emptyOnNonempty &&
    heapBcsVerify unqueriedBoundaryIOP sizes0 linHash linKey linEnc linFS true nonemptyOnEmpty &&
    !heapBcsVerifyFixedLen unqueriedBoundaryIOP sizes0 linHash linKey 8 linEnc linFS true
      nonemptyOnEmpty &&
    (honestMixed.roots ⟨0, by decide⟩).length == 8 &&
    (honestMixed.roots ⟨1, by decide⟩ == []) &&
    (honestMixed.roots ⟨2, by decide⟩).length == 8 &&
    heapBcsVerifyFixedLen mixedHeapIOPMeta mixedSizes linHash linKey 8 linEnc linFS true
      honestMixed &&
    !heapBcsVerifyFixedLen mixedHeapIOPMeta mixedSizes linHash linKey 8 linEnc linFS true badMixed

/-- info: true -/
#guard_msgs in
#eval checkHeapBoundary

private def mixedHeapSizes : Fin 3 → ℕ := ![3, 0, 5]

private def mixedHeapIOP : PublicCoinIOP 3 3 Bool Bool Bool Bool where
  proveRound _ _ w _ := fun _ => w
  queries _ _ :=
    [(⟨0, by decide⟩, ⟨0, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩),
     (⟨2, by decide⟩, ⟨4, by decide⟩)]
  decide x _ ans := ans == [x, x, x]

private theorem mixedHeapIOP_complete : IOPCompleteness mixedHeapIOP (fun x w => x = w) := by
  intro x w hxw chals
  subst hxw
  simp [iopVerify, iopAnswers, iopProverOracles, mixedHeapIOP]

private theorem mixedHeapIOP_inRange : HeapQueriesInRange mixedHeapIOP mixedHeapSizes := by
  intro x chals j idx hmem
  simp only [mixedHeapIOP, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

-- Perfect completeness of `heapBcsVerifyFixedLen` on non-power-of-two + empty-round
-- `sizes = ![3, 0, 5]` (depths `1`, `2`, `3`, and empty round `1`), plus `length_heapMerkleRoot`.
example (H : List Bool → List Bool → List Bool) (key : List Bool) {ℓ : ℕ}
    (hlen : ∀ y, (H key y).length = ℓ) (encSym : Bool → List Bool)
    (hFS : Bool → List (List Bool) → Bool) (x : Bool) :
    heapBcsVerifyFixedLen mixedHeapIOP mixedHeapSizes H key ℓ encSym hFS x
        (heapBcsProve mixedHeapIOP mixedHeapSizes H key encSym hFS x x) = true ∧
      (heapMerkleRoot H key 0 (fun _ => [])).length = 0 ∧
      (heapMerkleRoot H key 5 (fun _ => [])).length = ℓ :=
  ⟨heapBcsVerifyFixedLen_heapBcsProve_eq_true mixedHeapIOP_complete mixedHeapIOP_inRange
    H key hlen encSym hFS rfl,
   by simpa using length_heapMerkleRoot hlen 0 (fun _ => []),
   by simpa using length_heapMerkleRoot hlen 5 (fun _ => [])⟩

-- Exact power-of-two bridge `heapBcsVerifyFixedLen_two_pow_eq` at `r = 2, d = 1`.
example (H : List Bool → List Bool → List Bool) (key : List Bool) (encSym : Bool → List Bool)
    (hFS : Bool → List (List Bool) → Fin 4) (x : Bool) (prf : BCSProof 2 Bool) :
    heapBcsVerifyFixedLen CslibFrontierTests.Crypto.BCSInteractive.bitPairIOP (fun _ => 2 ^ 1)
        H key 8 encSym hFS x prf =
      bcsVerifyFixedLen CslibFrontierTests.Crypto.BCSInteractive.bitPairIOP
        H key 8 encSym hFS x prf :=
  heapBcsVerifyFixedLen_two_pow_eq CslibFrontierTests.Crypto.BCSInteractive.bitPairIOP
    H key 8 encSym hFS x prf

end CslibFrontierTests.Crypto.LinearProverRegression

end LinearProverRegressionSection

section SpecCompilerRegressionSection

namespace CslibFrontierTests.Crypto.SpecCompilerRegression

open Cslib Cslib.Interactive Cslib.Interactive.Spec Cslib.OracleComp Cslib.Probability
open Cslib.Crypto.Protocols.BCS

/-- 3-round interactive spec `[prover Bool, verifier Bool, prover Bool]`. -/
private abbrev xorSpec : Spec :=
  [.prover Bool (OracleInterface.full Bool), .verifier Bool,
   .prover Bool (OracleInterface.full Bool)]

private def xorProj : ChallengeProj Bool xorSpec := (id, ())

private noncomputable def xorVerifier : Verifier OracleSpec.empty xorSpec Bool Unit where
  samplers := (ProbComp.uniform Bool, ())
  decide x c := do
    let m₀ : Bool ← OracleComp.query (spec := OracleSpec.empty ⊕ₒ msgSpec xorSpec) (.inr (.inl ()))
    let m₂ : Bool ←
      OracleComp.query (spec := OracleSpec.empty ⊕ₒ msgSpec xorSpec) (.inr (.inr (.inl ())))
    return if m₂ == xor m₀ (c.1 && x) then some () else none

private theorem xorProj_valid :
    ChallengeProjValid Bool xorSpec xorVerifier.samplers xorProj := by
  refine ⟨?_, trivial⟩
  change ProbComp.eval (ProbComp.uniform Bool) = (PMF.uniformOfFintype Bool).map id
  rw [ProbComp.eval_uniform, PMF.map_id]

/-- Deterministic 3-round prover sending `(w, xor w (c && w))`. -/
private def detXorStrategy (_ w : Bool) : ProverStrategy Id xorSpec (Unit × Unit) :=
  (w, fun c => (xor w (c && w), ((), ())))

private noncomputable def xorProbStrategy (r w : Bool) :
    ProverStrategy (ProbOracleComp OracleSpec.empty) xorSpec (Unit × Unit) :=
  show ProbOracleComp OracleSpec.empty _ from
    pure (r, fun c =>
      pure (show ProbOracleComp OracleSpec.empty _ from pure (xor r (c && w), ((), ()))))

private noncomputable def detXorReduction :
    Reduction OracleSpec.empty OracleSpec.empty xorSpec Bool Bool Unit Unit where
  prover _ w := pure (xorProbStrategy w w)
  verifier := xorVerifier

private theorem detXor_strategyDetEq (x w : Bool) :
    ∃ st, plainLaw (detXorReduction.prover x w) = PMF.pure st ∧
      StrategyDetEq xorSpec st (detXorStrategy x w) := by
  refine ⟨xorProbStrategy w w, by simp [detXorReduction],
    fun c => pure (show ProbOracleComp OracleSpec.empty _ from pure (xor w (c && w), ((), ()))),
    by simp [xorProbStrategy],
    fun c => ⟨show ProbOracleComp OracleSpec.empty _ from pure (xor w (c && w), ((), ())),
      by simp, ((), ()), by simp, rfl⟩⟩

-- Computable evaluation of `evalDetStrategyAt` on `detXorStrategy`.
example :
    evalDetStrategyAt xorSpec xorProj (detXorStrategy true true) ⟨0, by decide⟩ Fin.elim0 = true ∧
      evalDetStrategyAt xorSpec xorProj (detXorStrategy true true) ⟨2, by decide⟩
        (fun _ => true) = false :=
  ⟨rfl, rfl⟩

private meta structure AltSpecCase (m : ℕ) where
  spec : Spec
  proj : ChallengeProj Bool spec
  strat : Bool → ProverStrategy Id spec Unit
  last : Fin spec.length
  last_eq : spec.get last = .prover Bool (OracleInterface.full Bool)

private meta def mkAltSpecCase : (m : ℕ) → AltSpecCase m
  | 0 =>
    { spec := [.prover Bool (OracleInterface.full Bool)]
      proj := ()
      strat := fun acc => (acc, ())
      last := ⟨0, Nat.zero_lt_one⟩
      last_eq := rfl }
  | m + 1 =>
    let sub := mkAltSpecCase m
    { spec := .verifier Bool :: .prover Bool (OracleInterface.full Bool) :: sub.spec
      proj := (id, sub.proj)
      strat := fun acc c => (xor acc c, sub.strat (xor acc c))
      last := ⟨sub.last.val + 2, Nat.add_lt_add_right sub.last.isLt 2⟩
      last_eq := sub.last_eq }

private meta def checkDeepEvalDetStrategy (m : ℕ) : Bool :=
  let c := mkAltSpecCase m
  let prev : Fin c.last.val → Bool := fun i => i.val % 3 == 0
  let got : Bool :=
    cast (congrArg RoundSym c.last_eq)
      (evalDetStrategyAt c.spec c.proj (c.strat false) c.last prev)
  let expected : Bool := (List.range m).foldl (fun a k => xor a ((2 * k) % 3 == 0)) false
  got == expected

-- Compiled deep-Spec check (`401` rounds) exercising offset-threaded `evalDetStrategyAt`.
/-- info: true -/
#guard_msgs in
#eval [1, 10, 50, 200].all checkDeepEvalDetStrategy

-- Positive external-module witness (without `import all`): relate `(specToBCS detXorReduction
-- xorProj).proveRound` to `detXorReduction.prover`, equate `specToBCS` with `specToBCSDet`, and
-- verify compiled transcript support membership.
example (x w : Bool) (prev : Fin 2 → Bool) (chals : Fin 3 → Bool) :
    (specToBCS detXorReduction xorProj).proveRound ⟨0, by decide⟩ x w Fin.elim0 0 =
        some ⟨⟨0, by decide⟩, w⟩ ∧
      (specToBCS detXorReduction xorProj).proveRound ⟨2, by decide⟩ x w prev 0 =
        some ⟨⟨2, by decide⟩, xor w (prev ⟨1, by decide⟩ && w)⟩ ∧
      specToBCS detXorReduction xorProj =
        specToBCSDet detXorStrategy detXorReduction.verifier xorProj ∧
      ∃ (τ : Transcript xorSpec) (out : Unit × Unit),
        decodeTranscript xorSpec xorProj
            (fun i => unTagSym i (iopProverOracles (specToBCS detXorReduction xorProj)
              x w chals i 0)) chals = some τ ∧
          (τ, out) ∈ (plainLaw (detXorReduction.prover x w >>=
            runStrategy xorSpec detXorReduction.verifier.samplers)).support := by
  obtain ⟨st, hlaw, hdet⟩ := detXor_strategyDetEq x w
  refine ⟨specToBCS_proveRound_of_strategyDetEq detXorReduction xorProj hlaw hdet
      ⟨0, by decide⟩ Fin.elim0 0,
    specToBCS_proveRound_of_strategyDetEq detXorReduction xorProj hlaw hdet
      ⟨2, by decide⟩ prev 0,
    specToBCS_eq_specToBCSDet detXorReduction detXorStrategy xorProj detXor_strategyDetEq,
    exists_decodeTranscript_iopProverOracles_specToBCS_mem_support detXorReduction xorProj
      xorProj_valid x w chals⟩

/-- 2-point randomized Schnorr-style XOR prover: samples uniform `r : Bool`, sends `r`, and
replies `xor r (c && w)`. -/
private noncomputable def randXorReduction :
    Reduction OracleSpec.empty OracleSpec.empty xorSpec Bool Bool Unit Unit where
  prover _ w := do
    let r ← ProbOracleComp.sample (ProbComp.uniform Bool)
    pure (xorProbStrategy r w)
  verifier := xorVerifier

-- Negative/collapse witness: `randXorReduction.prover` places positive probability on both
-- `r = false` and `r = true` in round `0`, yet `specToBCS randXorReduction xorProj` collapses
-- round `0` to a single fixed `Classical.choice` value `r₀` (never producing `!r₀`).
example (x w c : Bool) :
    (∀ r : Bool,
      ((r, (c, (xor r (c && w), ()))), ((), ())) ∈
        (plainLaw (randXorReduction.prover x w >>=
          runStrategy xorSpec randXorReduction.verifier.samplers)).support) ∧
    ∃ r₀ : Bool,
      (specToBCS randXorReduction xorProj).proveRound ⟨0, by decide⟩ x w Fin.elim0 0 =
          some ⟨⟨0, by decide⟩, r₀⟩ ∧
        (specToBCS randXorReduction xorProj).proveRound ⟨0, by decide⟩ x w Fin.elim0 0 ≠
          some ⟨⟨0, by decide⟩, !r₀⟩ := by
  constructor
  · intro r
    simp only [randXorReduction, xorProbStrategy, xorVerifier, runStrategy, plainLaw_bind,
      plainLaw_pure, plainLaw_sample, ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
      Probability.PMF.mem_support_uniformOfFintype, true_and]
    exact ⟨r, c, rfl⟩
  · obtain ⟨r₀, hr₀⟩ := exists_specToBCS_proveRound randXorReduction xorProj
      ⟨0, by decide⟩ x w Fin.elim0
    refine ⟨r₀, hr₀ 0, ?_⟩
    rw [hr₀ 0]
    intro h
    have h1 := Option.some.inj h
    have heq : r₀ = !r₀ := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
    cases r₀ <;> cases heq

end CslibFrontierTests.Crypto.SpecCompilerRegression

end SpecCompilerRegressionSection
