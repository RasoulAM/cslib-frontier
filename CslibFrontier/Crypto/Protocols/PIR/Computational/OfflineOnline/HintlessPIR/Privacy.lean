/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.HintlessPIR.Protocol
public import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.NonzeroLWE

import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.Basic
import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.HintlessPIR.WordCodecs
import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.SimplePIR
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.RealizePPT

/-!
# Zero-Hint HintlessPIR `OfflineOnlineCPIR`: Concrete and Asymptotic Adaptive Privacy

Establishes concrete (`ModuleLWE.advantage` + `LWE.advantage`) and asymptotic uniform strict-PPT
multi-query adaptive privacy (`IsMultiQueryCompPrivate`) for `hintlessPIROfflineOnline` on a
single shared nonzero public matrix `A` with nonzero secrets/RLWE masks and zero circular-security
assumptions (tracked under `#12909`). Word-level codecs and approximate rejection-trial samplers
are imported privately from `OfflineOnline.HintlessPIR.WordCodecs`.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.mlweMaskNonzeroA`,
  `mlweZeroSecretHybridDist`: rank-1 Module-LWE distinguisher wrappers reducing nonzero-mask and
  nonzero-secret Module-LWE games to standard uniform `ModuleLWE.advantage`.
* `Cslib.Crypto.Protocols.PIR.Computational.hintlessStepMLWEDist`,
  `hintlessStepLWEDist`: parameterized rank-1 Module-LWE and LWE single-slot hybrid distinguishers.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.hintlessPIROfflineOnline_ideal_advantage_le`,
  `hintlessPIROfflineOnline_multiQueryAdvantage_le`: concrete adaptive `Q`-query bounds on the
  shared nonzero CRS `A` with zero circular-security assumption.
* `Cslib.Crypto.Protocols.PIR.Computational.isMultiQueryCompPrivate_hintlessPIROfflineOnline`:
  asymptotic uniform strict-PPT `Q`-query adaptive privacy `IsMultiQueryCompPrivate` from
  `DecisionLWE` and rank-1 `DecisionModuleLWE`.

## References

* [B. Li, D. Micciancio, M. Raykova, and M. Schultz-Wu, *Hintless Single-Server Private Information
  Retrieval*][LiMicciancioRaykovaSchultzWu2024], CRYPTO 2024.
* [A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan, *One Server
  for the Price of Two: Simple and Fast Single-Server Private Information
  Retrieval*][HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], USENIX Security 2023.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR
open Cslib.Crypto.Protocols.PIR.Computational.HintlessPIRInternal
open Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix NNReal ENNReal

/-! ### 0. Rank-1 Module-LWE Nonzero-Mask and Nonzero-Secret Reduction -/

/-- Mask a rank-1 Module-LWE distinguisher to return `false` when `0 < n`, `1 < Q`, and
`A_r = 0`. -/
@[expose] def mlweMaskNonzeroA {n m Q : ℕ}
    (D : _root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q) →
      (Fin n → Fin (2 ^ m) → ZMod Q) → ProbComp Bool)
    (A_r : _root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q))
    (b_r : Fin n → Fin (2 ^ m) → ZMod Q) : ProbComp Bool :=
  if 0 < n ∧ 1 < Q ∧ A_r = 0 then pure false else D A_r b_r

/-- Rank-1 Module-LWE distinguisher isolating the `s_r = 0` event by conditioning on row `0` of
`A_r` being zero and plugging `b_r 0` into a uniformly chosen slot `j : Fin n`. -/
@[expose] noncomputable def mlweZeroSecretHybridDist {n m Q : ℕ} [NeZero Q] (η_rlwe : ℕ)
    (D : _root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q) →
      (Fin n → Fin (2 ^ m) → ZMod Q) → ProbComp Bool)
    (A_r : _root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q))
    (b_r : Fin n → Fin (2 ^ m) → ZMod Q) : ProbComp Bool :=
  if h : 0 < n then
    if A_r ⟨0, h⟩ 0 = 0 then do
      have : NeZero n := ⟨h.ne'⟩
      let j ← ProbComp.uniform (Fin n)
      let A_r' ← ProbComp.uniform (_root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q))
      let u_r ← ProbComp.uniform (Fin n → Fin (2 ^ m) → ZMod Q)
      let e_r ← OracleComp.replicateFin n
        (OracleComp.replicateFin (2 ^ m) (ProbComp.sampleCenteredBinomial η_rlwe))
      let v : Fin n → Fin (2 ^ m) → ZMod Q := fun k =>
        if k.val < j.val then u_r k else if k = j then b_r ⟨0, h⟩ else fun t => (e_r k t : ZMod Q)
      mlweMaskNonzeroA D A_r' v
    else pure false
  else pure false

private theorem eval_hintlessRLWEErrorLaw (n d Q η_rlwe : ℕ) [NeZero Q] :
    (ProbComp.eval (OracleComp.replicateFin n
      (OracleComp.replicateFin d (ProbComp.sampleCenteredBinomial η_rlwe)))).map
        (fun e k t => (e k t : ZMod Q)) =
      hintlessRLWEErrorLaw n d Q η_rlwe := by
  rw [hintlessRLWEErrorLaw]
  conv_rhs =>
    simp only [hintlessRLWEPolyNoise, ← ProbComp.eval_map]
    rw [← ProbComp.eval_replicateFin, ProbComp.eval_replicateFin_map_coords]

private noncomputable def mlweNonzeroReal (n m Q η_rlwe : ℕ) [NeZero Q]
    (D : _root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q) →
      (Fin n → Fin (2 ^ m) → ZMod Q) → ProbComp Bool) : Game := ProbComp.eval do
  let s_r ← sampleNonzero (Fin 1 → Fin (2 ^ m) → ZMod Q)
  let A_r ← sampleNonzero (_root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q))
  let e_r ← OracleComp.replicateFin n
    (OracleComp.replicateFin (2 ^ m) (ProbComp.sampleCenteredBinomial η_rlwe))
  D A_r (ModuleLWE.sample A_r s_r fun k t => (e_r k t : ZMod Q))

private noncomputable def mlweNonzeroRand (n m Q : ℕ) [NeZero Q]
    (D : _root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q) →
      (Fin n → Fin (2 ^ m) → ZMod Q) → ProbComp Bool) : Game := ProbComp.eval do
  let A_r ← sampleNonzero (_root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q))
  let b_r ← ProbComp.uniform (Fin n → Fin (2 ^ m) → ZMod Q)
  D A_r b_r

private noncomputable def lweNonzeroReal (c n w η : ℕ)
    (D : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w)) → (Fin c → ZMod (2 ^ w)) → ProbComp Bool) :
    Game := ProbComp.eval do
  let A ← sampleNonzero (_root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w)))
  let s ← sampleNonzero (Fin n → ZMod (2 ^ w))
  let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial η)
  D A (A *ᵥ s + fun k => (e k : ZMod (2 ^ w)))

private noncomputable def lweNonzeroRand (c n w : ℕ)
    (D : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w)) → (Fin c → ZMod (2 ^ w)) → ProbComp Bool) :
    Game := ProbComp.eval do
  let A ← sampleNonzero (_root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w)))
  let b ← LWE.sampleVector c w
  D A b

private theorem advantage_mlwe_sampleNonzero_le (n m Q η_rlwe : ℕ) [NeZero Q]
    (D : _root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q) →
      (Fin n → Fin (2 ^ m) → ZMod Q) → ProbComp Bool) :
    Game.advantage (mlweNonzeroReal n m Q η_rlwe D) (mlweNonzeroRand n m Q D) ≤
      4 * (ModuleLWE.advantage (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m) → ZMod Q))
            (hintlessRLWEErrorLaw n (2 ^ m) Q η_rlwe) (mlweMaskNonzeroA D) +
          (n : ℝ≥0) * ModuleLWE.advantage (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m) → ZMod Q))
            (hintlessRLWEErrorLaw n (2 ^ m) Q η_rlwe) (mlweZeroSecretHybridDist η_rlwe D)) := by
  by_cases hpos : 0 < n ∧ 1 < Q
  · rcases hpos with ⟨hn, hQ⟩
    let μA := PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q))
    let μE := hintlessRLWEErrorLaw n (2 ^ m) Q η_rlwe
    rw [show mlweNonzeroReal n m Q η_rlwe D = (ProbComp.eval (sampleNonzero _)).bind fun A_r =>
          (ProbComp.eval (sampleNonzero _)).bind fun s_r => μE.bind fun e_r =>
            ProbComp.eval (D A_r (ModuleLWE.sample A_r s_r e_r)) by
        simp only [mlweNonzeroReal, μE, ← eval_hintlessRLWEErrorLaw n (2 ^ m) Q η_rlwe, pmf_norm]
        pmf_swap,
      show mlweNonzeroRand n m Q D = (ProbComp.eval (sampleNonzero _)).bind fun A_r =>
          (PMF.uniformOfFintype _).bind fun b_r => ProbComp.eval (D A_r b_r) by
        simp only [mlweNonzeroRand, ProbComp.eval_uniform, pmf_norm]]
    refine (advantage_sampleNonzero_pair_le (exists_ne_zero_rlweMask hn hQ)
      (fun A_r s_r => μE.bind fun e_r => ProbComp.eval (D A_r (ModuleLWE.sample A_r s_r e_r)))
      (fun A_r => (PMF.uniformOfFintype _).bind fun b_r => ProbComp.eval (D A_r b_r))
      (fun A_r s_r => μE.bind fun e_r =>
        ProbComp.eval (mlweMaskNonzeroA D A_r (ModuleLWE.sample A_r s_r e_r)))
      (fun A_r => (PMF.uniformOfFintype _).bind fun b_r =>
        ProbComp.eval (mlweMaskNonzeroA D A_r b_r))
      (fun A_r _ => by by_cases hA : A_r = 0 <;> simp [hA, mlweMaskNonzeroA, hn, hQ,
        PMF.bind_const])
      (fun A_r => by by_cases hA : A_r = 0 <;> simp [hA, mlweMaskNonzeroA, hn, hQ,
        PMF.bind_const])
      ).trans (mul_le_mul_of_nonneg_left (add_le_add (le_of_eq ?_) (le_of_eq ?_)) bot_le)
    · refine congrArg₂ Game.advantage ?_ ?_
      · simp only [ModuleLWE.realGame, ModuleLWE.eval_realExperiment, μE]
        pmf_swap
      · simp [ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment]
    · have : NeZero n := ⟨hn.ne'⟩
      have hU := advantage_row0_uniformHybrid_eq (c := n) (Row := Fin 1 → Fin (2 ^ m) → ZMod Q)
        (sampleRow := ModuleLWE.sample) (fun A s e i hi => by
          simp [ModuleLWE.sample, moduleSISMap, show A i 0 = 0 from congrFun hi 0])
        (hintlessRLWEPolyNoise (2 ^ m) Q η_rlwe) (mlweMaskNonzeroA D)
      simp only [← show μA = PMF.uniformOfFintype (Fin n → Fin 1 → Fin (2 ^ m) → ZMod Q) by
        congr 1, hn, ↓reduceDIte] at hU
      have heval A b : ProbComp.eval (mlweZeroSecretHybridDist η_rlwe D A b) =
          if A ⟨0, hn⟩ = 0 then (PMF.uniformOfFintype (Fin n)).bind fun j => μA.bind fun A' =>
            (PMF.uniformOfFintype (Fin n → Fin (2 ^ m) → ZMod Q)).bind fun u => μE.bind fun e =>
              ProbComp.eval (mlweMaskNonzeroA D A' fun k =>
                if k.val < j.val then u k else if k = j then b ⟨0, hn⟩ else e k)
          else PMF.pure false := by
        simp only [mlweZeroSecretHybridDist, hn, ↓reduceDIte, show A ⟨0, hn⟩ 0 = 0 ↔ A ⟨0, hn⟩ = 0
          by simp [funext_iff, Fin.forall_fin_one]]
        split_ifs <;> simp only [ProbComp.eval_uniform, μA, μE,
          ← eval_hintlessRLWEErrorLaw n (2 ^ m) Q η_rlwe, pmf_norm]
      simp only [ModuleLWE.sample, moduleSISMap_zero, zero_add]
      rw [← mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne') ((Fintype.card _ : ℝ≥0)⁻¹ * _),
        ← mul_assoc (n : ℝ≥0)⁻¹, ← mul_inv_rev, ← Nat.cast_mul]
      refine congrArg ((n : ℝ≥0) * ·) (hU.symm.trans (congrArg₂ Game.advantage ?_ ?_))
      · simp only [ModuleLWE.realGame, ModuleLWE.eval_realExperiment, heval, μA, μE, pmf_norm]
        pmf_swap
      · simp only [ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment, heval, μA, μE, pmf_norm]
        congr!
  · have hQpos : 0 < Q := NeZero.pos Q
    have : Subsingleton (Fin n → Fin (2 ^ m) → ZMod Q) :=
      (by omega : n = 0 ∨ Q = 1).elim (· ▸ inferInstance)
        (· ▸ inferInstanceAs (Subsingleton (Fin n → Fin (2 ^ m) → ZMod 1)))
    simp [mlweNonzeroReal, mlweNonzeroRand, show ∀ A_r (v : Fin n → Fin (2 ^ m) → ZMod Q),
      D A_r v = D A_r 0 from fun A_r v => congrArg (D A_r) (Subsingleton.elim v 0), pmf_norm,
      PMF.bind_const]

/-! ### 1. Concrete Single-Slot Hybrid Distinguishers -/

/-- Parameterized Module-LWE single-slot hybrid distinguisher for slot `t`. -/
@[expose] noncomputable def hintlessStepMLWEDist (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B κ numQueries : ℕ)
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
    (qLawTail : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      Fin r × Fin c → ProbComp (List Bool))
    (sim : ProbComp (List Bool))
    (Adv : ServerView
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool)
    (t : Fin numQueries)
    (A_r : _root_.Matrix (Fin (n κ)) (Fin 1) (Fin (2 ^ m κ) → ZMod (Q κ)))
    (b_r : Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)) : ProbComp Bool := do
  let A ← sampleNonzero (_root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)))
  let hist ← OfflineOnlineCPIR.runIdealLoop sim t.val
  let idx_t := strat.choose t A [] [] hist
  let s ← sampleNonzero (Fin (n κ) → ZMod (2 ^ w κ))
  let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial (η κ))
  let q_t := serializeHintlessQueryFixed
    (P := { r := r, c := c, n := n κ, B := B, w := w κ, m := m κ, Q := Q κ })
    ⟨simplePIROnlineQuery B A s e idx_t.2,
      moduleLWEPairToRLWECtVecOf (w κ) (fun k => (s k).valMinAbs) (A_r, b_r)⟩
  let qs ← OfflineOnlineCPIR.runStatelessSuffix
    (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B) A [] [] strat
    (qLawTail A) (t.val + 1) (numQueries - (t.val + 1)) (by omega) (Fin.snoc hist q_t)
  Adv ⟨A, [], [], fun k => qs (Fin.cast (by omega) k)⟩

/-- Parameterized LWE single-slot hybrid distinguisher for slot `t`. -/
@[expose] noncomputable def hintlessStepLWEDist (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B κ numQueries : ℕ)
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
    (qLawTail : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      Fin r × Fin c → ProbComp (List Bool))
    (sim : ProbComp (List Bool)) (ctSamp : ProbComp (List Bool))
    (Adv : ServerView
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool)
    (t : Fin numQueries)
    (A : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)))
    (b : Fin c → ZMod (2 ^ w κ)) : ProbComp Bool := do
  let hist ← OfflineOnlineCPIR.runIdealLoop sim t.val
  let idx_t := strat.choose t A [] [] hist
  let ctW ← ctSamp
  let q_t := LWE.serializeSecret (b + fun k => if k = idx_t.2 then lweBlockScale (w κ) B else 0) ++
    ctW
  let qs ← OfflineOnlineCPIR.runStatelessSuffix
    (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B) A [] [] strat
    (qLawTail A) (t.val + 1) (numQueries - (t.val + 1)) (by omega) (Fin.snoc hist q_t)
  Adv ⟨A, [], [], fun k => qs (Fin.cast (by omega) k)⟩

/-! ### 2. Shared Single-Slot Hybrid Game Identities -/

private theorem moduleLWEPairToRLWECtVecOf_nonzeroMask_eq {n d Q : ℕ} [NeZero Q]
    (w : ℕ) (s_int : Fin n → ℤ) :
    ((ProbComp.eval (sampleNonzero (_root_.Matrix (Fin n) (Fin 1) (Fin d → ZMod Q)))).bind
        fun A_r =>
      (PMF.uniformOfFintype (Fin n → Fin d → ZMod Q)).bind fun b_r =>
        PMF.pure (moduleLWEPairToRLWECtVecOf w s_int (A_r, b_r))) =
      ProbComp.eval (nonzeroMaskRLWECtVecSamp n d Q) := by
  let col0 : _root_.Matrix (Fin n) (Fin 1) (Fin d → ZMod Q) ≃ (Fin n → Fin d → ZMod Q) :=
    { toFun := fun A k => A k 0
      invFun := fun a => _root_.Matrix.of fun k _ => a k
      left_inv := fun A => by
        ext k j t
        rw [Fin.eq_zero j]
        rfl
      right_inv := fun _ => rfl }
  let shift := Equiv.addRight fun (k : Fin n) (t : Fin d) =>
    if t.val = 0 then ((Q / 2 ^ w : ℕ) : ZMod Q) * (s_int k : ZMod Q) else 0
  simp only [nonzeroMaskRLWECtVecSamp, ProbComp.eval_uniform,
    ← eval_sampleNonzero_map_equiv col0 rfl, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun A_r => ?_)
  conv_rhs => rw [← PMF.uniformOfFintype_bind_equiv shift]
  rfl

private theorem hintlessPIROfflineOnline_stateless (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B κ : ℕ) :
    ∀ (crs : (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).CRS κ)
      (cst0 : (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).ClientSetupState κ)
      (_setupWire hintWire : List Bool) (idx : Fin r × Fin c),
      let cst :=
        (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).clientInit κ cst0 crs hintWire
      (ProbComp.eval ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).query κ cst idx)).map
          (fun (cst', _, qW) => (cst', qW)) =
        (ProbComp.eval (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B crs
          idx)).map (fun qW => (cst, qW)) := by
  intro crs cst0 _setupWire hintWire idx
  simp only [hintlessPIROfflineOnline, hintlessQueryWordLaw, hintlessParams, rhl_inline]

private theorem hintlessQueryWordLaw_eq_moduleLWE {r : ℕ} (n w η m Q η_rlwe c B : ℕ) [NeZero Q]
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (idx : Fin r × Fin c) :
    hintlessQueryWordLaw n w η m Q η_rlwe c B A idx = (do
      let s ← sampleNonzero (Fin n → ZMod (2 ^ w))
      let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial η)
      let s_r ← sampleNonzero (Fin 1 → Fin (2 ^ m) → ZMod Q)
      let A_r ← sampleNonzero (_root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q))
      let e_r ← OracleComp.replicateFin n
        (OracleComp.replicateFin (2 ^ m) (ProbComp.sampleCenteredBinomial η_rlwe))
      return serializeHintlessQueryFixed
        (P := { r := r, c := c, n := n, B := B, w := w, m := m, Q := Q })
        ⟨simplePIROnlineQuery B A s e idx.2,
          moduleLWEPairToRLWECtVecOf w (fun k => (s k).valMinAbs)
            (A_r, ModuleLWE.sample A_r s_r fun k t => (e_r k t : ZMod Q))⟩) := by
  simp only [hintlessQueryWordLaw]
  congr 1 with s
  congr 1 with e
  congr 1 with s_r
  congr 1 with A_r
  congr 1 with e_r
  rw [← hintlessQuery_ctS_eq_moduleLWEPairOf
    { r := r, c := c, n := n, B := B, w := w, m := m, Q := Q }
    A s (fun k => (s k).valMinAbs) e idx.2 s_r A_r e_r]
  rfl

section StepGames

variable {n w η m Q η_rlwe : ℕ → ℕ} [∀ κ, NeZero (Q κ)] {r c B κ numQueries : ℕ}
variable (strat :
    AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
variable (Adv :
    ServerView (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool)
variable (t : Fin numQueries)

private noncomputable def hintlessStepMidGame
    (qLawTail : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      Fin r × Fin c → ProbComp (List Bool))
    (sim ctSamp : ProbComp (List Bool)) : Game := ProbComp.eval do
  let A ← sampleNonzero (_root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)))
  let hist ← OfflineOnlineCPIR.runIdealLoop sim t.val
  let idx_t := strat.choose t A [] [] hist
  let s ← sampleNonzero (Fin (n κ) → ZMod (2 ^ w κ))
  let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial (η κ))
  let ctW ← ctSamp
  let q_t := LWE.serializeSecret (simplePIROnlineQuery B A s e idx_t.2) ++ ctW
  let qs ← OfflineOnlineCPIR.runStatelessSuffix
    (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B) A [] [] strat
    (qLawTail A) (t.val + 1) (numQueries - (t.val + 1)) (by omega) (Fin.snoc hist q_t)
  Adv ⟨A, [], [], fun k => qs (Fin.cast (by omega) k)⟩

private theorem eval_hintless_step_mlweReal {D : Fin r × Fin c → Fin (2 ^ B)}
    (sim : ProbComp (List Bool)) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries strat
        (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B) (fun _ => sim)
        Adv t false =
      mlweNonzeroReal (n κ) (m κ) (Q κ) (η_rlwe κ)
        (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries strat
          (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B) sim Adv t) := by
  simp only [OfflineOnlineCPIR.hybridStepGame, hintlessPIROfflineOnline, mlweNonzeroReal,
    hintlessStepMLWEDist, hintlessQueryWordLaw_eq_moduleLWE, Bool.false_eq_true, ↓reduceIte,
    List.isEmpty_nil, rhl_inline]
  rhl_swap left s_r to_front
  rhl_swap left A_r after s_r
  rhl_swap left e_r after A_r

private theorem eval_hintlessStepMidGame_eq_mlweRandom
    (qLawTail : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      Fin r × Fin c → ProbComp (List Bool))
    (sim : ProbComp (List Bool)) :
    hintlessStepMidGame strat Adv t qLawTail sim (hintlessExactCtSamp (n κ) (m κ) (Q κ)) =
      mlweNonzeroRand (n κ) (m κ) (Q κ)
        (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries strat qLawTail sim Adv t) := by
  simp only [hintlessStepMidGame, hintlessExactCtSamp, mlweNonzeroRand, hintlessStepMLWEDist,
    serializeHintlessQueryFixed, rhl_inline, ProbComp.eval_uniform]
  rhl_swap right A_r after e
  rhl_swap right b_r after A_r
  peel_binds A hist s e
  have hu := congrArg (fun μ => μ.bind fun ctS =>
    (ProbComp.eval (OfflineOnlineCPIR.runStatelessSuffix
      (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B) A [] [] strat (qLawTail A)
      (t.val + 1) (numQueries - (t.val + 1)) (by omega)
      (Fin.snoc hist (LWE.serializeSecret (simplePIROnlineQuery B A s e
        (strat.choose t A [] [] hist).2) ++ serializeRLWECtVecFixed ctS)))).bind
      fun qs => ProbComp.eval (Adv ⟨A, [], [], fun k => qs (Fin.cast (by omega) k)⟩))
    (moduleLWEPairToRLWECtVecOf_nonzeroMask_eq (d := 2 ^ m κ) (Q := Q κ) (w κ)
      (fun k => (s k).valMinAbs))
  simp only [nonzeroMaskRLWECtVecSamp, ProbComp.eval_uniform, pmf_norm] at hu
  exact hu.symm

private theorem eval_hintlessStepMidGame_eq_lweReal
    (qLawTail : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      Fin r × Fin c → ProbComp (List Bool))
    (sim ctSamp : ProbComp (List Bool)) :
    hintlessStepMidGame strat Adv t qLawTail sim ctSamp =
      lweNonzeroReal c (n κ) (w κ) (η κ)
        (hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries strat qLawTail sim ctSamp
          Adv t) := by
  simp only [hintlessStepMidGame, lweNonzeroReal, hintlessStepLWEDist, simplePIROnlineQuery,
    rhl_inline]
  rhl_swap left hist after e

private theorem eval_hintless_step_lweRandom {D : Fin r × Fin c → Fin (2 ^ B)}
    {qLawTail : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      Fin r × Fin c → ProbComp (List Bool)}
    (ctSamp : ProbComp (List Bool)) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries strat
        qLawTail (fun _ => hintlessSimOf c (w κ) ctSamp) Adv t true =
      lweNonzeroRand c (n κ) (w κ)
        (hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries strat
          qLawTail (hintlessSimOf c (w κ) ctSamp) ctSamp Adv t) := by
  simp only [OfflineOnlineCPIR.hybridStepGame, hintlessPIROfflineOnline, hintlessSimOf,
    lweNonzeroRand, hintlessStepLWEDist, ↓reduceIte, List.isEmpty_nil, rhl_inline,
    LWE.eval_sampleVector]
  rhl_swap right hist before b
  peel_binds A hist
  conv_lhs =>
    rw [← PMF.uniformOfFintype_bind_equiv (Equiv.addRight fun k =>
      if k = (strat.choose t A [] [] hist).2 then lweBlockScale (w κ) B else 0)]
  rfl

end StepGames

/-! ### 3. Concrete Two-Hybrid Adaptive `Q`-Query Privacy Bounds -/

/-- Concrete ideal-view adaptive privacy bound for `hintlessPIROfflineOnline` (zero circular
security): bounds the distinguishing advantage against `idealMultiQueryView` by a `numQueries`-term
sum of masked and zero-secret `ModuleLWE.advantage` and `LWE.advantage` terms. -/
theorem hintlessPIROfflineOnline_ideal_advantage_le (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B κ numQueries : ℕ) (D : Fin r × Fin c → Fin (2 ^ B))
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
    (Adv : ServerView
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool) :
    let qL := hintlessQueryWordLaw (r := r) (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B
    let sim := hintlessSimQueryWord (n κ) (w κ) (m κ) (Q κ) c
    let ctSamp := hintlessExactCtSamp (n κ) (m κ) (Q κ)
    Game.advantage
        ((ProbComp.eval ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).multiQueryServerView
          κ D numQueries strat)).bind fun v => ProbComp.eval (Adv v))
        ((ProbComp.eval ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).idealMultiQueryView
          κ D numQueries (fun _ => sim))).bind fun v => ProbComp.eval (Adv v)) ≤
      ∑ t : Fin numQueries,
        let mlweD := hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries strat qL sim Adv t
        let lweD := hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries strat qL sim ctSamp
          Adv t
        4 * (ModuleLWE.advantage (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
              (hintlessRLWEErrorLaw (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ)) (mlweMaskNonzeroA mlweD) +
            (n κ : ℝ≥0) * ModuleLWE.advantage
              (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
              (hintlessRLWEErrorLaw (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ))
              (mlweZeroSecretHybridDist (η_rlwe κ) mlweD)) +
        4 * (LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
              (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ)) (lweMaskNonzeroCRS lweD) +
            ∑ j : Fin c, LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
              (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ))
              (lweZeroSecretHybridDist (η κ) lweD j)) := by
  intro qL sim ctSamp
  refine (OfflineOnlineCPIR.multiQueryAdvantage_ideal_le_sum
    (hintlessPIROfflineOnline_stateless n w η m Q η_rlwe r c B κ)).trans
    (Finset.sum_le_sum fun t _ => ?_)
  let mid := hintlessStepMidGame strat Adv t qL sim (hintlessExactCtSamp (n κ) (m κ) (Q κ))
  refine (Game.advantage_triangle _ mid _).trans (add_le_add ?_ ?_)
  · dsimp only [mid]
    rw [eval_hintless_step_mlweReal, eval_hintlessStepMidGame_eq_mlweRandom]
    exact advantage_mlwe_sampleNonzero_le (n κ) (m κ) (Q κ) (η_rlwe κ) _
  · dsimp only [mid]
    rw [eval_hintlessStepMidGame_eq_lweReal, show sim =
      hintlessSimOf c (w κ) (hintlessExactCtSamp (n κ) (m κ) (Q κ)) from rfl,
      eval_hintless_step_lweRandom]
    exact advantage_lwe_sampleNonzero_le c (n κ) (w κ) (η κ) _

/-- Concrete `numQueries`-query adaptive privacy bound for `hintlessPIROfflineOnline` (zero
circular security): bounds `multiQueryAdvantage` by the ideal-view advantage sums for `strat₀` and
`strat₁`. -/
theorem hintlessPIROfflineOnline_multiQueryAdvantage_le (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B κ numQueries : ℕ) (D : Fin r × Fin c → Fin (2 ^ B))
    (strat₀ strat₁ :
      AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
    (Adv : ServerView
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool) :
    let qL := hintlessQueryWordLaw (r := r) (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B
    let sim := hintlessSimQueryWord (n κ) (w κ) (m κ) (Q κ) c
    let ctSamp := hintlessExactCtSamp (n κ) (m κ) (Q κ)
    let term (strat :
        AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries) :
        ℝ≥0 :=
      ∑ t : Fin numQueries,
        let mlweD := hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries strat qL sim Adv t
        let lweD := hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries strat qL sim ctSamp
          Adv t
        4 * (ModuleLWE.advantage (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
              (hintlessRLWEErrorLaw (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ)) (mlweMaskNonzeroA mlweD) +
            (n κ : ℝ≥0) * ModuleLWE.advantage
              (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
              (hintlessRLWEErrorLaw (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ))
              (mlweZeroSecretHybridDist (η_rlwe κ) mlweD)) +
        4 * (LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
              (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ)) (lweMaskNonzeroCRS lweD) +
            ∑ j : Fin c, LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
              (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ))
              (lweZeroSecretHybridDist (η κ) lweD j))
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).multiQueryAdvantage κ D numQueries
        strat₀ strat₁ Adv ≤ term strat₀ + term strat₁ := by
  intro qL sim ctSamp term
  unfold OfflineOnlineCPIR.multiQueryAdvantage
  refine (Game.advantage_triangle _
    ((ProbComp.eval ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).idealMultiQueryView
      κ D numQueries (fun _ => sim))).bind fun v => ProbComp.eval (Adv v)) _).trans
    (add_le_add
      (hintlessPIROfflineOnline_ideal_advantage_le n w η m Q η_rlwe r c B κ numQueries D strat₀ Adv)
      ?_)
  rw [Game.advantage_comm]
  exact hintlessPIROfflineOnline_ideal_advantage_le n w η m Q η_rlwe r c B κ numQueries D strat₁ Adv

/-! ### 4. Asymptotic Uniform Strict-PPT Multi-Query Adaptive Privacy -/

private structure HintlessPPTHyps (n w η m Q η_rlwe : ℕ → ℕ) : Prop where
  hn : ComputableInPolyTime n encUnary encUnary
  hw : ComputableInPolyTime w encUnary encUnary
  hη : ComputableInPolyTime η encUnary encUnary
  hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary
  hQ : ComputableInPolyTime Q encUnary encNat
  hη_rlwe : ComputableInPolyTime η_rlwe encUnary encUnary

section MLWEPPTWrappers

private def isZeroMLWEMatrixWord (sw : List Bool) : Bool :=
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode sw
  let mat := (Decoder.list (Decoder.list Decoder.nat)).decode p.1
  mat.all fun row => row.all fun x => decide (x = 0)

private theorem isZeroMLWEMatrixWord_encodeSample {n d Q : ℕ} [NeZero Q]
    (A : _root_.Matrix (Fin n) (Fin 1) (Fin d → ZMod Q)) (b : Fin n → Fin d → ZMod Q) :
    isZeroMLWEMatrixWord (ModuleLWE.encodeSample (A, b)) = decide (A = 0) := by
  unfold isZeroMLWEMatrixWord ModuleLWE.encodeSample ModuleSIS.encodeMatrix SIS.encodeMatrix
  simp only [Decoder.decode_enc]
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_ofFn, decide_eq_true_eq, forall_exists_index,
    forall_apply_eq_imp_iff]
  constructor
  · intro h
    refine expandModuleMatrix_injective ?_
    ext i j
    refine ZMod.val_injective Q ?_
    rw [show expandModuleMatrix (0 : _root_.Matrix (Fin n) (Fin 1) (Fin d → ZMod Q)) i j = 0 by
      simp [expandModuleMatrix, rotMatrix], ZMod.val_zero]
    exact h i j
  · rintro rfl i j
    simp [expandModuleMatrix, rotMatrix]

private theorem isPPT_mlweMaskNonzeroA {n m Q : ℕ → ℕ} [∀ κ, NeZero (Q κ)]
    {D : ModuleLWE.Distinguisher n (fun _ => 1) (fun κ => 2 ^ m κ) Q}
    (hD : ModuleLWE.Distinguisher.IsPPT D)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat) :
    ModuleLWE.Distinguisher.IsPPT (m := n) (d := fun _ => 1) (n := fun κ => 2 ^ m κ) (q := Q)
      (fun κ => mlweMaskNonzeroA (D κ)) := by
  obtain ⟨W, hW, hWD⟩ := hD.exists_bool_factor (words := encProd encUnary encBits)
    (toWords := ModuleLWE.Input.words) (fun _ => rfl)
  let wordD : Crypto.Distinguisher := fun κ sw =>
    if decide (0 < n κ) && decide (1 < Q κ) && isZeroMLWEMatrixWord sw then pure false
    else W (κ, sw)
  have hwordD : IsPPT encBool wordD := by
    realize_ppt [wordD, isZeroMLWEMatrixWord]
  refine (hwordD.on.preprocess (prepare := ModuleLWE.Input.words) (.of_eq fun _ => rfl)).congr
    fun x => ?_
  dsimp only [wordD, mlweMaskNonzeroA, ModuleLWE.Input.words]
  rw [isZeroMLWEMatrixWord_encodeSample]
  by_cases h : 0 < n x.secParam ∧ 1 < Q x.secParam ∧ x.matrix = 0
  · rcases h with ⟨hn', hQ', hA⟩
    simp [hn', hQ', hA]
  · have hbool : (decide (0 < n x.secParam) && decide (1 < Q x.secParam) &&
        decide (x.matrix = 0)) = false := by
      cases h1 : decide (0 < n x.secParam) <;> cases h2 : decide (1 < Q x.secParam) <;>
        cases h3 : decide (x.matrix = 0) <;> simp_all
    rw [hbool, ite_eq_right Bool.false_ne_true, ite_eq_right h]
    exact congrArg ProbComp.eval (hWD x).symm

private noncomputable def mlweZeroSecretHybridDistApprox {n m Q : ℕ} (η_rlwe prec : ℕ)
    (D : _root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q) →
      (Fin n → Fin (2 ^ m) → ZMod Q) → ProbComp Bool)
    (A_r : _root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q))
    (b_r : Fin n → Fin (2 ^ m) → ZMod Q) : ProbComp Bool :=
  if h : 0 < n then
    if A_r ⟨0, h⟩ 0 = 0 then do
      let jNat ← ProbComp.sampleModNat (n.size + prec) n
      let aList ← sampleApproxMatList n (2 ^ m) Q prec
      let uList ← sampleApproxMatList n (2 ^ m) Q prec
      let e_r ← OracleComp.replicateFin n
        (OracleComp.replicateFin (2 ^ m) (ProbComp.sampleCenteredBinomial η_rlwe))
      let j : Fin n := ⟨jNat % n, Nat.mod_lt jNat h⟩
      let A_r' : _root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q) :=
        _root_.Matrix.of fun k _ => decodeMatList n (2 ^ m) Q aList k
      let v : Fin n → Fin (2 ^ m) → ZMod Q := fun k =>
        if k.val < j.val then decodeMatList n (2 ^ m) Q uList k
        else if k = j then b_r ⟨0, h⟩
        else fun t => (e_r k t : ZMod Q)
      mlweMaskNonzeroA D A_r' v
    else pure false
  else pure false

private theorem closeTo_mlweZeroSecretHybridDist_approx {n m Q : ℕ} [NeZero Q] (η_rlwe prec : ℕ)
    (D : _root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q) →
      (Fin n → Fin (2 ^ m) → ZMod Q) → ProbComp Bool)
    (A_r : _root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q))
    (b_r : Fin n → Fin (2 ^ m) → ZMod Q) :
    CloseTo
      (ProbComp.eval (mlweZeroSecretHybridDist η_rlwe D A_r b_r))
      (ProbComp.eval (mlweZeroSecretHybridDistApprox η_rlwe prec D A_r b_r))
      ((((1 + 2 * n * 2 ^ m : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec : ℝ≥0)) := by
  cases n with
  | zero =>
    simp only [mlweZeroSecretHybridDist, mlweZeroSecretHybridDistApprox, lt_irrefl, ↓reduceDIte]
    exact (CloseTo.refl _).mono bot_le
  | succ k =>
    by_cases hA : A_r ⟨0, Nat.succ_pos k⟩ 0 = 0
    · have hj : CloseTo (PMF.uniformOfFintype (Fin (k + 1)))
          ((ProbComp.eval (ProbComp.sampleModNat ((k + 1).size + prec) (k + 1))).map
            fun jNat => (⟨jNat % (k + 1), Nat.mod_lt jNat (Nat.succ_pos k)⟩ : Fin (k + 1)))
          ((1 : ℝ≥0) / (2 : ℝ≥0) ^ prec) := by
        refine ((show ((Nat.cast : ℕ → ZMod (k + 1)) =
            fun jNat => (⟨jNat % (k + 1), Nat.mod_lt jNat (Nat.succ_pos k)⟩ : Fin (k + 1))) from
          funext fun jNat => Fin.ext (ZMod.val_natCast (k + 1) jNat)) ▸
            closeTo_uniform_sampleModNat_residue (k + 1) prec).mono (by simp)
      let eM : (Fin (k + 1) → Fin (2 ^ m) → ZMod Q) ≃
          _root_.Matrix (Fin (k + 1)) (Fin 1) (Fin (2 ^ m) → ZMod Q) :=
        Equiv.piCongrRight fun _ => (Equiv.funUnique (Fin 1) (Fin (2 ^ m) → ZMod Q)).symm
      have ha : CloseTo (PMF.uniformOfFintype _)
          ((ProbComp.eval (sampleApproxMatList (k + 1) (2 ^ m) Q prec)).map
            fun aList => eM (decodeMatList (k + 1) (2 ^ m) Q aList))
          ((((k + 1) * 2 ^ m : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec : ℝ≥0) := by
        have h := (closeTo_decodeMatList_replicate (k + 1) (2 ^ m) Q prec).symm.map eM
        rwa [PMF.uniformOfFintype_map_equiv, PMF.map_comp] at h
      have hu := (closeTo_decodeMatList_replicate (k + 1) (2 ^ m) Q prec).symm
      simp only [mlweZeroSecretHybridDist, mlweZeroSecretHybridDistApprox, Nat.succ_pos,
        ↓reduceDIte, hA, ↓reduceIte, ProbComp.eval_uniform, pmf_norm]
      have hstep := hj.bind fun j _ => ha.bind fun A_r' _ => hu.bind fun u_r _ =>
        CloseTo.refl ((ProbComp.eval (OracleComp.replicateFin (k + 1) (OracleComp.replicateFin
          (2 ^ m) (ProbComp.sampleCenteredBinomial η_rlwe)))).bind fun e_r =>
            ProbComp.eval (mlweMaskNonzeroA D A_r' fun i =>
              if i.val < j.val then u_r i else if i = j then b_r ⟨0, Nat.succ_pos k⟩
              else fun t => (e_r i t : ZMod Q)))
      simp only [PMF.bind_map, Function.comp_def, eM] at hstep
      refine hstep.mono ?_
      rw [add_zero, ← ENNReal.coe_pow, ← ENNReal.coe_div (pow_ne_zero _ two_ne_zero),
        ← ENNReal.coe_add, ← ENNReal.coe_add]
      refine ENNReal.coe_le_coe.mpr (le_of_eq ?_)
      rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_one_add,
        show 1 + ((k + 1) * 2 ^ m + (k + 1) * 2 ^ m) = 1 + 2 * (k + 1) * 2 ^ m by ring]
    · simp only [mlweZeroSecretHybridDist, mlweZeroSecretHybridDistApprox, Nat.succ_pos,
        ↓reduceDIte, hA, ↓reduceIte]
      exact (CloseTo.refl _).mono bot_le

private theorem advantage_mlweZeroSecretHybridDist_approx_le {n m Q : ℕ} [NeZero Q]
    (η_rlwe prec : ℕ)
    (D : _root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q) →
      (Fin n → Fin (2 ^ m) → ZMod Q) → ProbComp Bool) :
    ModuleLWE.advantage (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m) → ZMod Q))
        (hintlessRLWEErrorLaw n (2 ^ m) Q η_rlwe) (mlweZeroSecretHybridDist η_rlwe D) ≤
      ModuleLWE.advantage (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m) → ZMod Q))
        (hintlessRLWEErrorLaw n (2 ^ m) Q η_rlwe) (mlweZeroSecretHybridDistApprox η_rlwe prec D) +
      2 * ((((1 + 2 * n * 2 ^ m : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec : ℝ≥0)) := by
  unfold ModuleLWE.advantage
  let sμ := PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m) → ZMod Q)
  game_trans [ModuleLWE.realGame sμ (hintlessRLWEErrorLaw n (2 ^ m) Q η_rlwe)
      (mlweZeroSecretHybridDistApprox η_rlwe prec D),
    ModuleLWE.randomGame (mlweZeroSecretHybridDistApprox η_rlwe prec D)] using [_, le_rfl, _]
  · simp only [ModuleLWE.realGame, ModuleLWE.eval_realExperiment, pmf_norm]
    peel_binds _ _ A_r
    exact Game.closeTo_iff_advantage_le.mp (closeTo_mlweZeroSecretHybridDist_approx _ _ D A_r _)
  · simp only [ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment, pmf_norm]
    peel_binds A_r b_r
    exact Game.closeTo_iff_advantage_le.mp
      (closeTo_mlweZeroSecretHybridDist_approx _ _ D A_r b_r).symm
  · exact le_of_eq (by ring)

private theorem isPPT_mlweZeroSecretHybridDistApprox {n m Q η_rlwe : ℕ → ℕ} [∀ κ, NeZero (Q κ)]
    {D : ModuleLWE.Distinguisher n (fun _ => 1) (fun κ => 2 ^ m κ) Q}
    (hD : ModuleLWE.Distinguisher.IsPPT D)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat)
    (hη_rlwe : ComputableInPolyTime η_rlwe encUnary encUnary) :
    ModuleLWE.Distinguisher.IsPPT (m := n) (d := fun _ => 1) (n := fun κ => 2 ^ m κ) (q := Q)
      (fun κ => mlweZeroSecretHybridDistApprox (η_rlwe κ) κ (D κ)) := by
  obtain ⟨W, hW, hWM⟩ := (isPPT_mlweMaskNonzeroA hD hn hQ).exists_bool_factor
    (words := encProd encUnary encBits) (toWords := ModuleLWE.Input.words) (fun _ => rfl)
  let wordD : Crypto.Distinguisher := fun κ sw =>
    if decide (0 < n κ) && isZeroMLWERow0Word (2 ^ m κ) sw then do
      let jNat ← ProbComp.sampleModNat ((n κ).size + κ) (n κ)
      let aList ← sampleApproxMatList (n κ) (2 ^ m κ) (Q κ) κ
      let uList ← sampleApproxMatList (n κ) (2 ^ m κ) (Q κ) κ
      let eList ← OracleComp.replicate (n κ)
        (OracleComp.replicate (2 ^ m κ) (ProbComp.sampleCenteredBinomial (η_rlwe κ)))
      W (κ, buildHybridMLWESampleWord (n κ) (2 ^ m κ) (Q κ) jNat aList uList sw eList)
    else pure false
  refine ((show IsPPT encBool wordD by
    have _ := ComputableInPolyTime.unary_to_binary.comp hn
    have _ := ComputableInPolyTime.sampleCenteredBinomial hη_rlwe
    realize_ppt [wordD, isZeroMLWERow0Word]).on.preprocess (prepare := ModuleLWE.Input.words)
      (.of_eq fun _ => rfl)).congr fun ⟨κ, A_r, b_r⟩ => ?_
  by_cases hn' : 0 < n κ
  · simp only [wordD, mlweZeroSecretHybridDistApprox, ModuleLWE.Input.words, hn', decide_true,
      Bool.true_and, isZeroMLWERow0Word_encodeSample hn', decide_eq_true_eq, ↓reduceDIte]
    split_ifs with hA
    · simp only [← OracleComp.map_ofFn_replicateFin,
        ProbComp.eval_replicateFin_map_coords (n κ) _ List.ofFn, pmf_norm]
      peel_binds jNat aL uL e_r
      exact buildHybridMLWESampleWord_eq hn' jNat A_r b_r aL uL e_r ▸
        congrArg ProbComp.eval (hWM ⟨κ, _, _⟩).symm
    · rfl
  · simp [wordD, mlweZeroSecretHybridDistApprox, ModuleLWE.Input.words, hn']

end MLWEPPTWrappers

section AsymptoticStep

variable {n w η m Q η_rlwe : ℕ → ℕ} {r c B numQueries : ℕ}

private noncomputable def hintlessStepMLWEDistApprox [∀ κ, NeZero (Q κ)] (κ : ℕ)
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
    (qLawTail : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      Fin r × Fin c → ProbComp (List Bool))
    (sim : ProbComp (List Bool))
    (Adv : ServerView
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool)
    (t : Fin numQueries)
    (A_r : _root_.Matrix (Fin (n κ)) (Fin 1) (Fin (2 ^ m κ) → ZMod (Q κ)))
    (b_r : Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)) : ProbComp Bool := do
  let aWord ← sampleApproxNonzeroBits (c * n κ * w κ) κ
  let A := Cslib.Matrix.ofBinary c (n κ) (w κ) aWord
  let hist ← OfflineOnlineCPIR.runIdealLoop sim t.val
  let idx_t := strat.choose t A [] [] hist
  let sWord ← sampleApproxNonzeroBits (n κ * w κ) κ
  let s := LWE.decodeSecret (n κ) (w κ) sWord
  let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial (η κ))
  let q_t := serializeHintlessQueryFixed
    (P := { r := r, c := c, n := n κ, B := B, w := w κ, m := m κ, Q := Q κ })
    ⟨simplePIROnlineQuery B A s e idx_t.2,
      moduleLWEPairToRLWECtVecOf (w κ) (fun k => (s k).valMinAbs) (A_r, b_r)⟩
  let qs ← OfflineOnlineCPIR.runStatelessSuffix
    (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B) A [] [] strat
    (qLawTail A) (t.val + 1) (numQueries - (t.val + 1)) (by omega) (Fin.snoc hist q_t)
  Adv ⟨A, [], [], fun k => qs (Fin.cast (by omega) k)⟩

private theorem closeTo_hintlessStepMLWEDist_approx [∀ κ, NeZero (Q κ)] {κ : ℕ}
    {strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries}
    {qLawTail : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      Fin r × Fin c → ProbComp (List Bool)}
    {sim : ProbComp (List Bool)}
    {Adv : ServerView
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool}
    {t : Fin numQueries}
    (A_r : _root_.Matrix (Fin (n κ)) (Fin 1) (Fin (2 ^ m κ) → ZMod (Q κ)))
    (b_r : Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)) :
    CloseTo
      (ProbComp.eval (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries strat qLawTail sim
        Adv t A_r b_r))
      (ProbComp.eval (hintlessStepMLWEDistApprox (n := n) (w := w) (η := η) (m := m) (Q := Q)
        (η_rlwe := η_rlwe) (r := r) (c := c) (B := B) κ strat qLawTail sim Adv t A_r b_r))
      ((2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹ ^ κ)) := by
  simp only [hintlessStepMLWEDist, hintlessStepMLWEDistApprox, pmf_norm]
  let body (A : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)))
      (hist : Fin t.val → List Bool) (s : Fin (n κ) → ZMod (2 ^ w κ)) : PMF Bool :=
    (ProbComp.eval (OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial (η κ)))).bind
      fun e =>
        let q_t := serializeHintlessQueryFixed (P := hintlessParams n w m Q r c B κ)
          ⟨simplePIROnlineQuery B A s e (strat.choose t A [] [] hist).2,
            moduleLWEPairToRLWECtVecOf (w κ) (fun k => (s k).valMinAbs) (A_r, b_r)⟩
        (ProbComp.eval (OfflineOnlineCPIR.runStatelessSuffix
          (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B) A [] [] strat (qLawTail A)
          (t.val + 1) (numQueries - (t.val + 1)) (by omega) (Fin.snoc hist q_t))).bind fun qs =>
          ProbComp.eval (Adv ⟨A, [], [], fun k => qs (Fin.cast (by omega) k)⟩)
  have hstep := (closeTo_ofBinary_sampleApproxNonzeroBits c (n κ) (w κ) κ).symm.bind fun A _ =>
    CloseTo.bind_right (ProbComp.eval (OfflineOnlineCPIR.runIdealLoop sim t.val)) fun hist _ =>
      (closeTo_decodeSecret_sampleApproxNonzeroBits (n κ) (w κ) κ).symm.bind fun s _ =>
        CloseTo.refl (body A hist s)
  simp only [body, PMF.bind_map, Function.comp_def] at hstep
  exact hstep.mono (by
    simp only [add_zero, ← ENNReal.coe_pow, ← two_mul, ENNReal.coe_ofNat]
    exact le_rfl)

private theorem isPPT_hintlessSuffixTail (encIdx : Fin r × Fin c ↪ List Bool)
    (hp : HintlessPPTHyps n w η m Q η_rlwe)
    {fs : (k : Fin numQueries) →
      ℕ × List Bool × List Bool × List Bool × List (List Bool) → Fin r × Fin c}
    (hfs : ∀ k, ComputableInPolyTime (fs k) OfflineOnlineCPIR.encAdaptiveInput encIdx)
    (t : Fin numQueries) :
    IsPPTOn OfflineOnlineCPIR.encAdaptiveInput (encList encBits) (fun p =>
      OfflineOnlineCPIR.runStatelessSuffixList (hintlessQueryWordSamp n w η m Q η_rlwe r c B)
        (List.ofFn fun u : Fin (numQueries - (t.val + 1)) => fs ⟨t.val + 1 + u.val, by omega⟩)
        p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :=
  OfflineOnlineCPIR.isPPT_runStatelessSuffixList
    (qWordSamp := hintlessQueryWordSamp n w η m Q η_rlwe r c B)
    (isPPT_hintlessQueryWordSamp encIdx hp.hn hp.hw hp.hη hp.hd hp.hQ hp.hη_rlwe) _
    fun _ hf => by
      obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hf
      exact hfs _

private noncomputable def hintlessStepRunWord
    (n w η m Q η_rlwe : ℕ → ℕ) (r c B numQueries : ℕ)
    (fs : (k : Fin numQueries) →
      ℕ × List Bool × List Bool × List Bool × List (List Bool) → Fin r × Fin c)
    (t : Fin numQueries) (Adv : Crypto.Distinguisher)
    (qSlot : ℕ → List Bool → List Bool → ℕ → ProbComp (List Bool))
    (κ : ℕ) (crsWord auxWord : List Bool) : ProbComp Bool := do
  let hist ← OracleComp.replicate t.val
    (hintlessSimQueryWordSamp (n κ) (w κ) (m κ) (Q κ) c κ)
  let q_t ← qSlot κ crsWord auxWord (gridColVal (fs t (κ, crsWord, [], [], hist)))
  let tailFs := List.ofFn fun u : Fin (numQueries - (t.val + 1)) =>
    fs ⟨t.val + 1 + u.val, by omega⟩
  let qs ← OfflineOnlineCPIR.runStatelessSuffixList
    (hintlessQueryWordSamp n w η m Q η_rlwe r c B)
    tailFs κ crsWord [] [] (hist ++ [q_t])
  Adv κ (OfflineOnlineCPIR.encServerViewWords (crsWord, [], [], qs))

private theorem isPPTOn_hintlessStepRunWord (encIdx : Fin r × Fin c ↪ List Bool)
    (hp : HintlessPPTHyps n w η m Q η_rlwe)
    {fs : (k : Fin numQueries) →
      ℕ × List Bool × List Bool × List Bool × List (List Bool) → Fin r × Fin c}
    (hfs : ∀ k, ComputableInPolyTime (fs k) OfflineOnlineCPIR.encAdaptiveInput encIdx)
    (t : Fin numQueries) {Adv : Crypto.Distinguisher} (hAdv : IsPPT encBool Adv)
    {qSlot : ℕ → List Bool → List Bool → ℕ → ProbComp (List Bool)}
    (hq : IsPPTOn (encProd encUnary (encProd encBits (encProd encBits encUnary))) encBits
      (fun p => qSlot p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    IsPPTOn (encProd encUnary (encProd encBits encBits)) encBool
      (fun p => hintlessStepRunWord n w η m Q η_rlwe r c B numQueries fs t Adv qSlot
        p.1 p.2.1 p.2.2) := by
  have hsim := isPPT_hintlessSimQueryWordSamp c hp.hn hp.hw hp.hd hp.hQ
  have htail := isPPT_hintlessSuffixTail (B := B) encIdx hp hfs t
  have hft := hfs t
  unfold OfflineOnlineCPIR.encAdaptiveInput at hft htail
  realize_ppt [hintlessStepRunWord, OfflineOnlineCPIR.encServerViewWords]

private theorem eval_hintlessStepRunWord_eq [∀ κ, NeZero (Q κ)] {κ : ℕ}
    {strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries}
    {fs : (k : Fin numQueries) →
      ℕ × List Bool × List Bool × List Bool × List (List Bool) → Fin r × Fin c}
    (hfs : ∀ k (A : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)))
      (setupWire hintWire : List Bool) (hist : Fin k.val → List Bool),
      fs k (κ, Cslib.Matrix.toBinary A, setupWire, hintWire, List.ofFn hist) =
        strat.choose k A setupWire hintWire hist)
    (t : Fin numQueries) (Adv : Crypto.Distinguisher)
    (A : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ))) (auxWord : List Bool)
    (qSlot : ℕ → List Bool → List Bool → ℕ → ProbComp (List Bool)) :
    ProbComp.eval (hintlessStepRunWord n w η m Q η_rlwe r c B numQueries fs t Adv qSlot κ
        (Cslib.Matrix.toBinary A) auxWord) =
      (ProbComp.eval (OfflineOnlineCPIR.runIdealLoop
          (hintlessApproxSimQueryWord (n κ) (w κ) (m κ) (Q κ) c κ) t.val)).bind fun hist =>
        (ProbComp.eval (qSlot κ (Cslib.Matrix.toBinary A) auxWord
          (strat.choose t A [] [] hist).2.val)).bind fun q_t =>
          (ProbComp.eval (OfflineOnlineCPIR.runStatelessSuffix
            (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B) A [] [] strat
            (hintlessApproxQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B κ A)
            (t.val + 1) (numQueries - (t.val + 1)) (by omega) (Fin.snoc hist q_t))).bind fun qs =>
            ProbComp.eval (Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView
              (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B) (Q := numQueries)
              (fun κ => Cslib.Matrix.encBinary c (n κ) (w κ))
              ⟨A, [], [], fun k => qs (Fin.cast (Nat.add_sub_of_le (Nat.succ_le_of_lt t.isLt)).symm
                k)⟩)) := by
  have hQeq : t.val + 1 + (numQueries - (t.val + 1)) = numQueries := by omega
  simp only [hintlessStepRunWord, gridColVal, rhl_inline,
    OfflineOnlineCPIR.eval_replicate_eq_ofFn_runIdealLoop_of_eq
      (eval_hintlessSimQueryWordSamp_eq (n κ) (w κ) (m κ) (Q κ) c κ)]
  refine congrArg (PMF.bind _) (funext fun hist => ?_)
  rw [hfs t A [] [] hist]
  refine congrArg (PMF.bind _) (funext fun q_t => ?_)
  rw [show List.ofFn hist ++ [q_t] = List.ofFn (Fin.snoc hist q_t) by
      rw [List.ofFn_succ_last]
      simp only [Fin.snoc_castSucc, Fin.snoc_last],
    OfflineOnlineCPIR.eval_runStatelessSuffixList_eq_ofFn_cast
      (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B) (crs := A)
      (crsWord := Cslib.Matrix.toBinary A) (hintWire := [])
      (fun i => eval_hintlessQueryWordSamp_eq A i) (fun k h => hfs k A [] [] h)
      (t.val + 1) (numQueries - (t.val + 1)) hQeq _, PMF.bind_map]
  rfl

/-- Direct efficiency witness for `hintlessStepMLWEDistApprox`. -/
private theorem isPPT_hintlessStepMLWEDist [∀ κ, NeZero (Q κ)]
    (encIdx : Fin r × Fin c ↪ List Bool) (hp : HintlessPPTHyps n w η m Q η_rlwe)
    (strat : ∀ κ, AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ
      numQueries)
    (hstrat : OfflineOnlineCPIR.AdaptiveQueryStrategy.IsPolyTime
      (fun κ => Cslib.Matrix.encBinary c (n κ) (w κ)) encIdx strat)
    (t : Fin numQueries) (Adv : Crypto.Distinguisher) (hAdv : IsPPT encBool Adv) :
    ModuleLWE.Distinguisher.IsPPT (m := n) (d := fun _ => 1) (n := fun κ => 2 ^ m κ) (q := Q)
      (fun κ => hintlessStepMLWEDistApprox (n := n) (w := w) (η := η) (m := m) (Q := Q)
        (η_rlwe := η_rlwe) (r := r) (c := c) (B := B) κ (strat κ)
        (hintlessApproxQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B κ)
        (hintlessApproxSimQueryWord (n κ) (w κ) (m κ) (Q κ) c κ)
        (fun v => Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView
          (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B)
          (fun κ => Cslib.Matrix.encBinary c (n κ) (w κ)) v)) t) := by
  choose fs hfs_pt hfs_eq using hstrat
  have ⟨hn, hw, hη, hd, hQ, _⟩ := hp
  let qSlot (κ : ℕ) (crsW sw : List Bool) (col : ℕ) : ProbComp (List Bool) := do
    let sW ← sampleApproxNonzeroBits (n κ * w κ) κ
    let eL ← OracleComp.replicate c (ProbComp.sampleCenteredBinomial (η κ))
    return computeSimplePIRQueryWord (n κ) (w κ) c B col crsW sW eL ++
      extractCenteredRLWECtVecFixed (n κ) (2 ^ m κ) (w κ) (Q κ) sW sw
  refine ((show IsPPT encBool (fun κ sw => do
      let crsW ← sampleApproxNonzeroBits (c * n κ * w κ) κ
      hintlessStepRunWord n w η m Q η_rlwe r c B numQueries fs t Adv qSlot κ crsW sw) by
    have _ := isPPTOn_hintlessStepRunWord (B := B) encIdx hp hfs_pt t hAdv (qSlot := qSlot) <| by
      have _ := ComputableInPolyTime.sampleCenteredBinomial hη
      realize_ppt [qSlot]
    realize_ppt).on.preprocess (prepare := ModuleLWE.Input.words) (.of_eq fun _ => rfl)).congr
      fun ⟨κ, A_r, b_r⟩ => ?_
  simp only [hintlessStepMLWEDistApprox, ModuleLWE.Input.words]
  peel_binds aW
  rw [← Cslib.Matrix.toBinary_ofBinary (length_of_mem_support_sampleApproxNonzeroBits aW_mem),
    eval_hintlessStepRunWord_eq (fun k => hfs_eq k κ)]
  simp only [qSlot, ← OracleComp.map_ofFn_replicateFin, computeSimplePIRQueryWord_eq,
    LWE.serializeSecret, extractCenteredRLWECtVecFixed_encodeSample, serializeHintlessQueryFixed,
    Cslib.Matrix.ofBinary_toBinary, rhl_inline]
  rfl

/-- Direct efficiency witness for `hintlessStepLWEDist`. -/
private theorem isPPT_hintlessStepLWEDist [∀ κ, NeZero (Q κ)]
    (encIdx : Fin r × Fin c ↪ List Bool) (hp : HintlessPPTHyps n w η m Q η_rlwe)
    (strat : ∀ κ, AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ
      numQueries)
    (hstrat : OfflineOnlineCPIR.AdaptiveQueryStrategy.IsPolyTime
      (fun κ => Cslib.Matrix.encBinary c (n κ) (w κ)) encIdx strat)
    (t : Fin numQueries) (Adv : Crypto.Distinguisher) (hAdv : IsPPT encBool Adv) :
    LWE.Distinguisher.IsPPT (n := n) (m := fun _ => c) (w := w)
      (fun κ => hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries (strat κ)
        (hintlessApproxQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B κ)
        (hintlessApproxSimQueryWord (n κ) (w κ) (m κ) (Q κ) c κ)
        (sampleApproxRLWECtVecFixed (n κ) (2 ^ m κ) (Q κ) κ)
        (fun v => Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView
          (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B)
          (fun κ => Cslib.Matrix.encBinary c (n κ) (w κ)) v)) t) := by
  choose fs hfs_pt hfs_eq using hstrat
  have ⟨hn, hw, _, hd, hQ, _⟩ := hp
  let qSlot (κ : ℕ) (_ matW : List Bool) (col : ℕ) :=
    (extractSimplePIRQueryWord c (n κ) (w κ) B col matW ++ ·) <$>
      sampleApproxRLWECtVecFixed (n κ) (2 ^ m κ) (Q κ) κ
  refine ((show IsPPT encBool (fun κ matW => hintlessStepRunWord n w η m Q η_rlwe r c B numQueries
      fs t Adv qSlot κ (extractSimplePIRCRSWord c (n κ) (w κ) matW) matW) by
    have _ := isPPTOn_hintlessStepRunWord (B := B) encIdx hp hfs_pt t hAdv (qSlot := qSlot) <| by
      have _ := (isPPTOn_sampleApproxRLWECtVecFixed hn hd hQ).preprocess
        (ComputableInPolyTime.fst encUnary (encProd encBits (encProd encBits encUnary)))
      realize_ppt [qSlot]
    realize_ppt).on.preprocess (prepare := LWE.Input.words) (.of_eq fun _ => rfl)).congr
      fun ⟨κ, A, b⟩ => ?_
  simp only [LWE.Input.words, hintlessStepLWEDist, extractSimplePIRCRSWord_eq, qSlot,
    eval_hintlessStepRunWord_eq (fun k => hfs_eq k κ), extractSimplePIRQueryWord_eq, rhl_inline]

private theorem hintlessStep_approx_advantage_le [∀ κ, NeZero (Q κ)] {κ : ℕ}
    {D : Fin r × Fin c → Fin (2 ^ B)}
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
    (Adv : ServerView
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool)
    (t : Fin numQueries) :
    let sim := hintlessApproxSimQueryWord (n κ) (w κ) (m κ) (Q κ) c κ
    let aqL := hintlessApproxQueryWordLaw (r := r) (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B κ
    let mlweDA := hintlessStepMLWEDistApprox (n := n) (w := w) (η := η) (m := m) (Q := Q)
      (η_rlwe := η_rlwe) (r := r) (c := c) (B := B) κ strat aqL sim Adv t
    let lweD := hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries strat aqL sim
      (sampleApproxRLWECtVecFixed (n κ) (2 ^ m κ) (Q κ) κ) Adv t
    let eps1 : ℝ≥0 := (((numQueries - (t.val + 1)) * (κ * (1 + n κ) * 2 ^ m κ + 3) : ℕ) : ℝ≥0) /
      (2 : ℝ≥0) ^ κ
    let eps2 : ℝ≥0 := ((((κ + 1) * n κ * 2 ^ m κ + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0)
    let epsA : ℝ≥0 := 2 * ((2 : ℝ≥0)⁻¹ ^ κ)
    let epsM : ℝ≥0 := (((1 + 2 * n κ * 2 ^ m κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0)
    Game.advantage
        ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries strat
          (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B) (fun _ => sim)
          Adv t false)
        ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries strat
          (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B) (fun _ => sim)
          Adv t true) ≤
      eps1 + epsA +
        4 * (ModuleLWE.advantage (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
              (hintlessRLWEErrorLaw (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ)) (mlweMaskNonzeroA mlweDA) +
            (n κ : ℝ≥0) * (ModuleLWE.advantage
              (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
              (hintlessRLWEErrorLaw (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ))
              (mlweZeroSecretHybridDistApprox (η_rlwe κ) κ mlweDA) + 2 * epsM)) +
        epsA + eps2 +
        Game.advantage (lweNonzeroReal c (n κ) (w κ) (η κ) lweD)
          (lweNonzeroRand c (n κ) (w κ) lweD) +
        eps1 := by
  intro sim aqL mlweDA lweD eps1 eps2 epsA epsM
  have htail A hist : CloseTo _ _ (eps1 : ℝ≥0∞) :=
    (OfflineOnlineCPIR.closeTo_runStatelessSuffix_approx A [] [] strat _ (aqL A)
      (closeTo_hintlessQueryWordLaw_approx _ _ _ _ _ _ _ _ _ A) (t.val + 1)
      (numQueries - (t.val + 1)) (by omega) hist).mono (by simp [eps1, mul_div_assoc])
  let mlweD := hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries strat aqL sim Adv t
  let mR := mlweNonzeroReal (n κ) (m κ) (Q κ) (η_rlwe κ)
  let mU := mlweNonzeroRand (n κ) (m κ) (Q κ)
  game_trans [mR mlweD, mR mlweDA, mU mlweDA, mU mlweD,
    lweNonzeroReal c (n κ) (w κ) (η κ) lweD, lweNonzeroRand c (n κ) (w κ) lweD]
    using [_, _, _, _, _, le_rfl, _]
  · simp only [eval_hintless_step_mlweReal, mR, mlweNonzeroReal, mlweD, hintlessStepMLWEDist,
      rhl_inline]
    peel_binds _ _ _ A _ _ _
    exact Game.closeTo_iff_advantage_le.mp ((htail A _).bind_left _)
  · simp only [mR, mlweNonzeroReal, pmf_norm]
    peel_binds _ A_r _
    exact Game.closeTo_iff_advantage_le.mp (closeTo_hintlessStepMLWEDist_approx A_r _)
  · exact (advantage_mlwe_sampleNonzero_le (n κ) (m κ) (Q κ) (η_rlwe κ) mlweDA).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (advantage_mlweZeroSecretHybridDist_approx_le (η_rlwe κ) κ mlweDA) bot_le)) bot_le)
  · simp only [mU, mlweNonzeroRand, pmf_norm]
    peel_binds A_r b_r
    exact Game.closeTo_iff_advantage_le.mp (closeTo_hintlessStepMLWEDist_approx A_r b_r).symm
  · simp only [mU, mlweD, lweD, ← eval_hintlessStepMidGame_eq_mlweRandom,
      ← eval_hintlessStepMidGame_eq_lweReal, hintlessStepMidGame, ProbComp.eval_bind]
    peel_binds _ _ _ _
    exact Game.closeTo_iff_advantage_le.mp
      ((closeTo_exact_approxRLWECtVecFixed (n κ) (m κ) (Q κ) κ).bind_left _)
  · simp only [lweD, sim, hintlessApproxSimQueryWord,
      ← eval_hintless_step_lweRandom (D := D) strat Adv t _, OfflineOnlineCPIR.hybridStepGame,
      hintlessPIROfflineOnline, ↓reduceIte, List.isEmpty_nil, rhl_inline]
    peel_binds A _ _
    exact Game.closeTo_iff_advantage_le.mp ((htail A _).symm.bind_left _)
  · exact le_rfl

end AsymptoticStep

/-- **Asymptotic uniform strict-PPT multi-query adaptive privacy of `hintlessPIROfflineOnline`**:
under `DecisionLWE` with `c` samples and centered-binomial noise `LWE.noiseLaw (w κ) (η κ)`, rank-1
`DecisionModuleLWE` with centered-binomial error `hintlessRLWEPolyNoise (2 ^ m κ) (Q κ) (η_rlwe κ)`,
and zero circular-security assumptions, `hintlessPIROfflineOnline` satisfies
`IsMultiQueryCompPrivate` for every fixed `(r, c, B)`, database `D`, query count `numQueries`, and
index encoding `encIdx`. -/
theorem isMultiQueryCompPrivate_hintlessPIROfflineOnline {n w η m Q η_rlwe : ℕ → ℕ}
    [∀ κ, NeZero (Q κ)] {r c B : ℕ} (encIdx : Fin r × Fin c ↪ List Bool)
    (hLWE : DecisionLWE n (fun _ => c) w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hMLWE : DecisionModuleLWE n (fun _ => 1) (fun κ => 2 ^ m κ) Q
      (fun κ => hintlessRLWEPolyNoise (2 ^ m κ) (Q κ) (η_rlwe κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat)
    (hη_rlwe : ComputableInPolyTime η_rlwe encUnary encUnary)
    (D : Fin r × Fin c → Fin (2 ^ B)) (numQueries : ℕ) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).IsMultiQueryCompPrivate
      (fun κ => Cslib.Matrix.encBinary c (n κ) (w κ)) encIdx D numQueries := by
  intro strat₀ strat₁ h0 h1 Adv hAdv
  let encCRS (κ : ℕ) := Cslib.Matrix.encBinary c (n κ) (w κ)
  let P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B
  let AdvV (κ : ℕ) (v : ServerView P κ numQueries) :=
    Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView (P := P) encCRS v)
  have hMLWE' := (decisionModuleLWE_iff_decisionModuleLWEWith _ _ _ _ _).mp hMLWE
  let g (strat : ∀ κ, AdaptiveQueryStrategy P κ numQueries) (κ : ℕ) (t : Fin numQueries) b :=
    P.hybridStepGame κ D numQueries (strat κ)
      (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
      (fun _ => hintlessApproxSimQueryWord (n κ) (w κ) (m κ) (Q κ) c κ) (AdvV κ) t b
  have hsum strat
      (hstrat : OfflineOnlineCPIR.AdaptiveQueryStrategy.IsPolyTime encCRS encIdx strat) :
      Negligible fun κ => ∑ t : Fin numQueries, Game.advantage (g strat κ t false)
        (g strat κ t true) := by
    rw [← Finset.sum_fn]
    refine Negligible.sum Finset.univ fun t _ => ?_
    have hMLWED := isPPT_hintlessStepMLWEDist encIdx ⟨hn, hw, hη, hd, hQ, hη_rlwe⟩ strat hstrat t
      Adv hAdv
    have _ := hMLWE' _ (isPPT_mlweMaskNonzeroA hMLWED hn hQ)
    have _ := hMLWE' _ (isPPT_mlweZeroSecretHybridDistApprox hMLWED hn hd hQ hη_rlwe)
    have _ := negligible_lwe_sampleNonzero hLWE hn hw hη
      (isPPT_hintlessStepLWEDist encIdx ⟨hn, hw, hη, hd, hQ, hη_rlwe⟩ strat hstrat t Adv hAdv)
    have hbound (κ : ℕ) := hintlessStep_approx_advantage_le (D := D) (strat κ) (AdvV κ) t
    dsimp only [g, AdvV, encCRS, P, lweNonzeroReal, lweNonzeroRand, hintlessRLWEErrorLaw,
      ModuleLWE.advantage] at *
    negligible using hbound
  refine negligible_of_le ((hsum strat₀ h0).add (hsum strat₁ h1)) fun κ => ?_
  simpa only [OfflineOnlineCPIR.multiQueryAdvantage, Pi.add_apply, g, AdvV, encCRS, P,
    distinguishingGame_eq_bind, rhl_inline] using OfflineOnlineCPIR.stateless_multiQueryAdvantage_le
      (hintlessPIROfflineOnline_stateless n w η m Q η_rlwe r c B κ)

end Cslib.Crypto.Protocols.PIR.Computational
