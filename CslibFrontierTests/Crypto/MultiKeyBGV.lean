/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.MultiKey.BGVNative

/-!
# Concrete Witnesses for Native Polytime Multi-Key Leveled BGV Evaluation

External-module computable checks, active 2-party (`n = 2`) witnesses, shared-wire DAG witnesses,
boundary checks, and guard-separation witnesses for
`CslibFrontier.Crypto.Computational.RLWE.MultiKey.BGVNative`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MultiKeyBGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.MultiKey

private def mkS : Fin 2 → Negacyclic ℤ 2 :=
  ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, -1]]

private def mkR : Fin 2 → Negacyclic ℤ 2 :=
  ![Negacyclic.ofCoeffs ![0, 1], Negacyclic.ofCoeffs ![-1, 0]]

private def mkM0 : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 1]
private def mkM1 : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]

private def mkMsgs : ℕ → Negacyclic (ZMod 3) 2
  | 0 => mkM0
  | _ => mkM1

private def mkErrs : ℕ → Negacyclic ℤ 2
  | 0 => Negacyclic.ofCoeffs ![1, 0]
  | _ => Negacyclic.ofCoeffs ![0, -1]

private def mkParams (q1 b ks : ℕ) (hmod : 127 ≡ q1 [MOD 3]) (hle : 127 ≤ q1)
    (hdec : q1 ≤ 2 ^ (ks * b)) : BGV.LeveledParams 2 3 1 where
  q := fun j => if j = 0 then 127 else q1
  b := fun _ => b
  ksLen := fun _ => ks
  freshBd := 4
  kskBd := 1
  secretBd := 1
  ht := by decide
  hq_pos j _ := by
    by_cases hj : j = 0
    · simp [hj]
    · simp [hj]
      omega
  hq_mono j hj := by
    have hj0 : j = 0 := by omega
    subst hj0
    simpa using hle
  hq_mod j hj := by
    have hj0 : j = 0 := by omega
    subst hj0
    simpa using hmod
  hq_decomp j _ := by
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte]
      calc 127 ≤ q1 := hle
        _ ≤ 2 ^ (ks * b) := hdec
    · simp only [hj, ↓reduceIte]
      exact hdec

private def mkEKey : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]

private def mkAPrime {q1 b ks : ℕ} (hmod : 127 ≡ q1 [MOD 3]) (hle : 127 ≤ q1)
    (hdec : q1 ≤ 2 ^ (ks * b)) :
    let P := mkParams q1 b ks hmod hle hdec
    ∀ j, Fin (P.ksLen j) → Negacyclic (ZMod (P.q j)) 2 :=
  let P := mkParams q1 b ks hmod hle hdec
  fun j k => Negacyclic.ofCoeffs ![((k.val + 7 : ℕ) : ZMod (P.q j)), 3]

private def mkA {q1 b ks : ℕ} (hmod : 127 ≡ q1 [MOD 3]) (hle : 127 ≤ q1)
    (hdec : q1 ≤ 2 ^ (ks * b)) :
    let P := mkParams q1 b ks hmod hle hdec
    ∀ j, Fin (P.ksLen j) → Negacyclic (ZMod (P.q j)) 2 :=
  let P := mkParams q1 b ks hmod hle hdec
  fun j k => Negacyclic.ofCoeffs ![((k.val + 5 : ℕ) : ZMod (P.q j)), 11]

private def mkRks {q1 b ks : ℕ} (hmod : 127 ≡ q1 [MOD 3]) (hle : 127 ≤ q1)
    (hdec : q1 ≤ 2 ^ (ks * b)) :
    let P := mkParams q1 b ks hmod hle hdec
    ∀ j, Fin 2 → MKRelinKey 2 (P.q j) (P.ksLen j) :=
  let P := mkParams q1 b ks hmod hle hdec
  let a := mkA hmod hle hdec
  let a' := mkAPrime hmod hle hdec
  fun j i =>
    { bVec := fun k => a j k * castPoly (mkS i) + castPoly ((3 : ℤ) • mkEKey)
      dVec := fun k => a j k * castPoly (mkR i) +
        (2 ^ (k.val * P.b j) : ZMod (P.q j)) • castPoly (mkS i) + castPoly ((3 : ℤ) • mkEKey)
      fVec := fun k => a' j k * castPoly (mkS i) +
        (2 ^ (k.val * P.b j) : ZMod (P.q j)) • castPoly (mkR i) + castPoly ((3 : ℤ) • mkEKey) }

private def mkCts {q1 b ks : ℕ} (hmod : 127 ≡ q1 [MOD 3]) (hle : 127 ≤ q1)
    (hdec : q1 ≤ 2 ^ (ks * b)) :
    ℕ → MKCiphertext 2 2 ((mkParams q1 b ks hmod hle hdec).q 1) :=
  fun idx =>
    if idx = 0 then
      MKCiphertext.ofSingle 0 ⟨Negacyclic.ofCoeffs ![17, 29],
        Negacyclic.ofCoeffs ![17, 29] * castPoly (mkS 0) +
          castPoly (centerLiftPoly mkM0 + (3 : ℤ) • mkErrs 0)⟩
    else
      MKCiphertext.ofSingle 1 ⟨Negacyclic.ofCoeffs ![23, 41],
        Negacyclic.ofCoeffs ![23, 41] * castPoly (mkS 1) +
          castPoly (centerLiftPoly mkM1 + (3 : ℤ) • mkErrs 1)⟩

private def mkESm : Fin 2 → Negacyclic ℤ 2 :=
  ![Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, -1]]

private def mkCircuit : BGV.Circuit 2 3 1 0 :=
  .add (.mulModSwitch (by decide) (.add (.input 0) (.input 1)) (.input 1))
    (.modSwitch (by decide) (.input 0))

private theorem mkRks_valid {q1 b ks : ℕ} (hmod : 127 ≡ q1 [MOD 3]) (hle : 127 ≤ q1)
    (hdec : q1 ≤ 2 ^ (ks * b)) (hcop : Nat.Coprime 3 q1) :
    ValidMKRelinKeys (mkParams q1 b ks hmod hle hdec) 1 1 1 1
      (mkA hmod hle hdec) (mkAPrime hmod hle hdec) mkS mkR (mkRks hmod hle hdec)
      (fun _ _ _ => mkEKey) (fun _ _ _ => mkEKey) (fun _ _ _ => mkEKey) :=
  ⟨fun i p => by fin_cases i <;> fin_cases p <;> decide,
   fun j _ i => ⟨fun k => by simp [mkRks, Ciphertext.phase],
     fun k => by
       simp only [mkRks, Ciphertext.phase, add_assoc, add_sub_cancel_left, Nat.cast_ofNat],
     fun k => by
       simp only [mkRks, Ciphertext.phase, add_assoc, add_sub_cancel_left, Nat.cast_ofNat]⟩,
   fun _ _ _ _ p => by
     dsimp only [mkEKey]
     fin_cases p <;> decide,
   fun _ _ _ _ p => by
     dsimp only [mkEKey]
     fin_cases p <;> decide,
   fun _ _ _ _ p => by
     dsimp only [mkEKey]
     fin_cases p <;> decide,
   fun j _ => by
     dsimp only [mkParams]
     split_ifs
     · decide
     · exact hcop⟩

private theorem mkCts_fresh {q1 b ks : ℕ} (hmod : 127 ≡ q1 [MOD 3]) (hle : 127 ≤ q1)
    (hdec : q1 ≤ 2 ^ (ks * b)) :
    ValidMKFreshInputs (mkParams q1 b ks hmod hle hdec) mkS mkMsgs (mkCts hmod hle hdec) :=
  fun idx => by
    by_cases hidx : idx = 0
    · subst hidx
      refine ⟨centerLiftPoly mkM0 + (3 : ℤ) • mkErrs 0, ?_, by decide,
        fun p => by
          dsimp only [mkParams]
          fin_cases p <;> decide⟩
      simp only [mkCts, ↓reduceIte, MKCiphertext.phase_ofSingle, Ciphertext.phase]
      exact add_sub_cancel_left _ _
    · have hmsg : mkMsgs idx = mkM1 := by
        cases idx with
        | zero => exact absurd rfl hidx
        | succ _ => rfl
      refine ⟨centerLiftPoly mkM1 + (3 : ℤ) • mkErrs 1, ?_,
        hmsg.symm ▸ (by decide : castPoly (q := 3) (centerLiftPoly mkM1 + (3 : ℤ) • mkErrs 1) =
          mkM1),
        fun p => by
          dsimp only [mkParams]
          fin_cases p <;> decide⟩
      simp only [mkCts, hidx, ↓reduceIte, MKCiphertext.phase_ofSingle, Ciphertext.phase]
      exact add_sub_cancel_left _ _

-- Active 2-party `mkBGVModSwitchResidues` and `mkBGVMulModSwitchResidues` witnesses at
-- `n = 2, d = 2, t = 3, q = 127, q' = 31, b = 3, ℓ = 3`.
private example :
    let ct : MKCiphertext 2 2 127 :=
      ⟨![Negacyclic.ofCoeffs ![5, 125], Negacyclic.ofCoeffs ![10, 3]],
        Negacyclic.ofCoeffs ![14, 120]⟩
    let out : MKCtResidues := ⟨[[2, 1], [1, 0]], [2, 30]⟩
    mkBGVModSwitchResidues 3 127 31 (mkCtResidues ct) = out ∧
      mkCtResidues (mkBGVModSwitch 3 127 31 ct) = out := by
  intro ct out
  have h : mkBGVModSwitchResidues 3 127 31 (mkCtResidues ct) = out :=
    MKCtResidues.ext (by decide +kernel) (by decide +kernel)
  exact ⟨h, (mkBGVModSwitchResidues_eq (by decide) (by decide) ct).symm.trans h⟩

private example :
    let a' := mkAPrime (q1 := 127) (b := 3) (ks := 3) (by decide) (by decide) (by decide) 1
    let rks := mkRks (q1 := 127) (b := 3) (ks := 3) (by decide) (by decide) (by decide) 1
    let cts := mkCts (q1 := 127) (b := 3) (ks := 3) (by decide) (by decide) (by decide)
    let c1 := cts 0
    let c2 := cts 1
    mkBGVMulModSwitchResidues 2 3 127 31 3 3
        (polyVecResidues fun m => (a' m).coeffs)
        (List.ofFn fun i => mkRelinKeyResidues (rks i))
        (mkCtResidues c1) (mkCtResidues c2) =
      mkCtResidues (mkBGVModSwitch 3 127 31 (bgvMul 3 a' rks c1 c2)) :=
  mkBGVMulModSwitchResidues_eq (by decide) (by decide) _ _ _ _

-- Active depth-1 leveled 2-party BGV witness (`n = 2, d = 2, t = 3, L = 1, q₁ = 262141, q₀ = 127`,
-- `b = 3, ksLen = 6`) exercising all 3 gate tags and pinning the compiled output `[2, 2]` via
-- `decide +kernel`, then chaining directly to `mkBGVEvalCircuitDecryptResidues_compile_eq_plain`.
private example :
    let P := mkParams 262141 3 6 (by decide) (by decide) (by decide)
    let a' := mkAPrime (q1 := 262141) (b := 3) (ks := 6) (by decide) (by decide) (by decide)
    let rks := mkRks (q1 := 262141) (b := 3) (ks := 6) (by decide) (by decide) (by decide)
    let cts := mkCts (q1 := 262141) (b := 3) (ks := 6) (by decide) (by decide) (by decide)
    let comp := BGV.compileBGVCircuit 2 mkCircuit
    mkBGVEvalCircuitDecryptResidues 2 3 (mkBGVLeveledKeysResidues P a' rks) comp
        (List.ofFn fun i : Fin 2 => mkCtResidues (cts i.val))
        (List.ofFn fun i : Fin 2 => List.ofFn (mkS i).coeffs)
        (List.ofFn fun i : Fin 2 => List.ofFn (mkESm i).coeffs) 0 = [2, 2] := by
  decide +kernel

private example :
    let P := mkParams 262141 3 6 (by decide) (by decide) (by decide)
    let a' := mkAPrime (q1 := 262141) (b := 3) (ks := 6) (by decide) (by decide) (by decide)
    let rks := mkRks (q1 := 262141) (b := 3) (ks := 6) (by decide) (by decide) (by decide)
    let cts := mkCts (q1 := 262141) (b := 3) (ks := 6) (by decide) (by decide) (by decide)
    let comp := BGV.compileBGVCircuit 2 mkCircuit
    mkBGVEvalCircuitDecryptResidues 2 3 (mkBGVLeveledKeysResidues P a' rks) comp
        (List.ofFn fun i : Fin 2 => mkCtResidues (cts i.val))
        (List.ofFn fun i : Fin 2 => List.ofFn (mkS i).coeffs)
        (List.ofFn fun i : Fin 2 => List.ofFn (mkESm i).coeffs) 0 =
      polyResidues (mkCircuit.evalPlain mkMsgs).coeffs :=
  mkBGVEvalCircuitDecryptResidues_compile_eq_plain
    (B_r := 1) (B_b := 1) (B_d := 1) (B_f := 1) (A := 2) (B_sm := 1) (B := (20 : ℝ))
    (mkParams 262141 3 6 (by decide) (by decide) (by decide))
    (mkA (by decide) (by decide) (by decide)) (mkAPrime (by decide) (by decide) (by decide))
    mkS mkR (fun _ i p => by fin_cases i <;> fin_cases p <;> decide)
    (mkRks (by decide) (by decide) (by decide))
    (fun _ _ _ => mkEKey) (fun _ _ _ => mkEKey) (fun _ _ _ => mkEKey)
    (fun _ => mkRks_valid (by decide) (by decide) (by decide) (by decide))
    mkMsgs (mkCts (by decide) (by decide) (by decide))
    (fun _ => mkCts_fresh (by decide) (by decide) (by decide))
    (fun _ => ⟨by norm_num, by norm_num [mkParams],
      fun j hj => by
        have hj0 : j = 0 := by omega
        subst hj0
        norm_num [mkParams, mkBGVRelinNoise, mkRelinNoiseBound],
      fun j hj => by
        have hj0 : j = 0 := by omega
        subst hj0
        norm_num [mkParams]⟩)
    mkESm (fun _ i p => by fin_cases i <;> fin_cases p <;> decide)
    (fun _ => by norm_num [mkParams])
    mkCircuit (fun _ => by decide) (fun _ => by simp [mkCircuit, BGV.Circuit.AllInputsLt])

-- Shared-wire 2-party DAG witness at `n = 2, d = 2, t = 3, L = 1, q₁ = 1021, q₀ = 127` with
-- fan-out 3 on wire 2, chained directly through the 3 standalone gate laws.
private example :
    let P := mkParams 1021 3 4 (by decide) (by decide) (by decide)
    let a' := mkAPrime (q1 := 1021) (b := 3) (ks := 4) (by decide) (by decide) (by decide)
    let rks := mkRks (q1 := 1021) (b := 3) (ks := 4) (by decide) (by decide) (by decide)
    let cts := mkCts (q1 := 1021) (b := 3) (ks := 4) (by decide) (by decide) (by decide)
    let ct0 := cts 0
    let ct1 := cts 1
    let w2 := ct0.add ct1
    let w3 := mkBGVModSwitch 3 1021 127 (bgvMul 3 (a' 1) (rks 1) w2 w2)
    let w4 := mkBGVModSwitch 3 1021 127 w2
    let dag : BGV.BGVCircuitResidues :=
      ⟨[⟨0, 1, 0, 1⟩, ⟨1, 0, 2, 2⟩, ⟨2, 0, 2, 0⟩, ⟨0, 0, 3, 4⟩], 5⟩
    mkBGVEvalCircuitResidues 2 3 (mkBGVLeveledKeysResidues P a' rks) dag
      [mkCtResidues ct0, mkCtResidues ct1] = mkCtResidues (w3.add w4) ∧
      mkBGVEvalCircuitResidues 2 3 (mkBGVLeveledKeysResidues P a' rks) dag
        [mkCtResidues ct0, mkCtResidues ct1] = ⟨[[115, 111], [36, 92]], [106, 59]⟩ := by
  dsimp only
  set P := mkParams 1021 3 4 (by decide) (by decide) (by decide)
  set a' := mkAPrime (q1 := 1021) (b := 3) (ks := 4) (by decide) (by decide) (by decide)
  set rks := mkRks (q1 := 1021) (b := 3) (ks := 4) (by decide) (by decide) (by decide)
  set cts := mkCts (q1 := 1021) (b := 3) (ks := 4) (by decide) (by decide) (by decide)
  set ct0 := cts 0
  set ct1 := cts 1
  set t0 := [mkCtResidues ct0, mkCtResidues ct1]
  have h2 := mkBGVEvalGateResidues_add_eq (ℓ := 1) P a' rks t0 0 1 (fun _ => by decide)
    ct0 ct1 (fun _ => rfl) (fun _ => rfl)
  set t1 := t0 ++ [mkCtResidues (ct0.add ct1)]
  have h3 := mkBGVEvalGateResidues_mulModSwitch_eq (ℓ := 0) P a' rks t1 2 2 (fun _ => by decide)
    (ct0.add ct1) (ct0.add ct1) (fun _ => rfl) (fun _ => rfl)
  set w3 := mkBGVModSwitch 3 (P.q 1) (P.q 0)
    (bgvMul (P.b 1) (a' 1) (rks 1) (ct0.add ct1) (ct0.add ct1))
  set t2 := t1 ++ [mkCtResidues w3]
  have h4 := mkBGVEvalGateResidues_modSwitch_eq (ℓ := 0) P a' rks t2 2 0 (fun _ => by decide)
    (ct0.add ct1) (fun _ => rfl)
  set w4 := mkBGVModSwitch 3 (P.q 1) (P.q 0) (ct0.add ct1)
  set t3 := t2 ++ [mkCtResidues w4]
  have h5 := mkBGVEvalGateResidues_add_eq (ℓ := 0) P a' rks t3 3 4 (fun _ => by decide)
    w3 w4 (fun _ => rfl) (fun _ => rfl)
  refine ⟨?_, MKCtResidues.ext (by decide +kernel) (by decide +kernel)⟩
  simp only [mkBGVEvalCircuitResidues, mkBGVEvalTraceResidues, List.foldl_cons, List.foldl_nil]
  rw [h2, h3, h4, h5]
  rfl

-- Zero-corner agreements for `mkBGVModSwitchResidues_eq` and `mkBGVMulModSwitchResidues_eq`.
private example :
    let ct0 : MKCiphertext 0 0 0 := ⟨Fin.elim0, Negacyclic.ofCoeffs Fin.elim0⟩
    let ct01 : MKCiphertext 0 1 0 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![-1]⟩
    let ct13 : MKCiphertext 0 1 3 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![-1]⟩
    let ct12 : MKCiphertext 0 1 2 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![1]⟩
    let ct11 : MKCiphertext 0 1 1 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![0]⟩
    let a0 : Fin 0 → Negacyclic (ZMod 0) 1 := Fin.elim0
    let rk0 : Fin 0 → MKRelinKey 1 0 0 := Fin.elim0
    mkBGVModSwitchResidues 2 0 0 (mkCtResidues ct0) = mkCtResidues (mkBGVModSwitch 2 0 0 ct0) ∧
      mkBGVModSwitchResidues 2 0 0 (mkCtResidues ct01) = mkCtResidues (mkBGVModSwitch 2 0 0 ct01) ∧
      mkBGVModSwitchResidues 2 0 1 (mkCtResidues ct01) = mkCtResidues (mkBGVModSwitch 2 0 1 ct01) ∧
      mkBGVModSwitchResidues 2 0 2 (mkCtResidues ct01) = mkCtResidues (mkBGVModSwitch 2 0 2 ct01) ∧
      mkBGVModSwitchResidues 1 3 0 (mkCtResidues ct13) = mkCtResidues (mkBGVModSwitch 1 3 0 ct13) ∧
      mkBGVModSwitchResidues 2 3 0 (mkCtResidues ct13) = mkCtResidues (mkBGVModSwitch 2 3 0 ct13) ∧
      mkBGVModSwitchResidues 0 2 0 (mkCtResidues ct12) = mkCtResidues (mkBGVModSwitch 0 2 0 ct12) ∧
      mkBGVModSwitchResidues 0 1 0 (mkCtResidues ct11) = mkCtResidues (mkBGVModSwitch 0 1 0 ct11) ∧
      mkBGVMulModSwitchResidues 1 2 0 0 0 0 (polyVecResidues fun m => (a0 m).coeffs)
        (List.ofFn fun i => mkRelinKeyResidues (rk0 i)) (mkCtResidues ct01) (mkCtResidues ct01) =
        mkCtResidues (mkBGVModSwitch 2 0 0 (bgvMul 0 a0 rk0 ct01 ct01)) ∧
      mkBGVMulModSwitchResidues 1 2 0 1 0 0 (polyVecResidues fun m => (a0 m).coeffs)
        (List.ofFn fun i => mkRelinKeyResidues (rk0 i)) (mkCtResidues ct01) (mkCtResidues ct01) =
        mkCtResidues (mkBGVModSwitch 2 0 1 (bgvMul 0 a0 rk0 ct01 ct01)) ∧
      mkBGVMulModSwitchResidues 1 2 0 2 0 0 (polyVecResidues fun m => (a0 m).coeffs)
        (List.ofFn fun i => mkRelinKeyResidues (rk0 i)) (mkCtResidues ct01) (mkCtResidues ct01) =
        mkCtResidues (mkBGVModSwitch 2 0 2 (bgvMul 0 a0 rk0 ct01 ct01)) :=
  ⟨mkBGVModSwitchResidues_eq (by decide) (by decide) _,
    mkBGVModSwitchResidues_eq (by decide) (by decide) _,
    mkBGVModSwitchResidues_eq (by decide) (by decide) _,
    mkBGVModSwitchResidues_eq (by decide) (by decide) _,
    mkBGVModSwitchResidues_eq (by decide) (by decide) _,
    mkBGVModSwitchResidues_eq (by decide) (by decide) _,
    mkBGVModSwitchResidues_eq (by decide) (by decide) _,
    mkBGVModSwitchResidues_eq (by decide) (by decide) _,
    mkBGVMulModSwitchResidues_eq (by decide) (by decide) _ _ _ _,
    mkBGVMulModSwitchResidues_eq (by decide) (by decide) _ _ _ _,
    mkBGVMulModSwitchResidues_eq (by decide) (by decide) _ _ _ _⟩

-- Boundary checks: `tag = 9`, out-of-range level, `qHi = 0` on tags 1/2, `d = 0`, OOB `outWire`.
private example :
    let rk0 : MKRelinKeyResidues := ⟨[], [], []⟩
    let keys : MKBGVLeveledKeysResidues := ⟨[127, 1021], [3, 3], [4, 4], [[], []], [[rk0], [rk0]]⟩
    let z1 : MKCtResidues := ⟨[[0, 0]], [0, 0]⟩
    let in1 : MKCtResidues := ⟨[[1, 2]], [3, 4]⟩
    mkBGVEvalGateResidues 2 3 keys [in1] ⟨9, 0, 0, 0⟩ = z1 ∧
      mkBGVEvalGateResidues 2 3 keys [in1] ⟨0, 5, 0, 0⟩ = z1 ∧
      mkBGVEvalGateResidues 2 3 keys [in1] ⟨1, 1, 0, 0⟩ = z1 ∧
      mkBGVEvalGateResidues 2 3 keys [in1] ⟨2, 1, 0, 0⟩ = z1 ∧
      mkBGVEvalGateResidues 0 3 keys [] ⟨0, 0, 0, 0⟩ = ⟨[[]], []⟩ ∧
      mkBGVEvalCircuitResidues 2 3 keys ⟨[], 7⟩ [in1] = z1 :=
  ⟨MKCtResidues.ext (by decide +kernel) (by decide +kernel),
    MKCtResidues.ext (by decide +kernel) (by decide +kernel),
    MKCtResidues.ext (by decide +kernel) (by decide +kernel),
    MKCtResidues.ext (by decide +kernel) (by decide +kernel),
    MKCtResidues.ext (by decide +kernel) (by decide +kernel),
    MKCtResidues.ext (by decide +kernel) (by decide +kernel)⟩

-- Guard separations for `hq` (`q = 0, q' = 3`; `q = 0, q' ∈ {0, 2}` with `n = 1` or `d = 2`),
-- `hq'` (`t ∈ {0, 3}, q = 3, q' = 0`), and `AllInputsLt`.
private example :
    let ct0 : MKCiphertext 0 1 0 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![-1]⟩
    let ct0p : MKCiphertext 0 1 0 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![1]⟩
    let ct1a : MKCiphertext 1 1 0 := ⟨![Negacyclic.ofCoeffs ![1]], Negacyclic.ofCoeffs ![1]⟩
    let ct1b : MKCiphertext 1 1 0 := ⟨![Negacyclic.ofCoeffs ![0]], Negacyclic.ofCoeffs ![1]⟩
    let ct2 : MKCiphertext 0 2 0 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![0, 1]⟩
    let ct3 : MKCiphertext 0 1 3 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![-1]⟩
    let ct3p : MKCiphertext 0 1 3 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![1]⟩
    let a0 : Fin 0 → Negacyclic (ZMod 0) 1 := Fin.elim0
    let rk0 : Fin 0 → MKRelinKey 1 0 0 := Fin.elim0
    let rk1 : Fin 1 → MKRelinKey 1 0 0 := fun _ => ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
    let a2 : Fin 0 → Negacyclic (ZMod 0) 2 := Fin.elim0
    let rk2 : Fin 0 → MKRelinKey 2 0 0 := Fin.elim0
    let a3 : Fin 0 → Negacyclic (ZMod 3) 1 := Fin.elim0
    let rk3 : Fin 0 → MKRelinKey 1 3 0 := Fin.elim0
    let P := mkParams 1021 3 4 (by decide) (by decide) (by decide)
    let a' := mkAPrime (q1 := 1021) (b := 3) (ks := 4) (by decide) (by decide) (by decide)
    let rks := mkRks (q1 := 1021) (b := 3) (ks := 4) (by decide) (by decide) (by decide)
    let cts := mkCts (q1 := 1021) (b := 3) (ks := 4) (by decide) (by decide) (by decide)
    let c : BGV.Circuit 2 3 1 0 := .modSwitch (by decide) (.input 1)
    mkBGVModSwitchResidues 2 0 3 (mkCtResidues ct0) ≠ mkCtResidues (mkBGVModSwitch 2 0 3 ct0) ∧
      mkBGVModSwitchResidues 3 3 0 (mkCtResidues ct3) ≠ mkCtResidues (mkBGVModSwitch 3 3 0 ct3) ∧
      mkBGVModSwitchResidues 0 3 0 (mkCtResidues ct3) ≠ mkCtResidues (mkBGVModSwitch 0 3 0 ct3) ∧
      mkBGVMulModSwitchResidues 1 2 0 3 0 0 (polyVecResidues fun m => (a0 m).coeffs)
        (List.ofFn fun i => mkRelinKeyResidues (rk0 i)) (mkCtResidues ct0) (mkCtResidues ct0p) ≠
        mkCtResidues (mkBGVModSwitch 2 0 3 (bgvMul 0 a0 rk0 ct0 ct0p)) ∧
      mkBGVMulModSwitchResidues 1 2 0 0 0 0 (polyVecResidues fun m => (a0 m).coeffs)
        (List.ofFn fun i => mkRelinKeyResidues (rk1 i)) (mkCtResidues ct1a) (mkCtResidues ct1b) ≠
        mkCtResidues (mkBGVModSwitch 2 0 0 (bgvMul 0 a0 rk1 ct1a ct1b)) ∧
      mkBGVMulModSwitchResidues 1 2 0 2 0 0 (polyVecResidues fun m => (a0 m).coeffs)
        (List.ofFn fun i => mkRelinKeyResidues (rk1 i)) (mkCtResidues ct1a) (mkCtResidues ct1b) ≠
        mkCtResidues (mkBGVModSwitch 2 0 2 (bgvMul 0 a0 rk1 ct1a ct1b)) ∧
      mkBGVMulModSwitchResidues 2 2 0 0 0 0 (polyVecResidues fun m => (a2 m).coeffs)
        (List.ofFn fun i => mkRelinKeyResidues (rk2 i)) (mkCtResidues ct2) (mkCtResidues ct2) ≠
        mkCtResidues (mkBGVModSwitch 2 0 0 (bgvMul 0 a2 rk2 ct2 ct2)) ∧
      mkBGVMulModSwitchResidues 2 2 0 2 0 0 (polyVecResidues fun m => (a2 m).coeffs)
        (List.ofFn fun i => mkRelinKeyResidues (rk2 i)) (mkCtResidues ct2) (mkCtResidues ct2) ≠
        mkCtResidues (mkBGVModSwitch 2 0 2 (bgvMul 0 a2 rk2 ct2 ct2)) ∧
      mkBGVMulModSwitchResidues 1 3 3 0 0 0 (polyVecResidues fun m => (a3 m).coeffs)
        (List.ofFn fun i => mkRelinKeyResidues (rk3 i)) (mkCtResidues ct3) (mkCtResidues ct3p) ≠
        mkCtResidues (mkBGVModSwitch 3 3 0 (bgvMul 0 a3 rk3 ct3 ct3p)) ∧
      ¬ c.AllInputsLt 1 ∧
      mkBGVEvalCircuitResidues 2 3 (mkBGVLeveledKeysResidues P a' rks) (BGV.compileBGVCircuit 1 c)
        (List.ofFn fun i : Fin 1 => mkCtResidues (cts i.val)) ≠
        mkCtResidues (mkBGVEvalCt P a' rks cts c) :=
  ⟨fun h => absurd (congrArg MKCtResidues.body h) (by decide),
    fun h => absurd (congrArg MKCtResidues.body h) (by decide),
    fun h => absurd (congrArg MKCtResidues.body h) (by decide),
    fun h => absurd (congrArg MKCtResidues.body h) (by decide),
    fun h => absurd (congrArg MKCtResidues.masks h) (by decide),
    fun h => absurd (congrArg MKCtResidues.masks h) (by decide),
    fun h => absurd (congrArg MKCtResidues.body h) (by decide),
    fun h => absurd (congrArg MKCtResidues.body h) (by decide),
    fun h => absurd (congrArg MKCtResidues.body h) (by decide),
    by simp [BGV.Circuit.AllInputsLt],
    fun h => absurd (congrArg MKCtResidues.body h) (by decide +kernel)⟩

end CslibFrontierTests.Crypto.MultiKeyBGV
