/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly.Model
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly.Program
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Tactic.UpdateSimp

/-!
# Execution proofs for Phases 4–7 of `RectSignedButterfly`

Proves exact `ExecWithin` certificates for the left and right `7 → 10` Kronecker butterflies
(matching `Schonhage.DenseRect.phiCoeff` and `psiCoeff`), pointwise signed multiplication, and
the in-place `10 → 10` output Kronecker butterfly (matching `Schonhage.DenseRect.chiCoeff`) via
`Schonhage.CoordinateTransform.lsbStages`.

## Main results

* `Internal.exec_phase4LeftButterflyCode`, `Internal.exec_phase5RightButterflyCode`: `L`-stage
  `7 → 10` butterflies on `buf0 ↔ buf1` and `buf2 ↔ buf1`.
* `Internal.exec_phase6PointwiseMulCode`: pointwise signed multiplication `buf0[i] *= buf2[i]`.
* `Internal.exec_phase7OutButterflyCode`: `L`-stage in-place `10 → 10` output butterfly on `buf0`.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly.Internal

open Finset Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.MatrixMultiplication.Schonhage.CoordinateTransform
  (lsbStage lsbStages lsbStage_at_triple lsbStages_natAbs_le)
open Cslib.Algorithms.MatrixMultiplication.Schonhage.DenseRect (phiCoeff psiCoeff chiCoeff)

/-! ### Phases 4–5: Left and right `7 → 10` Kronecker butterflies -/

/-- Register state holding the 7 loaded signed lanes `v 0 .. v 6` and current stride. -/
private structure SliceRegs (stride : ℕ) (v : ℕ → ℤ) (s : Data 48) : Prop where
  st : s.regs rStride = stride
  v0 : s.regs rV0 = Signed.encode (v 0)
  v1 : s.regs rV1 = Signed.encode (v 1)
  v2 : s.regs rV2 = Signed.encode (v 2)
  v3 : s.regs rV3 = Signed.encode (v 3)
  v4 : s.regs rV4 = Signed.encode (v 4)
  v5 : s.regs rV5 = Signed.encode (v 5)
  v6 : s.regs rV6 = Signed.encode (v 6)

private theorem SliceRegs.of_acc {stride : ℕ} {v : ℕ → ℤ} {s1 s2 : Data 48}
    (h : SliceRegs stride v s1)
    (heq : ∀ r : Fin 48, 9 ≤ r.val → r ≠ rAcc → s2.regs r = s1.regs r) :
    SliceRegs stride v s2 := by
  struct_frame h

private theorem SliceRegs.of_out {stride : ℕ} {v : ℕ → ℤ} {s1 s2 : Data 48}
    (h : SliceRegs stride v s1)
    (heq : ∀ r : Fin 48, r ≠ rOutAddr → s2.regs r = s1.regs r) :
    SliceRegs stride v s2 := by
  struct_frame h

private theorem exec_storeBump {f : RectCallFrame} {w outBase stride val : ℕ}
    (hw : rectButterflyWidth f ≤ w) (step : ℕ) (reg : Fin 48) {v : ℕ → ℤ} (z : Data 48)
    (houtB : outBase + 9 * stride ≤ 16 * widthEnv f)
    (sr : SliceRegs stride v z) (hout : z.regs rOutAddr = outBase + step * stride)
    (hreg : z.regs reg = val) (hstep : step < 9 := by decide) :
    ∃ b, b.mem = Function.update z.mem (outBase + step * stride) val ∧
      b.regs rOutAddr = outBase + (step + 1) * stride ∧ SliceRegs stride v b ∧
      ∀ (tail : Code .standard 48) (y : Data 48) (T : ℕ), ExecWithin w tail b y T →
        ExecWithin w (.seq (storeBump reg) tail) z y (2 + T) := by
  have hf : Fits w (outBase + step * stride + stride) :=
    fits_of_le_widthEnv hw (by stride_omega [houtB, hstep])
  have hnext : outBase + step * stride + stride = outBase + (step + 1) * stride := by ring
  have ⟨b, hb, hbm, hbo, hsr⟩ : ∃ z', ExecWithin w (storeBump reg) z z' 2 ∧
      z'.mem = Function.update z.mem (outBase + step * stride) val ∧
      z'.regs rOutAddr = outBase + (step + 1) * stride ∧ SliceRegs stride v z' := by
    wram_exec [storeBump, hreg, hout, sr.st, hf, hnext]
    exact ⟨rfl, by wram_simp, sr.of_out fun r hr => Data.set_regs_of_ne hr _⟩
  exact ⟨b, hbm, hbo, hsr, fun _ _ _ ht => (hb.seq ht).mono (by omega)⟩

private theorem exec_storeFinal {w : ℕ} {addr val : ℕ} (z : Data 48)
    (ha : z.regs rOutAddr = addr) (hv : z.regs rAcc = val) :
    ∃ z', ExecWithin w (Code.op (B := .standard) (.store rOutAddr rAcc)) z z' 1 ∧
      z'.mem = Function.update z.mem addr val := by
  wram_exec [ha, hv]
  rfl

private theorem exec_load7_sliceRegs {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) {inBase outBase stride : ℕ} {v : ℕ → ℤ}
    (hinB : inBase + 6 * stride ≤ 16 * widthEnv f)
    (hxIn : x.regs rInAddr = inBase) (hxOut : x.regs rOutAddr = outBase)
    (hxSt : x.regs rStride = stride)
    (hmem : ∀ d < 7, x.mem (inBase + d * stride) = Signed.encode (v d)) :
    ∃ z0, ExecWithin w load7Code x z0 13 ∧ z0.mem = x.mem ∧
      SliceRegs stride v z0 ∧ z0.regs rOutAddr = outBase + 0 * stride := by
  have hfitW : Fits w (16 * widthEnv f) := fits_of_le_widthEnv hw le_rfl
  have hv (d : ℕ) {r : Fin 48} {z : Data 48} (hd : d < 7 := by decide)
      (hz : z.regs r = x.mem (inBase + d * stride) := by
        wram_simp
        exact congrArg x.mem (by ring)) :
      z.regs r = Signed.encode (v d) := hz.trans (hmem d hd)
  unfold load7Code
  wram_exec *
  exact ⟨rfl, ⟨by wram_simp [hxSt], hv 0, hv 1, hv 2, hv 3, hv 4, hv 5, hv 6⟩,
    by simpa only [Nat.zero_mul, Nat.add_zero] using (by wram_simp [hxOut])⟩

private theorem exec_slice_add_bump {f : RectCallFrame} {w outBase stride B d1 d2 : ℕ}
    (hw : rectButterflyWidth f ≤ w) (step : ℕ) {rA rB : Fin 48} {v : ℕ → ℤ} {z : Data 48}
    (houtB : outBase + 9 * stride ≤ 16 * widthEnv f) (hB : 3 * B ≤ widthEnv f)
    (hvB : ∀ d < 7, (v d).natAbs ≤ B)
    (sr : SliceRegs stride v z) (ho : z.regs rOutAddr = outBase + step * stride)
    (hA : z.regs rA = Signed.encode (v d1)) (hB' : z.regs rB = Signed.encode (v d2))
    (hstep : step < 9 := by decide) (hrB : 9 ≤ rB.val := by decide)
    (hd1 : d1 < 7 := by decide) (hd2 : d2 < 7 := by decide) :
    ∃ b, b.mem = Function.update z.mem (outBase + step * stride) (Signed.encode (v d1 + v d2)) ∧
      b.regs rOutAddr = outBase + (step + 1) * stride ∧ SliceRegs stride v b ∧
      ∀ (tail : Code .standard 48) (y : Data 48) (T : ℕ), ExecWithin w tail b y T →
        ExecWithin w (.seq (signedAdd rAcc rA rB) (.seq (storeBump rAcc) tail)) z y (20 + T) := by
  obtain ⟨a, ha, har, ham, hak⟩ := exec_signedAdd hw (dst := rAcc) hrB
    ((hvB d1 hd1).trans (by omega)) ((hvB d2 hd2).trans (by omega)) z hA hB'
  obtain ⟨b, hbm, hbo, hsr, hbk⟩ := exec_storeBump hw step rAcc a houtB (sr.of_acc hak)
    (by rw [hak _ (by decide) (by decide), ho]) har hstep
  exact ⟨b, ham ▸ hbm, hbo, hsr, fun _ _ _ ht => (ha.seq (hbk _ _ _ ht)).mono (by omega)⟩

private theorem exec_slice_sub2_bump {f : RectCallFrame} {w outBase stride B d1 d2 d3 : ℕ}
    (hw : rectButterflyWidth f ≤ w) (step : ℕ) {rA rB rC : Fin 48} {v : ℕ → ℤ} {z : Data 48}
    (houtB : outBase + 9 * stride ≤ 16 * widthEnv f) (hB : 3 * B ≤ widthEnv f)
    (hvB : ∀ d < 7, (v d).natAbs ≤ B)
    (sr : SliceRegs stride v z) (ho : z.regs rOutAddr = outBase + step * stride)
    (hA : z.regs rA = Signed.encode (v d1)) (hB' : z.regs rB = Signed.encode (v d2))
    (hC : z.regs rC = Signed.encode (v d3))
    (hstep : step < 9 := by decide) (hrB : 9 ≤ rB.val := by decide)
    (hrC : 9 ≤ rC.val := by decide) (hrC_ne : rC ≠ rAcc := by decide)
    (hd1 : d1 < 7 := by decide) (hd2 : d2 < 7 := by decide) (hd3 : d3 < 7 := by decide) :
    ∃ b, b.mem = Function.update z.mem (outBase + step * stride)
        (Signed.encode (v d1 - v d2 - v d3)) ∧
      b.regs rOutAddr = outBase + (step + 1) * stride ∧ SliceRegs stride v b ∧
      ∀ (tail : Code .standard 48) (y : Data 48) (T : ℕ), ExecWithin w tail b y T →
        ExecWithin w (.seq (signedSub rAcc rA rB)
          (.seq (signedSub rAcc rAcc rC) (.seq (storeBump rAcc) tail))) z y (42 + T) := by
  have h1 := hvB d1 hd1
  have h2 := hvB d2 hd2
  obtain ⟨a1, ha1, ha1r, ha1m, ha1k⟩ := exec_signedSub hw (dst := rAcc) hrB
    (h1.trans (by omega)) (h2.trans (by omega)) z hA hB'
  obtain ⟨a2, ha2, ha2r, ha2m, ha2k⟩ := exec_signedSub hw (dst := rAcc) hrC
    ((Int.natAbs_sub_le _ _).trans (by omega)) ((hvB d3 hd3).trans (by omega)) a1 ha1r
    ((ha1k _ hrC hrC_ne).trans hC)
  obtain ⟨b, hbm, hbo, hsr, hbk⟩ := exec_storeBump hw step rAcc a2 houtB
    ((sr.of_acc ha1k).of_acc ha2k)
    (by rw [ha2k _ (by decide) (by decide), ha1k _ (by decide) (by decide), ho]) ha2r hstep
  exact ⟨b, by rw [hbm, ha2m, ha1m], hbo, hsr,
    fun _ _ _ ht => (ha1.seq (ha2.seq (hbk _ _ _ ht))).mono (by omega)⟩

private theorem exec_slice_add2_final {f : RectCallFrame} {w outBase stride B : ℕ}
    (hw : rectButterflyWidth f ≤ w) {v : ℕ → ℤ} (z : Data 48) (hB : 3 * B ≤ widthEnv f)
    (hvB : ∀ d < 7, (v d).natAbs ≤ B)
    (sr : SliceRegs stride v z) (ho : z.regs rOutAddr = outBase + 9 * stride) :
    ∃ b, ExecWithin w
        (.seq (signedAdd rAcc rV0 rV1)
          (.seq (signedAdd rAcc rAcc rV2)
            (Code.op (B := .standard) (.store rOutAddr rAcc)))) z b 37 ∧
      b.mem = Function.update z.mem (outBase + 9 * stride)
        (Signed.encode (v 0 + v 1 + v 2)) := by
  have h0 := hvB 0 (by decide)
  have h1 := hvB 1 (by decide)
  obtain ⟨a1, ha1, ha1r, ha1m, ha1k⟩ := exec_signedAdd hw (dst := rAcc) (by decide)
    (h0.trans (by omega)) (h1.trans (by omega)) z sr.v0 sr.v1
  obtain ⟨a2, ha2, ha2r, ha2m, ha2k⟩ := exec_signedAdd hw (dst := rAcc) (by decide)
    ((Int.natAbs_add_le _ _).trans (by omega)) ((hvB 2 (by decide)).trans (by omega))
    a1 ha1r (sr.of_acc ha1k).v2
  obtain ⟨b, hb, hbm⟩ := exec_storeFinal a2
    (by rw [ha2k _ (by decide) (by decide), ha1k _ (by decide) (by decide), ho]) ha2r
  exact ⟨b, (ha1.seq (ha2.seq hb)).mono (by omega), by rw [hbm, ha2m, ha1m]⟩

private theorem exec_slice_negSum_final {f : RectCallFrame} {w outBase stride B : ℕ}
    (hw : rectButterflyWidth f ≤ w) {v : ℕ → ℤ} (z : Data 48) (hB : 3 * B ≤ widthEnv f)
    (hvB : ∀ d < 7, (v d).natAbs ≤ B)
    (sr : SliceRegs stride v z) (ho : z.regs rOutAddr = outBase + 9 * stride) :
    ∃ b, ExecWithin w
        ram[ rAcc ← #0; ⟪signedSub rAcc rAcc rV0⟫; ⟪signedSub rAcc rAcc rV1⟫;
             ⟪signedSub rAcc rAcc rV2⟫; *rOutAddr ← rAcc ] z b 62 ∧
      b.mem = Function.update z.mem (outBase + 9 * stride)
        (Signed.encode (-(v 0 + v 1 + v 2))) := by
  have h0 := hvB 0 (by decide)
  have h1 := hvB 1 (by decide)
  have hz0 : ∃ a0, ExecWithin w (Code.op (B := .standard) (.const rAcc 0)) z a0 1 ∧
      a0 = z.set rAcc 0 := by
    wram_exec [fits_const hw (c := 0) (by decide)]
    rfl
  obtain ⟨a0, ha0, rfl⟩ := hz0
  have sr0 := sr.of_acc (s2 := z.set rAcc 0) fun _ _ hne => Data.set_regs_of_ne hne 0
  obtain ⟨a1, ha1, ha1r, ha1m, ha1k⟩ := exec_signedSub hw (dst := rAcc) (by decide)
    (u := 0) (Nat.zero_le _) (h0.trans (by omega)) (z.set rAcc 0) (Data.set_regs_self ..) sr0.v0
  have hv0 : (0 - v 0).natAbs ≤ B := by simpa only [zero_sub, Int.natAbs_neg] using h0
  obtain ⟨a2, ha2, ha2r, ha2m, ha2k⟩ := exec_signedSub hw (dst := rAcc) (by decide)
    (hv0.trans (by omega)) (h1.trans (by omega)) a1 ha1r (sr0.of_acc ha1k).v1
  obtain ⟨a3, ha3, ha3r, ha3m, ha3k⟩ := exec_signedSub hw (dst := rAcc) (by decide)
    ((Int.natAbs_sub_le _ _).trans (by omega)) ((hvB 2 (by decide)).trans (by omega))
    a2 ha2r ((sr0.of_acc ha1k).of_acc ha2k).v2
  obtain ⟨b, hb, hbm⟩ := exec_storeFinal a3
    (by rw [ha3k _ (by decide) (by decide), ha2k _ (by decide) (by decide),
      ha1k _ (by decide) (by decide), Data.set_regs_of_ne (by decide), ho]) ha3r
  refine ⟨b, (ha0.seq (ha1.seq (ha2.seq (ha3.seq hb)))).mono (by omega), ?_⟩
  rw [hbm, ha3m, ha2m, ha1m, Data.set_mem,
    show (0 : ℤ) - v 0 - v 1 - v 2 = -(v 0 + v 1 + v 2) by ring]

private theorem mem_update10_spec {outBase stride : ℕ} {m0 m : ℕ → ℕ}
    {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ} (hstride : 0 < stride)
    (hm : m = Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update (Function.update
        m0 (outBase + 0 * stride) c0) (outBase + 1 * stride) c1) (outBase + 2 * stride) c2)
        (outBase + 3 * stride) c3) (outBase + 4 * stride) c4) (outBase + 5 * stride) c5)
        (outBase + 6 * stride) c6) (outBase + 7 * stride) c7) (outBase + 8 * stride) c8)
        (outBase + 9 * stride) c9) :
    (∀ d' : Fin 10, m (outBase + d'.val * stride) = match d'.val with
      | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4
      | 5 => c5 | 6 => c6 | 7 => c7 | 8 => c8 | _ => c9) ∧
    (∀ a, (∀ d' : Fin 10, a ≠ outBase + d'.val * stride) → m a = m0 a) := by
  refine ⟨fun d' => ?_, fun a ha => ?_⟩
  · fin_cases d' <;> update_simp [hm, hstride]
  · rw [hm]
    update_simp [ha ⟨0, by decide⟩, ha ⟨1, by decide⟩, ha ⟨2, by decide⟩, ha ⟨3, by decide⟩,
      ha ⟨4, by decide⟩, ha ⟨5, by decide⟩, ha ⟨6, by decide⟩, ha ⟨7, by decide⟩,
      ha ⟨8, by decide⟩, ha ⟨9, by decide⟩]

private theorem exec_leftSliceCode {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) {inBase outBase stride B : ℕ} {v : ℕ → ℤ}
    (hinB : inBase + 6 * stride ≤ 16 * widthEnv f)
    (houtB : outBase + 9 * stride ≤ 16 * widthEnv f)
    (hstride : 0 < stride) (hB : 3 * B ≤ widthEnv f)
    (hvB : ∀ d < 7, (v d).natAbs ≤ B)
    (hxIn : x.regs rInAddr = inBase) (hxOut : x.regs rOutAddr = outBase)
    (hxSt : x.regs rStride = stride)
    (hmem : ∀ d < 7, x.mem (inBase + d * stride) = Signed.encode (v d)) :
    ∃ y, ExecWithin w leftSliceCode x y 250 ∧
      (∀ d' : Fin 10,
        y.mem (outBase + d'.val * stride) =
          Signed.encode (∑ d ∈ range 7, phiCoeff d'.val d * v d)) ∧
      (∀ a, (∀ d' : Fin 10, a ≠ outBase + d'.val * stride) → y.mem a = x.mem a) := by
  obtain ⟨z0, hz0, hz0m, s, hz0o⟩ := exec_load7_sliceRegs hw x hinB hxIn hxOut hxSt hmem
  obtain ⟨b0, hm0, ho0, s0, k0⟩ := exec_slice_add_bump hw 0 houtB hB hvB s hz0o s.v0 s.v3
  obtain ⟨b1, hm1, ho1, s1, k1⟩ := exec_slice_add_bump hw 1 houtB hB hvB s0 ho0 s0.v0 s0.v4
  obtain ⟨b2, hm2, ho2, s2, k2⟩ := exec_storeBump hw 2 rV0 b1 houtB s1 ho1 s1.v0
  obtain ⟨b3, hm3, ho3, s3, k3⟩ := exec_slice_add_bump hw 3 houtB hB hvB s2 ho2 s2.v1 s2.v5
  obtain ⟨b4, hm4, ho4, s4, k4⟩ := exec_slice_add_bump hw 4 houtB hB hvB s3 ho3 s3.v1 s3.v6
  obtain ⟨b5, hm5, ho5, s5, k5⟩ := exec_storeBump hw 5 rV1 b4 houtB s4 ho4 s4.v1
  obtain ⟨b6, hm6, ho6, s6, k6⟩ := exec_slice_sub2_bump hw 6 houtB hB hvB s5 ho5 s5.v2 s5.v3 s5.v5
  obtain ⟨b7, hm7, ho7, s7, k7⟩ := exec_slice_sub2_bump hw 7 houtB hB hvB s6 ho6 s6.v2 s6.v4 s6.v6
  obtain ⟨b8, hm8, ho8, s8, k8⟩ := exec_storeBump hw 8 rV2 b7 houtB s7 ho7 s7.v2
  obtain ⟨b9, hb9, hm9⟩ := exec_slice_negSum_final hw b8 hB hvB s8 ho8
  have hspec := mem_update10_spec (m := b9.mem) hstride (by
    rw [hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm0, hz0m])
  refine ⟨b9, ?_, fun d' => ?_, hspec.2⟩
  · unfold leftSliceCode
    exact (hz0.seq (k0 _ _ _ (k1 _ _ _ (k2 _ _ _ (k3 _ _ _ (k4 _ _ _ (k5 _ _ _
      (k6 _ _ _ (k7 _ _ _ (k8 _ _ _ hb9)))))))))).mono (by omega)
  · rw [hspec.1 d', phiStep_formula]
    fin_cases d' <;> rfl

private theorem exec_rightSliceCode {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) {inBase outBase stride B : ℕ} {v : ℕ → ℤ}
    (hinB : inBase + 6 * stride ≤ 16 * widthEnv f)
    (houtB : outBase + 9 * stride ≤ 16 * widthEnv f)
    (hstride : 0 < stride) (hB : 3 * B ≤ widthEnv f)
    (hvB : ∀ d < 7, (v d).natAbs ≤ B)
    (hxIn : x.regs rInAddr = inBase) (hxOut : x.regs rOutAddr = outBase)
    (hxSt : x.regs rStride = stride)
    (hmem : ∀ d < 7, x.mem (inBase + d * stride) = Signed.encode (v d)) :
    ∃ y, ExecWithin w rightSliceCode x y 250 ∧
      (∀ d' : Fin 10,
        y.mem (outBase + d'.val * stride) =
          Signed.encode (∑ d ∈ range 7, psiCoeff d'.val d * v d)) ∧
      (∀ a, (∀ d' : Fin 10, a ≠ outBase + d'.val * stride) → y.mem a = x.mem a) := by
  obtain ⟨z0, hz0, hz0m, s, hz0o⟩ := exec_load7_sliceRegs hw x hinB hxIn hxOut hxSt hmem
  obtain ⟨b0, hm0, ho0, s0, k0⟩ := exec_slice_add_bump hw 0 houtB hB hvB s hz0o s.v0 s.v3
  obtain ⟨b1, hm1, ho1, s1, k1⟩ := exec_slice_add_bump hw 1 houtB hB hvB s0 ho0 s0.v1 s0.v4
  obtain ⟨b2, hm2, ho2, s2, k2⟩ := exec_slice_sub2_bump hw 2 houtB hB hvB s1 ho1 s1.v2 s1.v3 s1.v4
  obtain ⟨b3, hm3, ho3, s3, k3⟩ := exec_slice_add_bump hw 3 houtB hB hvB s2 ho2 s2.v0 s2.v5
  obtain ⟨b4, hm4, ho4, s4, k4⟩ := exec_slice_add_bump hw 4 houtB hB hvB s3 ho3 s3.v1 s3.v6
  obtain ⟨b5, hm5, ho5, s5, k5⟩ := exec_slice_sub2_bump hw 5 houtB hB hvB s4 ho4 s4.v2 s4.v5 s4.v6
  obtain ⟨b6, hm6, ho6, s6, k6⟩ := exec_storeBump hw 6 rV0 b5 houtB s5 ho5 s5.v0
  obtain ⟨b7, hm7, ho7, s7, k7⟩ := exec_storeBump hw 7 rV1 b6 houtB s6 ho6 s6.v1
  obtain ⟨b8, hm8, ho8, s8, k8⟩ := exec_storeBump hw 8 rV2 b7 houtB s7 ho7 s7.v2
  obtain ⟨b9, hb9, hm9⟩ := exec_slice_add2_final hw b8 hB hvB s8 ho8
  have hspec := mem_update10_spec (m := b9.mem) hstride (by
    rw [hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm0, hz0m])
  refine ⟨b9, ?_, fun d' => ?_, hspec.2⟩
  · unfold rightSliceCode
    exact (hz0.seq (k0 _ _ _ (k1 _ _ _ (k2 _ _ _ (k3 _ _ _ (k4 _ _ _ (k5 _ _ _
      (k6 _ _ _ (k7 _ _ _ (k8 _ _ _ hb9)))))))))).mono (by omega)
  · rw [hspec.1 d', psiStep_formula]
    fin_cases d' <;> rfl

private theorem kron_stage_bounds {b c L t M0 W : ℕ} (hb0 : 0 < b) (hb : b ≤ 10) (hc : 0 < c)
    (ht : t < L) (hM0 : c ^ L * M0 ≤ W) :
    b ^ (L - (t + 1)) * 10 * 10 ^ t ≤ 10 ^ L ∧
    b ^ (L - (t + 1)) * 10 ^ t ≤ 10 ^ (L - 1) ∧
    c * (c ^ t * M0) ≤ W ∧
    b ^ (L - t) / b = b ^ (L - (t + 1)) := by
  have htot : b ^ (L - (t + 1)) * 10 * 10 ^ t ≤ 10 ^ L := by
    calc b ^ (L - (t + 1)) * 10 * 10 ^ t
        = b ^ (L - (t + 1)) * 10 ^ (t + 1) := by
          simp only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 10]
      _ ≤ 10 ^ (L - (t + 1)) * 10 ^ (t + 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _)
      _ = 10 ^ L := by rw [← Nat.pow_add, Nat.sub_add_cancel ht]
  have h10 : b ^ (L - (t + 1)) * 10 ^ t * 10 ≤ 10 ^ (L - 1) * 10 :=
    (by ring : b ^ (L - (t + 1)) * 10 ^ t * 10 = b ^ (L - (t + 1)) * 10 * 10 ^ t).trans_le
      (htot.trans_eq (by rw [← mul_pow_sub_one (by omega : L ≠ 0) 10, Nat.mul_comm]))
  refine ⟨htot, by omega, ?_, ?_⟩
  · simpa only [Nat.pow_succ, Nat.mul_comm (c ^ t), Nat.mul_assoc] using
      (Nat.mul_le_mul_right M0 (Nat.pow_le_pow_right hc ht)).trans hM0
  · rw [show L - t = (L - (t + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_div_cancel _ hb0]

private theorem stage_time_le (L c : ℕ) :
    L * (c * 10 ^ L + 2) ≤ (c + 4) * (L + 1) * 10 ^ L := by
  have hpos : 1 ≤ 10 ^ L := Nat.pow_pos (by decide)
  calc L * (c * 10 ^ L + 2)
      ≤ L * ((c + 2) * 10 ^ L) := Nat.mul_le_mul_left L
          (by simpa only [add_mul] using Nat.add_le_add_left (by omega : 2 ≤ 2 * 10 ^ L) _)
    _ ≤ (L + 1) * ((c + 4) * 10 ^ L) :=
        Nat.mul_le_mul (Nat.le_succ L) (Nat.mul_le_mul_right _ (by omega))
    _ = (c + 4) * (L + 1) * 10 ^ L := by ring

/-- Shared per-block stride upper bound for `7 → 10` and `10 → 10` butterfly inner loops. -/
private theorem stride_block_hi_lt {hi numHi r stride lo lim : ℕ}
    (hr : 0 < r) (hhi : hi < numHi) (hlo : lo < stride) (htot : numHi * r * stride ≤ lim) :
    hi * r * stride + (r - 1) * stride + lo < lim := by
  have h1 : (hi + 1) * r * stride ≤ lim :=
    (Nat.mul_le_mul_right stride (Nat.mul_le_mul_right r hhi)).trans htot
  have h2 : (hi + 1) * r * stride = hi * r * stride + (r - 1) * stride + stride := by
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr) with ⟨r', rfl⟩
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  omega

/-- Shared executor for `loadStridedAddr dst radixReg baseReg`. -/
private theorem exec_loadStridedAddr {f : RectCallFrame} {w : ℕ}
    (hw : rectButterflyWidth f ≤ w) (dst radixReg baseReg : Fin 48)
    {hi radix stride lo base : ℕ} (x : Data 48)
    (hstride_pos : 0 < stride)
    (hbound : base + (hi * radix * stride + lo) ≤ 16 * widthEnv f)
    (hxHi : x.regs rHi = hi) (hxRad : x.regs radixReg = radix)
    (hxSt : x.regs rStride = stride) (hxLo : x.regs rLo = lo)
    (hxBase : x.regs baseReg = base)
    (hne1 : dst ≠ rStride := by decide) (hne2 : dst ≠ rLo := by decide)
    (hne3 : dst ≠ baseReg := by decide) :
    ∃ y, ExecWithin w (loadStridedAddr dst radixReg baseReg) x y 4 ∧
      y.mem = x.mem ∧ y.regs dst = base + (hi * radix * stride + lo) ∧
      ∀ r : Fin 48, r ≠ dst → y.regs r = x.regs r := by
  have hfitW : Fits w (16 * widthEnv f) := fits_of_le_widthEnv hw le_rfl
  have hhr : hi * radix ≤ hi * radix * stride := Nat.le_mul_of_pos_right _ hstride_pos
  unfold loadStridedAddr
  wram_exec * [hxHi, hxRad, hxSt, hxLo, hxBase, hne1, hne2, hne3]
  exact ⟨rfl, by wram_simp, fun r hr => by wram_simp [hr]⟩

/-- Shared executor for the 2-level `(rHi, rLo)` Kronecker butterfly loop `kronHiLoop loBody`. -/
private theorem exec_kronHiLoop {f : RectCallFrame} {w numHi stride Tbody : ℕ}
    (hw : rectButterflyWidth f ≤ w) (loBody : Code .standard 48)
    (Inv : ℕ → ℕ → (ℕ → ℕ) → Prop) (x : Data 48)
    (hnumHiW : numHi ≤ 10 ^ (10 * f.level)) (hstrideW : stride ≤ 10 ^ (10 * f.level))
    (hpres : loBody.Preserves rStride ∧ loBody.Preserves rNumHi ∧ loBody.Preserves rHi ∧
      loBody.Preserves rLo ∧ loBody.Preserves rC1)
    (hstep : ∀ (hi lo : ℕ) (s : Data 48), hi < numHi → lo < stride →
      Inv hi lo s.mem → s.regs rHi = hi → s.regs rLo = lo →
      (∀ r : Fin 48, loBody.Preserves r → r ≠ rHi → r ≠ rLo → s.regs r = x.regs r) →
      ∃ z, ExecWithin w loBody s z Tbody ∧ Inv hi (lo + 1) z.mem)
    (hroll : ∀ hi < numHi, ∀ mem, Inv hi stride mem → Inv (hi + 1) 0 mem)
    (hxHi : x.regs rHi = 0) (hxNH : x.regs rNumHi = numHi)
    (hxSt : x.regs rStride = stride) (hxC1 : x.regs rC1 = 1) (hInv0 : Inv 0 0 x.mem) :
    ∃ y, ExecWithin w (kronHiLoop loBody) x y (numHi * (stride * (Tbody + 3) + 6) + 2) ∧
      Inv numHi 0 y.mem ∧
      ∀ r : Fin 48, loBody.Preserves r → r ≠ rHi → r ≠ rLo → y.regs r = x.regs r := by
  have h10_le : 10 ^ (10 * f.level) ≤ widthEnv f := (le_widthEnv_basic f).2.2
  have hfitW : Fits w (16 * widthEnv f) := fits_of_le_widthEnv hw le_rfl
  have hpresLo (r) (hr : loBody.Preserves r) (hne : r ≠ rLo) :
      (ram[⟪loBody⟫; rLo ← rLo + rC1] : Code .standard 48).Preserves r :=
    ⟨hr, fun h => hne (Option.some.inj h).symm⟩
  have hpresHi (r) (hr : loBody.Preserves r) (hneH : r ≠ rHi) (hneL : r ≠ rLo) :
      (ram[rLo ← #0; while rLo < rStride do [⟪loBody⟫; rLo ← rLo + rC1];
        rHi ← rHi + rC1] : Code .standard 48).Preserves r :=
    ⟨fun h => hneL (Option.some.inj h).symm, hpresLo _ hr hneL,
      fun h => hneH (Option.some.inj h).symm⟩
  have hpresNH := hpresHi rNumHi hpres.2.1 (by decide) (by decide)
  have hpresSt := hpresLo rStride hpres.1 (by decide)
  unfold kronHiLoop
  wram_loop_count (fun hi s => Inv hi 0 s.mem) limit numHi cost (stride * (Tbody + 3) + 4)
    [hxNH, hxHi, hpresNH, Nat.zero_le, hInv0]
  · intro hi hhi v m hHi hInvHi
    have hsReg (r) (hr : loBody.Preserves r) (hneH : r ≠ rHi) (hneL : r ≠ rLo) :=
      Data.havoc_regs_of_preserves (hpresHi r hr hneH hneL) x v m
    have hlo0 (r) (hr : loBody.Preserves r) (hneL : r ≠ rLo) (v1 m1) :=
      (Data.havoc_regs_of_preserves (hpresLo r hr hneL)
        ((Data.havoc (ram[rLo ← #0; while rLo < rStride do [⟪loBody⟫; rLo ← rLo + rC1];
          rHi ← rHi + rC1] : Code .standard 48) x v m).set rLo 0) v1 m1).trans
        (Data.set_regs_of_ne hneL 0)
    wram_exec *
    wram_loop_count (fun lo s => Inv hi lo s.mem) limit stride cost (Tbody + 1)
      [hsReg rStride hpres.1 (by decide) (by decide), hxSt, hpresSt, Nat.zero_le, hInvHi]
    · intro lo hlo v1 m1 hLo hInvLo
      have hcall := hstep hi lo _ hhi hlo ((Data.havoc_mem _ _ _ _).symm ▸ hInvLo)
        ((hlo0 rHi hpres.2.2.1 (by decide) v1 m1).trans hHi) hLo
        (fun r hr hH hL => (hlo0 r hr hL v1 m1).trans (hsReg r hr hH hL))
      wram_call hcall framed with v2 m2 hInvNext
      wram_exec * [(Data.havoc_regs_of_preserves hpres.2.2.2.1 _ v2 m2).trans hLo,
        (Data.havoc_regs_of_preserves hpres.2.2.2.2 _ v2 m2).trans
          ((hlo0 rC1 hpres.2.2.2.2 (by decide) v1 m1).trans
            ((hsReg rC1 hpres.2.2.2.2 (by decide) (by decide)).trans hxC1))]
      exact ⟨by wram_simp, by simpa only [Data.set_mem, Data.havoc_mem] using hInvNext⟩
    · intro v1 m1 _ hInvEnd
      wram_exec * [(hlo0 rHi hpres.2.2.1 (by decide) v1 m1).trans hHi,
        (hlo0 rC1 hpres.2.2.2.2 (by decide) v1 m1).trans
          ((hsReg rC1 hpres.2.2.2.2 (by decide) (by decide)).trans hxC1)]
      exact ⟨Nat.le_of_eq (by ring), by wram_simp,
        by simpa only [Data.set_mem, Data.havoc_mem] using hroll hi hhi m1 hInvEnd⟩
  · intro v m _ hInvDone
    exact ⟨le_rfl, hInvDone, fun r hr hneH hneL =>
      Data.havoc_regs_of_preserves (hpresHi r hr hneH hneL) x v m⟩

/-- Shared executor for the 3-level `(rStage, rHi, rLo)` Kronecker butterfly loop
`kronStageLoop divReg loBody postHi`, shared by Phases 4–5 (`7 → 10`) and Phase 7 (`10 → 10`). -/
private theorem exec_kronStageLoop {f : RectCallFrame} {w radix Tbody Tpost Tstage : ℕ}
    (hw : rectButterflyWidth f ≤ w) (hrad0 : 0 < radix) (hrad10 : radix ≤ 10)
    (divReg : Fin 48) (loBody postHi : Code .standard 48)
    (hTstage : Tbody + Tpost + 18 ≤ 10 * Tstage)
    (StageInv : ℕ → Data 48 → Prop) (MemInv : ℕ → ℕ → ℕ → (ℕ → ℕ) → Prop) (x : Data 48)
    (hs : HoldsSession f x)
    (hLoPres : ∀ r : Fin 48, (9 ≤ r.val ∧ r.val ≤ 33) ∨ (44 ≤ r.val ∧ r.val ≤ 46) →
      loBody.Preserves r)
    (hPostPres : ∀ r : Fin 48, (9 ≤ r.val ∧ r.val ≤ 31) ∨ (44 ≤ r.val ∧ r.val ≤ 46) →
      postHi.Preserves r)
    (hdiv44 : 44 ≤ divReg.val ∧ divReg.val ≤ 46)
    (hStageToMem : ∀ t < 10 * f.level, ∀ s, StageInv t s → MemInv t 0 0 s.mem)
    (hStep : ∀ (t hi lo : ℕ) (s0 s : Data 48), t < 10 * f.level →
      hi < radix ^ (10 * f.level - (t + 1)) → lo < 10 ^ t →
      StageInv t s0 → MemInv t hi lo s.mem → HoldsSession f s →
      s.regs rHi = hi → s.regs rLo = lo → s.regs rStride = 10 ^ t →
      s.regs divReg = radix → s.regs rC3 = 10 →
      s.regs rSrc = s0.regs rSrc → s.regs rDst = s0.regs rDst →
      ∃ z, ExecWithin w loBody s z Tbody ∧ MemInv t hi (lo + 1) z.mem)
    (hRoll : ∀ t < 10 * f.level, ∀ hi < radix ^ (10 * f.level - (t + 1)), ∀ mem,
      MemInv t hi (10 ^ t) mem → MemInv t (hi + 1) 0 mem)
    (hPost : ∀ (t : ℕ) (s0 s1 : Data 48), t < 10 * f.level →
      StageInv t s0 → MemInv t (radix ^ (10 * f.level - (t + 1))) 0 s1.mem →
      s1.regs rSrc = s0.regs rSrc → s1.regs rDst = s0.regs rDst →
      ∃ s2, ExecWithin w postHi s1 s2 Tpost ∧ s2.mem = s1.mem ∧
        StageInv (t + 1) ((s2.set rStride (10 ^ (t + 1))).set rStage (t + 1)))
    (hxStg : x.regs rStage = 0) (hxStr : x.regs rStride = 1)
    (hxNH : x.regs rNumHi = radix ^ (10 * f.level))
    (hxC1 : x.regs rC1 = 1) (hxC3 : x.regs rC3 = 10) (hxDiv : x.regs divReg = radix)
    (hInv0 : StageInv 0 x) :
    ∃ y, ExecWithin w (kronStageLoop divReg loBody postHi) x y
        ((Tstage + 4) * (10 * f.level + 1) * 10 ^ (10 * f.level) + 2) ∧
      HoldsSession f y ∧ StageInv (10 * f.level) y := by
  set L := 10 * f.level
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2
  have hL_le : L ≤ 10 ^ L := ten_mul_le_ten_pow f.level
  have hfitW : Fits w (16 * widthEnv f) := fits_of_le_widthEnv hw le_rfl
  have hpresBody (r : Fin 48) (hr : (9 ≤ r.val ∧ r.val ≤ 26) ∨ (44 ≤ r.val ∧ r.val ≤ 46)) :
      (ram[rNumHi ← rNumHi / divReg; rHi ← #0; ⟪kronHiLoop loBody⟫; ⟪postHi⟫;
        rStride ← rStride * rC3; rStage ← rStage + rC1] : Code .standard 48).Preserves r := by
    refine ⟨?_, ?_, ⟨?_, ⟨hLoPres r (hr.imp (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩) id), ?_⟩, ?_⟩,
      hPostPres r (hr.imp (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩) id), ?_, ?_⟩ <;>
      exact fun h => absurd (Option.some.inj h ▸ hr) (by decide)
  have hpresL := hpresBody rL (Or.inl ⟨by decide, by decide⟩)
  have hssBody (v m) := holdsSession_of_eq hs fun r h1 h2 =>
    Data.havoc_regs_of_preserves (hpresBody r (Or.inl ⟨h1, h2⟩)) x v m
  unfold kronStageLoop
  wram_loop_count (fun t s => StageInv t s ∧ s.regs rStride = 10 ^ t ∧
      s.regs rNumHi = radix ^ (L - t))
    limit L cost (Tstage * 10 ^ L)
    [hs.rL_eq, hxStg, hpresL, Nat.zero_le, hInv0, hxStr, hxNH, Nat.pow_zero, Nat.sub_zero]
  · intro t htlt v m hStg ⟨hsInv, hsStr, hsNH⟩
    obtain ⟨_, hnh_stride, _, hnh_div⟩ :=
      kron_stage_bounds (c := 1) (M0 := 0) (W := 0) hrad0 hrad10 (by decide) htlt (by simp)
    have h10_sub : 10 * 10 ^ (L - 1) = 10 ^ L := mul_pow_sub_one (by omega) 10
    have hnh_le : radix ^ (L - (t + 1)) ≤ 10 ^ (L - 1) :=
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 10))).trans hnh_stride
    have hnh10 : radix ^ (L - (t + 1)) ≤ 10 ^ L := hnh_le.trans (by omega)
    have hstr10 := Nat.pow_succ 10 t ▸ Nat.pow_le_pow_right (by decide : 1 ≤ 10) htlt
    have hreg44 (r : Fin 48) (hr : 44 ≤ r.val ∧ r.val ≤ 46) :=
      Data.havoc_regs_of_preserves (hpresBody r (Or.inr hr)) x v m
    have hkeep {z : Data 48} (hz : ∀ r, loBody.Preserves r → r ≠ rHi → r ≠ rLo → z.regs r =
          (((Data.havoc (ram[rNumHi ← rNumHi / divReg; rHi ← #0; ⟪kronHiLoop loBody⟫; ⟪postHi⟫;
            rStride ← rStride * rC3; rStage ← rStage + rC1] : Code .standard 48) x v m).set
              rNumHi (radix ^ (L - (t + 1)))).set rHi 0).regs r) (r : Fin 48)
        (hr : (9 ≤ r.val ∧ r.val ≤ 28) ∨ (32 ≤ r.val ∧ r.val ≤ 33) ∨
          (44 ≤ r.val ∧ r.val ≤ 46)) := by
      have hne1 : r ≠ rHi := fun h => absurd (h ▸ hr) (by decide)
      have hne2 : r ≠ rLo := fun h => absurd (h ▸ hr) (by decide)
      have hne3 : r ≠ rNumHi := fun h => absurd (h ▸ hr) (by decide)
      exact (hz r (hLoPres r (hr.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1, by omega⟩)
            (Or.imp (fun ⟨h1, h2⟩ => ⟨by omega, h2⟩) id))) hne1 hne2).trans
        ((Data.set_regs_of_ne hne1 _).trans (Data.set_regs_of_ne hne3 _))
    wram_exec * [(hreg44 divReg hdiv44).trans hxDiv, Nat.ne_of_gt hrad0, hnh_div]
    wram_call (exec_kronHiLoop (Tbody := Tbody) hw loBody (MemInv t) _ hnh10
        (Nat.pow_le_pow_right (by decide) htlt.le)
        ⟨hLoPres _ (Or.inl ⟨by decide, by decide⟩), hLoPres _ (Or.inl ⟨by decide, by decide⟩),
         hLoPres _ (Or.inl ⟨by decide, by decide⟩), hLoPres _ (Or.inl ⟨by decide, by decide⟩),
         hLoPres _ (Or.inr ⟨by decide, by decide⟩)⟩
        (fun hi lo s hhi hlo hMI hsHi hsLo hsReg =>
          hStep t hi lo _ s htlt hhi hlo hsInv hMI
            (holdsSession_of_eq (hssBody v m) fun r h1 h2 => hkeep hsReg r (Or.inl ⟨h1, by omega⟩))
            hsHi hsLo ((hkeep hsReg rStride (Or.inl ⟨by decide, by decide⟩)).trans hsStr)
            ((hkeep hsReg divReg (Or.inr (Or.inr hdiv44))).trans
              ((hreg44 divReg hdiv44).trans hxDiv))
            ((hkeep hsReg rC3 (Or.inr (Or.inr ⟨by decide, by decide⟩))).trans
              ((hreg44 rC3 ⟨by decide, by decide⟩).trans hxC3))
            (hkeep hsReg rSrc (Or.inr (Or.inl ⟨by decide, by decide⟩)))
            (hkeep hsReg rDst (Or.inr (Or.inl ⟨by decide, by decide⟩))))
        (fun hi hhi mem hMI => hRoll t htlt hi hhi mem hMI)
        (by wram_simp) (by wram_simp [L]) (by wram_simp [hsStr])
        (by wram_simp [(hreg44 rC1 ⟨by decide, by decide⟩).trans hxC1])
        (by simpa only [Data.set_mem] using hStageToMem t htlt _ hsInv))
      with z1 ⟨hz1MI, hz1reg⟩
    wram_call (hPost t _ z1 htlt hsInv hz1MI
        (hkeep hz1reg rSrc (Or.inr (Or.inl ⟨by decide, by decide⟩)))
        (hkeep hz1reg rDst (Or.inr (Or.inl ⟨by decide, by decide⟩))))
      with z2 ⟨hz2m, hz2Inv⟩
    have hz2R (r : Fin 48) (hr : (9 ≤ r.val ∧ r.val ≤ 28) ∨ (44 ≤ r.val ∧ r.val ≤ 46)) :=
      (ExecWithin.regs_eq ‹ExecWithin w postHi z1 z2 Tpost›
        (hPostPres r (hr.imp (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩) id))).trans
        (hkeep hz1reg r (hr.imp id Or.inr))
    have hz2NH : z2.regs rNumHi = radix ^ (L - (t + 1)) := by
      rw [ExecWithin.regs_eq ‹ExecWithin w postHi z1 z2 Tpost›
            (hPostPres rNumHi (Or.inl ⟨by decide, by decide⟩)),
          hz1reg rNumHi (hLoPres _ (Or.inl ⟨by decide, by decide⟩)) (by decide) (by decide)]
      wram_simp [L]
    wram_exec * [(hz2R rStride (Or.inl ⟨by decide, by decide⟩)).trans hsStr,
      (hz2R rC3 (Or.inr ⟨by decide, by decide⟩)).trans
        ((hreg44 rC3 ⟨by decide, by decide⟩).trans hxC3),
      (hz2R rStage (Or.inl ⟨by decide, by decide⟩)).trans hStg,
      (hz2R rC1 (Or.inr ⟨by decide, by decide⟩)).trans
        ((hreg44 rC1 ⟨by decide, by decide⟩).trans hxC1)]
    refine ⟨?_, by wram_simp, by simpa only [← Nat.pow_succ] using hz2Inv,
      by wram_simp [← Nat.pow_succ], by wram_simp [hz2NH, L]⟩
    have h1 := Nat.add_le_add (Nat.mul_le_mul_right (Tbody + 3) hnh_stride)
      (Nat.mul_le_mul_right 6 hnh_le)
    have h2 := Nat.le_mul_of_pos_left Tpost (Nat.pow_pos (n := L - 1) (by decide : 0 < 10))
    have h3 : 10 ^ (L - 1) * (Tbody + 3) + 10 ^ (L - 1) * 6 + 10 ^ (L - 1) * Tpost +
        9 * 10 ^ (L - 1) = 10 ^ (L - 1) * (Tbody + Tpost + 18) := by ring
    have h4 := (Nat.mul_le_mul_left (10 ^ (L - 1)) hTstage).trans_eq
      (by rw [← Nat.mul_assoc, Nat.mul_comm (10 ^ (L - 1)) 10, h10_sub, Nat.mul_comm])
    have hpos1 := Nat.pow_pos (n := L - 1) (by decide : 0 < 10)
    rw [mul_add, ← mul_assoc]
    omega
  · intro v m _ ⟨hyInv, _, _⟩
    have hst := stage_time_le L Tstage
    exact ⟨by omega, hssBody v m, hyInv⟩

private theorem preserves_loadStridedAddr {dst radixReg baseReg r : Fin 48} (hne : r ≠ dst) :
    (loadStridedAddr dst radixReg baseReg).Preserves r :=
  have h : some dst ≠ some r := fun heq => hne (Option.some.inj heq).symm
  ⟨h, h, h, h⟩

private theorem mem_stage_of_triples {radix L t base : ℕ} {mem : ℕ → ℕ}
    {c : ℕ → ℕ → ℤ} {a0 : ℕ → ℤ}
    (h : ∀ hi' < radix ^ (L - (t + 1)), ∀ d' < 10, ∀ lo' < 10 ^ t,
      mem (base + ((hi' * 10 + d') * 10 ^ t + lo')) =
        Signed.encode (lsbStages radix 10 c (t + 1) a0 ((hi' * 10 + d') * 10 ^ t + lo'))) :
    ∀ idx < radix ^ (L - (t + 1)) * 10 ^ (t + 1),
      mem (base + idx) = Signed.encode (lsbStages radix 10 c (t + 1) a0 idx) := fun idx hidx => by
  have hidx' : idx < radix ^ (L - (t + 1)) * 10 * 10 ^ t := by
    simpa only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (10 ^ t) 10] using hidx
  obtain ⟨hi', d', lo', hhi', hd', hlo', rfl⟩ := idx_decomp_ten (Nat.pow_pos (by decide)) hidx'
  exact h hi' hhi' d' hd' lo' hlo'

private theorem disjoint_block_of_sep {b1 b2 n : ℕ} (h : b1 + n ≤ b2 ∨ b2 + n ≤ b1) :
    Disjoint (Block.mk b1 n).footprint (Block.mk b2 n).footprint :=
  Finset.disjoint_left.mpr fun _ ha hb => by
    simp only [Block.mem_footprint, Block.Owns] at ha hb
    omega

/-- Shared distinct-address lemma for strided `(hi, d, lo)` writes across Phases 4–5 and 7. -/
private theorem stride_addr_ne {base hi' d' lo' hi d'' lo t : ℕ}
    (hd' : d' < 10) (hd'' : d'' < 10) (hlo' : lo' < 10 ^ t) (hlo : lo < 10 ^ t)
    (hne : ¬(hi = hi' ∧ d'' = d' ∧ lo = lo')) :
    base + ((hi' * 10 + d') * 10 ^ t + lo') ≠ base + (hi * 10 * 10 ^ t + lo) + d'' * 10 ^ t :=
  fun heq => by
    have he1 := add_mul (hi' * 10) d' (10 ^ t)
    have he2 := add_mul (hi * 10) d'' (10 ^ t)
    have ⟨h1, h2, h3⟩ := stride_triple_inj hd' hd'' hlo' hlo
      (show (hi' * 10 + d') * 10 ^ t + lo' = (hi * 10 + d'') * 10 ^ t + lo by omega)
    exact hne ⟨h1.symm, h2.symm, h3.symm⟩

/-- Shared per-step index, magnitude, and destination-footprint bounds for Phases 4–5 and 7. -/
private theorem kron_step_bounds {b c L t hi lo M0 W : ℕ} {coeff : ℕ → ℕ → ℤ} {a0 : ℕ → ℤ}
    (hb0 : 0 < b) (hb10 : b ≤ 10) (hc0 : 0 < c) (ht : t < L)
    (hhi : hi < b ^ (L - (t + 1))) (hlo : lo < 10 ^ t)
    (hRowL1 : ∀ r < 10, ∑ d ∈ range b, (coeff r d).natAbs ≤ c)
    (ha0B : ∀ idx < b ^ L, (a0 idx).natAbs ≤ M0) (hM0B : c ^ L * M0 ≤ W) :
    0 < 10 ^ t ∧
    b ^ (L - t) * 10 ^ t ≤ 10 ^ L ∧
    hi * b * 10 ^ t + (b - 1) * 10 ^ t + lo < b ^ (L - t) * 10 ^ t ∧
    hi * 10 * 10 ^ t + 9 * 10 ^ t + lo < 10 ^ L ∧
    c * (c ^ t * M0) ≤ W ∧
    (∀ d < b, (hi * b + d) * 10 ^ t + lo < b ^ (L - t) * 10 ^ t) ∧
    (∀ d < b, (lsbStages b 10 coeff t a0 ((hi * b + d) * 10 ^ t + lo)).natAbs ≤ c ^ t * M0) ∧
    (∀ base (d' : Fin 10),
      base + (hi * 10 * 10 ^ t + lo) + d'.val * 10 ^ t ∈ (Block.mk base (10 ^ L)).footprint) := by
  have hst : 0 < 10 ^ t := Nat.pow_pos (by decide)
  obtain ⟨htot_out, _, hB_le, _⟩ := kron_stage_bounds hb0 hb10 hc0 ht hM0B
  have htot_in : b ^ (L - t) * 10 ^ t ≤ 10 ^ L :=
    (Nat.mul_le_mul_right _ (pow_le_ten_pow_of_le hb0 hb10 le_rfl)).trans
      (by rw [← Nat.pow_add, Nat.sub_add_cancel ht.le])
  have hhi_in : hi * b * 10 ^ t + (b - 1) * 10 ^ t + lo < b ^ (L - t) * 10 ^ t := by
    rw [show L - t = (L - (t + 1)) + 1 by omega, Nat.pow_succ]
    exact stride_block_hi_lt hb0 hhi hlo le_rfl
  have hhi10 : hi * 10 * 10 ^ t + 9 * 10 ^ t + lo < 10 ^ L :=
    stride_block_hi_lt (r := 10) (by decide) hhi hlo htot_out
  have hidx : ∀ d < b, (hi * b + d) * 10 ^ t + lo < b ^ (L - t) * 10 ^ t := fun d hd => by
    have := Nat.mul_le_mul_right (10 ^ t) (show d ≤ b - 1 by omega)
    have : (hi * b + d) * 10 ^ t + lo = hi * b * 10 ^ t + d * 10 ^ t + lo := by ring
    omega
  exact ⟨hst, htot_in, hhi_in, hhi10, hB_le, hidx,
    fun d hd => lsbStages_natAbs_le b 10 coeff c hRowL1 L t a0 M0 ha0B ht.le _ (hidx d hd),
    fun base d' => by
      simp only [Block.mem_footprint, Block.Owns]
      have := Nat.mul_le_mul_right (10 ^ t) (show d'.val ≤ 9 by omega)
      omega⟩

private theorem exec_kron7to10Code {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (slice : Code .standard 48) (c : ℕ → ℕ → ℤ) (initSrc : Fin 48)
    (srcBase : ℕ) (a0 : ℕ → ℤ) (M0 : ℕ)
    (hRow : ∀ t < 10, ∑ d ∈ range 7, (c t d).natAbs ≤ 3)
    (ha0B : ∀ i < 7 ^ (10 * f.level), (a0 i).natAbs ≤ M0)
    (hM0B : 3 ^ (10 * f.level) * M0 ≤ widthEnv f)
    (hpres : ∀ r : Fin 48, (9 ≤ r.val ∧ r.val ≤ 33) ∨ (44 ≤ r.val ∧ r.val ≤ 46) →
      slice.Preserves r)
    (hslice : ∀ (s : Data 48) (inBase outBase stride B : ℕ) (v : ℕ → ℤ),
      inBase + 6 * stride ≤ 16 * widthEnv f → outBase + 9 * stride ≤ 16 * widthEnv f →
      0 < stride → 3 * B ≤ widthEnv f → (∀ d < 7, (v d).natAbs ≤ B) →
      s.regs rInAddr = inBase → s.regs rOutAddr = outBase → s.regs rStride = stride →
      (∀ d < 7, s.mem (inBase + d * stride) = Signed.encode (v d)) →
      ∃ y, ExecWithin w slice s y 250 ∧
        (∀ d' : Fin 10, y.mem (outBase + d'.val * stride) =
          Signed.encode (∑ d ∈ range 7, c d'.val d * v d)) ∧
        (∀ a, (∀ d' : Fin 10, a ≠ outBase + d'.val * stride) → y.mem a = s.mem a))
    (x : Data 48) (hs : HoldsSession f x) (hinitSrc : x.regs initSrc = srcBase)
    (hsrcRange : srcBase + 10 ^ (10 * f.level) ≤ f.scratchPtr + 4 * 10 ^ (10 * f.level))
    (hdisjBuf1 : Disjoint (Block.mk srcBase (10 ^ (10 * f.level))).footprint
      (buf1Block f).footprint)
    (hxMem : ∀ idx < 7 ^ (10 * f.level), x.mem (srcBase + idx) = Signed.encode (a0 idx)) :
    ∃ y, ExecWithin w (kron7to10Code slice initSrc) x y
        (40 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 20) ∧
      HoldsSession f y ∧
      Modifies ((Block.mk srcBase (10 ^ (10 * f.level))).footprint ∪ (buf1Block f).footprint)
        x.mem y.mem ∧
      ∀ idx < 10 ^ (10 * f.level),
        y.mem (srcBase + idx) = Signed.encode (lsbStages 7 10 c (10 * f.level) a0 idx) := by
  set L := 10 * f.level
  set F := (Block.mk srcBase (10 ^ L)).footprint ∪ (buf1Block f).footprint
  have hsc_le : f.scratchPtr + 4 * 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).1
  have hfitW : Fits w (16 * widthEnv f) := fits_of_le_widthEnv hw le_rfl
  let srcOf (t : ℕ) : ℕ := if t % 2 = 0 then srcBase else f.scratchPtr + 10 ^ L
  let dstOf (t : ℕ) : ℕ := if t % 2 = 0 then f.scratchPtr + 10 ^ L else srcBase
  have hpresLo (r : Fin 48) (hr : (9 ≤ r.val ∧ r.val ≤ 33) ∨ (44 ≤ r.val ∧ r.val ≤ 46)) :
      (kron7to10LoBody slice).Preserves r :=
    ⟨preserves_loadStridedAddr fun h => absurd (h ▸ hr) (by decide),
     preserves_loadStridedAddr fun h => absurd (h ▸ hr) (by decide), hpres r hr⟩
  let StageInv (t : ℕ) (s : Data 48) : Prop :=
    Modifies F x.mem s.mem ∧ s.regs rSrc = srcOf t ∧ s.regs rDst = dstOf t ∧
    ∀ idx < 7 ^ (L - t) * 10 ^ t, s.mem (srcOf t + idx) = Signed.encode (lsbStages 7 10 c t a0 idx)
  let MemInv (t hi lo : ℕ) (mem : ℕ → ℕ) : Prop :=
    Modifies F x.mem mem ∧
    (∀ idx < 7 ^ (L - t) * 10 ^ t,
      mem (srcOf t + idx) = Signed.encode (lsbStages 7 10 c t a0 idx)) ∧
    (∀ hi' < 7 ^ (L - (t + 1)), ∀ d' < 10, ∀ lo' < 10 ^ t, hi' < hi ∨ (hi' = hi ∧ lo' < lo) →
      mem (dstOf t + ((hi' * 10 + d') * 10 ^ t + lo')) =
        Signed.encode (lsbStages 7 10 c (t + 1) a0 ((hi' * 10 + d') * 10 ^ t + lo')))
  unfold kron7to10Code
  wram_exec * [hinitSrc, hs.rBuf1_eq, hs.rPow7_eq]
  wram_call (exec_kronStageLoop (radix := 7) (Tbody := 258) (Tpost := 3) (Tstage := 36)
      hw (by decide) (by decide) rC2 (kron7to10LoBody slice)
      ram[rC4 ← rSrc; rSrc ← rDst; rDst ← rC4] (by decide) StageInv MemInv _
      (by regs_frame) hpresLo (by decide) ⟨by decide, by decide⟩
      (fun _ _ _ ⟨hmod, _, _, hM⟩ => ⟨hmod, hM, fun _ _ _ _ _ _ h => by omega⟩)
      (fun t hi lo s0 s htlt hhi hlo ⟨_, hs0Src, hs0Dst, _⟩ ⟨hmod1, hSrcM, hDstM⟩ _
          hsHi hsLo hsSt hsC2 hsC3 hsSrc hsDst => by
        obtain ⟨hstride_pos, htot_in, hhi7, hhi10, hB_le, hidx7, hvB, hw_dst⟩ :=
          kron_step_bounds (L := L) (by decide) (by decide) (by decide) htlt hhi hlo hRow ha0B hM0B
        have hbufs : srcOf t + 10 ^ L ≤ widthEnv f ∧ dstOf t + 10 ^ L ≤ widthEnv f ∧
            Disjoint (Block.mk (srcOf t) (10 ^ L)).footprint
              (Block.mk (dstOf t) (10 ^ L)).footprint ∧
            (Block.mk (dstOf t) (10 ^ L)).footprint ⊆ F := by
          dsimp only [srcOf, dstOf, F]
          split_ifs <;>
            exact ⟨by omega, by omega, by first | exact hdisjBuf1 | exact hdisjBuf1.symm,
              by first | exact subset_union_right | exact subset_union_left⟩
        unfold kron7to10LoBody
        refine WP.exists_execWithin ?_
        wram_call (exec_loadStridedAddr hw rInAddr rC2 rSrc s hstride_pos (by omega)
            hsHi hsC2 hsSt hsLo (hsSrc.trans hs0Src))
          with z1 ⟨hz1m, hz1In, hz1k⟩
        wram_call (exec_loadStridedAddr hw rOutAddr rC3 rDst z1 hstride_pos (by omega)
            ((hz1k _ (by decide)).trans hsHi) ((hz1k _ (by decide)).trans hsC3)
            ((hz1k _ (by decide)).trans hsSt) ((hz1k _ (by decide)).trans hsLo)
            ((hz1k _ (by decide)).trans (hsDst.trans hs0Dst)))
          with z2 ⟨hz2m, hz2Out, hz2k⟩
        wram_call (hslice z2 (srcOf t + (hi * 7 * 10 ^ t + lo)) (dstOf t + (hi * 10 * 10 ^ t + lo))
            (10 ^ t) (3 ^ t * M0) (fun d => lsbStages 7 10 c t a0 ((hi * 7 + d) * 10 ^ t + lo))
            (by omega) (by omega) hstride_pos hB_le hvB
            ((hz2k _ (by decide)).trans hz1In) hz2Out
            ((hz2k _ (by decide)).trans ((hz1k _ (by decide)).trans hsSt))
            (fun d hd => by
              rw [hz2m, hz1m, show srcOf t + (hi * 7 * 10 ^ t + lo) + d * 10 ^ t =
                srcOf t + ((hi * 7 + d) * 10 ^ t + lo) by ring]
              exact hSrcM _ (hidx7 d hd)))
          with z3 ⟨hz3Out, hz3Fr⟩
        refine ⟨by omega, fun a ha => ?_, fun idx hidx => ?_,
          fun hi' hhi' d' hd' lo' hlo' hlex => ?_⟩
        · rw [hz3Fr a fun d' heq => ha (hbufs.2.2.2 (heq ▸ hw_dst (dstOf t) d')), hz2m, hz1m]
          exact hmod1 a ha
        · rw [hz3Fr (srcOf t + idx) fun d' heq => disjoint_left.mp hbufs.2.2.1
            (Block.mem_footprint.mpr ⟨Nat.le_add_right _ _,
              Nat.add_lt_add_left (hidx.trans_le htot_in) _⟩)
            (heq.symm ▸ hw_dst (dstOf t) d'), hz2m, hz1m]
          exact hSrcM idx hidx
        · by_cases heq : hi = hi' ∧ lo = lo'
          · rcases heq with ⟨rfl, rfl⟩
            rw [show dstOf t + ((hi * 10 + d') * 10 ^ t + lo) =
              dstOf t + (hi * 10 * 10 ^ t + lo) + d' * 10 ^ t by ring, hz3Out ⟨d', hd'⟩]
            exact congrArg Signed.encode (lsbStage_at_triple c _ t hi d' lo hd' hlo).symm
          · rw [hz3Fr _ fun d'' => stride_addr_ne hd' d''.isLt hlo' hlo (fun h => heq ⟨h.1, h.2.2⟩),
              hz2m, hz1m]
            exact hDstM hi' hhi' d' hd' lo' hlo' (by omega))
      (fun _ _ _ _ _ ⟨hm1, hsm1, hdm1⟩ =>
        ⟨hm1, hsm1, fun hi' hhi' d' hd' lo' hlo' _ => hdm1 hi' hhi' d' hd' lo' hlo' (by omega)⟩)
      (fun t s0 s1 _ ⟨_, hs0Src, hs0Dst, _⟩ ⟨hz1mod, _, hz1DstM⟩ hs1Src hs1Dst => by
        have hswap : dstOf t = srcOf (t + 1) ∧ srcOf t = dstOf (t + 1) := by
          dsimp only [srcOf, dstOf]
          split_ifs <;> first | exact ⟨rfl, rfl⟩ | omega
        wram_exec [hs1Src.trans hs0Src, hs1Dst.trans hs0Dst]
        refine ⟨rfl, hz1mod, by wram_simp [hswap.1], by wram_simp [hswap.2], ?_⟩
        simpa only [Data.set_mem, ← hswap.1] using
          mem_stage_of_triples fun hi' hhi' d' hd' lo' hlo' =>
            hz1DstM hi' hhi' d' hd' lo' hlo' (Or.inl hhi'))
      (by wram_simp) (by wram_simp) (by wram_simp [L]) (by wram_simp) (by wram_simp) (by wram_simp)
      ⟨Modifies.refl _ _, by wram_simp [srcOf], by wram_simp [dstOf, L], fun idx hidx => by
        simp only [Nat.sub_zero, Nat.pow_zero, Nat.mul_one] at hidx
        simpa only [Data.set_mem, srcOf, Nat.zero_mod, ↓reduceIte, lsbStages] using hxMem idx hidx⟩)
    with y ⟨hySession, hymod, _, _, hyMem⟩
  dsimp only [L, srcOf] at hyMem ⊢
  refine ⟨?_, hySession, hymod, fun idx hidx => by
    simpa only [show 10 * f.level % 2 = 0 by omega, ↓reduceIte] using
      hyMem idx (by simpa only [Nat.sub_self, Nat.pow_zero, Nat.one_mul] using hidx)⟩
  simp only [Nat.reduceAdd]
  omega

theorem exec_phase4LeftButterflyCode {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (a0 : ℕ → ℤ) (M0 : ℕ)
    (ha0B : ∀ i < 7 ^ (10 * f.level), (a0 i).natAbs ≤ M0)
    (hM0B : 3 ^ (10 * f.level) * M0 ≤ widthEnv f)
    (x : Data 48) (hs : HoldsSession f x)
    (hxMem : ∀ idx < 7 ^ (10 * f.level), x.mem (f.scratchPtr + idx) = Signed.encode (a0 idx)) :
    ∃ y, ExecWithin w phase4LeftButterflyCode x y
        (40 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 20) ∧
      HoldsSession f y ∧ Modifies ((buf0Block f).footprint ∪ (buf1Block f).footprint) x.mem y.mem ∧
      ∀ idx < 10 ^ (10 * f.level), y.mem (f.scratchPtr + idx) =
        Signed.encode (lsbStages 7 10 phiCoeff (10 * f.level) a0 idx) :=
  exec_kron7to10Code hw leftSliceCode phiCoeff rBuf0 f.scratchPtr a0 M0
    (fun t _ => phiCoeff_rowL1 t) ha0B hM0B (by decide)
    (fun s _ _ _ _ _ => exec_leftSliceCode hw s)
    x hs hs.rBuf0_eq (by omega) (disjoint_block_of_sep (Or.inl le_rfl)) hxMem

theorem exec_phase5RightButterflyCode {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (a0 : ℕ → ℤ) (M0 : ℕ)
    (ha0B : ∀ i < 7 ^ (10 * f.level), (a0 i).natAbs ≤ M0)
    (hM0B : 3 ^ (10 * f.level) * M0 ≤ widthEnv f)
    (x : Data 48) (hs : HoldsSession f x)
    (hxMem : ∀ idx < 7 ^ (10 * f.level),
      x.mem (f.scratchPtr + 2 * 10 ^ (10 * f.level) + idx) = Signed.encode (a0 idx)) :
    ∃ y, ExecWithin w phase5RightButterflyCode x y
        (40 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 20) ∧
      HoldsSession f y ∧ Modifies ((buf2Block f).footprint ∪ (buf1Block f).footprint) x.mem y.mem ∧
      ∀ idx < 10 ^ (10 * f.level),
        y.mem (f.scratchPtr + 2 * 10 ^ (10 * f.level) + idx) =
          Signed.encode (lsbStages 7 10 psiCoeff (10 * f.level) a0 idx) :=
  exec_kron7to10Code hw rightSliceCode psiCoeff rBuf2
    (f.scratchPtr + 2 * 10 ^ (10 * f.level)) a0 M0 (fun t _ => psiCoeff_rowL1 t) ha0B hM0B
    (by decide) (fun s _ _ _ _ _ => exec_rightSliceCode hw s)
    x hs hs.rBuf2_eq (by omega) (disjoint_block_of_sep (Or.inr (by omega))) hxMem

/-! ### Phase 6: Pointwise signed multiplication -/

theorem exec_phase6PointwiseMulCode {f : RectCallFrame} {w : ℕ}
    (hw : rectButterflyWidth f ≤ w) (x : Data 48) (hs : HoldsSession f x)
    (a b : ℕ → ℤ) (Ba Bb : ℕ)
    (haB : ∀ idx < 10 ^ (10 * f.level), (a idx).natAbs ≤ Ba)
    (hbB : ∀ idx < 10 ^ (10 * f.level), (b idx).natAbs ≤ Bb)
    (hBaW : Ba ≤ widthEnv f) (hBbW : Bb ≤ widthEnv f) (hProdW : Ba * Bb ≤ widthEnv f)
    (hMemA : ∀ idx < 10 ^ (10 * f.level), x.mem (f.scratchPtr + idx) = Signed.encode (a idx))
    (hMemB : ∀ idx < 10 ^ (10 * f.level),
      x.mem (f.scratchPtr + 2 * 10 ^ (10 * f.level) + idx) = Signed.encode (b idx)) :
    ∃ y, ExecWithin w phase6PointwiseMulCode x y (30 * 10 ^ (10 * f.level) + 12) ∧
      HoldsSession f y ∧ Modifies (buf0Block f).footprint x.mem y.mem ∧
      ∀ idx < 10 ^ (10 * f.level),
        y.mem (f.scratchPtr + idx) = Signed.encode (a idx * b idx) := by
  have hsc_le := (le_widthEnv_basic f).1
  have h10_le := (le_widthEnv_basic f).2.2
  have hfitW : Fits w (16 * widthEnv f) := fits_of_le_widthEnv hw le_rfl
  unfold phase6PointwiseMulCode
  wram_exec *
  wram_loop_count (fun idx s => Modifies (buf0Block f).footprint x.mem s.mem ∧
      (∀ j < idx, s.mem (f.scratchPtr + j) = Signed.encode (a j * b j)) ∧
      (∀ j, idx ≤ j → j < 10 ^ (10 * f.level) → s.mem (f.scratchPtr + j) = Signed.encode (a j)))
    limit (10 ^ (10 * f.level)) cost 23 [hs.rPow10_eq, Nat.zero_le, Modifies.refl]
  · exact fun j _ hj => hMemA j hj
  · intro idx hidxlt v m hI ⟨hmod, hdone, hrem⟩
    have hmB : m (f.scratchPtr + 2 * 10 ^ (10 * f.level) + idx) = Signed.encode (b idx) :=
      (hmod _ fun h => absurd (Block.mem_footprint.mp h).2
        (Nat.not_lt.mpr (show f.scratchPtr + 10 ^ (10 * f.level) ≤ _ by omega))).trans
        (hMemB idx hidxlt)
    have habW : (a idx * b idx).natAbs ≤ widthEnv f :=
      Int.natAbs_mul (a idx) (b idx) ▸
        (Nat.mul_le_mul (haB idx hidxlt) (hbB idx hidxlt)).trans hProdW
    have hf2 : Fits w (f.scratchPtr + 2 * 10 ^ (10 * f.level) + idx) :=
      fits_of_le_widthEnv hw (by omega)
    wram_exec * [hs.rBuf0_eq, hI, hrem idx le_rfl hidxlt, hs.rBuf2_eq, hf2, hmB]
    wram_call (exec_signedMul hw (dst := rAcc) (by decide)
        ((haB idx hidxlt).trans hBaW) ((hbB idx hidxlt).trans hBbW) habW _
        (by wram_simp) (by wram_simp))
      framed with v1 m1 ⟨hz1r, hz1m, _⟩
    wram_exec * [hz1r, hI]
    refine ⟨by wram_simp, fun addr haddr => ?_, fun j hj => ?_, fun j hj1 hj2 => ?_⟩
    · rw [Data.set_mem, Data.write_mem, Function.update_of_ne
        (fun (heq : addr = f.scratchPtr + idx) => haddr (heq ▸ Block.mem_footprint.mpr
          ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hidxlt _⟩)), Data.havoc_mem, hz1m]
      exact hmod addr haddr
    · rcases eq_or_ne j idx with rfl | hne
      · wram_simp
      · rw [Data.set_mem, Data.write_mem, Function.update_of_ne (by omega), Data.havoc_mem, hz1m]
        exact hdone j (by omega)
    · rw [Data.set_mem, Data.write_mem, Function.update_of_ne (by omega), Data.havoc_mem, hz1m]
      exact hrem j (by omega) hj2
  · intro v m _ ⟨hmod, hdone, _⟩
    exact ⟨by omega, by regs_frame, hmod, hdone⟩

/-! ### Phase 7: In-place `10 → 10` output Kronecker butterfly -/

private def partialSum (v : ℕ → ℤ) : ℕ → ℤ
  | 0 => v 0
  | n + 1 => partialSum v n + v (n + 1)

private theorem partialSum_natAbs_le (v : ℕ → ℤ) (B : ℕ) (hv : ∀ t < 10, (v t).natAbs ≤ B)
    (n : ℕ) (hn : n < 10) : (partialSum v n).natAbs ≤ (n + 1) * B := by
  induction n with
  | zero => simpa only [partialSum, Nat.zero_add, Nat.one_mul] using hv 0 (by decide)
  | succ n ih =>
    have h1 := Int.natAbs_add_le (partialSum v n) (v (n + 1))
    have h2 := ih (by omega)
    have h3 := hv (n + 1) hn
    have : (n + 1 + 1) * B = (n + 1) * B + B := by ring
    dsimp only [partialSum]
    omega

private theorem exec_repeatOutAddStep {f : RectCallFrame} {w base stride B : ℕ}
    (hw : rectButterflyWidth f ≤ w) {v : ℕ → ℤ}
    (hbound : base + 9 * stride ≤ 16 * widthEnv f) (hB : 10 * B ≤ widthEnv f)
    (hvB : ∀ t < 10, (v t).natAbs ≤ B) :
    ∀ (m step : ℕ) (z : Data 48), step + m < 9 →
      z.regs rInAddr = base + step * stride → z.regs rStride = stride →
      z.regs rAcc = Signed.encode (partialSum v step) →
      (∀ t < 10, z.mem (base + t * stride) = Signed.encode (v t)) →
      ∃ z', ExecWithin w (repeatCode outAddStep m) z z' ((m + 1) * 20) ∧
        z'.mem = z.mem ∧ z'.regs rInAddr = base + (step + m + 1) * stride ∧
        z'.regs rStride = stride ∧
        z'.regs rAcc = Signed.encode (partialSum v (step + m + 1)) := by
  have h1 {step : ℕ} (z : Data 48) (hlt : step < 9)
      (hzIn : z.regs rInAddr = base + step * stride) (hzSt : z.regs rStride = stride)
      (hzAcc : z.regs rAcc = Signed.encode (partialSum v step))
      (hmem : ∀ t < 10, z.mem (base + t * stride) = Signed.encode (v t)) :
      ∃ z', ExecWithin w outAddStep z z' 20 ∧ z'.mem = z.mem ∧
        z'.regs rInAddr = base + (step + 1) * stride ∧ z'.regs rStride = stride ∧
        z'.regs rAcc = Signed.encode (partialSum v (step + 1)) := by
    have hnext : base + step * stride + stride = base + (step + 1) * stride := by ring
    have hf : Fits w (base + step * stride + stride) :=
      fits_of_le_widthEnv hw (by stride_omega [hbound, hlt])
    unfold outAddStep
    wram_exec* [hzIn, hzSt, hf, hnext, hmem (step + 1) (by omega)]
    wram_call (exec_signedAdd hw (dst := rAcc) (by decide)
        ((partialSum_natAbs_le v B hvB step (by omega)).trans
          ((Nat.mul_le_mul_right B (by omega)).trans hB))
        ((hvB (step + 1) (by omega)).trans (by omega)) _
        (by wram_simp [hzAcc]) (by wram_simp))
      with z' ⟨hz'r, hz'm, hz'k⟩
    exact ⟨by omega, hz'm, (hz'k _ (by decide) (by decide)).trans (by wram_simp),
      (hz'k _ (by decide) (by decide)).trans (by wram_simp [hzSt]), hz'r⟩
  intro m
  induction m with
  | zero => exact fun _ z => h1 z
  | succ m ih =>
    intro step z hlt hzIn hzSt hzAcc hmem
    obtain ⟨z1, hz1, hz1m, hz1i, hz1s, hz1a⟩ := h1 z (by omega) hzIn hzSt hzAcc hmem
    obtain ⟨z2, hz2, hz2m, hz2i, hz2s, hz2a⟩ :=
      ih (step + 1) z1 (by omega) hz1i hz1s hz1a (fun t ht => hz1m.symm ▸ hmem t ht)
    have hidx : step + 1 + m + 1 = step + (m + 1) + 1 := by omega
    exact ⟨z2, (hz1.seq hz2).mono (by omega), hz2m.trans hz1m, hidx ▸ hz2i, hz2s, hidx ▸ hz2a⟩

private theorem exec_outSliceCode {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) {base stride B : ℕ} {v : ℕ → ℤ}
    (hbound : base + 9 * stride ≤ 16 * widthEnv f)
    (hB : 10 * B ≤ widthEnv f) (hvB : ∀ t < 10, (v t).natAbs ≤ B)
    (hxIn : x.regs rInAddr = base) (hxSt : x.regs rStride = stride)
    (hmem : ∀ t < 10, x.mem (base + t * stride) = Signed.encode (v t)) :
    ∃ y, ExecWithin w outSliceCode x y 186 ∧
      y.mem = Function.update x.mem (base + 9 * stride)
        (Signed.encode (∑ t ∈ range 10, chiCoeff 9 t * v t)) := by
  have hm0 : x.mem base = Signed.encode (v 0) := by
    simpa only [Nat.zero_mul, Nat.add_zero] using hmem 0 (by decide)
  unfold outSliceCode
  wram_exec* [hxIn, hm0]
  wram_call (exec_repeatOutAddStep hw hbound hB hvB 8 0 _ (by decide)
    (by simpa only [Nat.zero_mul, Nat.add_zero] using (by wram_simp [hxIn]))
    (by wram_simp [hxSt]) (by wram_simp [partialSum]) hmem)
    with z1 ⟨hz1m, hz1i, _, hz1a⟩
  wram_exec* [hz1i, hz1a]
  rw [Data.write_mem, hz1m, chiStep_formula v ⟨9, by decide⟩]
  rfl

theorem exec_phase7OutButterflyCode {f : RectCallFrame} {w : ℕ}
    (hw : rectButterflyWidth f ≤ w) (x : Data 48) (hs : HoldsSession f x)
    (a0 : ℕ → ℤ) (M0 : ℕ)
    (ha0B : ∀ idx < 10 ^ (10 * f.level), (a0 idx).natAbs ≤ M0)
    (hM0B : 10 ^ (10 * f.level) * M0 ≤ widthEnv f)
    (hxMem : ∀ idx < 10 ^ (10 * f.level), x.mem (f.scratchPtr + idx) = Signed.encode (a0 idx)) :
    ∃ y, ExecWithin w phase7OutButterflyCode x y
        (26 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 20) ∧
      HoldsSession f y ∧ Modifies (buf0Block f).footprint x.mem y.mem ∧
      ∀ idx < 10 ^ (10 * f.level),
        y.mem (f.scratchPtr + idx) =
          Signed.encode (lsbStages 10 10 chiCoeff (10 * f.level) a0 idx) := by
  set L := 10 * f.level
  have hsc_le : f.scratchPtr + 4 * 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).1
  have hfitW : Fits w (16 * widthEnv f) := fits_of_le_widthEnv hw le_rfl
  let StageInv (t : ℕ) (s : Data 48) : Prop :=
    Modifies (buf0Block f).footprint x.mem s.mem ∧
    ∀ idx < 10 ^ L, s.mem (f.scratchPtr + idx) = Signed.encode (lsbStages 10 10 chiCoeff t a0 idx)
  let MemInv (t hi lo : ℕ) (mem : ℕ → ℕ) : Prop :=
    Modifies (buf0Block f).footprint x.mem mem ∧
    ∀ hi' < 10 ^ (L - (t + 1)), ∀ d' < 10, ∀ lo' < 10 ^ t,
      mem (f.scratchPtr + ((hi' * 10 + d') * 10 ^ t + lo')) = Signed.encode
        (lsbStages 10 10 chiCoeff (if hi' < hi ∨ (hi' = hi ∧ lo' < lo) then t + 1 else t) a0
          ((hi' * 10 + d') * 10 ^ t + lo'))
  have htot (t) (ht : t < L) : 10 ^ (L - (t + 1)) * 10 ^ (t + 1) = 10 ^ L := by
    rw [← Nat.pow_add, Nat.sub_add_cancel ht]
  have htot3 (t) (ht : t < L) : 10 ^ (L - (t + 1)) * 10 * 10 ^ t = 10 ^ L := by
    rw [Nat.mul_assoc, Nat.mul_comm 10, ← Nat.pow_succ, htot t ht]
  unfold phase7OutButterflyCode
  wram_exec * [hs.rPow10_eq]
  have hstage := exec_kronStageLoop (radix := 10) (Tbody := 190) (Tpost := 0) (Tstage := 22)
      hw (by decide) (by decide) rC3 phase7OutLoBody .skip (by decide) StageInv MemInv
      (((((x.set rStage 0).set rStride 1).set rNumHi (10 ^ (10 * f.level))).set rC1 1).set rC3 10)
      (by regs_frame) (by decide) (by decide) ⟨by decide, by decide⟩
      (fun t htlt _ ⟨hmod, hsMem⟩ => ⟨hmod, fun hi' hhi' d' hd' lo' hlo' => by
        rw [ite_eq_right (by omega)]
        have hlt : (hi' * 10 + d') * 10 ^ t + lo' < 10 ^ (L - (t + 1)) * 10 * 10 ^ t := by
          stride_omega [hhi', hd', hlo']
        exact hsMem _ (htot3 t htlt ▸ hlt)⟩)
      (fun t hi lo _ s htlt hhi hlo _ ⟨hmod1, hMem1⟩ hsS hsHi hsLo hsSt hsC3 _ _ _ => by
        obtain ⟨hstride_pos, _, _, hhi10, hB_le, _, hvB, hw_dst⟩ :=
          kron_step_bounds (L := L) (by decide) (by decide) (by decide) htlt hhi hlo
            (fun r _ => chiCoeff_rowL1 r) ha0B hM0B
        unfold phase7OutLoBody
        refine WP.exists_execWithin ?_
        wram_call (exec_loadStridedAddr hw rInAddr rC3 rBuf0 s hstride_pos (by omega)
            hsHi hsC3 hsSt hsLo hsS.rBuf0_eq)
          with z1 ⟨hz1m, hz1In, hz1k⟩
        have hout := exec_outSliceCode hw z1 (base := f.scratchPtr + (hi * 10 * 10 ^ t + lo))
            (stride := 10 ^ t) (B := 10 ^ t * M0)
            (v := fun d => lsbStages 10 10 chiCoeff t a0 ((hi * 10 + d) * 10 ^ t + lo))
            (by omega) hB_le hvB hz1In ((hz1k _ (by decide)).trans hsSt)
            (fun d hd => by
              rw [hz1m, show f.scratchPtr + (hi * 10 * 10 ^ t + lo) + d * 10 ^ t =
                f.scratchPtr + ((hi * 10 + d) * 10 ^ t + lo) by ring]
              simpa only [lt_irrefl, and_false, or_self, ↓reduceIte] using
                hMem1 hi hhi d hd lo hlo)
        wram_call hout with z2 hz2m
        refine ⟨by omega, fun a ha => ?_, fun hi' hhi' d' hd' lo' hlo' => ?_⟩
        · rw [hz2m, Function.update_of_ne
            (fun (h : a = _) => ha (h ▸ hw_dst f.scratchPtr ⟨9, by decide⟩)), hz1m]
          exact hmod1 a ha
        · by_cases heq : hi = hi' ∧ lo = lo'
          · rcases heq with ⟨rfl, rfl⟩
            rcases eq_or_ne d' 9 with rfl | hd9
            · rw [show f.scratchPtr + ((hi * 10 + 9) * 10 ^ t + lo) =
                f.scratchPtr + (hi * 10 * 10 ^ t + lo) + 9 * 10 ^ t by ring,
                hz2m, Function.update_self, ite_eq_left (by omega)]
              exact congrArg Signed.encode
                (lsbStage_at_triple chiCoeff _ t hi 9 lo (by decide) hlo).symm
            · rw [hz2m, Function.update_of_ne (stride_addr_ne hd' (by decide) hlo hlo
                fun h => hd9 h.2.1.symm), hz1m, ite_eq_left (by omega),
                lsbStages, lsbStage_at_triple chiCoeff _ t hi d' lo hd' hlo,
                chiStep_formula _ ⟨d', hd'⟩, ite_eq_left (by omega : d' < 9)]
              simpa only [lt_irrefl, and_false, or_self, ↓reduceIte] using
                hMem1 hi hhi d' hd' lo hlo
          · rw [hz2m, Function.update_of_ne
              (stride_addr_ne hd' (by decide) hlo' hlo fun h => heq ⟨h.1, h.2.2⟩), hz1m]
            simpa only [show (hi' < hi ∨ (hi' = hi ∧ lo' < lo + 1)) ↔
              (hi' < hi ∨ (hi' = hi ∧ lo' < lo)) by omega] using hMem1 hi' hhi' d' hd' lo' hlo')
      (fun t _ hi _ _ ⟨hm1, hdm1⟩ =>
        ⟨hm1, fun hi' hhi' d' hd' lo' hlo' => by
          simpa only [show (hi' < hi + 1 ∨ (hi' = hi + 1 ∧ lo' < 0)) ↔
            (hi' < hi ∨ (hi' = hi ∧ lo' < 10 ^ t)) by omega] using hdm1 hi' hhi' d' hd' lo' hlo'⟩)
      (fun t _ s1 htlt _ ⟨hz1mod, hz1Done⟩ _ _ =>
        ⟨s1, ⟨0, le_rfl, .skip⟩, rfl, hz1mod, fun idx hidx => by
          simpa only [Data.set_mem] using
            mem_stage_of_triples (fun hi' hhi' d' hd' lo' hlo' => by
              simpa only [ite_eq_left (Or.inl hhi' : hi' < 10 ^ (10 * f.level - (t + 1)) ∨ _)] using
                hz1Done hi' hhi' d' hd' lo' hlo')
              idx ((htot t htlt).symm ▸ hidx)⟩)
      (by wram_simp) (by wram_simp) (by wram_simp [L]) (by wram_simp) (by wram_simp) (by wram_simp)
      ⟨Modifies.refl _ _, fun idx hidx => by
        simpa only [Data.set_mem, lsbStages] using hxMem idx hidx⟩
  wram_call hstage with y ⟨hySession, hymod, hyMem⟩
  refine ⟨?_, hySession, hymod, hyMem⟩
  dsimp only [L]
  simp only [Nat.reduceAdd]
  omega

end Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly.Internal
