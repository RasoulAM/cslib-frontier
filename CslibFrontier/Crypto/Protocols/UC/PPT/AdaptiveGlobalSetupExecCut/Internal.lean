/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
public import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
public import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Internal stateless import-simulation and raw bitstring tunnel helpers

Proof-only stateless word-level import simulation (`ImportSim`) and raw channel-tagged bitstring
port tunnel under `Cslib.Crypto.Protocols.UC.AdaptiveGlobalSetupPPTInternal`, letting
`CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveGlobalSetupExecCut.Certificates` and
`CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveGlobalSetupExecCut.Execution` tunnel any
`WordInterface` (including `WordInterface.empty` and multi-channel dependent setups) through
existing closed-model adaptive-UC certificates without duplicating their codecs. Privately imported
by both modules and never re-exported on their public surfaces.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AdaptiveGlobalSetupPPTInternal.mapImport`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalSetupPPTInternal.ImportSim`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalSetupPPTInternal.ImportSim.mapCert`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalSetupPPTInternal.ImportSim.ofPortMap`.
* `Cslib.Crypto.Protocols.UC.AdaptiveGlobalSetupPPTInternal.rawPort`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalSetupPPTInternal.rawQuery`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalSetupPPTInternal.rawReplyHdl`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalSetupPPTInternal.liftNetWord`.

## Main results

* `Cslib.Crypto.Protocols.UC.AdaptiveGlobalSetupPPTInternal.ImportSim.simulate_lowerWith`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalSetupPPTInternal.ImportSim.support_subset`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalSetupPPTInternal.ImportSim.shiftParam_poly`.
* `Cslib.Crypto.Protocols.UC.AdaptiveGlobalSetupPPTInternal.exists_polytime_replyNorm_bound`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalSetupPPTInternal.isOraclePPTOn_rawReplyHdl`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalSetupPPTInternal.take_rawReplyHdl_eq`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalSetupPPTInternal.rawQuery_cancel`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AdaptiveGlobalSetupPPTInternal

open Cslib.Probability Turing.MultiTapeTM

/-- Replace every import query of `M` by a stateless handler `τ`, leaving `State` and `init`
unchanged. -/
@[expose] def mapImport {ιJ ιK ιE : Type} {J : ιJ → Type} {K : ιK → Type} {E : ιE → Type}
    (τ : (q : ιJ) → ProbOracleComp K (J q)) (M : Machine J E) : Machine K E where
  State := M.State
  init := M.init
  handle q s := ProbOracleComp.simulate τ ((M.handle q).run s)

/-- Stateless, polynomial-time word-level realization of an import handler `τ` from `iJ` to `iK`
with a unary polynomial-time reply-bound inflation `shift`. -/
structure ImportSim {ιJ ιK : Type} {J : ιJ → Type} {K : ιK → Type}
    (iJ : WordInterface J) (iK : WordInterface K)
    (τ : (q : ιJ) → ProbOracleComp K (J q)) : Type where
  /-- Reply-bound inflation needed on `iJ` so simulated `iK` replies of length `≤ b` are uncut. -/
  shift : ℕ → ℕ
  /-- `shift` is computable in polynomial time on unary inputs. -/
  shift_poly : ComputableInPolyTime shift encUnary encUnary
  /-- Word-level stateless handler answering an `iJ` request using `iK`'s function oracle. -/
  hdl : ℕ → iJ.Channel × List Bool → FunctionOracleComp iK.Channel (List Bool)
  /-- `hdl` is uniform strict oracle-PPT in `(1^b, (ch, w))`. -/
  hdl_ppt : IsOraclePPTOn (encStatelessHandlerCall encUnary (encFinite iJ.Channel)) encBits
    (fun x => hdl x.1 x.2)
  /-- Exact simulation of each `iJ.lowerQuery B q` whenever `shift b ≤ B`. -/
  sim_query : ∀ (b B : ℕ), shift b ≤ B → ∀ q : ιJ,
    ProbOracleComp.simulate (hdl b) (iJ.lowerQuery B q) = ProbOracleComp.lowerWith iK b (τ q)

namespace ImportSim

variable {ιJ ιK ιE α : Type} {J : ιJ → Type} {K : ιK → Type} {E : ιE → Type}
  {iJ : WordInterface J} {iK : WordInterface K} {iE : WordInterface E}
  {τ : (q : ιJ) → ProbOracleComp K (J q)}

/-- `ImportSim.sim_query` lifts from single queries to arbitrary `ProbOracleComp` programs. -/
theorem simulate_lowerWith (s : ImportSim iJ iK τ) {b B : ℕ} (hB : s.shift b ≤ B)
    (prog : ProbOracleComp J α) :
    ProbOracleComp.simulate (s.hdl b) (ProbOracleComp.lowerWith iJ B prog) =
      ProbOracleComp.lowerWith iK b (ProbOracleComp.simulate τ prog) := by
  rw [ProbOracleComp.lowerWith, ProbOracleComp.lowerWith, ProbOracleComp.simulate_simulate,
    ProbOracleComp.simulate_simulate]
  exact congrArg (ProbOracleComp.simulate · prog) (funext (s.sim_query b B hB))

/-- Lowered support after simulating `τ` at bound `b` lies in `iJ`'s support at `B ≥ shift b`. -/
theorem support_subset (s : ImportSim iJ iK τ) {b B : ℕ} (hB : s.shift b ≤ B)
    (prog : ProbOracleComp J α) :
    OracleComp.support (ProbOracleComp.lowerWith iK b (ProbOracleComp.simulate τ prog)) ⊆
      OracleComp.support (ProbOracleComp.lowerWith iJ B prog) := by
  rw [← s.simulate_lowerWith hB prog, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  unfold OracleComp.support
  rw [OracleComp.supportWith_interpret]
  exact OracleComp.supportWith_mono
    (fun | .inl _ => Set.subset_univ _ | .inr _ => Set.subset_univ _) _

/-- Shifting `PPTParam.replyBound` by `s.shift` is polynomial-time computable. -/
theorem shiftParam_poly (s : ImportSim iJ iK τ) :
    ComputableInPolyTime (fun p : PPTParam 0 =>
      (⟨p.secParam, s.shift p.replyBound, p.corrupted⟩ : PPTParam 0))
      (encPPTParam 0) (encPPTParam 0) := by
  have := s.shift_poly
  realize_ppt

/-- Transport a `PPTCertificate` along `mapImport τ` while preserving its `StateCodec`. -/
@[expose] noncomputable def mapCert (s : ImportSim iJ iK τ)
    {M : ℕ → Finset (Fin 0) → Machine J E} (cert : PPTCertificate M iJ iE) :
    PPTCertificate (fun κ C => mapImport τ (M κ C)) iK iE where
  codec := cert.codec
  init := cert.init
  normalize := cert.normalize
  growth p w := cert.growth ⟨p.secParam, s.shift p.replyBound, p.corrupted⟩ w
  growth_poly := by
    have hpb := s.shiftParam_poly.polyBounded_length
    growth_poly [cert.growth_poly, hpb]
  handle := by
    let EIn := encHandlerCall (encPPTParam 0) (encFinite iE.Channel) encBits
    have hprep : ComputableInPolyTime
        (fun x : PPTParam 0 × (iE.Channel × List Bool) × List Bool =>
          ((⟨x.1.secParam, s.shift x.1.replyBound, x.1.corrupted⟩ : PPTParam 0), x.2)) EIn EIn :=
      (s.shiftParam_poly.comp (.fst _ _)).prod (.snd _ _)
    have hh : IsOraclePPTOn (encStatelessHandlerCall EIn (encFinite iJ.Channel)) encBits
        (fun x => s.hdl (Prod.fst x.1).replyBound x.2) :=
      s.hdl_ppt.preprocess
        (prepare := fun x : (PPTParam 0 × _) × _ => ((Prod.fst x.1).replyBound, x.2))
        (((by fun_prop : ComputableInPolyTime PPTParam.replyBound (encPPTParam 0) encUnary).comp
          ((ComputableInPolyTime.fst _ _).comp (.fst _ _))).prod (.snd _ _))
    refine (cert.handle.isOraclePPTOn_simulate (operationEncoding := encFinite iJ.Channel)
      (handler := fun x req => s.hdl x.1.replyBound req) hprep hh).of_eq fun ⟨p, ⟨ch, w⟩, st⟩ => ?_
    dsimp only [wordHandle, mapImport, StateT.run]
    rw [ProbOracleComp.simulate_map, s.simulate_lowerWith le_rfl]
  preserve p req st res hres := by
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    exact cert.preserve ⟨p.secParam, s.shift p.replyBound, p.corrupted⟩ req st _
      (OracleComp.mem_supportWith_map_iff.mpr ⟨y, s.support_subset le_rfl _ hy, rfl⟩)

/-- Build an `ImportSim` from a `WordInterface.PortMap` with additive reply-length overhead `c₀`. -/
@[expose] def ofPortMap (m : WordInterface.PortMap iJ iK) (c₀ : ℕ)
    (hlen : ∀ c u, (m.replyMap c u).length ≤ u.length + c₀) :
    ImportSim iJ iK (fun q => m.replyBack q <$> ProbOracleComp.query (m.queryMap q)) where
  shift b := b + c₀
  shift_poly := by realize_ppt
  hdl b req := m.replyMap req.1 <$> (List.take b <$> ProbOracleComp.query
    (spec := fun _ : iK.Channel × List Bool => List Bool)
    (m.channelMap req.1, m.wordMap req.1 req.2))
  hdl_ppt := by
    have : ComputableInPolyTime m.channelMap (encFinite iJ.Channel) (encFinite iK.Channel) :=
      .of_finite _
    have := m.wordMap_poly
    have := m.replyMap_poly
    dsimp only [encStatelessHandlerCall]
    realize_ppt
  sim_query b B hB q := by
    simp only [WordInterface.lowerQuery, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query, Functor.map_map, m.channelMap_channel, m.wordMap_request]
    exact congrArg (· <$> _) (funext fun u => by
      rw [List.take_of_length_le ((hlen _ _).trans
          ((Nat.add_le_add_right (List.length_take_le b u) c₀).trans hB)), m.decodeReply_replyMap])

end ImportSim

variable {ι ιK α : Type} {I : ι → Type} {K : ιK → Type}

/-- Unary polynomial-time upper bound on normalized reply lengths of `iI` after `List.take b`. -/
theorem exists_polytime_replyNorm_bound (iI : WordInterface I) :
    ∃ f : ℕ → ℕ, ComputableInPolyTime f encUnary encUnary ∧
      ∀ (b : ℕ) (c : iI.Channel) (w u : List Bool),
        (iI.reply (iI.decodeQuery c w) (iI.decodeReply (iI.decodeQuery c w) (u.take b))).length ≤
          f b := by
  obtain ⟨C, d, hnorm⟩ := iI.computable_replyNormalize.polyBounded_length.exists_le
  let K₀ := 2 * Nat.card iI.Channel + 2
  have hpow : ∀ k : ℕ, ComputableInPolyTime (fun b : ℕ => (K₀ + b) ^ k) encUnary encUnary :=
    fun k => by
      induction k with
      | zero => simpa only [pow_zero] using ComputableInPolyTime.const 1
      | succ _ ih =>
        simp only [pow_succ]
        realize_ppt
  have := hpow d
  refine ⟨fun b => C * (K₀ + b) ^ d, by realize_ppt, fun b c w u => ?_⟩
  rw [iI.reply_decodeReply, (iI.request_decodeQuery c w).1]
  have hch := length_encFinite_lt c
  exact (hnorm (c, u.take b)).trans
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by enc_len [List.length_take, K₀]) d))

/-- Inhabited raw channel-tagged bitstring `WordPort` representing `iI` (even when `iI.Channel` is
empty). -/
noncomputable abbrev rawPort (iI : WordInterface I) :
    WordPort (Option iI.Channel × List Bool) (List Bool) :=
  WordPort.ofDecoder (Decoder.pair (Decoder.finite (Option iI.Channel)) Decoder.bits) Decoder.bits

/-- Execute a raw channel-tagged query against `iI`, returning the encoded reply (or `[]` on
`none`). -/
@[expose] def rawQuery (iI : WordInterface I) :
    Option iI.Channel × List Bool → ProbOracleComp I (List Bool)
  | (some c, w) => iI.reply (iI.decodeQuery c w) <$> ProbOracleComp.query (iI.decodeQuery c w)
  | (none, _) => pure []

/-- Word-level handler executing a decoded `rawPort iI` request through `chMap` on `iK`. -/
@[expose] noncomputable def rawReplyHdl (iI : WordInterface I) (iK : WordInterface K)
    (chMap : iI.Channel → iK.Channel) (b : ℕ) (req : List Bool) :
    FunctionOracleComp iK.Channel (List Bool) :=
  match ((rawPort iI).queryDecoder.decode req).1 with
  | some c =>
    let q := iK.decodeQuery (chMap c) ((rawPort iI).queryDecoder.decode req).2
    iK.reply q <$> ProbOracleComp.lowerWith iK b (ProbOracleComp.query q)
  | none => pure []

/-- `rawReplyHdl` is uniform strict oracle-PPT whenever `lim` and `req` are polynomial time. -/
theorem isOraclePPTOn_rawReplyHdl (iI : WordInterface I) (iK : WordInterface K)
    (chMap : iI.Channel → iK.Channel) {encIn : α ↪ List Bool} {lim : α → ℕ} {req : α → List Bool}
    (hlim : ComputableInPolyTime lim encIn encUnary)
    (hreq : ComputableInPolyTime req encIn encBits) :
    IsOraclePPTOn encIn encBits (fun a => rawReplyHdl iI iK chMap (lim a) (req a)) := by
  have hd : ComputableInPolyTime (fun a => (rawPort iI).queryDecoder.decode (req a))
      encIn (encProd (encFinite (Option iI.Channel)) encBits) :=
    (rawPort iI).queryDecoder.computableInPolyTime.comp hreq
  exact IsOraclePPTOn.finite_cases (tagEncoding := encFinite (Option iI.Channel))
    (tag := fun a => ((rawPort iI).queryDecoder.decode (req a)).1)
    (branch := fun oc a => match oc with
      | some c =>
        let q := iK.decodeQuery (chMap c) ((rawPort iI).queryDecoder.decode (req a)).2
        iK.reply q <$> ProbOracleComp.lowerWith iK (lim a) (ProbOracleComp.query q)
      | none => pure [])
    (by realize_ppt) fun
      | none => (ComputableInPolyTime.const ([] : List Bool)).isOraclePPTOn
      | some c => iK.isOraclePPTOn_lowerWith_decodeQuery (by realize_ppt) (by realize_ppt) hlim

/-- Truncating a prefixed `rawReplyHdl` output to `B` is a no-op once `B` covers the prefix and
every normalized `iK` reply at bound `b`. -/
theorem take_rawReplyHdl_eq (iI : WordInterface I) (iK : WordInterface K)
    (chMap : iI.Channel → iK.Channel) (pfx : List Bool) {b B : ℕ}
    (hbd : ∀ c w (u : List Bool), (iK.reply (iK.decodeQuery (chMap c) w)
      (iK.decodeReply (iK.decodeQuery (chMap c) w) (u.take b))).length + pfx.length ≤ B)
    (hpfx : pfx.length ≤ B) (p : Option iI.Channel × List Bool) :
    List.take B <$> ((pfx ++ ·) <$> rawReplyHdl iI iK chMap b ((rawPort iI).query p)) =
      (pfx ++ ·) <$> rawReplyHdl iI iK chMap b ((rawPort iI).query p) := by
  dsimp only [rawReplyHdl]
  rw [(rawPort iI).queryDecoder.decode_enc]
  rcases p with ⟨_ | c, w⟩
  · simp only [map_pure, List.append_nil, List.take_of_length_le hpfx]
  · dsimp only
    rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery]
    simp only [Functor.map_map]
    exact congrArg (· <$> _) (funext fun u =>
      List.take_of_length_le (by simpa only [List.length_append, Nat.add_comm] using hbd c w u))

/-- Decoding the reply of `rawQuery` on an encoded `iI` query recovers `ProbOracleComp.query q`. -/
theorem rawQuery_cancel (iI : WordInterface I) (q : ι) :
    iI.decodeReply q <$> rawQuery iI (some (iI.channel q), iI.request q) =
      ProbOracleComp.query q := by
  dsimp only [rawQuery]
  generalize hd : iI.decodeQuery (iI.channel q) (iI.request q) = q'
  cases hd.symm.trans (iI.decodeQuery_request q)
  simp only [Functor.map_map, iI.decodeReply_reply, id_map']

/-- Insert a `false` (`Sum.inl`) tag bit after the `true :: true` `.net` prefix of an
`adaptiveNet` word. -/
@[expose] def liftNetWord (w : List Bool) : List Bool :=
  if w.headD false && w.tail.headD false then true :: true :: false :: w.tail.tail else w

end Cslib.Crypto.Protocols.UC.AdaptiveGlobalSetupPPTInternal
