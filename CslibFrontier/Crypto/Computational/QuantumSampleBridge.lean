/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.QuantumSample
public import CslibFrontier.Crypto.Computational.QuantumWord
import CslibFrontier.Crypto.Computational.QuantumSampleElimination
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Relocation
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Tactic.RealizePPT

/-!
# Read-only challenges under word-input strict-QPT indistinguishability

The simulation is pointwise in the challenge. The same closed test and the
same classical advice work in both experiments. An advised reader starts with one
copy of its prescribed state. Adaptive reads reuse the same classical challenge
while the device state evolves. The zero-initialized case uses an empty register.

## Main results

* `HasPolyTimeView.exists_advised_closed_test` preserves the reader's initial quantum advice.
* `QuantumAdviceIndistinguishable.readOnly` transfers a word bound to the advised reader.
* `HasPolyTimeView.exists_closed_test` constructs one uniform closed test with
  polynomial classical advice and proves equality of output laws for every sample.
* `NonuniformQPTIndistinguishable.readOnly` proves that the reader has negligible
  distinguishing advantage if the encoded ensembles are indistinguishable by
  strict-QPT word tests with classical advice.
-/

public noncomputable section

namespace Cslib.Crypto

open Protocols.UC Protocols.UC.Quantum Turing.MultiTapeTM Cslib.Probability Cslib.Quantum

-- The read port returns a complete word. The device supplies at most the bit the
-- lowered reader uses. Identity relocation normalizes malformed device payloads.
private def answerWord {Ch : Type} (w : List Bool) :
    (DeviceOperation ⊕ Ch) × List Bool → FunctionOracleComp (DeviceOperation ⊕ Empty) (List Bool)
  | (.inl op, a) => List.take 1 <$> remapQuery id (.inl op, a)
  | (.inr _, _) => pure w

/-- Replacing classical reads by a pure reply preserves elementary device requests. -/
private theorem queriesSatisfy_eraseRead {ι V Y α : Type} (y : Y)
    (p : ProbOracleComp (QPorts V (fun _ : ι => Empty) (fun _ => Y)) α)
    (h : OracleComp.QueriesSatisfy IsElementaryReq p) :
    OracleComp.QueriesSatisfy IsElementaryReq (eraseRead y p) := by
  unfold eraseRead
  refine ProbOracleComp.QueriesSatisfy.simulate
    (p := fun r => IsElementaryReq (.inr r)) (p' := fun r => IsElementaryReq (.inr r))
    h ?_
  rintro (⟨k, w, U | _⟩ | ⟨i, e⟩) hq
  · exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inl _)) hq
  · exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inl _)) trivial
  · exact OracleComp.QueriesSatisfy.pure y

/-- Erasing the typed read port agrees with serving the fixed, encoded reply after lowering.
The original device requests use canonical encodings. Identity relocation preserves
their wire addresses. The single-bit prefix suffices for measurements. -/
private theorem qLowerWith_eraseRead {ι V Y α : Type} (port : WordInterface (fun _ : ι => Y))
    (lend : ∀ _ : ι, Empty ≃ Fin 0) (pos : WirePos V) (y : Y) (w : List Bool)
    (hword : ∀ i, port.reply i y = w)
    (prog : ProbOracleComp (QPorts V (fun _ : ι => Empty) (fun _ => Y)) α) :
    qLowerWith WordInterface.empty (lendCard := fun _ => 0) (fun i => i.elim)
        pos 0 (eraseRead y prog) =
      ProbOracleComp.simulate (answerWord w) (qLowerWith port lend pos w.length prog) := by
  rw [qLowerWith, qLowerWith, eraseRead, ProbOracleComp.simulate_simulate,
    ProbOracleComp.simulate_simulate]
  congr 1
  funext q
  rcases q with op | ⟨i, e⟩
  · simp only [answerRead, ProbOracleComp.simulate_query, qLowerQuery]
    exact (simulate_lowerOp_of_remap (answerWord w) id (List.take 1)
      (fun _ _ => rfl) (fun _ => by simp) pos pos (fun _ => rfl) op).symm
  · simp only [answerRead, ProbOracleComp.simulate_pure, qLowerQuery,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, answerWord, map_pure,
      List.take_length]
    rw [← hword i, port.decodeReply_reply]
    rfl

/-- A uniform strict oracle-PPT word program stays strict oracle PPT when its
classical port returns a word computed in polynomial time from the caller input.
Its environment reply limit is the length of that word. Device replies need only
their first bit because measurements inspect one bit and gates ignore replies. -/
private theorem isOraclePPTOn_answerWord {α β Ch : Type} [DecidableEq Ch]
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {prog : EnvParam → FunctionOracleComp (DeviceOperation ⊕ Ch) β}
    {k : α → ℕ} {z w : α → List Bool}
    (hprog : IsOraclePPTOn encEnvParam output prog)
    (hk : ComputableInPolyTime k input encUnary)
    (hz : ComputableInPolyTime z input encBits)
    (hw : ComputableInPolyTime w input encBits) :
    IsOraclePPTOn input output
      (fun x => ProbOracleComp.simulate (answerWord (w x)) (prog ⟨k x, (w x).length, z x⟩)) := by
  let prep (x : α) : EnvParam := ⟨k x, (w x).length, z x⟩
  have hprep : ComputableInPolyTime prep input encEnvParam := by
    realize_ppt [prep]
  let _ := hprog.finite_operations
  let call := encStatelessHandlerCall input (encFinite (DeviceOperation ⊕ Ch))
  let Req := (DeviceOperation ⊕ Ch) × List Bool
  refine hprog.isOraclePPTOn_simulate (operationEncoding := encFinite (DeviceOperation ⊕ Ch))
    (handler := fun x => answerWord (w x)) hprep ?_
  refine IsOraclePPTOn.finite_cases (input := call)
    (tagEncoding := encFinite (DeviceOperation ⊕ Ch))
    (tag := fun x : α × Req => x.2.1)
    (branch := fun ch x => answerWord (w x.1) (ch, x.2.2))
    (by unfold call Req encStatelessHandlerCall; realize_ppt) ?_
  rintro (op | ch)
  · have hreq : ComputableInPolyTime
        (fun x : α × Req => remapWord (Ch := Empty) id (.inl op, x.2.2)) call encBits :=
      (computable_remapWord (α := α) (Ch := Empty) (φ := fun _ => id)
        (ComputableInPolyTime.snd input encUnary)).comp
        (g := fun x : α × Req => (x.1, Sum.inl op, x.2.2))
        (by unfold call Req encStatelessHandlerCall; realize_ppt)
    exact IsOraclePPTOn.query_take (Sum.inl op : DeviceOperation ⊕ Empty) hreq
      (ComputableInPolyTime.const 1)
  · exact (hw.comp (ComputableInPolyTime.fst input _)).isOraclePPTOn

section Transfer

variable {ι : Type} {X Y : ℕ → Type}
    {enc : ∀ k, X k → List Bool} {port : DepWordInterface (fun k (_ : ι) => Y k)}
    {lend : ∀ _ : ℕ, ι → Empty ≃ Fin 0}
    {D : ∀ k, QEnvironmentOn (fun _ (_ : ι) => Empty) (fun _ => Y k)}
    {view : ∀ k, X k → Y k} {z : ℕ → List Bool} {a : QuantumAdvice}

/-- Compile a read-only test into one uniform device program, pointwise on the
classical challenge. The closed test starts on the reader's same quantum advice.
Its classical advice combines the view's advice code and the reader's input.
The statement does not require either challenge distribution to be samplable. -/
theorem HasPolyTimeView.exists_advised_closed_test (hv : HasPolyTimeView enc port view)
    (hD : (DepQEnvironmentOn.diagonal D).IsQPTWithAdvice (cardS := fun _ _ => 0) port lend a)
    (hz : PolynomiallyBounded (fun k => (z k).length)) :
    ∃ (T : ℕ → List Bool → Game) (aux : ℕ → List Bool),
      IsQPTWithAdvice a encBool T ∧ PolynomiallyBounded (fun k => (aux k).length) ∧
      ∀ k x, readOnlyTest (D k) k (z k) (view k x) =
        T k (encProd encBits encBits (aux k, enc k x)) := by
  obtain ⟨A, code, advice, f, ha, hf, hview⟩ := hv
  obtain ⟨pos, hp, helem, hinit⟩ := hD
  let input := encProd encUnary (encProd (encProd code encBits) encBits)
  have u := ComputableInPolyTime.id' (encIn := input)
  have hword := hf.comp (u.fst'.prod (u.snd'.fst'.fst'.prod u.snd'.snd'))
  have hs := isOraclePPTOn_answerWord hp u.fst' u.snd'.fst'.snd' hword
  obtain ⟨prog, hprog, heq⟩ := exists_word_program hs
  obtain ⟨p, hp⟩ := exists_advised_output hprog
  obtain ⟨T, ht⟩ := hp a
  refine ⟨T, fun k => encProd code encBits (advice k, z k), ⟨prog, p, hprog, ht⟩, ?_, ?_⟩
  · simp only [length_encProd, encBits_apply]
    exact (((PolynomiallyBounded.const 2).mul ha).add (PolynomiallyBounded.const 1)).add hz
  intro k x
  let aux := encProd code encBits (advice k, z k)
  let word := encProd encBits encBits (aux, enc k x)
  let y := view k x
  let w := f (k, advice k, enc k x)
  obtain ⟨m, hm, h⟩ := (hinit k (z k)).exists_closed_run (eraseRead y (D k k (z k)))
    (queriesSatisfy_eraseRead y _ (helem k (z k))) (p.eval (k + word.length))
  rw [qLowerWith_eraseRead (port.atParam k) (lend k) (pos k) y w
    (fun i => hview k i x)] at h
  rw [readOnlyTest_eq_runWith_eraseRead, ← ht k word m hm]
  have he := heq k ((advice k, z k), enc k x) _ (deviceOracle m Unit)
    (a.extend k m ((Nat.le_add_right _ _).trans hm))
  exact h.symm.trans (congrArg (PMF.map Prod.fst) he.symm)

/-- Substituting an efficiently prepared view of the same sample incurs no additional
distinguishing loss. Both experiments use the very same test and advice state. -/
theorem QuantumAdviceIndistinguishable.readOnly {p q : ∀ k, PMF (X k)}
    (h : QuantumAdviceIndistinguishable
      (fun k => (p k).map (enc k)) (fun k => (q k).map (enc k)))
    (hD : (DepQEnvironmentOn.diagonal D).IsQPTWithAdvice (cardS := fun _ _ => 0) port lend a)
    (hz : PolynomiallyBounded (fun k => (z k).length))
    (hv : HasPolyTimeView enc port view) :
    Negligible fun k =>
      Game.advantage ((p k).bind fun x => readOnlyTest (D k) k (z k) (view k x))
        ((q k).bind fun x => readOnlyTest (D k) k (z k) (view k x)) := by
  obtain ⟨T, aux, hT, haux, heq⟩ := hv.exists_advised_closed_test hD hz
  simpa only [PMF.bind_map, Function.comp_def, heq] using h a T hT aux haux

/-- A read-only quantum test has exactly the law of an ordinary closed
quantum test on the encoded sample with polynomial classical advice.
No assumption on the sample distribution or its efficient samplability
is needed. The advice combines the view's advice and the reader's input. -/
theorem HasPolyTimeView.exists_closed_test (hv : HasPolyTimeView enc port view)
    (hD : (DepQEnvironmentOn.diagonal D).IsQPT (cardS := fun _ _ => 0) port lend)
    (hz : PolynomiallyBounded (fun k => (z k).length)) :
    ∃ (T : ℕ → List Bool → PMF Bool) (advice : ℕ → List Bool),
      IsQPT encBool T ∧ PolynomiallyBounded (fun k => (advice k).length) ∧
      ∀ k x, readOnlyTest (D k) k (z k) (view k x) =
        T k (encProd encBits encBits (advice k, enc k x)) := by
  obtain ⟨T, aux, hT, haux, heq⟩ := hv.exists_advised_closed_test hD.withEmptyAdvice hz
  exact ⟨T, aux, isQPTWithAdvice_empty_iff.mp hT, haux, heq⟩

/-- If strict-QPT word tests with classical advice cannot distinguish the encoded
ensembles, then every strict-QPT reader of an efficient view has negligible advantage.
Both experiments use the same reader, view and classical advice. -/
theorem NonuniformQPTIndistinguishable.readOnly {p q : ∀ k, PMF (X k)}
    (h : NonuniformQPTIndistinguishable
      (fun k => (p k).map (enc k)) (fun k => (q k).map (enc k)))
    (hD : (DepQEnvironmentOn.diagonal D).IsQPT (cardS := fun _ _ => 0) port lend)
    (hz : PolynomiallyBounded (fun k => (z k).length))
    (hv : HasPolyTimeView enc port view) :
    Negligible fun k =>
      Game.advantage ((p k).bind fun x => readOnlyTest (D k) k (z k) (view k x))
        ((q k).bind fun x => readOnlyTest (D k) k (z k) (view k x)) := by
  obtain ⟨T, a, hT, ha, heq⟩ := hv.exists_closed_test hD hz
  have htest := h T hT a ha
  simpa only [PMF.bind_map, Function.comp_def, heq] using htest

end Transfer

/-! ## Two adaptive reads

The first request carries the auxiliary word. The second request carries the
first reply. The reader returns the first bit of the second reply while retaining
an arbitrary advice register. The example also covers the empty challenge.
-/

namespace TwoReads

private abbrev bits : WordPort (List Bool) (List Bool) where
  query := encBits
  queryDecoder := Decoder.bits
  reply := encBits
  replyDecoder := Decoder.bits

private abbrev ask {V : Type} (u : List Bool) :=
  liftC (V := V) (L := fun _ : List Bool => Empty) (Q := fun _ => List Bool) u

private abbrev lend (_ : ℕ) (_ : List Bool) : Empty ≃ Fin 0 := Equiv.equivOfIsEmpty _ _

private theorem ask_ppt {α : Type} {enc : α ↪ List Bool} {q : α → List Bool} {b : α → ℕ}
    (hq : ComputableInPolyTime q enc encBits) (hb : ComputableInPolyTime b enc encUnary) :
    IsOraclePPTOn enc encBits (fun x => qLowerWith (.net bits) (lend 0)
      Function.Embedding.ofIsEmpty (b x) (ask (V := Empty) (q x))) := by
  have hr : ComputableInPolyTime
      (fun x => encProd encBits (encList encUnary) (q x, [])) enc encBits := by
    realize_ppt
  exact (IsOraclePPTOn.query_take (Sum.inr () : DeviceOperation ⊕ Unit) hr hb).map
    ComputableInPolyTime.id'

private theorem encoded_view {X : ℕ → Type} (enc : ∀ k, X k → List Bool) :
    HasPolyTimeView (Y := fun _ => List Bool) enc (DepWordInterface.const (.net bits)) enc :=
  ⟨List Bool, encBits, fun _ => [], fun x => x.2.2, PolynomiallyBounded.const 0,
    by realize_ppt, fun _ _ _ => rfl⟩

private abbrev reader (a : QuantumAdvice) :
    QEnvironmentOn (fun _ (_ : List Bool) => Empty) (fun _ => List Bool) where
  Reg k := Fin (a.width k)
  init k _ := a.state k
  prog _ z := do
    let u ← ask z
    (fun v => v.headD false) <$> ask u

private theorem reader_qpt (a : QuantumAdvice) :
    (DepQEnvironmentOn.ofFixed (reader a)).IsQPTWithAdvice
      (DepWordInterface.const (.net bits)) lend a := by
  refine ⟨fun _ => Fin.valEmbedding, ?_, ?_, fun _ _ _ _ _ => rfl⟩
  · simp only [DepQEnvironmentOn.ofFixed, DepQEnvironmentOn.diagonal, reader,
      qLowerWith_bind, qLowerWith_map]
    have h₁ := ask_ppt (q := EnvParam.aux) (b := EnvParam.replyBound)
      (enc := encEnvParam) (by realize_ppt) (by realize_ppt)
    have h₂ := ask_ppt (q := fun x : EnvParam × List Bool => x.2) (b := fun x => x.1.replyBound)
      (enc := encProd encEnvParam encBits) (by realize_ppt) (by realize_ppt)
    exact h₁.bind_with (h₂.map (f := fun w => w.headD false) (by realize_ppt))
  · intro k z
    refine OracleComp.QueriesSatisfy.bind ?_ fun w => ?_
    · exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inr _)) trivial
    · rw [OracleComp.queriesSatisfy_map_iff]
      exact OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inr _)) trivial

private theorem read_twice (a : QuantumAdvice) (k : ℕ) (z y : List Bool) :
    readOnlyTest (reader a) k z y = PMF.pure (y.headD false) := by
  rw [readOnlyTest_eq_runWith_eraseRead]
  simp only [reader, eraseRead, ask, liftC, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, answerRead,
    pure_bind, map_pure, ProbOracleComp.runWith_pure, PMF.pure_map]

private example (state : QuantumAdvice) :
    ∃ (T : ℕ → List Bool → PMF Bool) (a : ℕ → List Bool),
      IsQPTWithAdvice state encBool T ∧ PolynomiallyBounded (fun k => (a k).length) ∧
      ∀ k (w : List Bool), T k (encProd encBits encBits (a k, w)) = PMF.pure (w.headD false) := by
  obtain ⟨T, a, hT, ha, heq⟩ :=
    (encoded_view (X := fun _ => List Bool) (fun _ => encBits)).exists_advised_closed_test
      (D := fun _ => reader state) (reader_qpt state) (z := fun _ => [true])
      (PolynomiallyBounded.const 1)
  exact ⟨T, a, hT, ha, fun k w => (heq k w).symm.trans (read_twice state k [true] w)⟩

end TwoReads

end Cslib.Crypto
