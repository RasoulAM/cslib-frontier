/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.Defs

/-!
# Internal Log Prefix and Merge Lemmas for Raft Safety

Internal structural log invariants (`HasPrefix`, `GoodLog`) and `mergeSuffix`/`mergeLog` prefix
preservation lemmas used by the Raft safety invariant modules; not re-exported by
`CslibFrontier.Computability.Distributed.Raft.Basic`.

## Main definitions

* `Cslib.Distributed.Raft.HasPrefix`: log prefix containment at a given 1-based length `k`.
* `Cslib.Distributed.Raft.GoodLog`: structural log well-formedness relative to a per-term leader
  log map (positive terms, monotone terms, and per-term leader-prefix agreement).

## Main results

* `Cslib.Distributed.Raft.hasPrefix_logTerm`,
  `Cslib.Distributed.Raft.le_length_of_hasPrefix_append_term_gt`,
  `Cslib.Distributed.Raft.length_pos_of_logUpToDate`: shared log-prefix term, suffix-length, and
  `LogUpToDate` non-emptiness helpers.
* `Cslib.Distributed.Raft.mergeLog_preserves_common_prefix`: `mergeLog` never truncates or alters
  any prefix on which the follower log already agrees with the leader log.
* `Cslib.Distributed.Raft.GoodLog.mergeLog_dichotomy`: under `GoodLog`, `mergeLog` either leaves
  the follower log unchanged or replaces it with `L.take (prevIdx + entries.length)`, preserving
  `GoodLog` and agreeing with `L` up through `prevIdx + entries.length`.
* `Cslib.Distributed.Raft.goodLog_append_singleton`: appending a current-term entry preserves
  `GoodLog` and term upper bounds.
-/

public section

namespace Cslib.Distributed.Raft

/-- `HasPrefix l L k` holds when `l` has length at least `k` and agrees with `L` on its first
`k` entries. -/
@[expose] def HasPrefix {V : Type*} (l L : List (LogEntry V)) (k : ℕ) : Prop :=
  k ≤ l.length ∧ l.take k = L.take k

/-- Extending a log on the right preserves `HasPrefix`. -/
theorem hasPrefix_of_prefix {V : Type*} {l₁ l₂ L : List (LogEntry V)} {k : ℕ}
    (hp : l₁ <+: l₂) (h : HasPrefix l₁ L k) : HasPrefix l₂ L k := by
  obtain ⟨r, rfl⟩ := hp
  exact ⟨le_trans h.1 (by simp), by rw [List.take_append_of_le_length h.1, h.2]⟩

/-- `HasPrefix` is downward closed in the prefix length `k`. -/
theorem hasPrefix_mono {V : Type*} {l L : List (LogEntry V)} {i k : ℕ}
    (hik : i ≤ k) (h : HasPrefix l L k) : HasPrefix l L i :=
  ⟨le_trans hik h.1,
    by simpa [List.take_take, Nat.min_eq_left hik] using congrArg (List.take i) h.2⟩

/-- Two logs agreeing on their first `k` entries (`HasPrefix L₁ L₂ k`) have the same `logTerm` at
1-based index `k`. -/
theorem hasPrefix_logTerm {V : Type*} {L₁ L₂ : List (LogEntry V)} {k : ℕ}
    (h : HasPrefix L₁ L₂ k) : logTerm L₁ k = logTerm L₂ k := by
  rw [← logTerm_take_of_le (le_rfl : k ≤ k), h.2, logTerm_take_of_le le_rfl]

/-- If `l ++ r` agrees with `L` on its first `k` entries, `logTerm L k = t`, and every entry in
the suffix `r` has term strictly greater than `t`, then `k ≤ l.length`. -/
theorem le_length_of_hasPrefix_append_term_gt {V : Type*} {l r L : List (LogEntry V)} {k t : ℕ}
    (hp : HasPrefix (l ++ r) L k) (hkt : logTerm L k = t) (hr : ∀ e ∈ r, t < e.term) :
    k ≤ l.length := by
  by_contra hlt_l
  have hlen : k ≤ l.length + r.length := by simpa using hp.1
  have hr_idx : k - 1 - l.length < r.length := by omega
  have hent : logEntry? (l ++ r) k = some r[k - 1 - l.length] := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [logEntry?_succ, List.getElem?_append_right (by omega), List.getElem?_eq_getElem hr_idx]
  have h1 : logTerm (l ++ r) k = r[k - 1 - l.length].term := logTerm_eq_of_logEntry?_some hent
  have h2 : logTerm (l ++ r) k = t := (hasPrefix_logTerm hp).trans hkt
  have h3 := hr _ (List.getElem_mem hr_idx)
  omega

/-- Any log at least as up-to-date as a log with positive last term or positive length is
non-empty. -/
theorem length_pos_of_logUpToDate {V : Type*} {L : List (LogEntry V)} {lt idx : ℕ}
    (hutd : LogUpToDate (lastLogTerm L) L.length lt idx) (hpos : 0 < lt ∨ 0 < idx) :
    1 ≤ L.length := by
  rcases L with _ | _
  · change LogUpToDate 0 0 lt idx at hutd
    unfold LogUpToDate at hutd
    omega
  · simp

/-- Any prefix of length `i` on which `log` and `L` already agree is preserved verbatim by
`mergeLog log prevIdx entries` whenever `entries` is a slice of `L` starting at `prevIdx`. -/
theorem mergeLog_preserves_common_prefix {V : Type*}
    {log L entries : List (LogEntry V)} {prevIdx i : ℕ}
    (hprev : prevIdx ≤ log.length)
    (hent : entries = (L.drop prevIdx).take entries.length)
    (hi_log : i ≤ log.length)
    (hpref : log.take i = L.take i) :
    i ≤ (mergeLog log prevIdx entries).length ∧
      (mergeLog log prevIdx entries).take i = log.take i := by
  have hlen_take : (log.take prevIdx).length = prevIdx := by simp [hprev]
  by_cases hip : i ≤ prevIdx
  · have hml := le_length_mergeLog (entries := entries) hprev
    exact ⟨by omega, by
      rw [mergeLog, List.take_append_of_le_length (by omega), List.take_take, Nat.min_eq_left hip]⟩
  · have hsub : ∀ (ex inc : List (LogEntry V)) (k : ℕ),
        k ≤ ex.length → ex.take (min k inc.length) = inc.take (min k inc.length) →
        k ≤ (mergeSuffix ex inc).length ∧ (mergeSuffix ex inc).take k = ex.take k := by
      intro ex
      induction ex with
      | nil => simp
      | cons e es ih =>
        rintro (_ | ⟨n, ns⟩) (_ | k) hk htk <;> simp_all [mergeSuffix, Nat.succ_min_succ]
    have htk_eq : (log.drop prevIdx).take (min (i - prevIdx) entries.length) =
        entries.take (min (i - prevIdx) entries.length) := by
      refine List.ext_getElem? fun r => ?_
      simp only [List.getElem?_take, List.getElem?_drop]
      split_ifs with h1
      · obtain ⟨hr1, hr2⟩ := lt_min_iff.mp h1
        have hlt_i : prevIdx + r < i := by omega
        have hpr := congrArg (fun l => l[prevIdx + r]?) hpref
        rw [hent]
        simp only [List.getElem?_take, List.getElem?_drop, hlt_i, hr2, ↓reduceIte] at hpr ⊢
        exact hpr
      · rfl
    obtain ⟨hsl, hst⟩ := hsub (log.drop prevIdx) entries (i - prevIdx)
      ((List.length_drop ..).symm ▸ Nat.sub_le_sub_right hi_log prevIdx) htk_eq
    refine ⟨?_, ?_⟩
    · rw [mergeLog, List.length_append, hlen_take]
      omega
    · rw [mergeLog, List.take_append, hlen_take, List.take_take, Nat.min_eq_right (by omega),
        hst, ← List.take_add, Nat.add_sub_of_le (by omega)]

/-- Structural log invariant relative to a per-term leader log map `leaderLog`. -/
structure GoodLog {V : Type*} (leaderLog : ℕ → Option (List (LogEntry V)))
    (l : List (LogEntry V)) : Prop where
  /-- Every entry stored in `l` carries a strictly positive term. -/
  pos : ∀ i e, logEntry? l i = some e → 0 < e.term
  /-- Terms in `l` are non-decreasing with 1-based index. -/
  mono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ l.length → logTerm l i ≤ logTerm l j
  /-- Every entry at index `i` with term `e.term` witnesses agreement with that term's leader log
  through index `i`. -/
  term_prefix : ∀ i e, logEntry? l i = some e →
    ∃ L, leaderLog e.term = some L ∧ i ≤ L.length ∧ l.take i = L.take i

/-- Two `GoodLog`s sharing the same term at 1-based index `i` agree on their entire prefix up
through `i`. -/
theorem GoodLog.logMatching {V : Type*} {ll : ℕ → Option (List (LogEntry V))}
    {l₁ l₂ : List (LogEntry V)} (hg₁ : GoodLog ll l₁) (hg₂ : GoodLog ll l₂)
    {i : ℕ} {e₁ e₂ : LogEntry V}
    (h₁ : logEntry? l₁ i = some e₁) (h₂ : logEntry? l₂ i = some e₂) (ht : e₁.term = e₂.term) :
    l₁.take i = l₂.take i := by
  obtain ⟨L₁, hL₁, _, ht₁⟩ := hg₁.term_prefix i e₁ h₁
  obtain ⟨L₂, hL₂, _, ht₂⟩ := hg₂.term_prefix i e₂ h₂
  exact ht₁.trans (Option.some.inj ((ht ▸ hL₁).symm.trans hL₂) ▸ ht₂.symm)

/-- Taking any prefix preserves `GoodLog`. -/
theorem GoodLog.take {V : Type*} {ll : ℕ → Option (List (LogEntry V))}
    {l : List (LogEntry V)} (hg : GoodLog ll l) (n : ℕ) : GoodLog ll (l.take n) where
  pos i e h := hg.pos i e (by grind)
  mono i j hi hij hj := by
    rw [List.length_take] at hj
    have := hg.mono i j hi hij (le_trans hj (Nat.min_le_right _ _))
    grind
  term_prefix i e h := by
    obtain ⟨L, hL, hiL, htake⟩ := hg.term_prefix i e (by grind)
    exact ⟨L, hL, hiL, by rw [List.take_take, Nat.min_eq_left (by grind), htake]⟩

/-- Extending leader logs on the right preserves `GoodLog`. -/
theorem GoodLog.mono_leaderLog {V : Type*} {ll₁ ll₂ : ℕ → Option (List (LogEntry V))}
    {l : List (LogEntry V)} (hg : GoodLog ll₁ l)
    (hext : ∀ t L, ll₁ t = some L → ∃ L', ll₂ t = some L' ∧ L <+: L') : GoodLog ll₂ l where
  pos := hg.pos
  mono := hg.mono
  term_prefix i e h := by
    obtain ⟨L, hL, hiL, htake⟩ := hg.term_prefix i e h
    obtain ⟨_, hL', ⟨r, rfl⟩⟩ := hext e.term L hL
    exact ⟨L ++ r, hL', le_trans hiL (by simp), by rw [htake, List.take_append_of_le_length hiL]⟩

/-- Under `GoodLog`, merging a matching `AppendEntries` slice either leaves `log` unchanged or
replaces it with `L.take (prevIdx + entries.length)`, agrees with `L` up through
`prevIdx + entries.length`, and preserves `GoodLog`. -/
theorem GoodLog.mergeLog_dichotomy {V : Type*} {ll : ℕ → Option (List (LogEntry V))}
    {log L entries : List (LogEntry V)} {prevIdx : ℕ}
    (hg_log : GoodLog ll log) (hg_L : GoodLog ll L)
    (hmatch : LogMatchAt log prevIdx (logTerm L prevIdx))
    (hlen : prevIdx + entries.length ≤ L.length)
    (hent : entries = (L.drop prevIdx).take entries.length) :
    (mergeLog log prevIdx entries = log ∨
      mergeLog log prevIdx entries = L.take (prevIdx + entries.length)) ∧
      (mergeLog log prevIdx entries).take (prevIdx + entries.length) =
        L.take (prevIdx + entries.length) ∧
      GoodLog ll (mergeLog log prevIdx entries) := by
  have hpref : log.take prevIdx = L.take prevIdx := by
    rcases prevIdx with _ | k
    · rfl
    · obtain ⟨e₁, he₁⟩ := logEntry?_isSome_of_bounds (by omega) hmatch.1
      obtain ⟨e₂, he₂⟩ := logEntry?_isSome_of_bounds (by omega) (by omega : k + 1 ≤ L.length)
      exact hg_log.logMatching hg_L he₁ he₂
        ((logTerm_eq_of_logEntry?_some he₁).symm.trans
          (hmatch.2.trans (logTerm_eq_of_logEntry?_some he₂)))
  have hdich : ∀ (ex inc : List (LogEntry V)),
      (∀ r (h₁ : r < ex.length) (h₂ : r < inc.length), ex[r].term = inc[r].term → ex[r] = inc[r]) →
      (mergeSuffix ex inc = ex ∨ mergeSuffix ex inc = inc) ∧
        (mergeSuffix ex inc).take inc.length = inc := by
    intro ex
    induction ex with
    | nil => simp
    | cons e es ih =>
      rintro (_ | ⟨n, ns⟩) hpt
      · simp
      · simp only [mergeSuffix]
        split_ifs with ht
        · obtain rfl : e = n := hpt 0 (by simp) (by simp) ht
          obtain ⟨hd, htk⟩ := ih ns fun r h₁ h₂ =>
            hpt (r + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂)
          exact ⟨hd.imp (congrArg (e :: ·)) (congrArg (e :: ·)), by simp [htk]⟩
        · exact ⟨Or.inr rfl, by simp⟩
  obtain ⟨hdisj, htake⟩ := hdich (log.drop prevIdx) entries fun r h₁ h₂ ht => by
    rw [List.length_drop] at h₁
    have he₁ : logEntry? log (prevIdx + r + 1) = some (log.drop prevIdx)[r] := by
      simp [List.getElem?_eq_getElem (by omega : prevIdx + r < log.length)]
    have he₂ : logEntry? L (prevIdx + r + 1) = some entries[r] := by
      have hre : entries[r] = L[prevIdx + r]'(by omega) :=
        (List.getElem_of_eq hent h₂).trans (by simp)
      simp [hre, List.getElem?_eq_getElem (by omega : prevIdx + r < L.length)]
    have := take_eq_iff_logEntry?.mp (hg_log.logMatching hg_L he₁ he₂ ht) (prevIdx + r + 1) le_rfl
    grind
  have hcomb : log.take prevIdx ++ entries = L.take (prevIdx + entries.length) := by
    conv_lhs => rw [hpref, hent]
    exact List.take_add.symm
  have hres : mergeLog log prevIdx entries = log ∨
      mergeLog log prevIdx entries = L.take (prevIdx + entries.length) :=
    hdisj.imp (fun h => by simp [mergeLog, h]) (fun h => by rw [mergeLog, h, hcomb])
  refine ⟨hres, ?_, hres.elim (fun h => h.symm ▸ hg_log) (fun h => h.symm ▸ hg_L.take _)⟩
  rw [mergeLog, List.take_append, List.length_take, Nat.min_eq_left hmatch.1,
    Nat.add_sub_cancel_left, htake, List.take_take, Nat.min_eq_right (Nat.le_add_right _ _), hcomb]

/-- Appending a fresh current-term entry preserves `GoodLog` and the term upper bound `≤ t`. -/
theorem goodLog_append_singleton {V : Type*} {ll : ℕ → Option (List (LogEntry V))}
    {L : List (LogEntry V)} {t : ℕ} {cmd : V}
    (hg : GoodLog ll L) (ht_pos : 0 < t)
    (hle : ∀ i e, logEntry? L i = some e → e.term ≤ t)
    (hLL : ll t = some (L ++ [⟨t, cmd⟩])) :
    GoodLog ll (L ++ [⟨t, cmd⟩]) ∧
      ∀ i e, logEntry? (L ++ [⟨t, cmd⟩]) i = some e → e.term ≤ t := by
  have hcases : ∀ {i e}, logEntry? (L ++ [⟨t, cmd⟩]) i = some e →
      (i ≤ L.length ∧ logEntry? L i = some e) ∨ (i = L.length + 1 ∧ e = ⟨t, cmd⟩) := by
    intro i e he
    rcases lt_or_eq_of_le (by grind : i ≤ L.length + 1) with hlt | rfl
    · exact Or.inl ⟨by omega, by grind⟩
    · exact Or.inr ⟨rfl, by grind⟩
  refine ⟨⟨fun i e he => ?_, fun i j hi hij hj => ?_, fun i e he => ?_⟩, fun i e he => ?_⟩
  · exact (hcases he).elim (fun h => hg.pos i e h.2) (fun h => h.2 ▸ ht_pos)
  · rw [List.length_append, List.length_singleton] at hj
    rcases lt_or_eq_of_le hj with hlt | rfl
    · have := hg.mono i j hi hij (by omega)
      grind
    · rcases lt_or_eq_of_le hij with hilt | rfl
      · obtain ⟨e, he⟩ := logEntry?_isSome_of_bounds hi (by omega : i ≤ L.length)
        rw [logTerm_append_left (by omega), logTerm_eq_of_logEntry?_some he,
          logTerm_eq_of_logEntry?_some (logEntry?_append_singleton_last L ⟨t, cmd⟩)]
        exact hle i e he
      · exact le_rfl
  · rcases hcases he with ⟨hi, he'⟩ | ⟨rfl, rfl⟩
    · obtain ⟨L₁, hL₁, hiL, htk⟩ := hg.term_prefix i e he'
      exact ⟨L₁, hL₁, hiL, by rw [List.take_append_of_le_length hi, htk]⟩
    · exact ⟨L ++ [⟨t, cmd⟩], hLL, by simp, rfl⟩
  · exact (hcases he).elim (fun h => hle i e h.2) (fun h => by rw [h.2])

end Cslib.Distributed.Raft
