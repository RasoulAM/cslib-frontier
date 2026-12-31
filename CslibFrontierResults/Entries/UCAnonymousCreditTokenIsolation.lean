/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditToken.Isolation

/-!
# Collected results: isolation, double-spend prevention, and boundary breaks for `fact`
-/

register_result "uc-act-isolation-double-spend-and-conservation" where
  title := "Ideal UC anonymous credit token `fact`: conservation, burn, and double-spend exclusion"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.ACTState.Inv.factRun,
    Cslib.Crypto.Protocols.UC.factRun_params_and_mono,
    Cslib.Crypto.Protocols.UC.factRun_finalized_issue_eq,
    Cslib.Crypto.Protocols.UC.factRun_finalized_spend_eq,
    Cslib.Crypto.Protocols.UC.ACTState.Inv.factRun_balance_bounds,
    Cslib.Crypto.Protocols.UC.ACTState.NoteBurned.factRun,
    Cslib.Crypto.Protocols.UC.ACTState.Inv.spendRefund_accept_burns_and_rejects,
    Cslib.Crypto.Protocols.UC.factRun_rejected_spend_not_accepted,
    Cslib.Crypto.Protocols.UC.factRun_accepted_spends_eq,
    Cslib.Crypto.Protocols.UC.execMachine_fact_accepted_spends_eq
  ]
  review := .recorded
  scope := "Library-original unconditional operational and UC-execution properties (no cited \
    external theorem; Canetti2020 and VOLEACT2026 are background context only) of the \
    deterministic, pull-based, static-corruption (n + 1)-party ideal functionality `fact` \
    (issuer 0, clients i ≠ 0; no computational assumptions, runtime/PPT bounds, or liveness). \
    Covers: preservation of `ACTState.Inv`, fixed `secParam`/`corrupt`, monotonicity of \
    `totalGranted`/`totalSpent`, and persistence of finalized issuance and spend entries across \
    finite `factRun` traces; exact conservation `totalSpent + totalOutstanding = totalGranted`, \
    per-note bound `note.balance ≤ 2 * (maxCredit s.secParam - 1)`, \
    `totalSpent + note.balance ≤ totalGranted`, and aggregate bound \
    `totalOutstanding ≤ notes.length * (2 * (maxCredit s.secParam - 1))`; permanent \
    `ACTState.NoteBurned` persistence (closing the originating `2 * r` issuance slot or \
    `2 * k + 1` spend slot, handle absence, and no pending spends); immediate acceptance of a \
    pending spend setting it to `.decided (some r) ctx debit`, updating totals, inserting the \
    undelivered change note `2 * sid + 1`, keeping unrelated spends and other notes intact, and \
    across every later trace blocking replay `spendReq`s and keeping every competing `.pending` \
    spend at `.finalized none` (no-op retries and `some (.spendResult none)` on `pollSpend` when \
    polled by its non-issuer submitting client); non-acceptance of `.decided none` / \
    `.finalized none` spends; and at-most-one-winner \
    exclusion (`sid₁ = sid₂`) across concurrent, staggered, sequential, and multi-client pending \
    spends on the same handle, both on `factRun` and lifted to two-phase `execMachine` runs \
    against arbitrary adversaries and static corruption sets C (including 0 ∈ C)."

register_result "uc-act-isolation-ownership-and-rejection" where
  title := "Ideal UC anonymous credit token `fact`: rejection boundaries and honest note isolation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.factOnInput_spendReq_eq_none_of_not_mem,
    Cslib.Crypto.Protocols.UC.factOnInput_issueReq_reject_iff,
    Cslib.Crypto.Protocols.UC.factOnInput_spendReq_reject_iff_of_mem,
    Cslib.Crypto.Protocols.UC.factRun_honest_note_isolated,
    Cslib.Crypto.Protocols.UC.exists_factRun_of_mem_support_execMachine,
    Cslib.Crypto.Protocols.UC.execMachine_fact_honest_note_isolated
  ]
  review := .recorded
  scope := "Library-original unconditional rejection and ownership-isolation properties \
    of the deterministic, pull-based, static-corruption ideal functionality `fact` (no cited \
    external theorem, computational assumptions, runtime/PPT bounds, or liveness). Covers: \
    `(none, s)` rejection of `spendReq` \
    on absent handles; exact `(none, s)` rejection equivalences for `issueReq` (issuer caller, \
    overlong `ctx`, `amt = 0`, or `maxCredit ≤ amt`) and `spendReq` on a present note under \
    unique handles (issuer caller, overlong `ctx`, undelivered note, wrong owner, wrong `ctx`, \
    overdraft, and each separate `(V4)` bound on `debit`, `credit`, `refund`, and \
    `balance - debit`); multi-step honest-note isolation showing that for `i ∉ s.corrupt` with no \
    pending or trace-submitted `spendReq` from `i` on `noteId`, a live note stays verbatim in \
    `notes`, retrievable by `i`, and impossible to look up or spend for every `j ≠ i` (honest, \
    corrupt, or corrupt issuer 0); and extraction of a guarded `factRun` trace from every state \
    in the support of a query-guarded `execMachine` run of `fact`, lifting honest-note isolation \
    to `execMachine` against arbitrary adversaries and static corruption sets C with `i ∉ C` \
    (including `0 ∈ C`). Does not prove a converse `corruptRouter` trace-driver lemma."

register_result "uc-act-isolation-lifecycle-and-breaks" where
  title := "Ideal UC anonymous credit token `fact`: multi-hop lifecycle and sharp separation breaks"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.factRun_actIssueTrace_accept,
    Cslib.Crypto.Protocols.UC.factRun_actSpendTrace_accept,
    Cslib.Crypto.Protocols.UC.factRun_actSpendChainTrace,
    Cslib.Crypto.Protocols.UC.factRun_init_issue_and_spend_chain,
    Cslib.Crypto.Protocols.UC.factRun_max_note_balance_tight,
    Cslib.Crypto.Protocols.UC.factRun_corruptPool_cross_spend_break,
    Cslib.Crypto.Protocols.UC.factRun_init_eq_self_of_degenerate,
    Cslib.Crypto.Protocols.UC.factRun_actIssueTrace_refuse,
    Cslib.Crypto.Protocols.UC.factRun_actSpendTrace_refuse,
    Cslib.Crypto.Protocols.UC.factRun_decided_issue_withheld,
    Cslib.Crypto.Protocols.UC.factRun_decided_spend_withheld
  ]
  review := .recorded
  scope := "Library-original unconditional positive lifecycle and sharp negative/separation \
    theorems stated directly on `factRun` (folding `fact`'s pure deterministic handlers \
    `factOnInput` and `factOnBackdoor`; no cited external theorem, runtime/PPT bounds, liveness, \
    or converse `corruptRouter` driver). Covers: cooperative 3-step issuance and single spend \
    with refund and delivery; sequential multi-hop spend chains (`ACTSpendChainValid`) from any \
    invariant state and end-to-end from `fact`'s initial state for all `i ≠ 0` (so any `n ≥ 1`, \
    including `n ≥ 2`), `ctx.length ≤ ctxBound κ`, and `1 ≤ amt < maxCredit κ` (so \
    `2 ≤ maxCredit κ`), conserving `totalGranted` and `totalSpent`, exposing `pollIssue` and \
    per-hop `pollSpend` receipts, and burning the initial handle when `hops ≠ []`; tightness of \
    `2 * (maxCredit κ - 1)` for `2 ≤ maxCredit κ` (and rejection of a subsequent `debit = 0` \
    spend by `(V4)`); corrupt-pool cross-client spend break showing distinct `i₁, i₂ ∈ C` \
    (`i₁ ≠ 0`, `i₂ ≠ 0`) share `owner = none` so `i₂` spends and burns a note issued to `i₁` \
    with no `spendReq` from `i₁` (proving sharpness of `i ∉ C`), while honest `j ∉ C` stay \
    blocked and `pollSpend 0` returns the receipt to `i₂` and `none` to `i₁`; \
    degenerate-parameter fixation of the initial \
    state when `n = 0 ∨ maxCredit κ ≤ 1`; issuer issuance and spend refusals (`accept = false`, \
    `refund? = none`) that only append `.finalized none` while leaving all live notes and totals \
    unchanged; and withheld-delivery breaks keeping a `.decided` issuance's handle `2 * reqId` \
    absent and a `.decided (some r) ctx debit` spend's undelivered change note verbatim and \
    unspendable (with `pollIssue`/`pollSpend` and `spendReq` returning `(none, s')`) across \
    arbitrary intervening traces avoiding that delivery (other honest clients' notes remain \
    protected via `factRun_honest_note_isolated`)."
