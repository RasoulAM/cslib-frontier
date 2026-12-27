# Primary-Source Audit: Error Rate and Blind Comparison

This report publishes the measured primary-source error rate, exact Clopper-Pearson 95% confidence bounds, 154-entry blind-vs-main concordance comparison, and tracked major defects for the `CslibFrontierResults` registry audit tracked under [#23185](https://github.com/cslib-community/cslib-frontier/issues/23185).

> **Disclosure (`0` human reviews):** All verdicts reported here are automated AI primary-source checks, with `0` human reviews. They do not represent `humanReviewed` verification under [results/README.md](README.md) or [policy/statements.md](../policy/statements.md).

## Snapshot and Methodology

- **Pinned snapshot:** `origin/main` at commit `f8f729208858` (`f8f72920885817177ab95b4ae19c4387d51d5377`).
- **Registry population at snapshot:** `2,640` entries total, consisting of `2,477` non-original (`original := false`) entries across `1,269` `recorded`, `751` `agentReviewed`, and `457` `externalAgentReviewed`, plus `163` independent formulations (`original := true`) and `0` `humanReviewed`.
- **Two independent audit passes (`1,569` automated checks total):**
  - **Stratified blind held-out sample (`300` entries):** Drawn proportionally without replacement from the `2,477` non-original entries by starting review tier and area with fixed seed `2026122723185` (`154` `recorded`, `91` `agentReviewed`, `55` `externalAgentReviewed`). Primary sources were retrieved and read independently with no access to main-pass verdicts or notes.
  - **Full main pass (`1,269` entries):** Exhaustive primary-source check over all `1,269` unchecked `recorded` non-original entries at `f8f729208858`, including all `154` `recorded` entries from the blind held-out sample.
- **Strict blocked-entry rule:** Sources that were paywalled, missing, image-only without readable text, or unavailable/bot-gated at retrieval time could not be read directly and are recorded as `blocked` (`unverified_source_unavailable`). Blocked entries are tracked in a separate denominator and excluded from the source-checked defect denominator rather than guessed. Defect rates below therefore apply strictly to primary-source-checked entries; true rates on paywalled or unretrieved sources could differ.
- **Severity rubric:**
  - `critical`: vacuous or unsound headline theorem, or a stand-in claiming a cited theorem without proving its mathematical substance.
  - `major`: material quantifier, parameter, domain, model, or hypothesis mismatch; wrong cited theorem or paper; or non-original (`original := false`) scope overclaim relative to the primary source.
  - `minor`: locator or page typo, missing or unverified secondary locator, or small attribution/scope polish where the formalized Lean mathematics matches the primary source.
- **Confidence intervals:** All 95% confidence intervals are exact two-sided Clopper-Pearson binomial intervals computed from `(k, n)` (for `k = 0`, the exact upper bound is `1 - 0.025^(1/n)`).

## Stratified 300-Entry Blind Held-Out Results

All percentages in the defect columns use the primary-source-checked denominator (`Checked`), with blocked entries reported separately (`Blocked` / `Sampled`).

| Starting tier | Sampled | Checked | Blocked (rate, 95% CI) | Faithful | Critical | Major | Minor | Critical + Major / checked (95% CI) | Any defect incl. minor / checked (95% CI) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `recorded` | 154 | 129 | 25 (16.23% [10.79%, 23.02%]) | 119 | 0 | 0 | 10 | 0/129 = 0.00% [0.00%, 2.82%] | 10/129 = 7.75% [3.78%, 13.79%] |
| `agentReviewed` | 91 | 65 | 26 (28.57% [19.59%, 39.00%]) | 59 | 0 | 3 | 3 | 3/65 = 4.62% [0.96%, 12.90%] | 6/65 = 9.23% [3.46%, 19.02%] |
| `externalAgentReviewed` | 55 | 37 | 18 (32.73% [20.68%, 46.71%]) | 37 | 0 | 0 | 0 | 0/37 = 0.00% [0.00%, 9.49%] | 0/37 = 0.00% [0.00%, 9.49%] |
| **Overall** | **300** | **231** | **69 (23.00% [18.36%, 28.18%])** | **215** | **0** | **3** | **13** | **3/231 = 1.30% [0.27%, 3.75%]** | **16/231 = 6.93% [4.01%, 11.00%]** |

- **Separate blocked denominator:** `69/300 = 23.00%` blocked (exact 95% CI `[18.36%, 28.18%]`), leaving `231/300 = 77.00%` primary-source-checked entries.
- **Critical defects:** `0/231 = 0.00%` (exact 95% CI `[0.00%, 1.58%]`).
- **Faithful rate (of checked):** `215/231 = 93.07%`.
- **Held-out major defects (`3`, all in `agentReviewed`):** `dell-van-melkebeek-oracle-protocol-packing`, `query-complexity-degree-separation`, and `paterson-zwick-weighted-twig-shrinkage` (detailed in the 41-defect summary table below).
- **Held-out minor findings (`13`: `10` `recorded`, `3` `agentReviewed`):** Locator or page typos, unverified secondary locators, or small attribution/scope polish where the Lean mathematics matches the primary sources.

## Full 1,269-Entry Main-Pass Results

The main pass checked all `1,269` unchecked `recorded` non-original entries at snapshot `f8f729208858`:

- **Checked vs. blocked:** `1,074/1,269` (`84.63%`) primary-source-checked; `195/1,269` (`15.37%`, exact 95% CI `[13.42%, 17.47%]`) blocked as `unverified_source_unavailable`.
- **Faithful:** `953/1,074` (`88.73%` of source-checked).
- **Critical defects:** `0/1,074` (`0.00%`, exact 95% CI `[0.00%, 0.34%]`).
- **Major defects:** `38/1,074` (`3.54%`, exact 95% CI `[2.52%, 4.82%]`).
- **Minor defects:** `83/1,074` (`7.73%` of source-checked).
- **Any defect incl. minor:** `121/1,074` (`11.27%`, exact 95% CI `[9.44%, 13.31%]`).

### Breakdown by Area (Exact 95% Clopper-Pearson CIs)

| Area | Entries | Checked | Blocked (rate) | Faithful | Critical | Major | Minor | Critical + Major / checked (95% CI) | Any defect incl. minor / checked (95% CI) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Complexity | 345 | 271 | 74 (21.45%) | 232 | 0 | 11 | 28 | 11/271 = 4.06% [2.04%, 7.15%] | 39/271 = 14.39% [10.44%, 19.14%] |
| Cryptography | 229 | 202 | 27 (11.79%) | 191 | 0 | 3 | 8 | 3/202 = 1.49% [0.31%, 4.28%] | 11/202 = 5.45% [2.75%, 9.53%] |
| Combinatorics, probability and analysis | 197 | 168 | 29 (14.72%) | 160 | 0 | 1 | 7 | 1/168 = 0.60% [0.02%, 3.27%] | 8/168 = 4.76% [2.08%, 9.17%] |
| Game theory and economics | 190 | 187 | 3 (1.58%) | 153 | 0 | 7 | 27 | 7/187 = 3.74% [1.52%, 7.56%] | 34/187 = 18.18% [12.93%, 24.47%] |
| Logic, automata and computability | 110 | 88 | 22 (20.00%) | 74 | 0 | 9 | 5 | 9/88 = 10.23% [4.78%, 18.53%] | 14/88 = 15.91% [8.98%, 25.25%] |
| Algorithms | 66 | 46 | 20 (30.30%) | 41 | 0 | 4 | 1 | 4/46 = 8.70% [2.42%, 20.79%] | 5/46 = 10.87% [3.62%, 23.57%] |
| Learning and statistics | 47 | 46 | 1 (2.13%) | 40 | 0 | 2 | 4 | 2/46 = 4.35% [0.53%, 14.84%] | 6/46 = 13.04% [4.94%, 26.26%] |
| Quantum and nonlocal games | 43 | 38 | 5 (11.63%) | 36 | 0 | 0 | 2 | 0/38 = 0.00% [0.00%, 9.25%] | 2/38 = 5.26% [0.64%, 17.75%] |
| Uncategorized | 42 | 28 | 14 (33.33%) | 26 | 0 | 1 | 1 | 1/28 = 3.57% [0.09%, 18.35%] | 2/28 = 7.14% [0.88%, 23.50%] |
| **Total** | **1,269** | **1,074** | **195 (15.37%)** | **953** | **0** | **38** | **83** | **38/1,074 = 3.54% [2.52%, 4.82%]** | **121/1,074 = 11.27% [9.44%, 13.31%]** |

## Blind Held-Out vs. Main-Pass Comparison (154-Entry Overlap)

All `154` `recorded` entries in the 300-entry blind sample were also audited independently by the 1,269-entry main pass, providing an uncontaminated concordance and missed-defect check.

### Retrieval Overlap

| Overlap category | Entries | Share of 154 |
|---|---:|---:|
| Checked by both passes | 124 | 80.52% |
| Blocked in both passes | 19 | 12.34% |
| Blocked only in held-out pass (checked by main pass) | 6 | 3.90% |
| Blocked only in main pass (checked by held-out pass) | 5 | 3.25% |
| **Total overlap** | **154** | **100.00%** |

### Concordance and Recall

- **Critical + Major agreement (on `124` doubly verified entries):** `121/124` (`97.58%`).
- **Critical/major defects caught by the blind held-out pass and missed by the main pass:** `0/124` (`0.00%`, exact 95% Clopper-Pearson upper bound `2.93%`; and `0/5` on the `5` entries verified only by the held-out pass).
- **Critical/major defects flagged by the main pass that the blind held-out pass marked faithful (`3/124`, `2.42%`):**
  1. `segerlind-buss-impagliazzo-resk-lower-bound` (main: major `wrong_cited_theorem_and_scope_mismatch`; held-out: faithful)
  2. `cramer-shoup-ddh-cca` (main: major `material_scheme_and_coverage_mismatch`; held-out: faithful)
  3. `liu-pass` (main: major `quantifier_and_parameter_weakening`; held-out: faithful)
- **Retrieval-difference major flag (`1/6` held-out-blocked, main-pass-checked):**
  - `mod-composite-low-degree-fourier-growth`: the held-out pass hit a transient ECCC outage and recorded `blocked`, whereas the main pass retrieved an archived copy of ECCC TR26-251 and flagged a major domain and bound weakening relative to Theorem 1.2 and Lemma 3.2.
- **Minor-severity concordance (on `124` doubly verified entries):** `5` flagged minor by both passes, `3` flagged minor only by the held-out pass, and `6` flagged minor only by the main pass (mostly optional secondary-locator or attribution polish).

## Tracked Major Defects (41 Total)

Every confirmed major defect across both passes (`3` in the held-out `agentReviewed` stratum and `38` in the main-pass `recorded` sweep) is listed below for transparent triage under [#23185](https://github.com/cslib-community/cslib-frontier/issues/23185) (fix, reclassify as `original := true` where a clean-room variant is genuinely weaker or distinct, or open focused `fidelity(...)` issues through ordinary review). Entries marked with `(*)` are the `3` blind-vs-main doubly checked disagreements; `(+)` marks the `1` retrieval-difference entry.

| # | Entry ID | Pass (starting tier) | Area | Defect class | Registry file | Summary |
|---:|---|---|---|---|---|---|
| 1 | `dell-van-melkebeek-oracle-protocol-packing` | Held-out (`agentReviewed`) | Complexity | `quantifier_parameter_hypothesis_mismatch` | [OracleProtocolVertexCover.lean](../CslibFrontierResults/Entries/OracleProtocolVertexCover.lean) | Restricts real `c`/`d > 0` to integer `d : Nat`, drops `t^{o(1)}`, omits BJK Thm 6 `L in coNP/poly`, and adds `hkappaPoly`. |
| 2 | `query-complexity-degree-separation` | Held-out (`agentReviewed`) | Complexity | `wrong_cited_theorem` | [QueryDegreeSeparation.lean](../CslibFrontierResults/Entries/QueryDegreeSeparation.lean) | Cited Buhrman-de Wolf Section 4.3 Example 3 is Nisan-Szegedy's 3-variable `E12` (`log_2 3`), not Kushilevitz's 6-variable function (`log_3 6`). |
| 3 | `paterson-zwick-weighted-twig-shrinkage` | Held-out (`agentReviewed`) | Complexity | `scope_mismatch_and_unverified_sources` | [PatersonZwick.lean](../CslibFrontierResults/Entries/PatersonZwick.lean) | Non-original claim to Paterson-Zwick Thm 2.1 / Cors 2.2-2.4 while proving a strictly weaker rational variant (`Gamma = 25/16` vs `(5 - sqrt(3))/2`), plus unverified secondary locators. |
| 4 | `chan-unrestricted-zero-triangle-wordram` | Main (`recorded`) | Algorithms | `wrong_source_endpoint` | [UnrestrictedThreeSumWordRAM.lean](../CslibFrontierResults/Entries/UnrestrictedThreeSumWordRAM.lean) | Cited Chan (2008) proves APSP/distance product only and contains no Zero-Weight Triangle theorem. |
| 5 | `unrestricted-convolution-3sum-wordram` | Main (`recorded`) | Algorithms | `source_problem_and_endpoint_mismatch` | [UnrestrictedThreeSumWordRAM.lean](../CslibFrontierResults/Entries/UnrestrictedThreeSumWordRAM.lean) | Chan (2008) has no Convolution-3SUM theorem, and Lean solves the strictly weaker one-array specialization rather than VWW (2013) three-array Convolution-3SUM. |
| 6 | `disjoint-set-two-param-inverse-ackermann-lower-bound` | Main (`recorded`) | Algorithms | `model_narrower_than_cited_source` | [HashingUnionFindDynamicGraph.lean](../CslibFrontierResults/Entries/HashingUnionFindDynamicGraph.lean) | Non-original claim to Tarjan (1977) Thm 5.4 while proving only a narrower memoryless strict-ancestor rewiring class rather than general separable reference machines. |
| 7 | `lazy-epoch-matching-stability` | Main (`recorded`) | Algorithms | `domain_restriction_bipartite_only` | [EDCSMatching.lean](../CslibFrontierResults/Entries/EDCSMatching.lean) | Restricts to bipartite graphs whereas cited Gupta-Peng (2013) Lemma 3.1 applies to general undirected graphs, without qualifying the title. |
| 8 | `mod-composite-low-degree-fourier-growth` (+) | Main (`recorded`) | Combinatorics, probability and analysis | `domain_and_bound_weaker_than_cited_source` | [PolynomialFoolingHSG.lean](../CslibFrontierResults/Entries/PolynomialFoolingHSG.lean) | Restricts `r <= m.minFac` with weaker exponential base and domain-reduction factor than ECCC TR26-251 Thm 1.2 and Lemma 3.2. |
| 9 | `paturi-saks-golden-ratio-parity` | Main (`recorded`) | Complexity | `weakened_conclusion_and_parameter_mismatch` | [PaturiSaksParity.lean](../CslibFrontierResults/Entries/PaturiSaksParity.lean) | Omits Paturi-Saks Thm 1 `O(m)` node-count bound and carries an extra `D` edge-count factor not absorbable in the `d = O(log log n)` regime. |
| 10 | `rank-property-natural-ac0-2` | Main (`recorded`) | Complexity | `weakened_resource_class_and_quantifier_restriction` | [Entries.lean](../CslibFrontierResults/Entries.lean) | Cites CIKK (2016) Thm 5.3 unqualified while weakening `NC^2` to `P/poly`, restricting primes to `p = 2`, and weakening largeness from `>= 1/2` to `2^(-O(n))`. |
| 11 | `hidden-matching-fourier-bias-bounds` | Main (`recorded`) | Complexity | `material_weakening_and_source_overclaim` | [HiddenMatchingFourier.lean](../CslibFrontierResults/Entries/HiddenMatchingFourier.lean) | Bounds only complement-distinguishing bias without `alpha` dependence (weaker than Gavinsky et al. Thm 1), omits cited Lemma 6, and cites an unformalized protocol lower bound. |
| 12 | `sharp-p-lowness` | Main (`recorded`) | Complexity | `wrong_cited_paper` | [Entries.lean](../CslibFrontierResults/Entries.lean) | Cited Koebler-Schoening-Toda-Toran (1992) never treats `coUP` or `#P`-lowness (which is in the 1989 Acta Informatica paper). |
| 13 | `kabanets-cai` | Main (`recorded`) | Complexity | `wrong_cited_theorem_or_model_mismatch` | [Entries.lean](../CslibFrontierResults/Entries.lean) | Lean proves uniform `MCSP in BPP -> no OWF/PRF`, whereas cited Kabanets-Cai (2000) Thm 2 proves `MCSP in P/poly -> no strong PRG in P/poly` and never mentions OWF/PRF. |
| 14 | `liu-pass` (*) | Main (`recorded`) | Complexity | `quantifier_and_parameter_weakening` | [Entries.lean](../CslibFrontierResults/Entries.lean) | Claims full Liu-Pass (2020) Thm 3.1, but part (c) proves only an existential polynomial threshold rather than the universal `t(n) >= (1 + eps)n` range. |
| 15 | `magnification` | Main (`recorded`) | Complexity | `hypothesis_strengthening_and_scope_weakening` | [Entries.lean](../CslibFrontierResults/Entries.lean) | Specializes McKay-Murray-Williams (2019) Thm 1.4 search/oracle `MCSP^A[s]` to oracle-free decision `MCSP[n^k]` and drops the `poly(s(n))` depth bound. |
| 16 | `mossel-shpilka-trevisan-local-prg-linear-barrier` | Main (`recorded`) | Complexity | `quantifier_and_version_mismatch` | [RangeAvoidanceLocalPRG.lean](../CslibFrontierResults/Entries/RangeAvoidanceLocalPRG.lean) | Cites ECCC TR03-043 Thm 7 (arbitrary `eps > 0` draft erratum, fixed in RSA 2006 Thm 3) while proving fixed bias without disclosing the quantifier drop or factor-of-2 convention. |
| 17 | `crt-doubling-sign-recovery` | Main (`recorded`) | Complexity | `missing_or_wrong_source_for_primary_theorems` | [WordRAMQuantumTimeSpace.lean](../CslibFrontierResults/Entries/WordRAMQuantumTimeSpace.lean) | Cited van Melkebeek-Watson (2012) covers only a fair-coin corollary and contains no CRT sign-recovery proofs; primary CRT theorems lack a verified source. |
| 18 | `lange-mckenzie-tapp-revspace-eq-dspace` | Main (`recorded`) | Complexity | `undisclosed_model_deviation` | [LangeMcKenzieTapp.lean](../CslibFrontierResults/Entries/LangeMcKenzieTapp.lean) | Public `RevSPACE` permits dirty work tapes/unreset heads, leaves run-dependent marker tape, and omits reverse-halting without disclosing deviations from LMT (2000) Sections 2.1-2.2. |
| 19 | `yap-collapse` | Main (`recorded`) | Complexity | `wrong_cited_theorem` | [Entries.lean](../CslibFrontierResults/Entries.lean) | Cited Bodlaender-Jansen-Kratsch (2014) Thm 2 is Fortnow-Santhanam weak OR-distillation, not Yap's collapse theorem (mentioned only in passing on p. 2). |
| 20 | `cramer-shoup-ddh-cca` (*) | Main (`recorded`) | Cryptography | `material_scheme_and_coverage_mismatch` | [Entries.lean](../CslibFrontierResults/Entries.lean) | Omits multi-challenge CCA with associated data on general `D`, formalizes a hardened variant rather than textbook `E_MCS`, and fixes a deterministic group schedule relative to Boneh-Shoup Ex. 12.27. |
| 21 | `partial-tag-encrypt-then-mac` | Main (`recorded`) | Cryptography | `analogue_registered_as_non_original` | [Entries.lean](../CslibFrontierResults/Entries.lean) | Registered non-original citing Boneh-Shoup Section 9.4.1.1 (randomized CBC mode) while formalizing an explicit one-block `prfCipher` analogue instead. |
| 22 | `micciancio-peikert-gaussian-free-cca2-step` | Main (`recorded`) | Cryptography | `stand_in_step_registered_as_cited_result` | [CryptoAtlasLattices.lean](../CslibFrontierResults/Entries/CryptoAtlasLattices.lean) | Registered non-original claiming Micciancio-Peikert (2012) Thm 6.3 while proving a Gaussian-free intermediate step under superpolynomial LWE and misattributing CHK (2004) Thm 1. |
| 23 | `walras-law-and-first-welfare-theorem` | Main (`recorded`) | Game theory and economics | `wrong_or_missing_source_attribution` | [MarketEquilibria.lean](../CslibFrontierResults/Entries/MarketEquilibria.lean) | Cited NRTV (2007) Ch. 6 covers Walras's law and Fisher reduction only; neither the First Welfare Theorem nor bang-per-buck equilibrium appears in Ch. 6. |
| 24 | `papadimitriou-gilboa-zemel-nash-np-hardness` | Main (`recorded`) | Game theory and economics | `partial_conclusion_coverage` | [BimatrixNashHardness.lean](../CslibFrontierResults/Entries/BimatrixNashHardness.lean) | Cites NRTV (2007) Thm 2.3 (NP-completeness) unqualified while proving only the NP-hardness direction (`InNP` remains open). |
| 25 | `nrtv-prediction-market-no-trade-agreement` | Main (`recorded`) | Game theory and economics | `wrong_source_or_unbacked_theorems` | [PredictionMarketNoTradeMatching.lean](../CslibFrontierResults/Entries/PredictionMarketNoTradeMatching.lean) | Cited Pennock-Sami (NRTV Ch. 26) does not formally state Aumann agreement or Milgrom-Stokey no-trade and uses quantity-dependent demand/supply rather than `clearPrice`. |
| 26 | `facility-location-schummer-vohra-trees` | Main (`recorded`) | Game theory and economics | `unbridged_alternative_definition` | [Entries.lean](../CslibFrontierResults/Entries.lean) | Replaces Schummer-Vohra (2001) Thm 1 path-based consistent-GMVS definition with an 8-axiom `TreeEMVS` family without proving equivalence or disclosing the unproved bridge in scope. |
| 27 | `varian-system-reliability-equilibria-and-welfare` | Main (`recorded`) | Game theory and economics | `partial_source_overclaim` | [SecurityEconomics.lean](../CslibFrontierResults/Entries/SecurityEconomics.lean) | Cites Varian (2004) Fact 9 in full while omitting weakest-link mutual strict-liability inadequacy, and Fact 4 proves only an effort bound rather than probability of success. |
| 28 | `load-balancing-fip-pos-one` | Main (`recorded`) | Game theory and economics | `wrong_cited_source` | [LoadBalancing.lean](../CslibFrontierResults/Entries/LoadBalancing.lean) | Attributes unrelated-machine FIP and `PoS = 1` theorems to Vocking (NRTV Ch. 20), which never defines or analyzes unrelated machines. |
| 29 | `load-balancing-unrelated-unbounded-pure-poa` | Main (`recorded`) | Game theory and economics | `wrong_cited_source` | [LoadBalancing.lean](../CslibFrontierResults/Entries/LoadBalancing.lean) | Attributes unrelated-machine unbounded pure PoA to Vocking (NRTV Ch. 20), which studies only uniformly related machines. |
| 30 | `pac-bayes-mcallester` | Main (`recorded`) | Learning and statistics | `unverified_mismatched_source` | [Entries.lean](../CslibFrontierResults/Entries.lean) | Theorems match SSBD (2014) Thm 31.1 / Ex. 31.2 (`2(m - 1)` denominator), but second source McAllester (1999) is left unverified and states a different `2m`-denominator bound. |
| 31 | `srm-nonuniform-learnability` | Main (`recorded`) | Learning and statistics | `quantifier_mismatch_and_overclaimed_theorem` | [Entries.lean](../CslibFrontierResults/Entries.lean) | `IsNonuniformLearnable` swaps quantifier order (`forall eps delta, exists A` vs SSBD Def. 7.1 `exists A, forall eps delta`) without disclosure, and Thm 7.5 rate is omitted. |
| 32 | `brzozowski-derivatives-residual-automaton` | Main (`recorded`) | Logic, automata and computability | `model_restriction_and_weakened_quotient` | [BrzozowskiDerivatives.lean](../CslibFrontierResults/Entries/BrzozowskiDerivatives.lean) | Omits extended Boolean operators and proves finiteness modulo a strictly coarser quotient than Brzozowski (1964) Thm 5.2 pure ACI of `+`, without disclosing either gap. |
| 33 | `kapron-cook-function-oracle-machine-cost` | Main (`recorded`) | Logic, automata and computability | `model_mismatch` | [HigherTypePolyTime.lean](../CslibFrontierResults/Entries/HigherTypePolyTime.lean) | Uses a custom unbridged 3-subroutine `FunctionOracleMachine` + `RunState.cost` model rather than native oracle TMs; none of the registered theorems appears in Kawamura-Cook (2012). |
| 34 | `kapron-cook-type2-polytime-closure` | Main (`recorded`) | Logic, automata and computability | `model_mismatch` | [HigherTypePolyTime.lean](../CslibFrontierResults/Entries/HigherTypePolyTime.lean) | Defines `Type2PolyTime` over the custom unbridged `FunctionOracleMachine` model rather than oracle TMs and cites theorems absent from Kawamura-Cook (2012). |
| 35 | `gradel-so-horn-captures-p` | Main (`recorded`) | Logic, automata and computability | `weakened_converse_extra_builtin_bit` | [Entries.lean](../CslibFrontierResults/Entries.lean) | `HornDefinable` includes built-in `BIT`, weakening the `P <= SO_exists-Horn` converse relative to Gradel (1992) and Gradel (2007) Thm 3.2.18 / Ex. 3.2.20 without disclosure in scope. |
| 36 | `immerman-vardi` | Main (`recorded`) | Logic, automata and computability | `weakened_converse_extra_builtin_bit` | [Entries.lean](../CslibFrontierResults/Entries.lean) | `LFPDefinable` includes built-in `BIT` without proving BIT-elimination, weakening the `P <= FO(LFP)` capture converse relative to Immerman (1986) Thm 1 (order only). |
| 37 | `immerman-l-capture` | Main (`recorded`) | Logic, automata and computability | `weakened_converse_extra_builtin_bit` | [Entries.lean](../CslibFrontierResults/Entries.lean) | `DTCDefinable` includes built-in `BIT` without formalizing Immerman (1987) Lemma 3.2, weakening the `L <= FO(DTC)` converse relative to Thm 4.2(1) (successor only). |
| 38 | `immerman-nl-capture` | Main (`recorded`) | Logic, automata and computability | `weakened_converse_extra_builtin_bit` | [Entries.lean](../CslibFrontierResults/Entries.lean) | `PosTCDefinable` includes built-in `BIT` without formalizing Immerman (1987) Lemma 3.2, weakening the `NL <= FO(pos TC)` converse relative to Thm 3.1 (successor only). |
| 39 | `first-order-logspace` | Main (`recorded`) | Logic, automata and computability | `strictly_weaker_fragment_than_cited_theorem` | [Entries.lean](../CslibFrontierResults/Entries.lean) | Registered theorems prove only order- and BIT-free `FO(wo <=) <= L`, omitting ordered/BIT built-ins and input constants of Immerman (1999) Thm 3.1. |
| 40 | `segerlind-buss-impagliazzo-resk-lower-bound` (*) | Main (`recorded`) | Logic, automata and computability | `wrong_cited_theorem_and_scope_mismatch` | [ResKLowerBounds.lean](../CslibFrontierResults/Entries/ResKLowerBounds.lean) | `sources` cites Segerlind-Buss-Impagliazzo (2004) Lemma 7.5 and Thm 7.7 (random CNF), contradicting `scope` because Lean proves an existential `16k(k+1)`-CNF bound via ordinary decision trees. |
| 41 | `zeta-finite-order` | Main (`recorded`) | Uncategorized | `wrong_source_for_registered_theorem` | [ZetaFiniteOrder.lean](../CslibFrontierResults/Entries/ZetaFiniteOrder.lean) | `zeta_minus_pole_entire_growth` bounds `(s - 1) zeta(s)`, which is neither stated nor proved in cited Hadamard (1893) Sections 34-38 (which cover `xi(x)`). |
