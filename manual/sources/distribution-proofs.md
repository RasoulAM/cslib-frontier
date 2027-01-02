<a id="bermanrothblumvaikuntanathan2018"></a>
## bermanrothblumvaikuntanathan2018

Itay Berman, Ron D. Rothblum, and Vinod Vaikuntanathan.
"Zero-Knowledge Proofs of Proximity."
*9th Innovations in Theoretical Computer Science Conference (ITCS 2018)*, LIPIcs Vol. 94, Art. 19, pp. 19:1-19:20, Schloss Dagstuhl, 2018 (bibliography key `BermanRothblumVaikuntanathan2018`), https://doi.org/10.4230/LIPIcs.ITCS.2018.19.
Checked firsthand on 2026-12-30 UTC against the official Dagstuhl LIPIcs PDF `LIPIcs.ITCS.2018.19.pdf` (SHA-256 `7027423e464358a4b460a06437df48940593226aa36e15aa0c038d1863787b93`): Section 2.1 Definition 9 (p. 19:12, interactive proofs of proximity), Section 2.2 Definition 10 (p. 19:13, honest-verifier statistical and perfect zero-knowledge proofs of proximity with explicit view `(m_1, ..., m_r; rho)` and oracle-access simulator), and Section 2.2 Definition 11 (p. 19:14, cheating-verifier statistical and perfect zero-knowledge proofs of proximity with auxiliary input `z`).
Cited in [Basic.lean](../../CslibFrontier/Computability/PropertyTesting/Distribution/Interactive/Basic.lean) as the primary reference for explicit-coin verifier views in proofs of proximity.

<a id="chiesagur2018"></a>
## chiesagur2018

Alessandro Chiesa and Tom Gur.
"Proofs of Proximity for Distribution Testing."
*9th Innovations in Theoretical Computer Science Conference (ITCS 2018)*, LIPIcs Vol. 94, Art. 53, pp. 53:1-53:14, Schloss Dagstuhl, 2018 (bibliography key `ChiesaGur2018`; full version ECCC TR17-155), https://doi.org/10.4230/LIPIcs.ITCS.2018.53.
Checked firsthand on 2026-12-30 UTC against the official Dagstuhl LIPIcs PDF `LIPIcs.ITCS.2018.53.pdf` (SHA-256 `c0fd1bac61463860eee47c7ae89f462ae45d2acf8a9b1a627bedaf6aa75c0c06`): Section 2 (pp. 53:2-53:4, MA and NP distribution testers, Theorem 1 on p. 53:3 for the generic MA upper bound and promise isolated-elements protocol, Theorem 2 on p. 53:4 for MA lifting `p * s = Omega(s_Pi)` and the `Omega(sqrt(n))` uniformity MA lower bound, and Theorem 3 on p. 53:4 for MA-to-NP derandomization), Section 3 (pp. 53:4-53:5, IP and AM distribution testers, Theorem 4 on p. 53:5 for the 1-round private-coin IP versus BPP exponential separation, and Theorem 5 on p. 53:5 for `r`-round AM lifting `c * s = Omega(s_Pi)`), Section 5.1 (pp. 53:7-53:8, granular MA and isolated-elements 1-round IP constructions), and Section 5.2 (pp. 53:8-53:10, SMP equality reduction, MA lifting, and AM induced-tester lifting).
Cited in [Basic.lean](../../CslibFrontier/Computability/PropertyTesting/Distribution/Interactive/Basic.lean), [PublicCoin.lean](../../CslibFrontier/Computability/PropertyTesting/Distribution/Interactive/PublicCoin.lean), and [Amplification.lean](../../CslibFrontier/Computability/PropertyTesting/Distribution/Interactive/Amplification.lean) for the sample-access distribution IP, MA, NP, and public-coin AM models and error amplification (with `Amplification.lean` also proving a standard information-theoretic adaptive sequential Azuma-Chernoff repetition theorem complementing the MA/AM amplification sketches on pp. 53:9-53:10).

<a id="hermanrothblum2022"></a>
## hermanrothblum2022

Tal Herman and Guy N. Rothblum.
"Verifying the Unseen: Interactive Proofs for Label-Invariant Distribution Properties."
*Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2022)*, pp. 1208-1219, ACM, 2022 (bibliography key `HermanRothblum2022`; full version ECCC TR22-052), https://doi.org/10.1145/3519935.3519987.
Bibliographic metadata cross-verified against reference `[HR22]` on printed p. 26 (PDF p. 28) of `HermanRothblum2024` (full STOC 2022 and ECCC TR22-052 PDFs were not retrieved locally).
Referenced as background in [Basic.lean](../../CslibFrontier/Computability/PropertyTesting/Distribution/Interactive/Basic.lean) for interactive proof systems for distribution properties.

<a id="hermanrothblum2024"></a>
## hermanrothblum2024

Tal Herman and Guy N. Rothblum.
"How to Verify Any (Reasonable) Distribution Property: Computationally Sound Argument Systems for Distributions."
Preprint arXiv:2409.06594 [cs.CC], 2024 (bibliography key `HermanRothblum2024`), https://arxiv.org/abs/2409.06594.
Checked firsthand on 2026-12-30 UTC against the arXiv PDF `2409.06594.pdf` (SHA-256 `6a8a0b8b35f24cb069c0b13abe5e29fc54e099a415372500f656db7e1834abda`, 32 pages): Section 3 (Preliminaries, before Section 3.1) Definition 3.1 (total variation distance, printed p. 10 / PDF p. 12); Section 3.1 Definition 3.2 (distribution property and distance `delta_TV(D, Pi) = inf`, printed p. 10 / PDF p. 12), Definition 3.3 (property tester, printed p. 11 / PDF p. 13), Definition 3.5 (label-invariant distribution property, printed p. 11 / PDF p. 13), Definition 3.6 (`tau`-approximate probability histogram, printed p. 11 / PDF p. 13), Definition 3.7 (printed pp. 11-12 / PDF pp. 13-14), and Remark 3.8 (printed p. 12 / PDF p. 14, citing `[HR22, Section 6.2]`); and Section 3.4 Definition 3.13 (printed pp. 14-15 / PDF pp. 16-17, interactive argument system for tolerant distribution testing with explicit security parameter `1^kappa`, black-box sample access for both prover and verifier, `delta_TV(D, Pi_N) = inf`, and computational soundness with `negl(kappa)` error against `poly`-size non-uniform cheating provers).
Cited in [Basic.lean](../../CslibFrontier/Computability/PropertyTesting/Distribution/Interactive/Basic.lean) for proximity definitions (`FarFrom` and `NearTo`) and as background for `IsTolerantDistIP`, which formalizes the unconditionally sound (information-theoretic) tolerant interactive proof analogue against arbitrary unbounded prover strategies using existential `NearTo` (some `q` in `P` with `dist p q <= eps_1`, coinciding with `inf` for closed properties) rather than the computationally sound argument system of Definition 3.13.
