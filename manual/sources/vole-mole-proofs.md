<a id="flaminietal2026"></a>
## flaminietal2026

Andrea Flamini, Karla Friedrichs, Jonathan Katz, Watson Ladd, Anja Lehmann, and Marek Sefranek.
"Issuer-Hiding BBS-Based Anonymous Credentials without Policy Keys."
Cryptology ePrint Archive, Paper 2026/870, 2026 (bibliography key `FlaminiEtAl2026`), https://eprint.iacr.org/2026/870 . Background reference on issuer-hiding anonymous credentials alongside the IETF MOLE security definitions and VOLE-in-the-Head proofs formalized under `CslibFrontier/Crypto/Protocols/AnonymousToken/VoleVitH/`.

<a id="katz2026mole"></a>
## katz2026mole

Jonathan Katz (with comments from Chris Patton).
"Security Definitions and Proofs for MOLE."
December 2026 working draft for IETF MOLE (bibliography key `Katz2026MOLE`).
Source for the concrete FAEST-EM-128f BAVC completeness bound (Section 4.6 and Footnote 4) in [BavcCompleteness.lean](../../CslibFrontier/Crypto/Protocols/AnonymousToken/VoleVitH/BavcCompleteness.lean) and for prefix-unpredictable zero knowledge (Definition 6) together with algebraic and adaptive building blocks toward Theorem 3 (Section 4.6.1) in [PrefixUnpredictableZK.lean](../../CslibFrontier/Crypto/Protocols/AnonymousToken/VoleVitH/PrefixUnpredictableZK.lean); full FAEST v3 VitH Theorem 3 remains open under https://github.com/cslib-community/cslib-frontier/issues/24661 .
