<a id="kulkarnital2016"></a>
## kulkarnital2016

Raghav Kulkarni and Avishay Tal, *On Fractional Block Sensitivity*, Chicago Journal of Theoretical Computer Science 2016, Article 8, pp. 1–16 ([published PDF](https://cjtcs.cs.uchicago.edu/articles/2016/8/cj16-08.pdf), [DOI](https://doi.org/10.4086/cjtcs.2016.008), bibliography key `KulkarniTal2016`).
Section 1, pp. 2–3 (printed and PDF pages agree), defines `fbs(f, x)` as a relaxation of the packing of blocks sensitive at `x`; maximizing over `x` gives `fbs(f)`.
Page 3 relates the measure to bounded-error randomized query complexity via randomized certificate complexity.
[The inputwise expected query cost bound](../../CslibFrontier/Computability/QueryComplexity/Randomized/FractionalBlockSensitivity.lean) is a direct argument using the measure, not a transcription of a theorem from the paper.
The Lean packing has real weights indexed by all blocks with zero weight on nonsensitive blocks; the source's upper bound of `1` on each sensitive block's weight follows from its per-coordinate constraints since every sensitive block is nonempty.
