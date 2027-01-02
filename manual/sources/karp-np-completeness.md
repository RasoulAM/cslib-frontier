<a id="karp1972"></a>
## karp1972

Richard M. Karp.
"Reducibility among Combinatorial Problems."
In R. E. Miller and J. W. Thatcher (eds.), *Complexity of Computer Computations*, Plenum Press, 1972, pp. 85–103. https://doi.org/10.1007/978-1-4684-2001-2_9 . Bibliography key `Karp1972`.
The scan shows the title, author and abstract but not the volume's metadata, which comes from `references.bib` and the DOI record; its printed page range agrees with the 19 pages at offset 84.
Inspected on 2027-01-01 in the scanned copy at https://cgi.di.uoa.gr/~sgk/teaching/grad/handouts/karp.pdf, linked from Wikipedia's article on Karp's 21 problems (SHA-256 `778c8b3507620a68154bc74b29810e0de6d2c4dd7ee5d24b84c7e7ba61404b81`, 19 pages, printed page = PDF page + 84); locators are printed pages.
Definitions 3, 4 and 5 (pp. 88, 91 and 93) define `∝`, NP and completeness, and p. 89 fixes standard one-one encodings with integers in binary.
Problem 4 of the Main Theorem (p. 94), SET PACKING, asks whether a family `{Sⱼ}` contains `ℓ` mutually disjoint sets, for a positive integer `ℓ`; [SetPacking.lean](../../CslibFrontier/Computability/Complexity/Problems/SetPacking.lean) formalizes it with the family as a list and any `ℓ`.
Problem 6 (p. 94), SET COVERING, asks for at most `k` members of a family `{Sⱼ}` whose union is `⋃ Sⱼ`, for a positive integer `k`; [NPComplete.lean](../../CslibFrontier/Computability/Complexity/Problems/SetCover/NPComplete.lean) formalizes it as `SetCovering`, with any `k`.
Karp's reductions CLIQUE ∝ SET PACKING (p. 97) and NODE COVER ∝ SET COVERING (p. 98) are not formalized as stated: the library reduces from independent sets, which is Karp's packing construction on the complement graph, and from hitting sets through the incidence dual.
