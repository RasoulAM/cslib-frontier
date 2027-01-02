<a id="buhrmandewolf2003zeroerror"></a>
## buhrmandewolf2003zeroerror

Harry Buhrman and Ronald de Wolf.
*Quantum Zero-Error Algorithms Cannot be Composed*.
Information Processing Letters 87(2), pp. 79–84, 2003 (bibliography key `BuhrmanDeWolf2003ZeroError`).
Checked against https://arxiv.org/pdf/quant-ph/0211029v2 (5 July 2003), §2, pp. 2–3.
On p. 2, mode 2 requires probability at least `1 / 2` of the correct Boolean answer, probability zero of the opposite answer, and allows a third outcome (“don't know”).
The query-circuit discussion on that page uses the two rightmost bits: a one on the last bit means abstention, otherwise the adjacent bit is the answer.
On p. 3, the language-class definition allows uniform circuit families and restricts amplitudes to algebraic numbers; the displayed inclusions include `ZQP ⊆ BQP`.
The Lean class uses the first two bits with the opposite flag polarity and the ordinary fixed-gate library model.
Both Lean inclusions are direct native-model arguments, not a proof of exact gate-set or quantum-machine equivalence, or of any oracle or query complexity result from the paper.

<a id="nishimuraozawa2002uniform"></a>
## nishimuraozawa2002uniform

Harumichi Nishimura and Masanao Ozawa.
*Computational Complexity of Uniform Quantum Circuit Families and Quantum Turing Machines*.
Theoretical Computer Science 276, pp. 147–181, 2002 (bibliography key `NishimuraOzawa2002Uniform`).
Checked against https://arxiv.org/pdf/quant-ph/9906095v3 (26 December 2000), §5, pp. 22–26.
On pp. 23–24 the paper distinguishes its quantum-machine `ZQP` from its circuit `ZUPQC`.
The circuit definition treats `01` as acceptance and `00` as rejection, requires a uniform positive margin above `1 / 2` for the correct answer, and gives one of these two answer outcomes probability zero on each input.
Theorem 5.3(2), p. 26, gives only the machine-to-circuit direction `ZQP ⊆ ZUPQC`; the following paragraph explains why the approximation from Theorem 5.2 does not settle the reverse direction.
Neither theorem is claimed as a Lean endpoint.
