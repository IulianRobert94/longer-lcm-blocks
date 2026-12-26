# Longer blocks with smaller least common multiple

**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

[Paper](paper/longer-lcm-blocks.pdf) · [LaTeX](paper/longer-lcm-blocks.tex) · [Lean declarations](Blocks.lean) · [Statements and axioms](verification/lean.txt)

**Cambie's Conjecture 2 holds.** For any prescribed number of extra terms, a later and longer block of consecutive integers can have a smaller least common multiple than the earlier block. In fact this happens for every sufficiently large length of the first block. The entries may all be taken polynomially bounded in that length.

The example with 100 and 110 terms below illustrates the phenomenon. All endpoints are included.

| Earlier block | Later block | Extra terms | Floor of the ratio of the two LCMs |
|---|---|---:|---:|
| 3368–3467 | 3469–3578 | 10 | 11,846 |
| 33801–34520 | 34522–35266 | 25 | 5,050,942,203,846 |
| 371060–376059 | 376061–381128 | 68 | 78,070,437,057,962,626,186,383,820,726,391,246,770 |

[Direct integer checks](examples.py) are independent of the proofs.

## What was already known

[Erdős, 1979, pp. 67–68](https://static.renyi.hu/~p_erdos/1979-22.pdf#page=1) asked about one extra term. [Stijn Cambie](https://arxiv.org/pdf/2410.09138#page=2) solved that problem, now catalogued as [Erdős 678](https://www.erdosproblems.com/678). He proved an arbitrarily large constant ratio with one extra term, then asked about an arbitrarily large length difference. This project proves the latter conjecture. His separate Question 3 about residues remains outside the proof.

## Quantitative theorem in Lean

Write $M_k(n)=\operatorname{lcm}(n+1,\ldots,n+k)$. If $k\ge10^4$, $(100\log k)^2\le k$ and $10^8(C+1)^2\log k<k$ for integers $k,C$ with $C\ge0$, there exist $k^9\le n<n+k<m<k^9+5k^6$ with $m+k+C\le k^{10}$ and

$$M_k(n)>k^{C+1} M_{k+C}(m).$$

The proof counts how often a prime power occurs in a block beyond its first occurrence. After centering these counts, a well-separated set of primes contributes a large second moment on every interval of length $k^6$. A large fluctuation can be paired with an ordinary one in the appropriate order.

- [Exact LCM identity](Blocks/LCM.lean) and [periodic sums](Blocks/Period.lean).
- [Mixed moments](Blocks/Moments.lean), [selection of primes](Blocks/Primes.lean) and [separation](Blocks/Variance.lean).
- [Explicit theorem and all large lengths](Blocks/Compare.lean).
- [Same two definitions as in the earlier formalization](Blocks/Cambie.lean) and an unconditional proof using them.

## Further results in the paper

Theorem 2 estimates the smallest starting point $n_k$ for an equal-length reversal in the same paper by Erdős. In particular $n_k\ll k^2/\log k$. Theorem 3 gives positive proportions of reversals with one unused integer, and a limiting normal law in a different range. These two theorems have written proofs. Only their common starting point and the main quantitative theorem above have been checked in Lean.

## Reproduction

~~~sh
lake exe cache get
lake --wfail build
lake env lean Blocks.lean
python3 -B examples.py
~~~

Lean 4.36.0 and the pinned Mathlib suffice. The local build succeeded with warnings treated as errors. Each of the final declarations reports only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. See [NOTICE](NOTICE) for attribution.

[GitHub Actions](https://github.com/IulianRobert94/longer-lcm-blocks/actions) · [Software Heritage origin](https://archive.softwareheritage.org/browse/origin/?origin_url=https://github.com/IulianRobert94/longer-lcm-blocks) · [Bibliographic record](PRIORITY.md)

OpenAI Codex was used as a research, proof development, verification and writing tool.
