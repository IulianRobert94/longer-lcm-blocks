# Source comparison and verification

**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

Research and source review on 26 December 2026. OpenAI Codex was used as a tool. This is a research manuscript with a formal proof of its first theorem. It has not been peer reviewed.

## Exact claim

1. [Erdős, §2](https://static.renyi.hu/~p_erdos/1979-22.pdf#page=1) uses n as the integer immediately before the first term. His equal-length minimum is a separate request for an estimate. His conjecture about the first local decrease is another question.
2. [Cambie, Theorem 1 and Conjecture 2](https://arxiv.org/pdf/2410.09138#page=2) use first terms x and y. We use x=n+1 and y=m+1. The proof gives the strict separation y>x+k and exactly k+C terms in the second block. The already solved one-extra-term question is also [formalized elsewhere](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/678.lean).
3. The [Google DeepMind project](https://github.com/google-deepmind/formal-papers-2024/tree/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2410.09138) states the conjecture and proves it conditional on Cambie's separate CRT question. We use its definitions [of the lcm](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2410.09138/Papers/arxiv_2410_09138/IntroExamples.lean#L74-L75) and [of Conjecture 2](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2410.09138/Papers/arxiv_2410_09138/IntroExamples.lean#L166-L169) in a local namespace. The [final declaration](Blocks/Cambie.lean) requires no such hypothesis. [Lean output](verification/lean.txt).

## Overlap and literature

- [Farhi and Kane](https://arxiv.org/abs/0808.1507) study the periodic quotient of product by lcm. The valuation idea also occurs in Cambie's Claim 5. We claim no priority for either ingredient.
- [Cambie's discussion on MathOverflow](https://mathoverflow.net/questions/479382/sieve-method-works-for-variant-question) concerns the separate sieve question. 
- [Pachi Boente, version 4, Remark 7](https://zenodo.org/records/24931043) cites Cambie's one-extra-term theorem in a study of equal least common multiples. The [OpenAlex record](https://openalex.org/W4403564324) returned one citation in the search. Semantic Scholar returned none.
- [Eric Li, 2026, §7](https://arxiv.org/pdf/2606.08216#page=12) studies a related single binomial coefficient fluctuation in the logarithmic range. Our third theorem concerns the difference of the logarithms of two lcms and includes a shift-dependent variance computation.
- [Granville and Ramaré, (5.1)](https://dms.umontreal.ca/~andrew/PDF/ramare.pdf#page=18) supplies the exponential sum bound for the extra terms at early starting points. The lower bound for the first reversal uses the classical [Vinogradov–Korobov prime number theorem](https://teorth.github.io/expdb/blueprint/chap-prime_counting_function.html). These inputs enter the written extensions only.

The review included the original articles, the above citing work, the [problem history](https://erdosproblems.ai/wiki/problems/integer_sequences/E0678), arXiv, web and GitHub searches combining 2410.09138, Cambie, Conjecture 2, longer blocks, Erdős 678, consecutive integers, least common multiple, minimum, upper bound, variance and normal distribution. I found no earlier unconditional proof of Conjecture 2 or the same quantitative estimates in these sources. The search cannot exclude parallel or unindexed work. No DOI or publication in a journal is asserted.

## Public record

The initial public version is dated 26 December 2026. See the [commit history](https://github.com/IulianRobert94/longer-lcm-blocks/commits/main/) for the timestamp and [GitHub Actions](https://github.com/IulianRobert94/longer-lcm-blocks/actions) for the status of the public verification. A public timestamp establishes availability of this version. Worldwide priority requires separate bibliographic evidence.
