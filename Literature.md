# Public data and related results on the penultimate coefficient

The [prior-art assessment](PRIOR_ART.md) documents the scope of the literature and code searches. The following notes give the numerical source and explain how to interpret the observations.

## Which coefficient is being counted?

Let $M=\lfloor n^2/4\rfloor$. In [Section 8, Proposition 8.1 and Corollary 8.3](https://arxiv.org/html/2609.13764v1#S8), Kitaev, Qiu and Xu identify the boxed 12 count with strong Bruhat up-degree and give $M$ as its maximum. For odd length the top coefficient is $n$. The result in the root project concerns the coefficient at $M-1$. The [companion paper](https://github.com/raqeraw1215/odd-box12-lean/blob/main/defect-two/output/pdf/BoxTwo.pdf) treats $M-2$. Neither evaluates the entire distribution or settles Conjecture 8.5 on unimodality.

[Adin and Roichman, Section 2](https://www.mat.univie.ac.at/~slc/s/s53adinroi.pdf#page=3) use the strong descent graph on values. The complement $c_i=n+1-\pi_i$ reverses the strict value inequalities and preserves the open rectangle condition. Mapping position $i$ to value $c_i$ therefore identifies the two cover graphs. The classification in their Proposition 2.9 treats maximum down-degree. The root project's graph has exactly one missing edge.

The triangle-free non-bipartite bound attributed to Erdős in [Zou, Feng and Li](https://arxiv.org/html/2507.11817v1#S1) gives $e\le r^2+1$ at order $2r+1$. The penultimate layer exceeds it by $r-2$. The formal proof derives the stronger structural statement it needs directly.

## Public coefficient data

The [Is It Solved record iis:2611.00212](https://github.com/isitsolved/journal/blob/37551949f83b7867acbf41e8a15ed605b8271ff8/papers/iis-2611-00212-boxed-12-counts-on-permutations-exact-unimodality-checks/README.md) links to the [archive of coefficient arrays](https://files.isitsolved.com/files/82d2665a3939fb440cce4c6de9e8ba6a89d375ca0094f340e26c9271158f0da1/boxed12-through-15.zip). Its SHA-256 digest is `82d2665a3939fb440cce4c6de9e8ba6a89d375ca0094f340e26c9271158f0da1`. These are the entries at zero-based index $M-1$ in each row's `coefficients` array in `boxed12_rows.json`. The review read the published rows without rerunning their generator.

| $n$ | 5 | 7 | 9 | 11 | 13 | 15 |
|---|---:|---:|---:|---:|---:|---:|
| Exponent | 5 | 11 | 19 | 29 | 41 | 55 |
| Coefficient | 22 | 26 | 34 | 42 | 50 | 58 |
| $4n-2$ | 18 | 26 | 34 | 42 | 50 | 58 |

The two smallest entries also appear in [Su, Kitaev and Zhang, class 38](https://arxiv.org/pdf/2605.19429#page=30). At length five the coefficient is 22 and the formula gives 18. The data predate this project.

## Other records

The [fixed low-degree result](https://github.com/SCOPE-Science/SCOPE2026/commit/1e494d20be453d7a26ace24364c156f4d4dffa20) applies when $n\ge 2k$. At $k=r(r+1)-1$ we have $2k-n=2r^2-3>0$. The related [edge census](https://github.com/SCOPE-Science/SCOPE2026/blob/main/2026/10/18/inversion-graded-hasse-edge-census-of-the-strong-bruhat-order--021d1fd8aa14/RESULT.md) instead records weights by inversion number. [Forest-like permutations](https://arxiv.org/pdf/math/0603617#page=7) have at most $n-1$ cover edges when the graph is a forest. The [length-two mesh pattern classification](https://github.com/isitsolved/journal/blob/main/papers/iis-2612-00835-length-two-mesh-patterns-have-105-distribution-classes/README.md) addresses equidistribution.

Two screening records, [trureturing-tools](https://github.com/the-omega-institute/trureturing-tools/blob/450e646fdf3d88669fd50876f6a5ede344b34b74/tools/scripts/agent/openproblem/SCREENED-OUT-R71.md) and [Erdős 993](https://github.com/BrettRey/erdos-problem-993/blob/666dab08639bd7ca0ad85eae2772f4cab9c0869a/runs/arxiv-triage-20261002/RETURN_batch_1.md), mention the broader unimodality problem. A [proof commit](https://github.com/lefttosolve2/open-math-agents/commit/8f7b694063f334eef3946d6034052ff9db249c96) with the same arXiv identifier concerns [Conjecture 7.5 on boxed 2143](https://github.com/lefttosolve2/open-math-agents/commit/aa5ef60a32e3de2f5756065cbf7c6b6adf36df10). None of these records evaluates the penultimate coefficient in all odd lengths.
