# Prior art and scope of the result

Reviewed on 11 December 2026. The public coefficient tables and the scope of the search are documented below.

## Assessment

For odd $n=2r+1$, let $M=\lfloor n^2/4\rfloor=r(r+1)$. The reviewed papers, public computation records and repositories yielded no complete proof of $[q^{M-2}]D_n(q)=15n-10$ for all odd $n\ge9$, or a more general result directly evaluating this coefficient. Priority remains provisional.

The proposed contribution is a classification of the permutations two covers below the maximum, a bijection with level sizes and pairs of Ferrers diagrams at adjacent levels, and the resulting count $30r+5$. The [Lean theorem](BoxTwo.lean) verifies the total for every $r\ge4$. The [refinement by common endpoints](output/pdf/BoxTwo.pdf#page=5) has a separate mathematical proof. The statistic, the extremal results and the numerical observations predate this project.

## Results checked

| Source | Relevance and limits |
|---|---|
| [Kitaev, Qiu and Xu, Section 8](https://arxiv.org/html/2609.13764v1#S8) | Proposition 8.1 identifies the statistic with strong Bruhat up-degree. Corollary 8.3 gives the maximum, leading coefficient and mean. Remark 8.4 records the final three coefficients at length seven. Proposition 8.7 tracks prefix statistics under insertion. Conjecture 8.5 asks for unimodality of the full distribution. The present formula has no conjecture number in that paper and leaves unimodality open. |
| [Adin and Roichman, Section 2](https://www.mat.univie.ac.at/~slc/s/s53adinroi.pdf#page=3) | Lemma 2.7 proves triangle-freeness of the strong descent graph. Proposition 2.9 classifies permutations of maximum down-degree. Complementing values by $c_i=n+1-\pi_i$ reverses the value inequalities and preserves the empty rectangle condition. Relabeling $i$ by $c_i$ therefore identifies our position graph with the strong descent graph of $c$. The defect-two layer also includes unbalanced complete bipartite graphs and balanced graphs missing two edges. |
| [Zou, Feng and Li, introduction](https://arxiv.org/html/2507.11817v1#S1) | The bound of Erdős for non-bipartite triangle-free graphs gives $e\le r^2+1$. Our target exceeds this by $r-3$. The [graph proof](BoxTwo/Graph.lean) establishes the needed bound directly. |
| [SCOPE, fixed low Bruhat up-degree](https://github.com/SCOPE-Science/SCOPE2026/blob/1e494d20be453d7a26ace24364c156f4d4dffa20/2026/11/02/polynomial-stabilization-of-fixed-low-bruhat-up-degree-layers--ab2bac71ce92/RESULT.md) | Its range is $n\ge2k$ for fixed exponent $k$. Here $k=r(r+1)-2$ varies with length and $2k-n=2r^2-5>0$. The separate [edge census](https://github.com/SCOPE-Science/SCOPE2026/blob/main/2026/10/18/inversion-graded-hasse-edge-census-of-the-strong-bruhat-order--021d1fd8aa14/RESULT.md) weights edges by the inversion count of the lower permutation. |
| [Open Math Agents, statement](https://github.com/lefttosolve2/open-math-agents/commit/aa5ef60a32e3de2f5756065cbf7c6b6adf36df10) | The [proof commit mentioning the same arXiv number](https://github.com/lefttosolve2/open-math-agents/commit/8f7b694063f334eef3946d6034052ff9db249c96) treats Conjecture 7.5 on avoidance of boxed 2143. |

## Companion proof and code reuse

The [penultimate coefficient theorem](https://github.com/raqeraw1215/odd-box12-lean/blob/main/OddBox12.lean) counts $8r+2$ permutations with $M-1$ covers for $r\ge3$. This project retains the [empty rectangle definition](BoxTwo/Basic.lean) and reuses elementary graph counts through the triangle lemma from the [earlier graph module](https://github.com/raqeraw1215/odd-box12-lean/blob/main/OddBox12/Graph.lean). The verification and kernel replay scripts were adapted from that project. The defect-two proof derives its classification from a dominating edge and normalized levels, independently of the penultimate coefficient theorem.

## Public numerical evidence

[Is It Solved, iis:2611.00212](https://github.com/isitsolved/journal/blob/37551949f83b7867acbf41e8a15ed605b8271ff8/papers/iis-2611-00212-boxed-12-counts-on-permutations-exact-unimodality-checks/README.md) supplies [coefficient arrays through length 15](https://files.isitsolved.com/files/82d2665a3939fb440cce4c6de9e8ba6a89d375ca0094f340e26c9271158f0da1/boxed12-through-15.zip). The review checked the archive digest, the length of each array and its sum $n!$, then read the entries at index $M-2$.

| $n$ | 7 | 9 | 11 | 13 | 15 |
|---|---:|---:|---:|---:|---:|
| $M-2$ | 10 | 18 | 28 | 40 | 54 |
| Public coefficient | 129 | 125 | 155 | 185 | 215 |
| $15n-10$ | 95 | 125 | 155 | 185 | 215 |

The [independent exhaustive checks](logs/small.log) at lengths seven and nine also track the graph type of each permutation. The 129 permutations at length seven consist of 95 bipartite and 34 non-bipartite realizations. The theorem starts at length nine.

## Search trail

The review covered arXiv, indexed web pages, GitHub code, READMEs, result files and commits. Search terms included Box(12), boxed 12, strong Bruhat up-degree, strong Bruhat down-degree, strong descents, near-maximal, defect two, second subleading coefficient, 15n−10, 15n-10, 30r+5 and 2609.13764.

The following paired queries returned no matches in the indicated GitHub searches.

| Search | Paired terms |
|---|---|
| Code | "strong Bruhat" "defect two" |
| Code | "boxed 12" "15n-10" |
| Commits | "Box(12)" "Bruhat" |
| Commits | "boxed 12" "near-maximal" |

Some GitHub requests encountered rate limits. The assessment covers successfully retrieved records only. Unindexed branches, unpublished work, recent commits and results expressed in other terminology may have escaped the search.
