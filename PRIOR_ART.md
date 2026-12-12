# Prior art and scope of the result

**Review date** — 11 December 2026, Los Angeles. The initial review preceded the proof. Supplementary searches checked equivalent formulas and identified related proof repositories. The [data and literature notes](Literature.md) includes the data archive, its SHA-256 digest and links to individual records.

## Assessment

The reviewed sources did not yield a public proof, a claim of a complete proof, or a general theorem already evaluating the penultimate coefficient for all odd $n\ge7$. The proposed contributions are the exact count $4n-2$, the classification by the two endpoints of the missing edge, and the formal proof. Priority remains provisional. The statistic, its extremal value and the numerical observations all predate this project. The question was supplied by the requester. It has no conjecture number in the paper of Kitaev, Qiu and Xu.

## Results checked

| Source | Relevance and limits |
|---|---|
| [Kitaev, Qiu and Xu, Section 8](https://arxiv.org/html/2609.13764v1#S8) | Proposition 8.1 identifies the statistic with strong Bruhat up-degree. Corollary 8.3 gives the maximum, leading coefficient and mean. Remark 8.4 records the answer for length seven. The insertion identity depends on prefix statistics. Conjecture 8.5 concerns full unimodality. |
| [Adin and Roichman, Section 2](https://www.mat.univie.ac.at/~slc/s/s53adinroi.pdf#page=3) | Lemma 2.7 proves triangle-freeness. Proposition 2.9 classifies maximum down-degree. Value complementation takes our position graph to the strong descent graph after relabeling position $i$ by $n+1-\pi_i$. Deleting one cross edge changes the classification. |
| [Zou, Feng and Li, introduction](https://arxiv.org/html/2507.11817v1#S1) | The recalled bound of Erdős for non-bipartite triangle-free graphs gives $e\le r^2+1$, short of our target by $r-2$. It implies bipartiteness in the range studied. The project proves the needed graph statement directly. |
| [Is It Solved, iis:2611.00212](https://github.com/isitsolved/journal/blob/37551949f83b7867acbf41e8a15ed605b8271ff8/papers/iis-2611-00212-boxed-12-counts-on-permutations-exact-unimodality-checks/README.md) | The archived coefficient rows give $22,26,34,42,50,58$ at odd lengths $5,7,9,11,13,15$. In particular the observation through 15 belongs to this public record. |
| [SCOPE, fixed low Bruhat up-degree](https://github.com/SCOPE-Science/SCOPE2026/blob/1e494d20be453d7a26ace24364c156f4d4dffa20/2026/11/02/polynomial-stabilization-of-fixed-low-bruhat-up-degree-layers--ab2bac71ce92/RESULT.md) | Its polynomial formula is valid for $n\ge2k$ with fixed exponent $k$. Here $2k-n=2r^2-3>0$. The generating function also uses indecomposable contributions at the very length under study. |
| [Open Math Agents, statement file](https://github.com/lefttosolve2/open-math-agents/commit/aa5ef60a32e3de2f5756065cbf7c6b6adf36df10) | The [proof commit mentioning the same arXiv number](https://github.com/lefttosolve2/open-math-agents/commit/8f7b694063f334eef3946d6034052ff9db249c96) concerns Conjecture 7.5 on avoidance of boxed 2143. |

## Search trail

The searches covered arXiv, indexed web results, GitHub code, READMEs, result files and commit records. Terms included boxed 12, Box(12), strong Bruhat up-degree, strong Bruhat down-degree, strong descents, strong descent graph, near-maximum, next-to-maximal, penultimate coefficient, 4n−2, 4n-2, 8r+2 and 2609.13764.

The following additional literal pairs were searched in both GitHub code and commits. No matching result was returned for these paired searches.

~~~text
"boxed 12" "4n-2"
"bruhat" "8r+2"
"Box(12)" "penultimate coefficient"
"strong Bruhat" "near-maximum"
"boxed 12" "next-to-maximal"
"strong Bruhat" "4n-2"
"strong descents" "penultimate coefficient"
~~~

Search indexes can omit branches, private work, unindexed files and alternative mathematical terminology. Some initial commit requests were rate limited and were subsequently retried. A negative search cannot establish absolute priority.
