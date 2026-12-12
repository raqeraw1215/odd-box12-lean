# The second subleading coefficient of the boxed 12 distribution in odd length

[Paper](output/pdf/BoxTwo.pdf) · [LaTeX](paper/BoxTwo.tex) · [Lean theorem](BoxTwo.lean) · [Prior art](PRIOR_ART.md) · [Axiom audit](logs/axioms.log)

For a permutation $\pi$, let $b(\pi)$ count the increasing pairs of positions whose open rectangle contains no other permutation point. For every integer $r\ge4$ and $n=2r+1$, we prove

$$
\#\{\pi\in S_n:b(\pi)=r(r+1)-2\}
= [q^{r(r+1)-2}]\sum_{\pi\in S_n} q^{b(\pi)}
= 30r+5=15n-10.
$$

This counts permutations two covers below the maximum strong Bruhat up-degree. Complementing values gives the same count for down-degree. The [companion project](https://github.com/raqeraw1215/odd-box12-lean) treats permutations one cover below the maximum.

## The proof

The triangle-free cover graph must be bipartite and have an edge whose two neighborhoods cover all vertices. Orienting such an edge determines two to four levels. Each level is decreasing, every cover goes up exactly one level, and the lowest level is numbered zero. Connectedness makes the levels independent of the choice of edge.

At each boundary between consecutive levels, we record reversals in position order and in value order separately. The reversals on each axis form a Ferrers diagram. Write $s_i$ for level sizes, padding at the end with zeros. If $g$ is the total number of cells and $m=s_0+s_2$, $\ell=s_1+s_3$, then

$$ b(\pi)=m\ell-s_0s_3-g. $$

The pairs between levels zero and three have intermediate points, while every cell represents one incomparable pair. The [bijection](BoxTwo/Classification.lean) shows exactly which level sizes and diagrams occur, and recovers a unique permutation for each choice. At fixed ordered part sizes the count is $m$ for the complete graph and $14m-5$ when two edges are missing.

| Cover graph | Two levels | Three levels | Four levels | Total |
|---|---:|---:|---:|---:|
| Complete $K_{r-1,r+2}$ | $2$ | $2r-1$ | $0$ | $2r+1$ |
| Two missing edges sharing a smaller-part vertex | $4$ | $10r-6$ | $6$ | $10r+4$ |
| Two missing edges sharing a larger-part vertex | $4$ | $10r-8$ | $6$ | $10r+2$ |
| Two disjoint missing edges | $2$ | $8r-8$ | $4$ | $8r-2$ |
| **All types** | **12** | **$30r-23$** | **16** | **$30r+5$** |

The [paper, Section 6](output/pdf/BoxTwo.pdf#page=5) proves the refinement by common endpoints. The Lean project proves the bijection, the ordered part-size counts and the total independently of that refinement. At $n=7$, there are 95 bipartite realizations and another 34 with non-bipartite graphs, giving 129 instead of 95.

## Lean statement

```lean
theorem odd_box12_defect_two (r : ℕ) (hr : 4 ≤ r) :
    (univ.filter (fun p : Equiv.Perm (Fin (2*r+1)) => b p = r*(r+1)-2)).card =
      30*r+5
```

The namespace is `BoxTwo`. [Basic.lean](BoxTwo/Basic.lean) defines the covers and the statistic by strict inequalities. Using zero-based coordinates preserves each comparison. [Audit.lean](Audit.lean) states the same result with the two definitions expanded. Both statements have only the lower bound on $r$ as a hypothesis.

## Reproduction

This directory is a standalone Lake project. **Start in `defect-two/`** when working from the repository checkout. The root Lake project builds the companion theorem. Lean and Mathlib are pinned to v4.24.0, with Mathlib at [f897ebcf](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). The [manifest](lake-manifest.json) pins the other dependencies.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run scripts/Replay.lean
```

Alternatively, after fetching the cache run `python scripts/verify.py` with Python 3.10 or later. This rebuilds the project, checks the pinned revisions and tracked dependency files, audits the theorem statements, and replays all project modules in a fresh Lean environment with the external dependencies imported. It writes new records in `logs/`.

| Record | Result |
|---|---|
| [Build](logs/build.log) | 1028 jobs completed, with an initially empty project build directory and cached dependencies |
| [Axiom audit](logs/axioms.log) | Four dependency checks, including the fully expanded statement |
| [Kernel replay](logs/kernel.log) | 512 distinct declarations in 15 project modules |
| [Small cases](logs/small.log) | Exact matches for all bipartite permutations and graph types at lengths seven and nine |

```text
'BoxTwo.odd_box12_defect_two' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Source map

| Modules | Role |
|---|---|
| [Basic](BoxTwo/Basic.lean), [Graph](BoxTwo/Graph.lean) | Empty rectangles, triangle-free edge bound and existence of a dominating edge |
| [Height](BoxTwo/Height.lean) | Existence and uniqueness of the normalized levels |
| [Profile](BoxTwo/Profile.lean), [Board](BoxTwo/Board.lean), [Budget](BoxTwo/Budget.lean) | Level sizes, coordinate ranks, diagrams and numerical bounds |
| [Naming](BoxTwo/Naming.lean), [Scan](BoxTwo/Scan.lean) | Reading the parameters of a permutation |
| [Realize](BoxTwo/Realize.lean), [Score](BoxTwo/Score.lean) | Constructing both orders and verifying the cover count |
| [Classification](BoxTwo/Classification.lean) | The bijection `layer_equiv` |
| [GapCount](BoxTwo/GapCount.lean), [CountTable](BoxTwo/CountTable.lean), [Count](BoxTwo/Count.lean) | Ferrers diagrams of size at most two, part-size tables and `profile_count` |
| [BoxTwo.lean](BoxTwo.lean) | The finite-set result |

## Examples and typesetting

```sh
python checks/generate.py 4
python checks/verify_small.py
tectonic --outdir output/pdf paper/BoxTwo.tex
python scripts/package.py
```

The [generator](checks/generate.py) takes $r$ and emits one JSON object per permutation, including its graph type, level sizes and cells. For $r=4$ this gives all 125 length-nine solutions. For $r=3$ it generates the bipartite subset only. The [independent check](checks/verify_small.py) enumerates all permutations at lengths seven and nine, counts covers directly and compares the sets and graph types. Neither program enters the formal proof.

The [typesetting log](logs/latex.log) records the Tectonic invocation. On Windows, if needed, set `$env:FONTCONFIG_FILE = (Resolve-Path -LiteralPath scripts/windows-fonts.conf).Path`. The packaging script checks the verification records and source hashes, builds the standalone archive and checks every entry.

## Provenance and status

The question was proposed from the [public coefficient tables through length 15](https://github.com/isitsolved/journal/blob/main/papers/iis-2611-00212-boxed-12-counts-on-permutations-exact-unimodality-checks/README.md). The definition and initial graph-counting identities, as well as the verification scripts, draw on the companion project. The present argument does not assume the result for one missing edge. OpenAI Codex agents developed the classification, wrote the manuscript and Lean project, and ran the checks. The [prior-art assessment](PRIOR_ART.md) records the search limits. Priority is provisional and no independent human peer review is claimed. The full unimodality question in [Kitaev, Qiu and Xu, Conjecture 8.5](https://arxiv.org/html/2609.13764v1#S8) remains outside this result.
