# The boxed 12 distribution in odd length

Two independent Lean 4 projects count permutations just below the maximum strong Bruhat up-degree. Write $n=2r+1$ and $M=r(r+1)$.

| Exponent | Number of permutations | Range | Paper | Lean project |
|---|---:|---|---|---|
| $M-1$ | $8r+2=4n-2$ | $r\ge3$ | [One cover below the maximum](output/pdf/OddBox12.pdf) | [Root theorem](OddBox12.lean) |
| $M-2$ | $30r+5=15n-10$ | $r\ge4$ | [Two covers below the maximum](https://github.com/raqeraw1215/odd-box12-lean/blob/main/defect-two/output/pdf/BoxTwo.pdf) | [Defect-two project](https://github.com/raqeraw1215/odd-box12-lean/tree/main/defect-two) |

For the second paper, see the [LaTeX source](https://github.com/raqeraw1215/odd-box12-lean/blob/main/defect-two/paper/BoxTwo.tex), [formal theorem](https://github.com/raqeraw1215/odd-box12-lean/blob/main/defect-two/BoxTwo.lean) and [verification records](https://github.com/raqeraw1215/odd-box12-lean/tree/main/defect-two/logs). Run its build commands from `defect-two/`. The instructions below apply to the first paper.

## The penultimate coefficient

**Result.** Let $b(\pi)$ count increasing pairs of positions whose open rectangle contains no other point of the permutation. For every integer $r\ge 3$ and $n=2r+1$,

$$
\#\{\pi\in S_n:b(\pi)=r(r+1)-1\}
= [q^{r(r+1)-1}]\sum_{\pi\in S_n} q^{b(\pi)}
=8r+2=4n-2.
$$

Equivalently this counts permutations one cover below the maximum strong Bruhat up-degree. Complementing all values gives the same count for down-degree. At $n=5$ the answer is 22 instead of 18. [Kitaev, Qiu and Xu, Conjecture 8.5](https://arxiv.org/html/2609.13764v1#S8) asks for unimodality of the whole distribution and remains outside this result.

[English paper](output/pdf/OddBox12.pdf) · [LaTeX](paper/OddBox12.tex) · [Prior art](PRIOR_ART.md) · [Data and literature notes](Literature.md) · [Lean proof](OddBox12.lean) · [Axiom output](logs/axioms.log)

## The proof

The cover graph is triangle-free. The degree sum outside the neighborhood of a maximum-degree vertex shows that the graph must be $K_{r,r+1}$ with one missing edge. The two parts and the missing pair are unique. Orienting the edges by position and taking reachability recovers every value comparison.

Write $x<y$ for the missing positions and $m,\ell$ for the sizes of their respective parts. If $\pi_x<\pi_y$, four decreasing blocks of lengths $1,\ell-1,m-1,1$ are forced. Otherwise the endpoints are consecutive in exactly one coordinate. For consecutive values, the positions have block order $P,x,U,V,y,S$ and the values have increasing block order $P,U,y,x,V,S$. The outside lengths $i=|P|$ and $j=|S|$ satisfy $i<\ell$, $j<m$ and $ij=0$. Each of the $m+\ell-1$ choices occurs exactly once. Inversion exchanges the two inversion classes.

| Missing pair | For each ordered choice of sizes | Total |
|---|---:|---:|
| Increasing | 1 | 2 |
| Inverted, consecutive values | $2r$ | $4r$ |
| Inverted, consecutive positions | $2r$ | $4r$ |

## Lean statement

```lean
theorem odd_box12_penultimate (r : ℕ) (hr : 3 ≤ r) :
    (univ.filter (fun p : Equiv.Perm (Fin (2*r+1)) => b p = r*(r+1)-1)).card = 8*r+2
```

The namespace is `OddBox12`. [Cov](OddBox12/Basic.lean) uses strict comparisons on `Fin n`, so subtracting one from both coordinates preserves the original condition. [b](OddBox12/Layer.lean) is the cardinality of a filter over all ordered pairs. [Audit.lean](Audit.lean) states the result again without either helper definition and proves it directly by applying the main theorem. The only assumption is $3\le r$.

## Reproduction

Lean and Mathlib are pinned to **v4.24.0**. The [manifest](lake-manifest.json) fixes Mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` and pins all transitive dependencies. With Git and [Elan](https://github.com/leanprover/elan) available, run from the repository root. The first command fetches the dependency cache on a fresh checkout.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run scripts/Replay.lean
```

Alternatively, after fetching the cache, run `python scripts/verify.py` with Python 3.10 or later. This rebuilds the project, checks dependency revisions and tracked files, audits the printed dependencies of twelve results, and replays the project declarations with Lean's kernel. It writes fresh logs under `logs/`. The recorded run used a Windows x86-64 toolchain and an empty project build directory with the dependency cache already present. The portable ZIP excludes both the local toolchain and cache.

| Evidence | Contents |
|---|---|
| [Build](logs/build.log) | Versions, source hashes, all nine project modules and dependency revisions |
| [Axiom audit](logs/axioms.log) | Printed definitions, original and expanded statements, twelve dependency reports |
| [Kernel replay](logs/kernel.log) | 325 distinct declarations across nine modules with external dependencies imported |
| [Finite checks](logs/experiments.txt) | Exhaustive counts at lengths 5, 7, 9 and exact set comparisons at 7 and 9 |
| [Proof review](research/math-review.md) | Boundary cases, uniqueness and checks on the templates |
| [Formal review](research/lean-review.md) | Translation, bijection and verification boundaries |

The final theorem prints

```text
'OddBox12.odd_box12_penultimate' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Source map

| File | Role |
|---|---|
| [Basic](OddBox12/Basic.lean) | Empty rectangles and the two parts with a distinguished missing pair |
| [Graph](OddBox12/Graph.lean) | Degree argument, balanced sizes, unique missing edge and converse count |
| [Order](OddBox12/Order.lean) | Recovery by reachability, transposition of the two coordinates |
| [Layer](OddBox12/Layer.lean) | Equivalence with the original statistic and uniqueness with $x<y$ |
| [Chain](OddBox12/Chain.lean) | Comparable endpoints and the forced four-block order |
| [Gap](OddBox12/Gap.lean) | Inverted endpoints, disjoint alternatives, parameter bounds and uniqueness |
| [Construct](OddBox12/Construct.lean) | Explicit coordinate maps, bijectivity and all cover checks |
| [Codes](OddBox12/Codes.lean) | Existence and uniqueness in both directions of the coding |
| [Main module](OddBox12.lean) | Finite-set bijection and evaluation of the count |

## Experiments and typesetting

```sh
python scripts/check.py
tectonic --outdir output/pdf paper/OddBox12.tex
```

The [check](scripts/check.py) uses only the standard library. The [typesetting log](logs/latex.log) records the exact Tectonic invocation. On Windows set `$env:FONTCONFIG_FILE = (Resolve-Path -LiteralPath scripts/windows-fonts.conf).Path` if the default font configuration is unavailable.

## Portable archive

Run `python scripts/package.py` to produce the verified source archive with a single top-level directory and a SHA256SUMS file. It checks the saved source digests and logs and reopens the ZIP to verify every entry. If line endings change, regenerate the verification logs for the new checkout first.

## Provenance and status

The requester proposed the question based on [public data through length 15](https://github.com/isitsolved/journal/blob/main/papers/iis-2611-00212-boxed-12-counts-on-permutations-exact-unimodality-checks/README.md). OpenAI Codex agents carried out the review, developed the mathematical argument, wrote the manuscript and Lean project, and performed internal checks. The [prior-art assessment](PRIOR_ART.md) records the limits of the search. No public proof covering the full formula was identified. Priority is provisional and no independent human peer review is claimed.
