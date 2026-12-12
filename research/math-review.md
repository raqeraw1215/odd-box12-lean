# Mathematical checks

The claim concerns only odd lengths $2r+1$ with $r\ge3$. Its proof in [the manuscript](../paper/OddBox12.tex) uses the following checks.

* **Graph cutoff.** The degree-sum bound is $e+s\le d(2r+1-d)$, where $s$ counts internal edges in the complement of the maximum-degree neighborhood. The product $(d-r)(d-r-1)$ cannot be 1. If $s=1$, both endpoints have $d-1$ neighbors in a set of size $d$ and their neighborhoods there are disjoint. This contradicts $d\ge3$.
* **Recovering the labels.** Direct each edge toward the larger position. Reachability recovers every increasing pair. Thus a graph on fixed positions determines at most one permutation. A graph isomorphism class alone would lose the positions.
* **No direction assumption.** When the missing pair increases, a path of two or more steps forces common neighbors into the interval. This gives four blocks. When it decreases, passing to the inverse exchanges position and value gaps. In the case of consecutive values the earlier endpoint is first in its part, the later endpoint last in its part, and only one outside block can be nonempty.
* **Empty blocks.** If $i=\ell-1$, then $V$ is empty but $j=0$ and $U$ is nonempty. If $j=m-1$, then $U$ is empty but $i=0$ and $V$ is nonempty. If $i=j=0$, neither outside block occurs and both middle blocks are nonempty. In all three cases the missing endpoints are separated in position. The two inverse classes are disjoint.
* **Counting.** Each ordered pair of part sizes has one comparable code and $2r$ consecutive-value codes. The inverse of a normalized code reverses the part sizes. Allowing both orders gives two comparable codes, $4r$ normalized inversion codes, and $4r$ inverse codes.
* **Small sizes.** The [independent enumeration](../scripts/check.py) counts the open rectangles of every permutation for $n=5,7,9$. At lengths seven and nine, exact set equality and absence of duplicate template outputs were checked. The [log](../logs/experiments.txt) gives $22,26,34$ respectively. All three coefficients were already present in the [public data](../Literature.md). No computation on larger permutations is needed.

The result makes no assertion about the modal coefficient or about the even-length penultimate layer.
