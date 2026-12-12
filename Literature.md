# 奇数阶 Box(12) 次高系数的文献核查

**核查日期为 2026 年 12 月 11 日（美国太平洋时间）。** 在下述可查范围内，未发现对所有奇数 $n\ge7$ 给出 $[q^{\lfloor n^2/4\rfloor-1}]D_n(q)=4n-2$ 的公开完整证明、完整证明声称，或已把该数值作为特例算出的一般性定理。全参数公式及其排列分类仍有可能是新结果。这个判断不保证优先权。该问题由已有统计和数据提炼而来，原论文没有给它编猜想号。

## 既有结果及其范围

1. Kitaev、Qiu、Xu 的 [Coincidences and Growth of Boxed Mesh Patterns，第 8 节](https://arxiv.org/html/2609.13764v1#S8) 中，命题 8.1 识别 $b=d_+$，推论 8.3 给出最大值 $\lfloor n^2/4\rfloor$ 及最高系数（奇数阶为 $n$），注记 8.4 明列 $[q^{11}]D_7=26$。命题 8.7 插入最大元时需要各前缀的从右向左极大元数，未给出目标层计数。猜想 8.5 涉及全分布单峰性，单独求奇数阶的次高系数不足以解决该猜想。
2. Adin、Roichman 的 [On Degrees in the Hasse Diagram of the Strong Bruhat Order，第 2 节](https://www.mat.univie.ac.at/~slc/s/s53adinroi.pdf#page=3)（[arXiv](https://arxiv.org/abs/math/0505020)）中，定义 2.5 的强下降图以值为顶点，引理 2.7 证明无三角形，命题 2.9 分类并计数达到最大向下度的排列。取 $c_i=n+1-\pi_i$，则 $\pi_i<\pi_k<\pi_j$ 等价于 $c_i>c_k>c_j$，且位置顺序不变。因此 $i\mapsto c_i$ 是本题位置图到 $c$ 的强下降图的同构，$b(\pi)=d_-(c)$。值补是对合，故上下度同分布。命题 2.9 要求完整的平衡完全二分图，缺一条边时不能直接套用其分类。
3. Zou、Feng、Li 的 [Spectral extremal problems for non-bipartite graphs without odd cycles，引言](https://arxiv.org/html/2507.11817v1#S1) 把无三角形非二分图的界 $e\le\lfloor(n-1)^2/4\rfloor+1$ 归于 Erdős。代入 $n=2r+1$，目标边数超出此界 $r-2$。这个界只能约束图，不能直接数出实现图的排列。
4. SCOPE 的[固定低次系数项目](https://github.com/SCOPE-Science/SCOPE2026/blob/main/2026/11/02/polynomial-stabilization-of-fixed-low-bruhat-up-degree-layers--ab2bac71ce92/RESULT.md) 对固定 $k$ 给出 $[q^k]D_n$ 在 $n\ge 2k$ 时的多项式性。本题 $k=r(r+1)-1$ 满足 $2k-n=2r^2-3>0$。其形式生成函数仍需知道不可分块的分布，在目标长度包含长度 $n$ 本身的块，不能直接推出本题数值。同库的[按逆序数分次的覆盖边统计](https://github.com/SCOPE-Science/SCOPE2026/blob/main/2026/10/18/inversion-graded-hasse-edge-census-of-the-strong-bruhat-order--021d1fd8aa14/RESULT.md) 给每条边以下端点逆序数为指数，求的是加权边数。
5. [Bousquet-Mélou 与 Butler 的 Forest-like permutations，定理 8](https://arxiv.org/pdf/math/0603617#page=7) 研究森林等受限类，森林至多有 $n-1$ 条边。[长度二网格模式的分布等价分类](https://github.com/isitsolved/journal/blob/main/papers/iis-2612-00835-length-two-mesh-patterns-have-105-distribution-classes/README.md) 处理不同模式之间的等分布，不给出这里的次高系数。

## 数据来源

逐行读取了 [isitsolved/journal 的 iis:2611.00212 计算记录](https://github.com/isitsolved/journal/blob/main/papers/iis-2611-00212-boxed-12-counts-on-permutations-exact-unimodality-checks/README.md) 所附的 [boxed12-through-15.zip](https://files.isitsolved.com/files/82d2665a3939fb440cce4c6de9e8ba6a89d375ca0094f340e26c9271158f0da1/boxed12-through-15.zip) 内 boxed12_rows.json 的 coefficients 数组，以下取从零开始的下标 $\lfloor n^2/4\rfloor-1$。这是对公开数据的核对，没有重跑其生成程序。压缩包 SHA-256 为 82d2665a3939fb440cce4c6de9e8ba6a89d375ca0094f340e26c9271158f0da1。

| $n$ | 5 | 7 | 9 | 11 | 13 | 15 |
|---|---:|---:|---:|---:|---:|---:|
| 指数 | 5 | 11 | 19 | 29 | 41 | 55 |
| 系数 | 22 | 26 | 34 | 42 | 50 | 58 |

其中 $n=5,7$ 的两个系数也可见 [Su、Kitaev、Zhang 论文第 30 页的第 38 类](https://arxiv.org/pdf/2605.19429#page=30)。$n=5$ 时 $4n-2=18$ 与实际值 22 不同。这些数据均先于本项目公开。

## 检索方法及限制

通过 arXiv 全文检索、网页检索、GitHub 文件和提交搜索交叉查找 boxed 12、Box(12)、strong Bruhat up-degree、strong Bruhat down-degree、strong descents、strong descent graph、near-maximum、next-to-maximal、penultimate coefficient、4n−2、4n-2、8r+2、2609.13764。核对了上述两个项目库的目录名、相关 README 和 RESULT 文件以及[计算记录的提交](https://github.com/isitsolved/journal/commit/37551949f83b7867acbf41e8a15ed605b8271ff8)和[低次系数的提交](https://github.com/SCOPE-Science/SCOPE2026/commit/1e494d20be453d7a26ace24364c156f4d4dffa20)。检出的 [trureturing-tools 研究记录](https://github.com/the-omega-institute/trureturing-tools/blob/450e646fdf3d88669fd50876f6a5ede344b34b74/tools/scripts/agent/openproblem/SCREENED-OUT-R71.md) 和 [Erdős 993 项目筛选记录](https://github.com/BrettRey/erdos-problem-993/blob/666dab08639bd7ca0ad85eae2772f4cab9c0869a/runs/arxiv-triage-20261002/RETURN_batch_1.md) 涉及原文的单峰猜想，均未声称解决本题。GitHub 文件检索主要覆盖默认分支，部分追加的全局提交检索触发限流。未索引的代码、未公开工作及不同措辞的结果仍可能遗漏。

追加的提交检索重试后还找到了 [open-math-agents 的 2609.13764 证明提交](https://github.com/lefttosolve2/open-math-agents/commit/8f7b694063f334eef3946d6034052ff9db249c96)。经对照[该项目的命题文件](https://github.com/lefttosolve2/open-math-agents/commit/aa5ef60a32e3de2f5756065cbf7c6b6adf36df10)，其目标是猜想 7.5 的 Box(2143) 避免数增长，与第 8 节的本题不同。
