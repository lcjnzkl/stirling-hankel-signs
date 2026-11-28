# 查新记录：高阶 Stirling 集合分拆多项式的负 Hankel 子式

2026-11-28｜针对一项数学猜想的定向查新｜15 项文献及指南，另列检索入口。编号在文末解析；同一文章的预印本、期刊版和多个索引不作独立证据累加。

**结论。** 有明确出处的待证命题是 Deb 与 Sokal 预印本猜想 1.4(d) 的 `r ≥ 3` 分支 [1]，也就是 Deb 博士论文猜想 6.1.3(d) [2]。这份草稿给出了一个覆盖所有参数的负系数证明，而非又一张数值表。原作者已指明一个候选子式。若作为短文投稿，最值得展示的是：为什么这个候选一定有效、为什么任意不连续的三阶子式也有同样的首项，以及为何在主矩阵中可以精确数出负方向。未查到另一篇已经给出这些结论的文献；这句话不是全球首创声明。

## 1. 原题到底问了什么〔出处把握：高〕

令 `Π_r(N,k)` 表示把 `N` 个不同元素分成 `k` 个块、每块至少 `r` 个元素的方法数。研究的三角阵不是 `Π_r(n,k)`，而是 `Π_r(n+(r−1)k,k)`。固定 `n`、用 `x` 记录块数就得到行多项式 `p_n`。再用 `p_(i+j)` 作第 `i` 行第 `j` 列的元素，才得到猜想里的 Hankel 矩阵。这里有两个矩阵，先后的区别决定了查新范围。[1, §1.1、§1.3]

“逐系数全非负”是指该 Hankel 矩阵每个有限子式的每个系数都非负。要求它失败，只需要一个系数为负；要求它对每个 `r ≥ 3` 都失败，则要给覆盖无限多个 `r` 的论证。原作者在附录 C 给出具体行号 `1,2,3` 和列号 `0,1,2`，用的是 “it seems that” 的措辞 [1]。把它写成“过去连该去看哪个矩阵都不知道”会抹去他们最直接的贡献。反过来，只报 `r=3` 的 `−16`，也还没有证明 `r ≥ 3` 的命题。

博士论文的页码是正文标出的 254 页，原 PDF 中能逐字核对相同的正反分界 [2]。2025 年 arXiv 稿将其列为总猜想的四小项之一，期刊书目已由 Crossref 及第一作者的出版物页交叉核实：*SIAM Journal on Discrete Mathematics*，40 卷，1994–2042 页，DOI `10.1137/25M1782297` [1]。因此，本稿引用编号时特指可逐行核对的 arXiv v1，不假定排版后的编号或附录位置没有变化。

## 2. 哪些结果原已成立〔出处把握：高〕

`r=1` 给出通常的 Bell（Touchard）多项式。非负的 Stieltjes 连分式给出逐系数的结论；Sokal 的讲义有这一例子 [8]。普通 Bell 多项式的特定 Hankel 行列式还有显式乘积 [9]。这两个说法的强度也不一样：少数连续主子式有漂亮公式，不自动等于每个子式的每个系数都非负。这里引用它们只为辨明低阶基准，不把 Bell 情形写成本稿推导的结果。

`r=2` 是 Ward 多项式。Elvey Price 与 Sokal 的定理 1 给出 Thron 型连分式；Pétréolle、Sokal 与 Zhu 的一般定理把这类正系数连分式联系到 Hankel 全非负 [4,5]。Deb–Sokal 的 §1.3 已经明确作出了这一步推论 [1]。证明高阶失败不需要重新证明这两个正例，机器检查也没有假称形式化了低阶连分式理论。

2026 年的 Chen–Wang 论文所用的列提升和这里相同，因而是最容易造成重复的后续工作 [3]。核对摘要、章节结构和结论后，其第 3 节处理的是固定一行的系数对数凹性，第 4 节处理多项式的非实根。那对应的是原文 1.4(c)，不是 1.4(d)。同样，DataCite 检出了 Carptopus 的 cycle rows 草稿 [7]，它用的是置换的循环，不是集合的块，研究性质也不是这里的 Hankel 子式。不能因为这些论文也写着 “Stirling” 和 “log-concavity” 就宣称冲突或忽略它们。

## 3. 为什么新结果不只是原表格中的一项

这部分陈述本项目的推导，证据是 `paper.tex` 中的证明及 `formal/StirlingWitness.lean`，不是引用搜索引擎的说法。先从行多项式中只留下一个块与两个块的计数。除了第零行以外，一个块的系数总是 1；于是一次行差和一次列差可以消去所有这些相同项。对三阶子式，五次项完全取决于两块计数的二阶差分 `h_n`。这解释了为什么不用估算大多项式的全部系数，也解释了为何零行零列相交的那个角是例外。若误把该角也当成以 `x` 起步，连首项次数都会弄错。

产生负号的地方可以单独复查。取 `q=r−3`、`N=n+2r−2`，相邻差分满足 `h_(n+1)=2h_n+C(N,q)`。把它代入三阶首项公式，其相反数是

```
C(N,q)^2 + h_n · [C(N,q) − C(N,q−1)] .
```

两项都正；`q=0` 时规定 `C(N,−1)=0`。这个等式给出每个 `r ≥ 3、n ≥ 1` 的整数证书，而不只是使很多测试通过的判别式。不连续行列指标的五次项也可展开为二阶核子式之和：每一项都严格同号，不会在求和时抵消。进一步利用“一个指数项减去一个固定次数多项式”的表达式，得到子式阶数恰为 `r` 时的显式首项与主矩阵惯性公式。有限秩 Hankel 核的指数—多项式分解本身是经典思路 [12,13]；本稿不主张发明了这种分解，所给的是本计数问题中具体的符号、常数和重复次数。

这一结论强于仅有“逐系数全非负失败”，因为负系数恰好是最低非零系数，给足够小的正 `x` 代值后仍为负。用**主**子式而非只用移位子式，才能直接排除实线上非负测度的矩表示。[8] 讨论了一般矩问题；文中的直接理由只是 Gram 矩阵必须半正定。不能把这个论证延伸至所有正 `x`，更不能把某个固定矩阵的“小”解释为同时适用于无穷多组指标的统一半径。

## 4. 竞争性解释与投稿风险〔优先权把握：有限〕

**最强的反对理由是结论太接近原作者已报的线索。** 只确认附录 C 的一个猜测，审稿人可能认为它只够作一个短注。故本稿定理 1 说明所有三阶子式的最低项系数何时为负、何时为正；定理 4 回答另一个问题：当矩阵大小与块大小参数相等、变量取充分小的正数时，一个避开左上角的主矩阵里到底有几个负特征值。后一个答案随 `r` 增长，不是“同一张表算得更长”。这提供了值得送审的内容，但不能代替编辑对重要性的判断。比较对象见 [1,2]。

**几个会把查新带偏的近邻。** 第一，不做列提升的关联 Stirling 阵在原文 §1.1 就有低阶障碍；那不是本稿的对象 [1]。第二，有些 `r`-Bell 文献中的 `r` 指若干指定元素必须在不同块里，而不是每块至少多大 [11]。第三，针对 Eulerian 或准 Eulerian 三角阵的普通三阶全非负，并不讨论集合分拆行多项式的 Hankel 矩阵 [6,10]。最后，即便某工作已经给出一般指数多项式核的因子分解，也还需要把具体的两块分拆数化到那个核上，并确定它的符号 [12,13]。本稿对这些步骤给出独立证明。

**仍有两处缺口。** 其一，出版社定稿 PDF 和补充材料入口本次返回 HTTP 403。作者列出的公开版本、HAL 存档和索引均能确认出处，但不能据此断言期刊排版定稿没有新增证明或致谢。其二，OpenAlex 的前向引用和 DataCite 的 DOI 题名检索都可能漏掉近期草稿、未登记稿、非英文题名和仅在正文中出现的结果。对前人是否早有未公开论证也不作判断。优先权问题应另行确认，不能让 Lean 的成功检验代替查新。

## 5. 核验与投稿前清单

- [x] 原题归属：预印本 1.4(d)、附录 C、博士论文 6.1.3(d) 均已核对；正例及先验候选均已署明来源 [1,2,4,5]。
- [x] 核心命题：Lean 检查任意阶数、任意正移位的真正三阶行列式及其五次项系数；不是一个预先假定行列式符号的引理。公理审计见 `formal/audit.txt`。
- [x] 另一路计算：整块计数、整数多项式行列式和有理数代值不使用正文的差分公式；左上角、`r=1,2`、不连续下标以及一个随 `x` 变号的具体例子均有对照。
- [ ] 获取 SIAM 定稿及补充材料；在有条件时用 MathSciNet/zbMATH 再做前向引用检索，特别核对附录之外的修改。
- [ ] 由独立的人重推定理 1、4，并决定能否对稿件署名负责。在此之前不建议直接送审，更不是已经投稿。

若考虑 *Electronic Journal of Combinatorics*，须先看其官方投稿清单 [15]。该刊明确要求，AI 得到的证明须由作者用自己的话重写，且作者能为每一步负责。这与“拿到一个经过 Lean 检验的文件就能投稿”不是一回事；其他期刊也要逐家查当时的政策。没有代联系作者、上传预印本、申请 DOI 或投稿。

## 检索方法与可复核入口

本次为定向标准深度：先筛掉已有近期解答的候选，再逐项读选定问题的原文、后续工作和近邻文献；未使用子代理。第一轮定位对象，第二轮特意找反证据：是否已解决、是否由于名称相近查错三角阵、是否只验证了某些 `r`、原作者是否已经给过所声称的新例子。起初关注“一处负系数”，但附录 C 明确列出了该窗口，因此最终把论文的贡献改为**统一证明、非连续子式和谱惯性**。这也是为何正文只引五项直接相关的文献，而不把所有检索命中都放进参考文献。

可复跑的英文关键词包括 `higher-order Stirling`, `higher order Stirling`, `Stirling subset polynomials Hankel`, `Deb Sokal Conjecture 1.4(d)`, `lifted Stirling subset`, `negative shifted Hankel minor`, `higher-order Ward polynomials`, `non-Stieltjes moments`, `coefficientwise Hankel total positivity`, `Stirling subset inertia`, `finite rank Hankel polynomial exponential`, `r-associated vs r-Bell`。还检索了带 `Zenodo`、`Hexagon`、`HAL` 的变体。不同站点的括号、连字符、重音处理不同，空结果不算排他证据。

| 入口 | 本次实际观察及解释 |
|---|---|
| [arXiv 原稿](https://arxiv.org/abs/2507.18959v1)、[HAL 镜像](https://hal.science/hal-05213917) | 原文可核对定义、猜想与实验；镜像同源，不是两次独立发现。 |
| [Crossref](https://api.crossref.org/works/10.1137/25M1782297)、[第一作者出版物页](https://bishaldeb.com/research.html) | 核对作者、期刊、卷页及 DOI。Crossref 记录发布日期 2026-11-25；公开提问至少可追溯到 2023 年博士论文。 |
| [OpenAlex 工作记录](https://openalex.org/W4415314497) | 以论文 ID 向前追踪，返回两项：[3]、[6]。也查了向后参考文献，但不把它当成施引论文。该计数是索引快照，不是现实中的全部读者或后续工作。 |
| [DataCite 题名检索](https://api.datacite.org/dois?query=titles.title%3A%22higher-order%20Stirling%22) | 精确词组检出 4 个 DOI：两篇 arXiv 稿以及 [7] 的版本号和总记录。另一条 `titles.title:("Stirling subset" AND (Hankel OR positivity))` 却返回零，说明仅看复杂查询的零命中会漏掉已知原文。 |
| 公理审计与有限检验 | Lean 源文件作为原程序重新检查；Python 精确整数结果另存 JSON。这些是本项目的证据，不是外部同行评审，也不作为新颖性的独立来源。 |

## 文献及摘记

访问日期均为 2026-11-28。层级 1 表示正式论文、原始学术材料或期刊官方政策；层级 2 表示作者讲义或其他可识别的公开稿。标为层级 1 的 arXiv 稿仍是预印本，层级不是“已审稿”的同义词。

1. **B. Deb、A. D. Sokal**，[预印本全文](https://arxiv.org/html/2507.18959v1)，[期刊 DOI](https://doi.org/10.1137/25M1782297)。层级 1。核对 §1.1 式 (1.4)、§1.3 猜想 1.4(d)、附录 C 的三阶候选。整份查新的首要依据。
2. **B. Deb**，[Enumerative combinatorics, continued fractions and total positivity](https://discovery.ucl.ac.uk/id/eprint/10179955/)，UCL 博士论文，2023。层级 1。第 254 页猜想 6.1.3(d) 明确给出 `r=1,2` 与 `r≥3` 的分界，比 arXiv 稿更早。
3. **W. Y. C. Chen、E. L. Wang**，[The Higher-order Stirling Triangles](https://arxiv.org/abs/2610.09362v1)，2026 年预印本。层级 1。第 3、4 节涉及行对数凹性、零点；须与用各行的生成多项式构成的 Hankel 矩阵问题分开。
4. **A. Elvey Price、A. D. Sokal**，[Phylogenetic trees, augmented perfect matchings, and a Thron-type continued fraction for the Ward polynomials](https://doi.org/10.37236/9571)，2020。层级 1，基础文献。定理 1 给普通 Ward 行多项式的 T-连分式。
5. **M. Pétréolle、A. D. Sokal、B.-X. Zhu**，[Lattice paths and branched continued fractions](https://doi.org/10.1090/memo/1450)，2023。层级 1，基础文献。第 9 章的逐系数 Hankel 正性结果与 [4] 合用；不是高阶失败证明。
6. **J. Mao**，[Eulerian triangle is totally positive of order 3](https://arxiv.org/abs/2608.29224)，2026 年预印本。层级 1。前向引文命中；其三阶正性针对 Eulerian 数阵。
7. **Carptopus**，[A Complete Log-Concavity Classification for Higher-Order Stirling Cycle Rows](https://doi.org/10.5281/zenodo.22244404)，Zenodo 草稿。层级 2。描述明说 cycle rows 和 log-concavity，作者自标待外部复核；没有拿它作本结果的依据。
8. **A. D. Sokal**，[Coefficientwise total positivity (via continued fractions) for some Hankel matrices of combinatorial polynomials](https://www.qmul.ac.uk/maths/media/maths/research/sokal.pdf)，2015 年讲义。层级 2，基础背景。列明 Bell 多项式的正系数连分式及 Hankel/矩序列的联系。
9. **P. Barry**，[Combinatorial polynomials as moments, Hankel transforms and exponential Riordan arrays](https://arxiv.org/abs/1105.3044)，2011。层级 1，基础背景。给出普通 Bell 多项式的 Hankel 变换；它不是对本文所有高阶非连续子式的公式。
10. **J. F. Barbero G.、J. Salas、E. J. S. Villaseñor**，[Generalized Stirling permutations and forests: Higher-order Eulerian and Ward numbers](https://doi.org/10.37236/4814)，2015。层级 1。较早的 higher-order/Ward 命名近邻；不可仅据题名将它与本文猜想等同。
11. **E. Mainar、J. M. Peña、B. Rubio**，[On the Total Positivity and Accurate Computations of r-Bell Polynomial Bases](https://doi.org/10.3390/axioms12090839)，2023。层级 1。这里 `r` 标记被要求在不同块的指定元素；是查新中的同名异物。
12. **B. Mourrain**，[Polynomial-exponential decomposition from moments](https://arxiv.org/abs/1609.05720)，2016/2017。层级 1，基础背景。有限秩 Hankel 核与指数多项式表示有一般理论，不能把这层技术本身包装为首创。
13. **T. Sauer**，[Reconstructing sparse exponential polynomials from samples: Stirling numbers and Hermite interpolation](https://arxiv.org/abs/1610.02780)，2016/2017。层级 1，基础背景。出现 Hankel–Vandermonde 分解和 Stirling 名称，但目标是指数多项式重构，不是集合分拆多项式的负系数。
14. **B. Deb**，[Coefficientwise Hankel total positivity: a survey](https://bishaldeb.com/talks/Sokalfest_2026.pdf)，2026 年 6 月讲义。层级 2。用于核对当前术语及非负连分式理论的位置；报告的检索命中不被误当成解决某个编号猜想的公告。
15. **The Electronic Journal of Combinatorics**，[Submissions / Author Guidelines](https://www.combinatorics.org/ojs/index.php/eljc/about/submissions)。层级 1。官方清单中的 AI 条款是对潜在投稿操作的限制，不是对本稿数学质量的评价。
