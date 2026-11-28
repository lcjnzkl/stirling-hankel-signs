# 一个负系数判定了高阶 Stirling 多项式的分界

**Negative Hankel minors of higher-order Stirling subset polynomials** · Luke6B · 研究预印本 v0.1 · 2026-11-28 · 未经同行评审

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24633767.svg)](https://doi.org/10.5281/zenodo.24633767)

[英文论文 PDF](paper.pdf) · [LaTeX 源稿](paper.tex) · [中文查新记录](DEEP_RESEARCH_prior-art.md) · [Lean 4 证明](formal/StirlingWitness.lean) · [精确计算脚本](verify.py) · [本次完整输出](verification.json)

**问题。** Deb 和 Sokal 用集合分拆的计数构造了一族多项式。计数当然都是非负整数；但把多项式排成矩阵再取行列式，要做减法，系数就未必非负。哪些阶数能保证**每个子式的每个系数**仍然非负？

**答案：恰好是 `r = 1, 2`。** 这两个正例是前人的结果。本稿对每一个 `r ≥ 3` 给出严格的负系数，证明了 [Deb–Sokal 预印本的猜想 1.4(d)](https://arxiv.org/html/2507.18959v1#S1.Thmtheorem4) 中剩下的一半。这个问题更早见于 [Deb 的博士论文](https://discovery.ucl.ac.uk/id/eprint/10179955/) 第 254 页。原作者也已经指出一个疑似出现负系数的三阶子式；这里的新内容不是找到那个例子，而是证明通则。

## 可以手算的例子

取 `r = 3`，记第 `n` 个多项式为 `p_n`。它的 `x^k` 系数，是把 `n + 2k` 个不同元素分成 `k` 个无标号块、每块至少 3 个元素的方法数。把 `p₁,p₂,p₃` 排成第一行，第二、三行各向后移一项，得到一个三阶 Hankel 行列式。

| 行号 `n` | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| 分成两块的方法数 | 0 | 10 | 35 | 91 | 210 |
| 相邻三项的二阶差分 | 15 | 31 | 63 | | |

例如 `10` 来自把 6 个元素分成两组 3 个：`C(6,3)/2 = 10`。给行列式做相邻行、列之差后，五次项的系数就是 **`15 × 63 − 31² = −16`**。三次、四次项都消掉了。这个子式在 `x = 1/10000` 处为负，在 `x = 1/1000` 处反而为正，所以结果绝不是“每个正数代进去都得到负值”。

## 一般证明多做了什么

固定 `r ≥ 3`，记 `a_n` 为两块分拆数，`h_n = a_(n+2) − 2a_(n+1) + a_n`。任意连续的三阶窗口，只要起始总下标 `n ≥ 1`，五次项系数就是 `h_n h_(n+2) − h_(n+1)²`。论文式 (2) 把这个系数的**相反数**写成两个严格正整数的和，因而一次覆盖了所有 `r` 和所有正移位。

- **不连续也成立。** 任取三个递增行号和三个递增列号，只要没有选到左上角 `p₀ = 1`，最低非零项都是五次项，且系数严格为负。选到了左上角，最低项改为正的三次项。这是论文定理 1。
- **负性不限于一个方向。** 对每组固定的 `r` 个正下标，同时取相应的行和列。当 `x > 0` 足够小时，所得 `r × r` 实对称矩阵恰好有 `⌊(r−1)/2⌋` 个负特征值。定理 4 还给出任意避开左上角的 `r × r` 子式的最低项系数。这里的“足够小”可以依赖于下标和 `r`。
- **矩问题的推论。** 对每个 `r ≥ 3`，当 `x > 0` 足够小时，这串多项式值甚至不是实线上非负测度的矩序列。若是矩序列，则相应主矩阵应是函数 `t, t², t³` 的 Gram 矩阵，不可能有负行列式。

## 证明与核验的边界

| 材料 | 覆盖范围 |
|---|---|
| [论文](paper.pdf) | 全部陈述的纸笔证明，包含定理 1（所有 `2×2`、`3×3` 子式）、定理 4（`r×r` 广义范德蒙首项与惯性计数）与推论 5（非矩序列）。 |
| [Lean 4](formal/StirlingWitness.lean) · [公理审计](formal/audit.txt) | 从列提升后的 Stirling 递推定义行多项式，**完整形式化并机械验证了定理 1 全部四种情形**（对每个 `r = q+3 ≥ 3` 以及任意严格递增的行/列下标组 `I, J`，包含连续移位窗口、任意非连续 `2×2`/`3×3` 避角与含角子式、较低次项系数精确归零、严格符号，以及 `r=3` 连续窗口闭式 `-2^(m+3)`）。定理 4 与推论 5 暂不计入 Lean 覆盖范围。 |
| [Python](verify.py) · [输出](verification.json) | 不使用论文的二项式尾和公式；直接选出指定元素所在的整块计数，再用整数多项式行列式核对。枚举 `r=3,…,12`、行列号均取自 `0,…,5` 的全部 6,250 个二阶及三阶子式；另做 1,250 个 `r=1,2` 低阶对照、42 个 `r × r` 精确系数检查和 18 个有理数点的惯性检查。 |

Lean 中按最后一个元素所在的块是否恰有 `r` 个元素分类，得到与论文定义相同的递推；形式化全部采用严格证明且零 `sorry`，公理审计列出的公理只有 Lean 标准公理 `propext`、`Classical.choice`、`Quot.sound`。

## 复现

Python 核验仅用标准库，记录使用 Python 3.11.5。在仓库根目录运行：

```sh
python verify.py
pdflatex paper.tex && pdflatex paper.tex   # 或使用 tectonic paper.tex
```

Lean 项目锁定了 Lean 与 mathlib `v4.36.0`（见 [formal/lean-toolchain](formal/lean-toolchain) 与 [formal/lake-manifest.json](formal/lake-manifest.json)）。在 `formal` 目录内运行：

```sh
cd formal
lake exe cache get
lake build
```

GitHub Actions 同时运行精确 Python 校验/PDF 构建（[`.github/workflows/verify.yml`](.github/workflows/verify.yml)）与 Lean 4 完整构建及 `#print axioms` 公理审计（[`.github/workflows/lean.yml`](.github/workflows/lean.yml)）。

## 发布与许可说明

**状态：研究草稿，未公开投递、未经独立同行评审。** 选题、推导、正文与校验代码由 **Luke6B** 在 AI 辅助下完成。有限检索没有发现同一证明，不等于保证优先权。投稿前须先核对 *SIAM J. Discrete Math.* 期刊定稿与补充材料，并由独立人类学者复核证明。归档 DOI：[10.5281/zenodo.24633767](https://doi.org/10.5281/zenodo.24633767)。

本仓库采用双许可协议：
- **代码、Lean 形式化证明与自动化脚本**（`verify.py`、`formal/StirlingWitness.lean`、`formal/lakefile.toml`、`formal/lake-manifest.json`、`formal/lean-toolchain`、`.github/`）：基于 [MIT License](LICENSE) 开源；
- **论文文稿、中文研究记录与核验输出**（`paper.tex`、`paper.pdf`、`README.md`、`DEEP_RESEARCH_prior-art.md`、`verification.json`、`formal/audit.txt`）：基于 [CC BY 4.0](LICENSE-CONTENT) 授权。
