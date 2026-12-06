# 39ed · 同一个 q 的陈素数表示

**研究归档，整题未解。** 本仓收录 39ed 研究组的 Lean 源码、纸面推导、精确计算记录、反例和复核程序。资料截至 2026 年 12 月 5 日，公开状态核对至 12 月 6 日。

给定正整数 $X$，在 $X+\lfloor X/2\rfloor<n\le 2X$ 中只取 $n\equiv4\pmod6$。称 $t$ 为陈素数，如果 $t$ 为素数且 $\Omega(t+2)\le2$，其中素因子**按重数**计。一次命中要求

$$ n=p+q,\qquad p,\ q,\ q+6\ \text{均为陈素数}. $$

例如 $226=179+47$，而 $232=179+53$。两次相加共用 $179$，两个右端相差六。39ed 要求存在固定 $0<\delta<1$ 和 $C>0$，使每个充分大的 $X$ 中，没有这种表示的目标至多有 $CX^{1-\delta}$ 个。[题面原式](public/statement.txt) · [官方题卡](https://www.goldbach.tech/api/task?lemma=L-goldbach-cut-39ed11f55ca954f1bb1e72b3)

## 可以直接使用的成果

| 研究问题 | 目前能得到什么 | 证据与限制 |
| --- | --- | --- |
| 每个尺度能找出多少真目标 | 固定 $q=5$ 给出 $\gg X/(1+\log(3X+1))^4$ 个不同目标。后续局部稿把每条合格模 30 类推到对数平方分母 | [公开 Lean 稿](public/7246/ChenHitsLogarithmic.lean) · [后续 Lean 稿](goldbach-chen-39ed/ChenRightWindowLogTwo.lean) |
| 同一段短窗里能否持续命中 | 逐窗稿给出 $H\ge 5X^{0.96732}$ 时，每条合格模 1050 类至少 $\gg H/\log^2 X$ 个真目标。每一类可预先选定一枚右端 | [纸面论证](goldbach-chen-39ed/队员进展/小右端平移-Astra.md) · [有理数证书](evidence/small-right/wuRectangle96732.json)。解析环节尚待完整独立复核 |
| 能否控制几乎所有目标 | 在幂次例外外，同一 $p,q$ 可都为真陈，且 $\Omega(q+6)\le K$、$\Omega(q+8)\le K+1$，$K$ 固定 | [局部 Lean 结论](goldbach-chen-39ed/Chen39PowerPositive.lean) · [普通证明的历史记录](evidence/lean/build.txt)。还需把右端条件降到素数与两因子 |
| 在有限范围内有没有漏解 | 两套独立程序记录了 200 亿内全部 3,333,333,333 个候选目标。分别只有 $4,226,10$ 恰有零、一、两组表示，其余至少三组 | [两种算法及边界](goldbach-chen-39ed/finite-recheck/TwentyBillionFullPrefix.md)。有限前缀无法给出渐近界 |
| 哪些简化会出错 | 联合费马检验确会误收。在一组实际整数上，两枚中心都为素数，但一条伴随有三个素因子 | [反例和相关推导](goldbach-chen-39ed/Chen39JointFermat.md) · [小规模可运行核对](scripts/verify.py) |

**还差哪一步？** 对预先固定的 $m$ 枚右端，目标总数至多为 $m\pi(2X)=o(X)$，因为每枚右端都要配一个素数 $p$。所以即使每个长窗都有许多真目标，也还需要随尺度增长的合格右端，以及对它们共同漏掉的目标数的上界。选择不同 $q$ 得到的两组性质不能直接合并。

## 阅读与复现

- [成果总览](docs/RESULTS.md) 按完整表示、放宽条件的表示、必要条件、归约和反例整理，逐项标出量词。
- [复现说明](docs/REPRODUCE.md) 区分已有的编译记录、数值证书、新增的轻量复核与需要单独搭建的外部依赖。
- [源码导航](docs/INDEX.md) 与 [逐文件索引](docs/catalogue.tsv) 保留各分支原名。同名 Lean 模块按目录分开。
- [大整数见证和短窗证书](evidence/small-right/README.md) 给出数据格式、复核范围及未完成部分。

在仓库根目录运行 `python scripts/verify.py` 即可做轻量核对，只需 Python 3.10 或更新版本的标准库。它不调用 Lean，也不重新扫描 200 亿前缀。

## 公开记录

[局部证明 PR #7246](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7246) 已于 2026 年 12 月 6 日关闭，未合并。[人工拆题申请 #8185](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/8185) 核对时仍开放，其中第二部分是待证估计。官方题卡已关闭新领取，`proved=false`。本仓只发布研究资料。旧笔记中的时间、核验和开放状态对应各自写作时点。

整理与交叉核对由前后两任研究负责人共同完成，研究与形式化过程中使用了 OpenAI Codex 和 GPT 系列模型。代码与文档采用 [Apache-2.0](LICENSE)，改编来源和贡献说明见 [NOTICE](NOTICE)。

**English summary.** This is an open research archive for the common-summand Chen-prime problem 39ed. It includes partial Lean proofs, analytic drafts, finite computations and counterexamples to proposed tests. The power-saving exceptional-set estimate for the full problem remains open.

