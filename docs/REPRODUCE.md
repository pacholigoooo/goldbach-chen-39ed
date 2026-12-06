# 怎样核对这份归档

## 十几秒内可以完成的检查

在仓库根目录用 Python 3.10 或更新版本运行以下命令。无需联网。

```sh
python scripts/verify.py
python scripts/lean_plan.py published
python scripts/lean_plan.py bounded
```

第一条逐项核对 [SHA256SUMS](../SHA256SUMS) 中的文件，并做五组检查。

1. 用试除法判定六枚右端及其加六，枚举 175 条模 1050 类。
2. 在 $4,10,226$ 上穷举全部右端。读取两份前缀结果，比较规模、分类数和分窗表校验和。
3. 对联合费马误收例做整数分解和精确模幂验算。
4. 验证三份短窗证书的原始摘要，再用有理数重算两份矩形证书的最后一步减法。
5. 检查 56,029 条大整数记录的索引、偏移、同目标去重和覆盖计数。

后两条只读 Lean 导入关系并输出依赖顺序。开源整理期间运行了上述轻量核对和八个入口的依赖分析，没有启动 Lean、重算大规模积分或重扫 200 亿前缀。

[逐文件索引](catalogue.tsv) 给出源码、历史文稿和证据的路径、字节数、文件类型、题名与 SHA-256。索引自身与校验表通过单独的方式处理。校验表覆盖索引，排除校验表自身。按 Git 保存的原始字节核对，换行符的改变也会使校验失败。

## 复查局部 Lean 结果

[官方命题表达式](../public/desk39.txt)保留原始字节，其 SHA-256 为 `f592824532ab34363467b5e984306285e08cd05464161a2d519146f61cf84675`。它和[带声明名的题面](../public/statement.txt)中的表达式一致。

本仓保留多个时期的独立源码。每个入口使用单独的构建目录。将所有文件合在一个模块内会碰到重复定义、不同版本的同名模块和相互独立的演算环境。

### 从公开版本开始

在另一个目录准备 [PR 固定版本](https://github.com/pacholigoooo/goldbach-proofs/tree/1844ae0a7b0d401cd4b19cebba6abf01324db020) 的 `lean/`，按上游说明安装 Lean 4.36.0、Lake、Mathlib 及其余依赖。需要可编译的上游社区模块和相应缓存。以下命令中，`ARCHIVE` 是本仓绝对路径。

```sh
cd /path/to/goldbach-proofs/lean
lake build Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d Conjectures.Goldbach.ChenPrescribedProgressions
lake env lean "$ARCHIVE/public/7246/ChenHitsLogarithmic.lean"
lake env lean "$ARCHIVE/public/7246/ChenRightWindowReduction.lean"
lake env lean "$ARCHIVE/extensions/ChenWindowTransfer.lean"
```

公开的两个 Lean 文件按原字节保存。说明稿的上游相对链接改为固定提交链接。[历史声明核对](../goldbach-chen-39ed/normal-sol/7246Audit.md)记载当时的检查方法。[有限平移回执](../evidence/lean/ChenWindowTransfer.json)保留来源摘要、工具链、退出码和原公理输出。题面单独存为文本，去掉了上游用于占位的证明体。

### 后续研究入口

多个分支基于 [de423746 版本](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/de423746b17cfa099340988b7f9f45a04039cdf6)，个别后续分支还需要新版的上游模块。优先遵循文件头记录的版本。用 `python scripts/lean_plan.py 名称` 列出该入口的外部模块。备妥对应上游项目并构建这些导入后，可显式附加 `--lean-dir /path/to/goldbach-proofs/lean` 尝试逐文件编译。新脚本的编译路径尚未实际重放，出现错误会在第一个失败的文件停止。

| 名称 | 入口与范围 |
| --- | --- |
| `published` | 公开的两份局部结果 |
| `transfer` | 只依赖 Mathlib 的平移、连续表示与计数 |
| `log-two` | 每个模 30 类的对数平方下界和最小右端 |
| `near` | 同点真陈对与两条额外移位的对数粗筛 |
| `bounded` | 同点真陈对与两条额外移位的固定阶因子数界 |
| `inventory` | 移动右端库存的交集估计和去重 |
| `five` | 至多五个不同素模的真右端覆盖 |
| `ordinary` | 普通 Fourier 证明及后续各项检查 |

[普通 Fourier 原件](../tools/audit39public/portable/Chen39SourceFourier.lean)改名后得到[普通版入口](../tools/audit39public/ordinary39/QuantRowsToJoint39ExplicitFourier.lean)，保留独立于[早期元编程版](../tools/QuantRowsToJoint39ExplicitFourier.lean)的实现。计划脚本优先取普通版。另有两个 `ChenCorrelationReduction.lean` 文件分别位于[主目录](../goldbach-chen-39ed/ChenCorrelationReduction.lean)和[早期工具目录](../tools/ChenCorrelationReduction.lean)，导入不同。计划脚本使用主目录版本。旧的[构建脚本](../tools/audit39public/portable/build39_ordinary_chain.py)需要已备好的中间模块，保留作历史方法参考。

[AP83 分支](../goldbach-chen-39ed/fast-sol/ap83b0918/README.md)另用[固定上游版本](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/75740829da384ed4c35c28b6f2798fcf17ae2e19)。[圆法旁支](../goldbach-chen-39ed/队员进展/队长-圆法工具包复核.md)需要外部 [Goldbach GRH Circle Toolkit](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/tree/79efb8015892a4e3e3447f5b40eb5a2d42e492ca)。这些快照、缓存和二进制依赖未捆绑进仓库。

### 公理记录如何解读

[普通证明记录](../evidence/lean/build.txt)和[末端检查](../evidence/lean/Review39Window.txt)为按格式摘取的历史输出。[声明公理表](../evidence/lean/axioms.tsv)从旧日志提取了 686 种声明与公理清单的组合，公理均在 `propext`、`Classical.choice`、`Quot.sound` 范围内。它只证明当时出现过这样的输出。单行公理清单不能保证整个文件编译成功，日志中也未必包含对应源文件的哈希。

**失败核查另列。** 三份历史日志中有[五条含 sorryAx 的记录](../evidence/lean/failed-checks.tsv)。涉及 `Chen39CofactorP3Closure`、`Chen39MarkedBandUpper` 和 `QuantRowsToJoint39MarkedOverlap` 的部分声明。旧检查中有未识别的名字、目标状态错误和参数不匹配。即使同一声明名也出现过常规输出，仍须在指定源码版本上单独重放。这五条不作为成功证据。579 位样本的 `native_decide` 另有信任要求，详见[数据说明](../evidence/small-right/README.md)。

## 复查有限实验

[200 亿完整前缀](../goldbach-chen-39ed/finite-recheck/TwentyBillionFullPrefix.md)保留两套不同的 C++20 实现和交叉检查。第一套筛出左端位图并对小右端分组相加，第二套用独立因数统计和互斥的饱和计数状态。小右端未达到三组的四个目标还要逐项处理，其中 $16$ 有第三组。两个原始结果分别为 [prefix](../goldbach-chen-39ed/finite-recheck/twenty-billion-prefix.json) 和 [independent](../goldbach-chen-39ed/finite-recheck/twenty-billion-independent.json)。

如要复跑，建议在临时副本中操作，避免覆盖已有证据。以配置好 x64 MSVC 的终端为例，在 `goldbach-chen-39ed/finite-recheck` 内执行以下命令。分窗验证另需 NumPy。

```text
cl /nologo /std:c++20 /EHsc /O2 CheckTwentyBillionPrefix.cpp
cl /nologo /std:c++20 /EHsc /O2 CheckTwentyBillionIndependent.cpp
CheckTwentyBillionPrefix.exe 20000000000 2000000 2 replay.csv > replay.json
CheckTwentyBillionIndependent.exe 20000000000 2 > independent-replay.json
python ../normal-sol/VerifyChen39FullPrefix.py replay.json replay.csv --small-top 100000
```

其他程序包括 Python、Node.js、C++20 和历史 PowerShell 示例。部分脚本依赖 NumPy、SciPy、PARI、FLINT、外部论文或本地已编译模块。旧路径已尽量改成相对路径，旧笔记中的命令仅代表原环境。先检查文件头、输入与输出目标，尤其注意会生成表格或覆盖缓存的脚本。

