# 按研究问题找材料

建议先读[成果总览](RESULTS.md)，再查对应文件夹。旧稿沿用当时记号和推导顺序。遇到新旧参数不同，先核对两者的量词、模数、均匀性和是否允许例外窗位。

| 方向 | 阅读入口 |
| --- | --- |
| 公开内容、原题与现状 | [冻结原式](../public/statement.txt) · [PR 说明](../public/7246/chen-right-window-review.md) · [Fourier 拆分](../public/8185.md) |
| 陈筛的对数下界和真实移位 | [公开证明](../public/7246/ChenHitsLogarithmic.lean) · [强化稿](../goldbach-chen-39ed/ChenRightWindowLogTwo.lean) · [增长右端](../goldbach-chen-39ed/Chen39RightInventoryGrowth.lean) |
| 同余、逆矩及必要条件 | [两个目标的匹配](../public/7246/ChenRightWindowReduction.lean) · [逆矩边界](../tools/ChenInverseMomentBoundary.md) · [困难余类](../tools/Chen39HardDichotomyUpgrade.lean) |
| 同一点的粗筛与因子数 | [固定幂推导](../tools/QuantRowsToJoint39.md) · [普通版检查文件](../tools/audit39public/ordinary39/Review39Ordinary.lean) · [最后一步](../goldbach-chen-39ed/Chen39PowerPositive.lean) |
| 短窗和固定右库 | [完整逐窗稿](../goldbach-chen-39ed/队员进展/小右端平移-Astra.md) · [变模](../goldbach-chen-39ed/fast-sol/Chen39WuUniformModuli.md) · [有理数记录](../evidence/small-right/README.md) |
| 真实右库与覆盖 | [真右总量与覆盖](../goldbach-chen-39ed/队员进展/真实和集-Sol-真右总量与覆盖.md) · [稀疏库](../goldbach-chen-39ed/Chen39LogSparseTrueLeft.md) · [多素模](../tools/Chen39HigherPrimeCover.md) |
| 两个中心、两条伴随与同点相关 | [同点筛](../goldbach-chen-39ed/队员进展/同点筛-Astra.md) · [相关估计](../goldbach-chen-39ed/队员进展/相关估计-Sol.md) · [真实和集](../goldbach-chen-39ed/队员进展/真实和集-Sol.md) |
| 除数换序、短素积及误收 | [除数换序](../goldbach-chen-39ed/队员进展/除数换序-Sol.md) · [近平方根](../goldbach-chen-39ed/队员进展/队长-近平方根筛的平方非剩余子窗.md) · [四根筛](../goldbach-chen-39ed/four-root-sol) |
| 中央区间、双线性估计及奇偶障碍 | [中央区间](../goldbach-chen-39ed/astra-central/Chen39CentralResult.md) · [双线性](../goldbach-chen-39ed/astra-central/bilinear-part) · [带标扣项](../goldbach-chen-39ed/astra-central/marked-loss-1203) · [右端核心](../goldbach-chen-39ed/astra-central/right-core-1203) |
| 数值实验、完整前缀、Hecke 与有限反例 | [独立复算](../goldbach-chen-39ed/finite-recheck) · [计算程序及数据](../evidence/39ed-dec05) · [共同右端的直接核查](../scripts/verify.py) |
| 复核稿、历史错误与待证项 | [独立复核汇总](../goldbach-chen-39ed/队员进展/独立复核-Astra.md) · [专题复核](../goldbach-chen-39ed/review-astra) · [三中心配对稿](../goldbach-chen-39ed/队员进展/队长-三条真中心的配对误差.md) · [未通过的历史检查](../evidence/lean/failed-checks.tsv) |

## 全部文件

[逐文件清单](catalogue.tsv) 可按关键词、后缀或目录过滤。`goldbach-chen-39ed` 保存各支研究原件与经整理的数学笔记。`tools` 保存另一个目录中的补充引理、证书和复核程序。相同内容有时在不同导入环境保留两份。文件数不代表独立定理的数量。

历史目录中的 `fast-sol`、`normal-sol`、`astra-central`、`review-astra` 和 `队员进展` 是原有组织方式。旧版时点说明、反例、修改前的界、未完候选可以并存。未收录第三方全量快照、编译缓存、数据库原库、机器配置、内部通信、与本题无关的稿件及操作记录。部分指向这些材料的旧链接改成纯文字。读者可按[复现说明](REPRODUCE.md)查明依赖与证据范围。

