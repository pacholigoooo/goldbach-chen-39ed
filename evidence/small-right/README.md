# 小右端与大整数样本

这里保存按只读快照导出的研究表和证书。原数据库的临时游标、依赖包、机器配置、二进制缓存和运行服务没有打包。两份较长的说明分别是[小右端的多重表示](39ed-details-final.md)和[分行构造与有限复核](39ed-full-audit-1749.md)。时间较晚的[逐窗稿](../../goldbach-chen-39ed/队员进展/小右端平移-Astra.md)补充了短窗参数及最新的连续候选记录。

## 短窗数值证书

| 文件 | 适用范围 |
| --- | --- |
| [wu96950Pointwise.json](wu96950Pointwise.json) | 较早的逐窗参数与角区间返还 |
| [wuRectangle96732.json](wuRectangle96732.json) | 逐窗参数 $0.96732$，筛级 $0.46731$。按有理数计算最终余量大于 $0.00165604$ |
| [wuRectangleAlmost95232.json](wuRectangleAlmost95232.json) | 平均窗候选 $0.95232$，正向、三素、至少六素的筛级分别为 $0.46820,0.46423,0.47138$。最终余量大于 $0.00119693$ |

原始证书逐字节保留，摘要见 [source-digests.json](source-digests.json)。同名 Python 程序是从原计算代码中提取的可移植版本。根路径改为从文件位置推导，最后一行打印标准化的 JSON，省去原来的数据库写入。`original_recipe_sha256` 指修改前的版本，发布版脚本的校验值见根目录 [SHA256SUMS](../../SHA256SUMS)。

在仓库根目录准备 Python、NumPy 和 Node.js 后，可分别运行 `python evidence/small-right/wuRectangle96732.py` 和 `python evidence/small-right/wuRectangleAlmost95232.py`。程序会读取主研究目录中的 JavaScript 筛权实现。此次归档只重算证书中的有理数减法并核对来源摘要。数值余量的正性只验证了这部分计算，仍须检查解析输入和误差能否满足原假设。

## 256 位与 1024 位连续目标

[目标与右端](tables/consecutive_right_hits.csv) 的四列为 `e,j,i,q`，对应

$$ n=3\cdot 2^{e-1}+4+6j,\qquad q=6(i+j)+5,\qquad p=n-q. $$

每行登记一枚右端。按 `(e,j)` 分组后对 `q` 去重。[索引高位表](tables/consecutive_right_high.csv) 与[原始扫描进度](tables/consecutive_right_state.csv)便于定位对应批次。

| 位数 | 预定目标数 | 已有见证的目标数 | 至少三组 | 登记总组数 |
| --- | ---: | ---: | ---: | ---: |
| 256 | 17,500 | 17,500 | 17,500 | 52,500 |
| 1024 | 1,750 | 1,520 | 836 | 3,529 |

256 位组的最大已登记右端为 116,392,937。原稿记录了构造时对大素数使用 FLINT 和 PARI 的检验。独立全表重验未完成。1024 位组记录到偏移块 $i<15,269,888$，属于部分扫描。两组均未穷尽全部表示。

## 579 位样本

[十段排除源码](579-bit/native)从原压缩包分别提取。该组使用 `native_decide`，依赖本地编译器执行。[正向见证文件](579-bit/MinimumWitness579.lean)是恢复的版本，回执中明确记录 `restored_file_recompiled=false`。原始退出码不能转作恢复稿的编译结论。[旧记录和十段摘要](tables/lean579_receipt.csv)

## 更多有限数据

### 189 枚小右端与两组大右端库

[189 枚真右端的分行证书](banks/fixed-54.json)保留 175 行分别选取的 54 枚端点及局部禁位。在仓库根目录运行 `python evidence/small-right/check_189.py` 可以用标准库重算端点、因数、模数和删点条件。另有 [105 枚版本](banks/fixed-105.json)。

[大右端库](banks)内两种规模分别为每类 41,588 枚和 309,661 枚，每种规模各四类，共 1,404,996 行。每个 CSV 的三列给出右端、右端加二的一个因子、右端加八的一个因子。对应的 `fixed-*.json` 保存行分配和原始小端序三元组流的哈希。[复核程序](check_large_banks.py)用 cypari 重建原始字节并检验素性与因数，发布时已核对原始哈希、行数、同余和整除关系，未重跑整库判素。

### 样本表复核程序

[连续目标复核](check_consecutive.py)需要 python-flint 和 cypari。以参数 `256 17500 3` 复查完整的 256 位表。它要求每个指定目标恰有相同条数的已登记记录，因此不能直接对未完成的 1024 位表使用该参数组合。

[579 位批量样本输入](tables/witness_inputs.csv)另有两个各 1,024 个目标的族，`dense` 有八个次序，`binary` 有四个次序。列为族名、次序、目标序号、右端和左伴随的已知因子。用 [witness_batches.py](witness_batches.py) 的 `order` 子命令检查次序，`run` 使用两个数论库做批次检验并创建新的 SQLite 进度文件。历史批次摘要见 [witness_checks.csv](tables/witness_checks.csv)。

### 其余表格

- [各行的右端记录](tables/k_records.csv)、[对称锚点](tables/sym_anchor_targets.csv)、[固定步长](tables/fixed_ap_targets.csv)、[三项](tables/ap3_targets.csv)及[四项进程](tables/ap4_targets.csv)提供小右端和等差构型的样本。
- [可变步长](tables/nat_chain_targets.csv)、[矩形构型](tables/fixed_rectangle_witness.csv)、[大尺度构型](tables/large_shape_targets.csv)、[截点试验](tables/critical_finite_rows.csv)各自使用旧稿定义的参数。不能把不同表的右端当成同一个见证。
- [全部研究表](tables)含原始字段名。大整数按十进制文本保存，数组列保留原文。读取时使用任意精度整数，避免表格软件将长整数自动转为浮点数。

