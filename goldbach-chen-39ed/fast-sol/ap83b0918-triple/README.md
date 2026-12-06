# 39ed 公共素数的二维积分

## 真素数和物理窗口

置 \(L=\lfloor(\lfloor5X/6\rfloor+8)/5\rfloor\)、\(U=\lfloor(\lfloor7X/8\rfloor+2)/5\rfloor\)，共同窗取 \(L<u\le U\)，窗长 \(H=U-L=X/120+O(1)\)。令 \(w(t)=\mathbf 1_{t\text{ 素}}\log t\)，\(F_T,F_A,F_B,G\) 分别在同一下标 \(u\) 上取实系数 \(w(5u-2),w(5u-8),w(5u+4),w(u)\)。

对 \(j=A,B\)，两支的准确未掩罩计数为

\[
 \sum_{u\in(L,U]}w(5u-2)w(f_j(u))w(u)
   =\int_{\mathbb T^2}F_T(x)F_j(y)G(-x-y)\,dx\,dy.
\]

这里的 \(\mathbb T\) 有单位 Haar 质量，Fourier 系数约定为 \(\widehat F(k)=\int_{\mathbb T}F(t)e(-kt)\,dt\)。三个系数下标若是 \(v_T,v_j,u\)，指数就是 \((v_T-u)x+(v_j-u)y\)。因此两个正交积分强制同一个物理 \(u\)。回到模五进程的自然下标时，\(F_T,F_A,F_B\) 的相位分别要还原 \(e(t),e(2t),1\)。从 \((x,y)\) 换到任意两频的坐标，矩阵行列式的绝对值为 1。

## 主区和可支付的混合区

取 \(Q\asymp\log^{12}X\) 和 \(W\asymp Q/X\)，记 \(\mathfrak M\) 为个别约分分母至多 \(Q\)、半宽 \(W\) 的主弧群。两支的三频共同主区有同一个真实对数权主项

\[
 \sigma H+o(X),\qquad
 \sigma=\frac{225}{32}\prod_{\ell\ge7,\;\ell\;\text{素}}
       \frac{1-3/\ell}{(1-1/\ell)^3}>0.
\]

Lean 已核验各局部根数和因子，\(2,3,5\) 分别给出 \(4,9/8,25/16\)。任一 \(\ell\ge7\) 有三个互异根。主区的连续积分与分母级数是纸面推导。必须先按完整分母三元组汇总约分分子，再对这些组取绝对值。这个分组也支付恰有两频在原主弧的完整混合区。该区的第三频在分母至多 \(Q^2\)、半宽 \(2W\) 的有理弧上，其符号贡献合计 \(o(X)\)。两项均可用官仓 GRH 级数误差，或用经典 Siegel–Walfisz 对对数权真素数的范围。 [共同主区和两频补区](MajorBoxNormalization.md) · [Siegel–Walfisz 原文 §1.2](https://arxiv.org/pdf/2108.10878#page=3)

恰一频近原主弧时，该相位距约分中心 \(|\beta|\le X^{-1}\log^{-4}X\) 或 \(X^{-1}\log^4X\le |\beta|\le W\) 的两块也各为 \(o(X)\)。主系数为零的分母一并可扣。用主弧谱系数的四次范数和窄弧上的二次范数配对，内外两块各得 \(O(X\sqrt{\log Q/\log X})+o(X)\)。这里同一行上的物理窗端点保留在 Fourier 变换中，估计覆盖正负整数系数。 [单频主弧内外沿](Chen39AP83MixedAudit.md)

## 剩余有符号项

整条 \(i\) 方向主弧带（其余两频自由）沿横向正交后，变成
\[
  S_i=\sum_{u\in(L,U]} w(f_j(u))w(f_k(u))
        \widehat{\mathbf1_{\mathfrak M}F_i}(u),\qquad \{i,j,k\}=\{0,T,A\}\ \text{或}\ \{0,T,B\},
\]
其中 \(F_0=G\)，\(f_0(u)=u\)。扣去三频共同主区和恰两频主的区后，恰一频主的项就是 \(S_i-\sigma H+o(X)\)。投影核可写成有限 Ramanujan 和。其逐 CRT 行带符号误差见纸证式 (5)。特别是 \(i=0\) 如能给严格余量，必然要支付原物理窗内同 \(u\) 的真差六素数对。另外两个方向需要 \(u\) 与一个固定仿射式的真素数对。仅零有理中心一块的符号值已经是该对手真素对的实际质量减其预期主项，再乘以该主频的模数密度。 [一主频的真素对投影](OneMajorProjection.md)

三频全小时，把每列的系数写作 \(a_i(u)-\widehat{\mathbf1_{\mathfrak M}F_i}(u)\)，其中 \(a_i=\mathbf1_{(L,U]}w(f_i)\)。全小弧的积分是这三个残差在同一下标的三乘积和。对一个固定支路，恰一主弧的未付部分与全小弧的实部之和若能达到 \(-\sigma H+\delta X\)（\(\delta>0\)），便得到 \(\gg X/\log^3 X\) 个同点真三素数。移动滞后的均方估计允许 \((0,0)\) 进入例外。一个保留非负稀疏权、逐渐增多的局部排除、两两独立波动与相同范数尺度的模型，其全小弧主项恰为 \(-\sigma H\)。模型检验的是范数和局部排除这一组输入。 [全小弧模型和剩余式](Chen39AP83MixedAudit.md)

2026-12-02 官仓提交 `9dd595451259c00083e7a049b22d670cf049a2b9` 的 `ChenTailGrh` 在显式 Dirichlet 无零假设和 \(\log x\ge4600\) 下给截至 \(x\) 的平方自由真陈素数下界 \(x/(250\log^2x)\)。这条前缀未指定能把伴随写成 \(5u\) 的模五类。`ShiftedChenSwitching` 对斜率 \(\pm1\) 的单素母列扣去相应筛层，结论保留的是平方自由 \(P_2\)。把粗切取到 \(z>5\) 时，其起始粗集已经排除强制五倍数。两份精确声明均留下同点第二个真素数测试。 [ChenTailGrh](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9dd595451259c00083e7a049b22d670cf049a2b9/lean/Conjectures/TwinPrimes/ChenTailGrh.lean) · [ShiftedChenSwitching](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9dd595451259c00083e7a049b22d670cf049a2b9/lean/Conjectures/TwinPrimes/ShiftedChenSwitching.lean#L73)

## 加入原窗左陈和右伴随

在 A 支给公共 \(u\) 的系数乘上 \(\mathbf1_{\operatorname{Chen}(n-(5u-8))}\mathbf1_{P_2(5u-6)}\)，在 B 支乘上 \(\mathbf1_{\operatorname{Chen}(n-(5u-2))}\mathbf1_{P_2(5u+6)}\)，同时保留 \(q\le n\)。这里 \(P_2\) 按重数计至多两枚素因子。强制伴随为 \(5u\)，由真素数 \(u\) 直接封闭。Lean 的 `marked_physical_union_of_positive` 从任一正积分给出在 \((5X/6,7X/8]\) 的 \(q\)，在 \((3X/5,2\lfloor3X/5\rfloor]\) 的 \(p=n-q\)，以及 \(p,q,q+6\) 的全部陈条件。

`marked_affine_minor_lag_energy` 对任意这样的掩码统一成立。固定横向滞后为零，对任意有限 \(h\) 集，沿一个原仿射列小弧的误差平方和至多 \(C X^3/\log^5X\)。它应付的是移动 \(h\) 的平均。直接把无掩码的 \(\sigma H\) 或小弧估计套到依赖 \(n\) 的公共列，会留下未证明的掩码分布。


## 本地复编和入口

核心源码位于本目录的 `source`，两份弧几何和模三转移源码位于本目录根部，所有编译产物集中于 `olean`。沿用 `goldbach-two-sol-1130\lean` 的 Lean 4.36.0 环境。把下面各项按顺序置于 Lake 已配置的 `LEAN_PATH` 之前。第 2 项中的 83b0918 和 Frontier olean 已核对与上次指定 SHA 独立复编的文件逐字节相同。

1. `goldbach-chen-39ed\fast-sol\ap83b0918-triple\olean`
2. `tools\audit39public\physicalzero-merged`
3. `goldbach-chen-39ed\fast-sol\ap83b0918\olean`
4. `goldbach-chen-39ed\fast-sol\.build`
5. `tools\audit39public\finitefamily`
6. `tools\audit39public\ordinary39`
7. `tools\audit39public`

先从本目录根部复编 `Chen39AP83ArcGeometry`、`Chen39AP83MixedAudit`。再从 `source` 复编 `Chen39SharedCoreFourier`、`Chen39SharedCoreLocal`、`Chen39SharedCoreLag`、`Chen39SharedTripleLeft`、`Chen39OneMajorProjection` 和 `Chen39SharedCoreMinor`。使用 `lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -DmaxHeartbeats=650000 -R <源码根> -o <olean 路径> <源码路径>`。最后在独立进程中复编 `Chen39SharedTripleNecessity`。该必要条件模块沿用旧 Frontier 依赖，和 83b0918 模块在同一个 Lean import 文件内会遇到重复声明。

| 模块 | 可调用声明 |
| --- | --- |
| `Chen39SharedCoreFourier` | `Chen39ModFiveAP83.two_core_triples` |
| `Chen39SharedCoreLocal` | `Chen39ModFiveAP83.small_triple_local_factors`, `large_triple_local_factor` |
| `Chen39SharedCoreLag` | `Chen39ModFiveAP83.physical_affine_minor_lag_energy` |
| `Chen39OneMajorProjection` | `Chen39OneMajorProjection.strip_projects_same_index`, `actual_pair_negative_small_cutoff` |
| `Chen39AP83ArcGeometry` | `Chen39AP83ArcGeometry.add_close_to_rationals`, `rational_gap`, `outside_other_arc` |
| `Chen39AP83MixedAudit` | `Chen39AP83MixedAudit.physical_ordinary_minor_sup`, `ordinary_coefficient_energy` |
| `Chen39SharedCoreMinor` | `Chen39ModFiveAP83.enlarged_bare_minor_sup_from_main` |
| `Chen39SharedTripleLeft` | `Chen39ModFiveAP83.marked_affine_minor_lag_energy`, `marked_physical_union_of_positive` |
| `Chen39SharedTripleNecessity` | `Chen39SharedCoreNecessity.frozen_forces_true_triple_union_growth` |
