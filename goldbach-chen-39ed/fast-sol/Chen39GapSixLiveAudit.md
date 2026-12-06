# 39ed 官仓固定差六核验

## 当前索引与源码

2026-12-01 22:56:49 UTC（北京时间 12 月 2 日 06:56:49）直读官网。
受信索引共 6459 项，响应体 SHA-256 为
`5d71b5be8ce950e439999577d89209ec2e04c17bf765ae111241e085a791fcbb`，
Last-Modified 为 22:55:44 UTC。索引是模块名到源码 SHA-256 的字典。
GitHub API 与只读 Git refs 独立给出的 `main` 提交均为
`01bfbd42f7b68b42a969c7418fbecd3adcf72391`。
官网任务仍为 `proved=false`、`resolved=false`、待核验数 0，推荐导入列表为空。

相对上次本地核验点 `de423746b17cfa099340988b7f9f45a04039cdf6`，GitHub 比较给出
173 个提交。检查了变化的 117 个 Goldbach、TwinPrimes、Cuts Lean 路径及 19 个已有候选。
其中 133 个模块的原始源码字节哈希与在线条目逐一相同。另有两个试探性旧路径返回 404，
一个存在的历史源码 `GoldbachTwinsDensityOne` 未列入此次受信索引。
具名声明、使用 `Nat.Prime (q+6)` 的旧切分和当前新增结果都没有提供已解除关键前提的差六供给。
这是对上述路径和目标签名的核查。

[官网受信索引](https://www.goldbach.tech/verified-imports.json) ·
[39ed 公开状态](https://www.goldbach.tech/api/task?lemma=L-goldbach-cut-39ed11f55ca954f1bb1e72b3) ·
[官仓固定提交](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/01bfbd42f7b68b42a969c7418fbecd3adcf72391) ·
[两次提交间源码变化](https://github.com/CGandGameEngineLearner/goldbach-proofs/compare/de423746b17cfa099340988b7f9f45a04039cdf6...01bfbd42f7b68b42a969c7418fbecd3adcf72391)

## RH、GRH 和短窗结论

- `Main.lean` 导出 `riemannHypothesis`、`riemannZeta_eq_zero_re`、`LFunction_ne_zero_of_half_lt_re`、`LFunction_eq_zero_re`、`LFunction_eq_zero_re_of_isPrimitive`。零线声明覆盖任意正模数和任意 Dirichlet 字符的临界带。本原版另有本原前提。右半平面无零版排除主字符在 \(s=1\) 的代入。可用 `LFunction_eq_zero_re` 实际填入下面两条的 GRH 参数。两个消费者的本地源码按 LF 规范化后与当前受信哈希完全吻合。本轮用 Lean 4.36.0 再编调用证书，八条公理检查均只有标准三公理。[前次及本地调用证书](rh-gap-six/GRHApplications.lean) · [官仓导入规则](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01bfbd42f7b68b42a969c7418fbecd3adcf72391/AGENTS.md#L7)
- `Conjectures.Goldbach.GrhProgressionError` 对所有正 \(d\)、约化 \(a\) 和整数 \(X\ge2\) 统一给出 \(\left|\sum_{m\le X,\ m\equiv a(d)}\Lambda(m)-X/\varphi(d)\right|\le C\sqrt X\log^2(2dX)\)。`Conjectures.TwinPrimes.ApShortError` 接同一 GRH 前提，在 \(X<p<51X/50\)、奇 \(d\le X\)、\(d\mid p+2\) 给 \(p\) 的真素数对数质量 \(X/(50\varphi(d))+O(\sqrt X\log^2(2dX))\)。两条以一个真素变量计数。短窗条件 \(d\mid p+2\) 是整除测试。[进程误差](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01bfbd42f7b68b42a969c7418fbecd3adcf72391/lean/Conjectures/Goldbach/GrhProgressionError.lean#L3897) · [短窗进程误差](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01bfbd42f7b68b42a969c7418fbecd3adcf72391/lean/Conjectures/TwinPrimes/ApShortError.lean#L4174)
- `Conjectures.Goldbach.GrhGoldbachExceptionDensity` 接同一 GRH，对每个 \(\varepsilon>0\) 给 \([4,X]\) 的普通二素表示失败数 \(O_\varepsilon(X^{1/2+\varepsilon})\)。`FrontierGrhGoldbachTransfer` 给所有充分大偶数的普通二素表示，另要每个 \(\varepsilon>0\) 的逐偶数深小弧实部下界 \(-\varepsilon n\)。分别在 \(n,n+6\) 得到的表示各自选择加数。[例外数](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01bfbd42f7b68b42a969c7418fbecd3adcf72391/lean/Conjectures/Goldbach/GrhGoldbachExceptionDensity.lean#L6557) · [逐点迁移](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01bfbd42f7b68b42a969c7418fbecd3adcf72391/lean/Conjectures/Goldbach/FrontierGrhGoldbachTransfer.lean#L7)
- `ShortWindowImprovedDensity` 无附加假设，存在固定 \(0<\delta<13/225\)，对每个 \(\varepsilon>0\) 及所有充分大 \(x\)，在 \([x,x+\lfloor x^{13/225-\delta}\rfloor]\) 中，普通二素表示失败偶数至多 \(\varepsilon x^{13/225-\delta}\)。`ShortIntervalFourFifthsGrh` 接右半平面无零前提，只对 \(4\cdot10^{18}\le x\le10^{44}\) 保证 \([x,x+(4/5)\log^2x]\) 有一个普通 Goldbach 偶数。一个给普通表示的薄窗密度，另一个给固定有限范围的单个目标。[薄窗密度](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01bfbd42f7b68b42a969c7418fbecd3adcf72391/lean/Conjectures/Goldbach/ShortWindowImprovedDensity.lean#L6036) · [有限短窗](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01bfbd42f7b68b42a969c7418fbecd3adcf72391/lean/Conjectures/Goldbach/ShortIntervalFourFifthsGrh.lean#L9290)
- `ChenForcedThree` 用 `Main` 消去 \(\Re s>7/8\) 的无零输入，结论把没有两个 `ok` 端点表示的偶数限制为 \(O(X^{1-1/10000})\)。`ok(p)` 要求 \(p>3\) 素、\(9\nmid p+2\)，并且 \(p+2\) 去除至多一枚 3 后 \(\Omega\le2\)。在 \(n\equiv4\bmod6\) 两端模六余五，去 3 分支不出现。该端点定理没有第二个共享加数方程。[去三接口](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01bfbd42f7b68b42a969c7418fbecd3adcf72391/lean/Conjectures/Goldbach/ChenForcedThree.lean#L43736)
- `UnconditionalShort` 的结论是 \(X<p<51X/50\)、\(D=\lfloor X^{1/3}\rfloor\) 上的短除数相关趋向 \(2C_{\rm twin}/50\)。被加权的是 \(\log p\sum_{d\mid p+2,d\le D}-\mu(d)\log d\)。完整的 \(\Lambda(p+2)\) 要把 \(d>D\) 的带符号尾项加回。`RoughWindowPrimeExtraction` 在 \(X\ge4096\) 将 \(p+2\) 的粗集质量下界 \(M\) 减去平方和异素半素数质量上界 \(E,F\)，给真对质量下界 \(M-E-F\)，正余量另需建立。[短除数极限](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01bfbd42f7b68b42a969c7418fbecd3adcf72391/lean/Conjectures/TwinPrimes/UnconditionalShort.lean#L10957) · [有限提取](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01bfbd42f7b68b42a969c7418fbecd3adcf72391/lean/Conjectures/TwinPrimes/RoughWindowPrimeExtraction.lean#L119)

## 固定差六切分与比值假设

`Cut7b96dda1d95004bda32283b1` 的结论是普通三素表示 \(n=p+q,\ q+6\) 素的
失败数 \(O_A(H/(1+\log X)^A)\)，对每个 \(\varepsilon>0\)、自然数 \(A\)、
充分大 \(X\) 和 \(X^{7/120+\varepsilon}\le H\le X,\ \sqrt X\le H\)。
它的 `supply` 直接假设真差六对 \(q\le n,\ (n-q,6)=1\) 的数目乘
\(\log^3(n+2)/(n+1)\) 低于 1 的目标具有相同节省。`dispersion` 假设
该归一供给减去以 \(\log^5(n+2)/(n+1)\) 归一的真三素表示数，其正部平方和
同样有节省。已经有独立 Lean 证书只用前一项、取 \(H=X=4Y\)，推出
\[
 2Y+1\le Q_6(4Y)\log^3(4Y+2),\qquad
 Q_6(T)=\#\{q\le T:q,q+6\text{ 素}\}.
\]
因此该切分的第一个输入已经包含无穷真差六。另一批按薄窗分段的切分
拆的是 \(H\) 与 \(\sqrt X,X^{2/3}\) 的比较或 \(A=0\) 与 \(A>0\)。
例如 `Cutaf4fa9f45b6ffa19a626cc3a` 将 \(H\le X^{2/3}\) 和 \(H>X^{2/3}\) 的真三素亏损界作为两个输入。
`Task14a4dab4f245d68841b97ff4` 与 `Task5d18bebb5886b1f386dbdeff` 只证 \(A=0\) 的 \(2H\) 全窗计数界。
`Task6147934b99c0327c75d8457b` 同时要求 \(\varepsilon\le0\) 与 \(\varepsilon>0\)。
`Task83c8f8eb7fb8b166603e9bff` 的 \(\varepsilon>1\)、\(H\le X\) 与 \(H\ge X^{7/120+\varepsilon}\)
在 \(X\ge2\) 无共同窗口。

[普通差六切分的输入](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01bfbd42f7b68b42a969c7418fbecd3adcf72391/lean/Conjectures/Cuts/Cut7b96dda1d95004bda32283b1.lean#L8) ·
[供给蕴涵的 Lean 证书](rh-gap-six/GapSixSupply.lean#L24) ·
[长短窗切分](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01bfbd42f7b68b42a969c7418fbecd3adcf72391/lean/Conjectures/Cuts/Cutaf4fa9f45b6ffa19a626cc3a.lean#L8) ·
[零指数分支](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01bfbd42f7b68b42a969c7418fbecd3adcf72391/lean/Conjectures/Cuts/Task14a4dab4f245d68841b97ff4.lean#L3) ·
[空参数分支](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01bfbd42f7b68b42a969c7418fbecd3adcf72391/lean/Conjectures/Cuts/Task6147934b99c0327c75d8457b.lean#L5)

| 受信声明 | 本轮核到的类型和证明依赖 |
| --- | --- |
| `RatiosUniformPrimePairs` | 设 \(0<\omega\le1/2\)，接受冻结 \(\zeta\) 比值误差与全字符 GRH。结论对每个 \(\varepsilon,\delta>0\) 最终统一于 \(1\le h\le X^{1-\delta}\)，给 \(\sum_{m\le X}\Lambda(m)\Lambda(m+h)=\mathfrak S(h)X+O(X^{1-\omega+\varepsilon})\)。实际证明取 \(u=v=0,\ a=b=\omega/8\)，被积比值为 1，第一主项为 \(Q\)，而字面代入 `riemannZeta 1` 的第二主项模长由代码下界为 \(\gg Q^{1-3\omega/8}\)。该值在 Mathlib 是有限非零数。GRH 供给剩余 \(\zeta\) 因子的非零性，误差取 \(\varepsilon=\omega/2\) 后矛盾。 |
| `TwinPrimes.RatiosConditionalEndpoint` | 结论 \(\forall B\ \exists p>B,\ p,p+2\) 素，接受同一冻结比值前提和 GRH，以相同零偏移矛盾证结论。 |
| `RatiosConditionalPointwise` | 假设对所有 \(q>1\) 的本原字符系综比值误差以及 GRH，结论是所有充分大偶数 \(N\) 上普通 \(\sum_{m\le N}\Lambda(m)\Lambda(N-m)\) 的点态渐近。正文调用 `ratiosPremise_false`，用同一素因子支撑的模数族比较归一化余项。在 \(a+b\to1\) 穿孔极限，归一对偶系数导数差随 \(\log q\) 增长，和输入对该极限的固定界冲突。该反证无需 GRH 参数。 |
| `RatiosPrimeConductorPointwise` | 把同一 Dirichlet 比值前提限制到素导子 \(q\)。取 \(a=b=1/2,\ s=t=1/2+\eta\)，高度为零。观测和的实部非负，冻结主项实部 \(\le-2c(q-2)\)，其中固定 \(c>0\) 用到字面 \(\zeta(1)<0\)。故与假定 \(O(q^{1-\omega/2})\) 的界冲突。Lean 终点调用 `frozenPrimeRatiosPremise_false`。 |

[统一差计数](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01bfbd42f7b68b42a969c7418fbecd3adcf72391/lean/Conjectures/Goldbach/RatiosUniformPrimePairs.lean#L441) ·
[孪生终点](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01bfbd42f7b68b42a969c7418fbecd3adcf72391/lean/Conjectures/TwinPrimes/RatiosConditionalEndpoint.lean#L446) ·
[全导子反证](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01bfbd42f7b68b42a969c7418fbecd3adcf72391/lean/Conjectures/Goldbach/RatiosConditionalPointwise.lean#L801) ·
[素导子反证](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01bfbd42f7b68b42a969c7418fbecd3adcf72391/lean/Conjectures/Goldbach/RatiosPrimeConductorPointwise.lean#L597)

Gou–Wang–Xu 的纸面定理 1.2 接受 RH 和原文解析正则化的 \(\mathrm{RCZ}(\omega_Z)\)。
它确实推出每个固定正偶差的普通素对渐近。选 \(h=6\)，两前缀相减可覆盖原 \(J_X\)。
对 \(L,U\asymp X\)，只凭前缀误差可保证的薄窗长度须压过 \(X^{1-\omega_Z+\varepsilon}\)。
该定理没有给指定轮模类的差六相关、\(q+2\) 的陈条件或 \(q+8\) 的陈条件。
[原文假设 1.2 和定理 1.2](https://arxiv.org/pdf/2611.18825#page=3)

## 有界间距与仿射组

- Polymath 的 \(\mathrm{DHL}[50,2]\) 无条件给 \(H_1\le246\)，GEH 下的 \(\mathrm{DHL}[3,2]\) 给 \(H_1\le6\)。例如对 \(\{0,2,6\}\) 取至少两枚素数，可能差 2、4 或 6。普通任意有界间距或 \(\liminf\) 上界把差量留在结论的存在量词内，39ed 则固定这个值。[Polymath 定理 1.4、3.2](https://arxiv.org/pdf/1407.4897#page=3)
- 外部 OpenAI 模块 `PrimeGap186.dhl_40_2` 对任意可容整数四十元集合 \(H\) 给 `Set.Infinite {n : ℤ | 2 ≤ (H.filter (fun h => (n+h).toNat.Prime)).card}`。`primeGapLiminf_le_186` 给 \(\liminf (p_{i+1}-p_i)\le186\)。其 Lean 正文接受 `kloosterman3_bound`、`kloosterman2_correlation_bound`、`physical_integral_bounds` 三条输入。前两条由作者引用已知有限域估计，第三条另有 Python 数值证书。该模块未出现在这次 39ed 受信索引，且其已证的条件类型保留任选的两个平移。[外部项目的实际 Lean 与输入说明](https://github.com/openai/PrimeGaps186/blob/main/README.md) · [冻结类型](https://github.com/openai/PrimeGaps186/blob/main/Challenge.lean)
- 把强制五支写成 \(q=5u-8,\ q+6=5u-2\) 时，两式同线性部分。Green–Tao 线性形式素数渐近的有限复杂度限制排除此对。素数等差组可以让公差另行量化。固定公差 6 正是这里要另外控制的相关。[Green–Tao 的系统范围](https://arxiv.org/abs/math/0606088)

## 一个较弱的同点检验

令 \(J_X=(L,U]\) 为原证明使用的 \(L=\lfloor5X/6\rfloor,\ U=\lfloor7X/8\rfloor\)。
设 \(S\subseteq J_X\)，且 \(q\in S\) 的轮模余类在 \(\{11,311,347,647\}\pmod{1050}\) 中。
定义
\[
 R_6(S)=\sum_{q\in S}\Lambda(q)\Lambda(q+6),\qquad
 V=U+6,\qquad
 E_7(V)=2\lfloor V^{1/7}\rfloor\lfloor\log_2V\rfloor\log^2V.
\]
`exists_wheel_gap_six_of_mangoldt_mass` 严格证明 \(R_6(S)>E_7(V)\) 即在同一个 \(q\in S\)
上得到两枚真素数。`wheel_shifted_mass_le_prime_pairs_add_error` 同时给
\(R_6(S)\le \#\{q\in S:q,q+6\text{ 素}\}\log^2V+E_7(V)\)。
因为两端模 3 都为 2，偶次幂被排除。模 7 都落在 \(\{2,3,4\}\)，立方被排除。
模 25 都落在 \(\{3,11,17,22\}\)，五次幂被排除。真素数之外有非零 \(\Lambda\) 的项
只能来自至少七次的素幂。对任意较薄子窗 \((A,B]\subseteq J_X\)，第 \(k\) 次幂允许
的底数区间长度至多 \((B-A)A^{-6/7}\)（\(k\ge7\)），所以其纸面污染可再降至
\(O((1+(B-A)A^{-6/7})\log^3 V)\)。

固定 \(K\ge7\) 时还可提升轮模。对每个 \(7\le r\le K\) 的素数 \(r\)，
先选模 \(r\) 避开六个归一线性式的根。对 \(r=7\) 保留原有合式余类，
对 \(r>7\) 因至多六根而有选择。给定模 \(r\) 的类，\(x^r\bmod r^2\)
由 \(x\bmod r\) 决定，且 \(x^r\equiv x\bmod r\)。因此 \(r\) 个提升中各有
至多一个让 \(q\)、\(q+6\) 成为 \(r\) 次幂剩余，删去至多两个后仍可选。
CRT 同时保留模 1050 的原类和新增提升。指数 \(e\in[2,K]\) 有素因子 \(r\le K\)，
所以排除相应 \(r\) 次幂即排除该指数。错误阈值自然降至
\(O_K(V^{1/(K+1)}\log^3 V)\)，其中 \(K\) 固定。这是纸面的轮模推广，所需的
相应轮模相关正下界仍是输入。

Lean 文件以 4.36.0、`autoImplicit=false`、`relaxedAutoImplicit=false`、`warningAsError=true`
编译。四个导出量的公理仅 `propext`、`Classical.choice`、`Quot.sound`。
该检验只要求普通差六真素对。要接到 39ed，仍须保留同一 \(q\) 的 \(q+2,q+8\)
两项 Chen 条件，以及目标对应的左陈加数。

[轮模提取定理](Chen39GapSixCorrelationAudit.lean#L283) ·
[相对原冻结结论的必要供给](../GapSixNecessary.lean#L104)
