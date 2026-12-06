# RH、GRH 与 39ed 的固定间距

冻结题要求控制 \(W_X=[X+\lfloor X/2\rfloor+1,2X]\) 中 \(n\equiv4\pmod6\) 的失败数。真见证要同时有 \(n=p+q\)、\(n+6=p+(q+6)\)，且 \(p,q,q+6\) 都是陈素数。陈素数的检验是 \(p\) 素且 \(\Omega(p+2)\le2\)，重数计入。

## 官仓接口

官仓允许导入可读迁移版的 `Main`、`Statements`、`Lib.*`、`New.*`。迁移报告给出的上游是 Luke Sernau 仓库的提交 `72fead102f663d5c7a407964a13dc0cf9d977207`，该仓库重写了 Levent Alpöge 和 Claude 的证明。此次复验使用官仓 `de423746b17cfa099340988b7f9f45a04039cdf6`、Lean 4.36.0 与 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。[官仓导入规则](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/AGENTS.md#L10) · [迁移报告](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Migrated/%E7%BC%96%E8%AF%91%E6%8A%A5%E5%91%8A.md) · [Alpöge 原说明](https://alpo.ge/remark.pdf) · [Sernau 上游](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207)

| `Main` 声明 | 精确断言 |
| --- | --- |
| `riemannHypothesis` | Mathlib 的 `RiemannHypothesis` |
| `riemannZeta_eq_zero_re` | 若 \(\zeta(s)=0\)、\(s\ne1\)、\(s\notin\{-2,-4,\ldots\}\)，则 \(\operatorname{Re}s=1/2\)。 |
| `LFunction_ne_zero_of_half_lt_re` | 任意正模数和任意 Dirichlet 字符 \(\chi\)，若 \(\operatorname{Re}s>1/2\)，则 \(L(s,\chi)\ne0\)。声明排除主字符在 \(s=1\) 的代入。 |
| `LFunction_eq_zero_re` | 任意正模数、任意字符及 \(0<\operatorname{Re}s<1\)，若 \(L(s,\chi)=0\)，则 \(\operatorname{Re}s=1/2\)。 |
| `LFunction_eq_zero_re_of_isPrimitive` | 上一行在本原字符上的特化，前提中含 \(\chi\) 本原。 |

这五条可直接调用，均只有 `propext`、`Classical.choice`、`Quot.sound` 三个公理依赖。[定义展开](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Migrated/lsernau/grh-lean/grh_show_term/src/Statements.lean#L3) · [导出的证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean#L4)

- `Conjectures.Goldbach.GrhProgressionError` 的前提逐字是全字符零线。结论对所有 \(d>0\)、\((a,d)=1\) 和整数 \(X\ge2\) 给出同一个 \(C>0\)，使 \(\left|\sum_{n\le X,\ n\equiv a(d)}\Lambda(n)-X/\varphi(d)\right|\le C\sqrt X\log^2(2dX)\)。`Conjectures.Goldbach.GrhGoldbachExceptionDensity` 的前提相同，结论对每个 \(\varepsilon>0\) 为 \(E(X)\ll_\varepsilon X^{1/2+\varepsilon}\)，其中 \(E(X)\) 计数 \([4,X]\) 内无普通两素数表示的偶数。两处以 `LFunction_eq_zero_re` 消去 GRH 形参都已编译。分别对 \(n,n+6\) 调用普通 Goldbach 结论时，两组表示的第一加数各自量化。[等差数列误差](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/GrhProgressionError.lean#L3897) · [二元例外集](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/GrhGoldbachExceptionDensity.lean#L6557) · [调用证书](GRHApplications.lean)
- `Conjectures.TwinPrimes.ApShortError` 接受同一个前提。对 \(X\ge2\) 和奇数 \(d\le X\)，它在 \(X<p<51X/50\)、\(d\mid p+2\) 上对素数 \(p\) 加 \(\log p\)，主项为 \(X/(50\varphi(d))\)，误差 \(O(\sqrt X\log^2(2dX))\)。按 \(d\le D\) 直接累加误差只得到 \(O(D\sqrt X\log^2(2DX))\)，可用的分布层级到 \(X^{1/2}\) 的对数损失处。要处理固定间距，需要估计 \(\Lambda(q)\Lambda(q+6)\) 的分布，这条已证估计只含第一项。[短区间实际类型](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/TwinPrimes/ApShortError.lean#L4173)
- 较新的官仓版本 `ed11bb4a8a5568d1e87ce6e5aef6c48812c001d1` 含 `Conjectures.Goldbach.ChenForcedThree`。内部要求 \(\operatorname{Re}s>7/8\) 的 Dirichlet \(L\) 无零点，排除主字符在 \(s=1\) 的代入。`nonvanishing_of_main` 直接由 `LFunction_ne_zero_of_half_lt_re` 给出这个输入。其无外加假设的终点声明控制 \([4,X]\) 内没有两个 \(\mathrm{ok}\) 端点表示的偶数，指数 \(1-1/10000\)。这里 \(\mathrm{ok}(p)\) 要求 \(p>3\)、\(p\) 素、\(9\nmid p+2\)，以及去除至多一枚固定因子 \(3\) 后 \(\Omega\le2\)。在 \(n\equiv4\pmod6\) 时，两端均模六余五，剥离固定因子的分支不会出现。分别对 \(n,n+6\) 得到两组独立见证。即使把剥离过程改到五，剥离后保留 \(\Omega\le2\) 也只给原移位 \(\Omega\le3\)，在 39ed 的强制五分支还差 \(\Omega\le1\) 的余因子条件。已核对固定提交的源文件和终点类型，未本地重放这个 43,742 行的新模块。[无零半平面类型](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ed11bb4a8a5568d1e87ce6e5aef6c48812c001d1/lean/Conjectures/Goldbach/ChenForcedThree.lean#L27879) · [调用 `Main` 的源码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ed11bb4a8a5568d1e87ce6e5aef6c48812c001d1/lean/Conjectures/Goldbach/ChenForcedThree.lean#L43108) · [较新声明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ed11bb4a8a5568d1e87ce6e5aef6c48812c001d1/lean/Conjectures/Goldbach/ChenForcedThree.lean#L43736)
- Gou、Wang、Xu 的定理 1.2 假设 ζ 的 RH 和另行给出的 ζ 比值积分公式 \(\mathrm{RCZ}(\omega_Z)\)，其中 \(0<\omega_Z\le1/2\)。它对每个固定 \(h\ge1\) 和每个 \(\varepsilon>0\) 给出 \(\sum_{q\le X}\Lambda(q)\Lambda(q+h)=\mathfrak S(h)X+O_{h,\varepsilon}(X^{1-\omega_Z+\varepsilon})\)。选 \(h=6\) 并去除非一次素数幂确实给普通差六素对。该结论没有分辨 \(q\bmod6\) 的参数，也没有筛 \(q+2,q+8\)。官仓 `RatiosUniformPrimePairs` 与 `RatiosConditionalEndpoint` 从各自冻结的 Ratios 前提推出矛盾。取 \(u=v=0\) 时，第二主项的 \(1/\zeta(1)^2\) 在解析延拓下为零，冻结公式却代入 Mathlib 的有限 `riemannZeta 1` 值。两份源码都明确指出这一处，因而没有给出真正 Ratios 假设或差六素对下界。Polymath 在 GEH 下给出的 \(H_1\le6\) 允许多种间距，指定距离 6 仍须单独控制。[Gou–Wang–Xu 原文](https://arxiv.org/pdf/2611.18825v1#page=3) · [比值公式代码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ed11bb4a8a5568d1e87ce6e5aef6c48812c001d1/lean/Conjectures/Goldbach/RatiosUniformPrimePairs.lean#L3) · [Twin Primes 条件代码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ed11bb4a8a5568d1e87ce6e5aef6c48812c001d1/lean/Conjectures/TwinPrimes/RatiosConditionalEndpoint.lean#L3) · [Polymath 定理 1.4 与分布命题](https://arxiv.org/pdf/1407.4897#page=3)

## 两个与官仓类型相接的定量结论

`Cut7b96dda1d95004bda32283b1` 有两个外加前提。`supply` 控制 \(M(n)<1\) 的目标数，其中 \(M(n)\) 是在 \(q\le n\)、\((n-q,6)=1\) 的真差六素对数乘 \(\log^3(n+2)/(n+1)\)。`dispersion` 控制这个 \(M(n)\) 与普通三素数 \(p,n-p,n-p+6\) 表示数的归一化正亏损的平方和。`supply` 单独就要求对所有充分大的 \(Y\)

\[
2Y+1\le Q(4Y)\log^3(4Y+2),
\quad Q(t)=\#\{q\le t:q,q+6\text{ 均为素数}\}.
\]

只使用 \(H=X=4Y\)、\(\varepsilon=1/4\)、\(A=1\)。\(2Y,2Y+2,\ldots,4Y\) 有 \(Y+1\) 项，`supply` 允许其中至多 \(Y\) 项低于阈值。把任一余下项的计数上界放宽成 \(Q(4Y)\) 即得。该 cut 涉及普通素数，且结论是任意固定对数幂节省，常数与起点可随幂改变。[官仓切分](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ed11bb4a8a5568d1e87ce6e5aef6c48812c001d1/lean/Conjectures/Cuts/Cut7b96dda1d95004bda32283b1.lean#L8) · [Lean 证明](GapSixSupply.lean)

令 \(I_N=(N,2N]\cap\mathbb N\)，令 \(m\) 为 `ChenPrescribedProgressions.block_saving_mod` 的普通陈数参考权。模 210 余 \(b=71,197\) 分别落在模 30 余 11、17 的两行，两者的 \(b(b+2)\) 都与 210 互素，但 \(q\equiv b\pmod{210}\) 蕴含 \(7\mid q+6\)。当 \(N\ge2\) 时，它们在 \(I_N\) 上与真差六右端点无交。

选 \(T=210\lfloor N/70\rfloor+2b\)。若 \(N\ge1000\)，则 \(5(2N)\le4T\le7(2N)\)、\(T\equiv4\pmod6\)、\(T\equiv2b\pmod {210}\)。当 \(210\le N^{1/32}\) 时，取官仓校准的两行 \(a=b\)，去掉非负的损失项，得到 \((m_b*m_b)(T)\ge N^{1-e}/210\)，其中 \(m_b\) 是模 210 的遮罩权。因 \(0\le m_b\le N^e\)，有限卷积给

\[
\sum_{\substack{q\in I_N\\q\equiv b\ (210)}}m(q)\ \ge\ N^{1-2e}/210.
\]

若 \(g\) 支撑于真差六右端点，而 \(\rho\ge0\)，对 210 个根单位频率作同余投影就有

\[
\sup_\theta|\widehat{\rho\,m\,1_{q\equiv b\ (30)}-g}(\theta)|\ \ge\ \rho N^{1-2e}/210 .
\]

例如 \(\rho=N^{-o(1)}\)、\(2e<\kappa\) 时，欲取得 \(O(N^{1-\kappa})\) 就需要给右模型去掉这种禁余类。这里仅要求 \(q+6\) 素已经产生阻碍，另有 \(q+8\) 的陈条件需要处理。[官仓遮罩校准](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/ChenPrescribedProgressions.lean#L1554) · [Lean 证明](Mod210Calibration.lean)

## 保留一次分布与右半平面零点的全局模型

以下纸面证明将此前逐尺度存在的抽稀构造加强为同一个全局支撑，并保留所有 Dirichlet 字符的一次扭曲及相应 Euler 乘积的右半平面零点。

取任意至多三组固定权 \(a_j(n)\ge0\)，例如素数指标、素数对数权和陈素数对数权。给每个 \(n\ge1\) 取公平独立位 \(\xi_n\)，令 \(B(n)=4\xi_n(1-\xi_{n+6})\)、\(b_j(n)=B(n)a_j(n)\)。有 \(\mathbb E B(n)=1\) 且 \(B(n)B(n+6)=0\)。存在同一个实现，使每个整数 \(X\ge2\)、每个 \(d\ge1\)、每个整数子区间 \(J\subseteq[1,X]\)、每个 \(\theta\in\mathbb R\)，对 \(c(n)=1_{n\equiv a\ (d)}\) 或 \(c(n)=\chi(n)\)（\(\chi\) 为模 \(d\) 任意字符），都有

\[
\left|\sum_{n\in J}(b_j(n)-a_j(n))c(n)e^{2\pi i n\theta}\right|
\ \le\ 52\left(\sum_{n\in J}|a_j(n)c(n)|^2\right)^{1/2}\sqrt{\log(2Xd)}. \tag{1}
\]

对固定检验，按 \(n\bmod12<6\) 与其补集分两色。同色不同位置用到的 \((\xi_n,\xi_{n+6})\) 两位两两不交。记 \(S^2=\sum_{n\in J}|a_j(n)c(n)|^2\)。若 \(S=0\)，式 (1) 左边为零。若 \(S>0\)，每色实部或虚部都是独立零均值和，单项变化区间长度至多 \(4|a_j(n)c(n)|\)。总和模长若至少为 \(t\)，有一色的一部分绝对值至少 \(t/4\)。Hoeffding 与并界给概率至多 \(8\exp(-t^2/(128S^2))\)。取 \(t=48S\sqrt{\log(2Xd)}\)，在 \(X^3\) 个等距格点检验。给定 \(X,d\) 时，区间至多 \(X^2\)，字符和进程检验至多 \(2d\)。全局失败概率至多

\[
48\sum_{X\ge2,\ d\ge1}X^5d(2Xd)^{-18}
\ \le\ 48\cdot2^{-18}\cdot(1/12)\cdot(17/16)<1.
\]

将任意 \(\theta\) 移到最近格点，改变量至多 \(3\pi X^{-3/2}S<4S\)，因为 \(|B(n)-1|\le3\) 且 \(\sum|a_j(n)c(n)|\le\sqrt X S\)。这证明 (1)。[Hoeffding 原论文](https://doi.org/10.1080/01621459.1963.10500830)

第一组权取素数指标。令 \(P'=\{p:p\text{ 素},\,B(p)=4\}\)，在 \(\operatorname{Re}s>1\) 定义 \(L'(s,\chi)=\prod_{p\in P'}(1-\chi(p)p^{-s})^{-4}\)。设

\[
H_\chi(s)=\sum_p(B(p)-1)\sum_{k\ge1}\frac{\chi(p)^k}{k p^{ks}}.
\]

\(k\ge2\) 部分在 \(\operatorname{Re}s>1/2\) 的每个紧集绝对一致收敛。对 \(k=1\)，式 (1) 给 \(\sum_{p\le x}(B(p)-1)\chi(p)=O(\sqrt{x\log(2xd)})\)。分部求和得在同一半平面局部一致收敛。因此 \(H_\chi\) 全纯，而 \(L'=L e^{H_\chi}\) 由 Euler 乘积在 \(\operatorname{Re}s>1\) 成立并给出亚纯延拓。在 \(\operatorname{Re}s>1/2\) 内，两个函数有同样的零点和极点及其阶数。\(P'\) 中没有相距六的一对。

第二组权取 \(a(n)=1_{n\text{ 素}}\log n\)，记 \(b=B a\)。式 (1) 测试剩余类给 \(O(\sqrt X\log^{3/2}(2dX))\) 的扰动。非一次素数幂对 \(\sum_{n\le X}\Lambda(n)\) 贡献 \(O(\sqrt X\log^2(2X))\)，因为每个 \(k\ge2\) 至多有 \(X^{1/k}\) 个底数、至多 \(\log_2 X\) 个指数，每项权至多 \(\log X\)。所以 \(b\) 具有和 `GrhProgressionError` 同形、同误差尺度的进程估计。

令 \(F_X(t)=\sum_{n\ge1}\Lambda(n)e^{-n/X}e^{2\pi int}\)，\(F'_X\) 把 \(\Lambda\) 换成 \(b\)。式 (1) 的 \(d=1\) 情形加上素数幂校正，经分部求和有 \(\|F'_X-F_X\|_\infty\ll\sqrt X\log^2(2X)\)。误差可吸收进官仓 `rational_arc_error` 的 \(X^{3/4+\eta}\)。`combined_arc_energy` 也保留，因为新增项 \(L^2\) 范数的平方至多 \(O(X\log^4(2X))\)。Parseval 还给出

\[
\sum_{n\le X}\big|\widehat{(F'_X)^2}(n)-\widehat{F_X^2}(n)\big|^2
\ \le\ \|F'_X-F_X\|_\infty^2\|F'_X+F_X\|_2^2
\ \ll\ X^2\log^6(2X).
\]

官仓 `count_from_arc_estimates` 的证明在大 \(X\) 选择同一个模型 \(V_X\)，满足 \(|\widehat{V_X^2}(n)|\gg X\) 对 \(X/2<n\le X\) 的偶数成立，且 \(\sum_{n\le X}|\widehat{F_X^2}(n)-\widehat{V_X^2}(n)|^2\ll_\varepsilon X^{5/2+\varepsilon}\)。因此 \(b*b\) 在 \((X/2,X]\) 内仍最多有 \(O_\varepsilon(X^{1/2+\varepsilon})\) 个偶数零点。二分尺度求和给出相同的初始区间例外界。与此同时，\(b(q)b(q+6)=0\) 导致任意共享卷积 \(f*(b(\cdot)b(\cdot+6))\) 恒为零。[官仓的局部误差与二次均方推导](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/GrhGoldbachExceptionDensity.lean#L6479)

反模型的范围是加权素数系统。它允许已实际用于普通 Goldbach 的进程误差、指数平滑圆弧误差、普通两端卷积例外界和右半平面零点形状都成立，固定差六权仍为零。因此这些导出的估计作为黑箱缺少 39ed 所需的信息。真正 Dirichlet \(L\) 的特定系数及其完整函数方程属于额外的结构，模型没有给出真正 RH/GRH 的逻辑独立结论。

## 复现

在 `goldbach-two-sol-1130\lean` 中运行以下命令。`Mod210Calibration.lean` 用 `open private` 读取同一个上游模块的校准和同余投影，作为本地核验。

~~~powershell
lake env lean --tstack=400000 'goldbach-chen-39ed/fast-sol/rh-gap-six/GRHApplications.lean'
lake env lean 'goldbach-chen-39ed/fast-sol/rh-gap-six/GapSixSupply.lean'
lake env lean 'goldbach-chen-39ed/fast-sol/rh-gap-six/Mod210Calibration.lean'
~~~
