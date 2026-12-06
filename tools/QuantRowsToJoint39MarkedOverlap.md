# 39ed 固定五支路的同一候选交集

## 已核证的固定差输入

本机直接核对的 `origin/main` 为 `699543ea`。`Taskd41277720cf67bc674bbb1a1` 的三真素写在被计数的例外谓词里，但参数 \(A\) 被限定为零。该定理仅从有限区间基数得到 \(O(H)\)。`Cut7b96dda1d95004bda32283b1` 明写两项前提，分别是真 \(q,q+6\) 的供应下界和与左素数相接的平方正亏损估计。分窗母题 `Cutd59d597b9ec86b317d49e4d8` 把原冻结上半窗本身列为前提。`BalancedThreeFactorGap` 输出随实例变化的差 \(0<p-q\le\sqrt n\)，并约束 \(p-q+1\in P_3\)。`GoldbachTwinsDensityOne` 允许两个目标使用不同的见证。`PrimeLocalCompatibleColors` 要求两个输入集合在相容固定行上的相对真素密度之和大于 \(1+\delta\)。它的真素颜色版本不会产生 \(q,q+6\) 相差固定 6 的输入。\(q,q+6\) 作为线性形式有同一个线性部，也不能从有限复杂度的线性素元组定理直接获得。对更新的 `d32e2e` 快照，独立审计也未找到真右端点下界。[更新快照审计](../goldbach-chen-39ed/normal-sol/39ed-d32e2e-主线审计.md)

## 同一候选集的净预算

令 \(S\) 为任一宽轮兼容行的 `wideSquarefreeFixedPowerRight`。令 \(D_6,D_8\) 分别为未通过 \(\mathrm{Prime}(q+6)\) 和 \(\Omega(q+8)\le2\) 的候选。其余成功集合为 \(G=S\setminus(D_6\cup D_8)\)。准确计数是
\[
 |G|+|D_6|+|D_8|=|S|+|D_6\cap D_8|.
\]
任意实共用权都满足完全相同的求和恒等式。若用上下界代入，进入正边的是 \(S\) 和重叠的**下界**。两个坏集合分别只可用**上界**作为损失。对指定 \(S\)，严格赤字不等式和实际有一项成功等价。这个集合始终保留同一个 \(T,q,T-q\)。[Lean 交集接口](QuantRowsToJoint39Intersection.lean)

## 一个可证的真实双坏重叠下界

以下推导在 Lean 4.36 以 `-DautoImplicit=false -DwarningAsError=true` 通过。所有常数和截点在取尺度极限前固定。原物理块出口 `physical_double_failure_count` 与最终原窗、全积平方自由出口 `same_window_double_failure_count` 均仅依赖 `propext`、`Classical.choice` 和 `Quot.sound`。[原块组装](QuantRowsToJoint39MarkedGlobal.lean) · [原窗定理](QuantRowsToJoint39MarkedFinal.lean)

设 \(N=\lfloor3X/5\rfloor\)、\(B=3N\)、\(L=\log B\)。用已经核验的原 Chen rank 参数，令
\[
 \alpha=Q^{-3},\qquad \kappa=\alpha/2^{28},\qquad
 \gamma=\frac{\alpha}{2^{40}(Q+b'+1)},\qquad
 Y=\lfloor B^\gamma\rfloor.
\]
令 \(V=V_6(T,w)\) 是原六根密度，\(w\) 是原两陈锚点的 cutoff。设 \(P=(c_0\alpha^2)^2\)；原模型常数 \(m_0\ge\sqrt P\,L\)。只看任一兼容的 \(q\equiv b_0\bmod1050\) 且 \(b_0\bmod30=17\) 的行。此时 \(5\mid q+8\)。

取 \(R=\{r\text{ 素}:B^{2\gamma}<r\le B^{3\gamma}\}\) 和 \(U=\{s\text{ 素}:B^{4\gamma}<s\le B^{5\gamma}\}\)。把 \(r\mid q+6,\ s\mid q+8\) 记在同一个 \(q\) 上。两标记素数互异且均大于 \(Y\) 和 7。给定 \(T\)，剔除 \(r\mid(T+6)(T+8)\) 或 \(s\mid(T+8)(T+10)\) 的标签。每一边被剔素数的个数为 \(O_\gamma(1)\)，因为素数互异、下界为 \(B^{2\gamma}\) 而乘积除一个 \(O(B^2)\) 的数。因此被剔的素数倒数和 \(o(1)\) 对 \(T\) 一致。由已验 Mertens 第二定理，允许标签的两条倒数和分别至少 \(\log(3/2)/2\) 和 \(\log(5/4)/2\)。记两常数的积为 \(h_\star>0\)。

在每对允许标签上，联立原右行和 \(q\equiv-6\bmod r,\ q\equiv-8\bmod s\)。这是模 \(D=1050rs\) 的一条行。模 \(r\) 的两右锚点是 \(-6,-4\)，两左锚点是 \(T+6,T+8\)。模 \(s\) 对应 \(-8,-6,T+8,T+10\)。这些值按选择都不为零；两标记均在 \(Y\) 外，因而允许在对应的右附加式上为零。原模 1050 处理小素数。故读原六根屏蔽于 \(p\nmid D\)，在 \(p\mid D\) 用上述物理根校验即可。线性变量的可用区间长度至少 \(N/2-O(1)\)。由于 \(D=O(B^{8\gamma})=o(N)\)，其中至少有 \(N/(8D)\) 个完整的进程指数。变模数下筛给每对标签至少
\[
 m_0^2\left(\frac{N V}{16 D}-R_w\right)
\]
的共用模型质量。删掉 \(p\mid D\) 的局部乘积因子只增加 \(V\)，所以仍可保守采用原 \(V\)。圆整项 \(R_w=\mathrm{sixRounding}(w)\ll B^{1/4}\)，由 \(w\le B^{1/131072}\) 及原分块宽度 \(O(\log B)\) 得。全部标签对至多 \(B^{8\gamma}\)，故合计圆整 \(o(NV)\)，使用原统一 \(V\gg L^{-6}\) 下界。[Lean 变模数主项](QuantRowsToJoint39MarkedModel.lean)

令 \(G_0(q)=\sum_{r\in R,s\in U}{\bf1}_{r\mid q+6,s\mid q+8}\)。在物理块内，每个正数 \(q+6,q+8\le B\)，且不同标记素数都 \(\ge B^\gamma\)，故每边至多 \(1/\gamma\) 个，\(G_0(q)\le K=\gamma^{-2}\)。令 \(g=G_0/K\) 在物理块外取零。两权同时用 \(f'=fg,\ U'=Ug\)。总模型质量对右权线性，所有项非负，所以丢弃不允许标签对后，足够大 \(N\) 时仍有下界
\[
 M(T)\ \ge\ \frac{h_\star}{33600}\,\gamma^2 P\,N L^2 V
\]
在每一条指定兼容行同时成立。这里 \(1/33600\) 留出一半以支付上述合计圆整。

两旧 debit 和右上权替换 debit 在每个 \(q\) 都仅乘同一个 \(0\le g(q)\le1\)，故其和至多原无标记 debit。记 \(A_Q\) 为已证的两个 rank 系数之和。按其定义 \(A_Q=O(Q^D e^{-\lambda Q})\) 对某固定 \(D,\lambda>0\)。而 \(\gamma^2 P\asymp Q^{-20}\)。先固定 \(Q\) 足够大使 rank 部分至多所需归一主项的四分之一（将原 \(BL^2V\) 转成 \(3NL^2V\)）。再用已验的 \(B/z=o(BV)\) 支付平方尾的四分之一。这给至少半个上述主项的净正余量。左侧残差的傅里叶界原样保留，因为 \(0\le f'\le1\)。每对标签的右乘是一个模 \(rs\) 的余类掩码，设原 \(uU\) 的界为 \(N^{1-\kappa/2}\)，则 \(uU'\) 的界至多 \(B^{8\gamma}N^{1-\kappa/2}/K\)。\(\gamma\le 2^{-12}\kappa\) 保证最终不超过 \(N^{1-\kappa/4}\)。外层仍只用模 1050 的行。因而旧 `eventually_power_exceptions` 以 \(\kappa/2\) 为保存参数，给统一例外集 \(|E_N|\le1050^2N^{1-\kappa/4}\)。用上述主项与 \(V\gg L^{-6}\) 选阈值 \(t=c_1N/L^4\)，可令 \(3t\) 不超过净正余量。逐目标、逐兼容行用 `count_of_margin` 给 \(\gg N/L^6\) 个实际选中 \(q\)。这一步不需要给每个标记模数分配独立的例外集。[Lean 标记与 debit](QuantRowsToJoint39MarkedOverlap.lean)

选中 \(q\) 来自同一个正权反射对，四原锚在位，\(f(q)>0\)，且 \(G_0(q)>0\)。因 \(Y\le w\) 与 \(B\ge X\) 最终成立，它属于原尺度 \(\gamma\) 的宽轮固定幂次候选。两标记都是适当真因子，具体地 \(r<q+6\)，\(5s<q+8\)，因为 \(r,s\le B^{5\gamma}=o(N)\) 而 \(q>N\)。于是 \(q+6\) 合数且 \(q+8\) 至少有三个素因子，确实落入 \(D_6\cap D_8\)。用同一目标的已验宽轮全积平方自由扣减，删除 \(O_\gamma(X^{1-\min(\gamma,1)/2})=o(X/L^6)\) 个。故存在固定 \(c,\gamma,\rho>0\)，在原窗每个充分大尺度，对同一 \(O(X^{1-\rho})\) 例外集外每个目标及其每一条兼容强制五行，
\[
 \big|D_6\cap D_8\big| \ \ge\ c\,X/(1+\log X)^6.
\]
这里两个集合取于同一宽轮、同一 \(X,T,\gamma,b_0\) 的平方自由家族。此结论只放进正的重叠项。要使两项真测试同点成功，还需两坏集的净亏损严格小于该正预算。现有余类或符号输入未给出这一净节省。

## 同一双坏集合上的真实权质量

取原四锚点的非负实际权
\[
 A_T(q)=\Lambda(T-q)\Lambda_2(T-q+2)\Lambda(q)\Lambda_2(q+2).
\]
每个宽轮候选的四锚点都没有不超过 \(\lfloor X^\gamma\rfloor\) 的素因子。对于真素数，\(\Lambda(t)=\log t\)。平方自由的平移 \(t\) 若为素数，则 \(\Lambda_2(t)\ge \log^2t\)。若为半素数 \(rs\)，则 \(\Lambda_2(t)=2\log r\log s\)。由此逐点有 \(A_T(q)\ge (\gamma\log X)^6\)。在双坏集合上，平方自由性分别保证 \(\Lambda(q+6)=0\) 和 \(\Lambda_2(q+8)=0\)。于是对同一批尺度、目标与兼容强制五行，
\[
 \sum_{q\in D_6\cap D_8} A_T(q)\gg X.
\]
若在此双坏集合上预测量 \(F(q)\ge\beta>0\)，则 \(\sum_{q\in S} A_T(q)\,|F(q)-\Lambda(q+6)\Lambda_2(q+8)|\gg\beta X\)。这严格限制用绝对误差替换真右权。带符号和可能发生抵消，以上结论不评价其净值。两条结论均已通过 Lean 严格编译和三标准公理审计。[真实权质量和替换费用](QuantRowsToJoint39MarkedWeights.lean)

## 原冻结命题本身的独立必要性

固定任意 \(m>0\)、\(30\mid m\)、\(a<m\)、\(a\bmod30=16\)。以原冻结命题为前提，对每个充分大的 \(X\)，
\[
 (\log X)^2 \ll_m (1+\log\log X)\,N_{17}(X;m,a)+N_{23}(X;m,a).
\]
两个计数分别是真仿射三素族 \(q=30j+17\) 和 \(q=30j+23\) 中 \(q\le2X\) 的合格项。第一族要求 \(q,q+6,(q+8)/5\) 真素。第二族要求 \(q,q+6,(q+2)/5\) 真素。每项 \(q\) 对所有素数 \(\ell\mid m\) 避开 \(q\equiv a\bmod\ell\)，且在这些 \(\ell\) 中至多有一项满足 \(q\equiv a+2\bmod\ell\)。若 \(\ell^2\mid m\)，还必须避开 \(q\equiv a+2\bmod\ell^2\)。这是无须选宽轮的结论。原因是左 \(p\) 若 \(>m^2\)，\(p+2\in P_2\) 禁止任意两个已标记的素数，因为它们的乘积将耗尽全部素因子并迫使 \(p+2\le m^2\)。有限小端点以一维陈端容量扣除。对第二真仿射族，\(p+2\) 自带 5，因此仍可使用无需 \(\log\log X\) 的更强两线性式容量。 [Lean 冻结必要性](Chen39RestrictedAffineSupply.lean)
