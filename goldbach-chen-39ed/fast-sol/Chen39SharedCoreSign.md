# 39ed 的共同真素核心

## 同一个 \(u\) 的有符号下权

令 \(J_X=(\lfloor5X/6\rfloor,\lfloor7X/8\rfloor]\)，\(q_A=5u-8,\ q_B=5u-2\)，外侧真素测试为 \(t_A=5u-8,\ t_B=5u+4\)。共享指标 \(C(u)\) 是 \(u,q_B\) 同时为真素的指示。A 的指标 \(A_n(u)\) 同时检查 \(q_A\in J_X\)、\(q_A\le n\)、\(n-q_A\) 真陈及 \(\Omega(5u-6)\le2\)。B 的指标 \(B_n(u)\) 同时检查 \(q_B\in J_X\)、\(q_B\le n\)、\(n-q_B\) 真陈及 \(\Omega(5u+6)\le2\)。两个指标保留各自的左端。若 \(n\equiv1\bmod5\)，写 \(v=(n+4)/5-u\)，两支左端分别是 \(5v+4\) 与 \(5v-2\)。后者的真陈条件在物理大端点恰为 \(v,5v-2\) 同时真素。[真并集等价与两左端归一](Chen39SharedCoreSign.lean#L35)

令 \(\lambda=(-1)^\Omega\)，\(e(t)=\mathbf1_{\Omega(t)\ge3,\ \Omega(t)\text{ 为奇数}}\)。对 \(t>1\) 有
\[
 P(t)=\mathbf1_{t\ \mathrm{prime}}=\frac{1-\lambda(t)}2-e(t).
\]
这里按重数计因子，适用于平方。设 \(x=A_n(u)P(t_A)\)、\(y=B_n(u)P(t_B)\)。真物理并集的指示恰为 \(C(u)(x+y-xy)\)，其下权 \(C(u)(x+y)/2\) 省去两支之间的乘积。对任意有限物理支持和任意同点非负权 \(w(u)\)，设
\[
\begin{aligned}
 M_n&=\sum_u w(u)C(u)(A_n(u)+B_n(u)),\\
 T_n&=\sum_u w(u)C(u)(A_n(u)\lambda(t_A)+B_n(u)\lambda(t_B)),\\
 D_n&=\sum_u w(u)C(u)(A_n(u)e(t_A)+B_n(u)e(t_B)).
\end{aligned}
\]
则实际加权并集至少为 \((M_n-T_n-2D_n)/4\)。当两个外侧式都至多有两个因子，\(D_n=0\)。若从单个真素 \(q_B\) 作母变量，只将 \(u,t_A,t_B\) 先压到 \(P_2\)，则下权展开为每支乘 \((1-\lambda(u))(1-\lambda(t_i))/8\)，仍需该支实际筛条件内的 \(\lambda(u)\lambda(t_i)\) 交叉项。单个未加权移位的消去无法给出这个项。[精确等式、加权下权与单素母变量展开](Chen39SharedCoreSign.lean#L108)

一个实算压力点是 \(X=21147,n=31966,u=3701\)。共享的 \(3701,18503\) 都真素，左端 \(13469,13463\) 各自真陈，两个未强制右伴随都为 \(P_2\)，而 \(t_A=18497=53\cdot349,\ t_B=18509=83\cdot223\)。两外侧都是偶符号，\(A_n=B_n=C=1\) 时真并集和上面的有符号下权都为零。这也表明两个外侧符号的乘积为 \(+1\) 不足以判定真素。[真物理点的 Lean 核验](Chen39SharedCoreSignExample.lean)

还可把失效从单点提升到整个物理右窗。对 \(X=58004,n=88396\)，存在同点真核心及双 \(P_2\) 松弛，但逐一核验右窗内全部 \(q\) 后没有真表示。原题的全右端在同一 \(n\) 可以成功，取 \(p=88379,q=17\)，有 \(p+2=31\cdot2851,\ q+8=25\)。[右窗穷尽](Chen39SharedCoreAudit.lean) · [窗外合法见证](Chen39SharedCoreSignExample.lean)

## 现有分布输入覆盖的范围

对 \(X\ge64\)，真物理并集上的 \(u\) 满足
\[
\Big\lfloor\frac{\lfloor5X/6\rfloor+2}{5}\Big\rfloor<u
  \le\Big\lfloor\frac{\lfloor7X/8\rfloor+8}{5}\Big\rfloor,\qquad u>5 .
\]
所以哪怕只在无界的 \(X\) 上证明一次正质量，也已经推出固定仿射双素 \(u,5u-2\) 有无穷多个。这个推论不依赖目标平均的强弱。官仓单素 BV 或 Siegel–Walfisz 可结算 \(q_B\) 一条素数母列。现有双线式筛给实际共同双素数 \(O(X/\log^2X)\) 的上界，未提供增长下界。[物理窗推出双素无穷的 Lean 声明](Chen39SharedCoreSign.lean#L172) · [官仓双线式上筛](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/TwinPrimes/CofactorTwoLinearSieve.lean#L2969)

真实共同核心上 \(q_A+8=q_B+2=5u\)。当 \(u>5\) 为素时，\(\Lambda(5u)=0,\ \mu(5u)=1\)，且 \(\lambda(5u)=1\)。因而用未剥五的一阶 Mangoldt 权会把真核心全部消去，裸固定移位的 Möbius 消去也无法替代这个正分量。剥五后必须处理 \(u,5u-2\) 的仿射尺度及上节的实际两左掩码。Lichtman 的固定移位结果在素数上对裸 \(\mu(p+2)\) 给对数节省。它的任意有界权只作用于指定的亚指数光滑部分，不涵盖这里逐 \(n\) 的真陈掩码。Gou、Wang、Xu 的整数素数对结果另有 \(L\)-函数比值假设，且原式按固定加法移位结算。[未剥五权的精确支撑](Chen39SharedCoreSign.lean#L208) · [Lichtman 定理及权重条件](https://arxiv.org/html/2611.28392v1) · [Gou、Wang、Xu 的结果](https://arxiv.org/html/2611.18825v1)

在真核心上再取剥五后的 Möbius 对数截断 \(-\sum_{d\mid u,\ d\le D}\mu(d)\log d\)，若 \(D\le\lfloor(\lfloor5X/6\rfloor+2)/5\rfloor\)，截断值也逐点为零。素数 \(u\) 只有除数 \(1,u\)，前者权零，后者全在长除数端。此处被漏掉的权精确等于 \(\log u\)。最新核到的官仓单素小弧四次范数定理，其被积和仍只有一枚真素坐标。[真核心的短截断零项](Chen39SharedCoreSign.lean#L253) · [单素进程的四次范数](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75740829da384ed4c35c28b6f2798fcf17ae2e19/lean/Conjectures/Cuts/Task83b0918ec06adfbe3b67046d.lean#L1767)

实际 \(P_2\) 外项有一段可无条件扣除。若外项最小素因子 \(r\ge\sqrt X/(\log X)^A\)，六根换序上筛在保留真 \(u,5u-2\) 和该支真陈左端后给出 \(O_A(X(1+\log\log X)^9/\log^7X+X^{21/32}\log^5X)=o(X/\log^6X)\)。对全段仍缺正的 \(M_n\) 和有效的 \(T_n+2D_n\) 上界。[原窗近平衡带的纸面证明](Chen39SharedCoreAudit.md#L50)

## 原题强制的累计增长

若官题的幂次例外断言成立，那么对所有充分大的 \(X\)，至多 \(X\) 的不同共同核心 \(u\equiv5\bmod6\) 至少有 \(c\log^2X/(1+\log\log X)\) 个。这个结论在每个与 \(16\bmod30\) 兼容的固定目标进程中也成立，保留相应的左端同余限制。精确去重的关键是 A 的 \(q\mapsto(q+8)/5\) 和 B 的 \(q\mapsto(q+2)/5\) 各自注入，之后对两个像取并集。接回原左陈容量所需的乘子是 \(2+\log\log X\)。这是原题蕴含的累计主张。[固定进程和去重后增长](Chen39SharedCoreNecessity.lean#L97)

定量结论可以要求每个计入的核心至少实际出现在该进程、该尺度内某个 \(n\) 的真表示中。这里保留原题所有 \(q\le n\)。在 \(16\bmod30\) 类由 A、B 提供这些核心。\(4\bmod30\) 类还允许从第三支的左强制五得到核心。[实际见证的条件增长](Chen39SharedCoreNecessityHardProgression.lean#L149)

固定端点的损失如下。若 \(q\le5\)，则 \(q=5\)，因为 \(2+6,3+6\) 均为合数。此时每个成功 \(n\) 映到真陈左端 \(n-5\)。若左端恰为 5，则 \(q=n-5\) 本身为真陈。这两类共占 \(O(X(1+\log\log X)/\log^2X)=o(X)\) 个目标。若 \(q\equiv1\bmod6\)，原目标 \(n\equiv4\bmod6\) 强制左素数 \(p=3\)。在 \(n\equiv1\bmod5\) 的硬类中，\(q+2\) 同时被 3 和 5 整除，\(P_2\) 强制它等于 15，因而只有 \(n=16\)。固定进程的证明为局部条件另留有限的小端点阈值，同样损失 \(o(X)\)。[真实端点分类](Chen39HardPairGeometry.lean#L98) · [累积左陈容量](../../tools/Chen39RestrictedAffineSupply.lean#L102)

在固定细化进程 \(n\equiv a\bmod m\)，其中 \(30\mid m,a\equiv16\bmod30\)，B 的原目标由 \(n=5(u+v)-4\) 给定，且 \(u,v\) 同属累计共同核心。容量二分为每个充分大的 \(X\)，全部 \(u\le X\) 的共同核心数至少 \(\sqrt{X/(32m)}\)，或者该进程允许的 A 支投影数已经 \(\gg\log^2X/(1+\log\log X)\)。[逐尺度二分](Chen39SharedCoreNecessityDichotomy.lean#L85)

累计下界还能排除共同核心全部挤在更小尺度。官仓双线式上筛经二进区间相加给 \(\#\{u\le Y:u,5u-2\ \mathrm{prime}\}\ll Y/\log^2Y\)。在固定目标进程的累计下界中取 \(Y=\lfloor c_0(\log X)^2\log\log X\rfloor\)，\(\log Y\sim2\log\log X\)。选足够小的 \(c_0>0\)，则删去 \(u\le Y\) 之后仍留下 \(\gg\log^2X/(1+\log\log X)\) 个受限共同核心。这一步为纸面推论。
