# 有界长度的连续真素右簇与同点真陈左端

## 结论

给定固定 \(m\ge2\)。存在固定 \(K,D_m,R_m\) 和 \(\rho_m,\eta_m>0\)，对所有充分大的 \(X\)，在
\[
X+\lfloor X/2\rfloor<n\le2X,\qquad n\equiv4\bmod6
\]
内除 \(O_m(X^{1-\rho_m})\) 个目标外，每个 \(n\) 有
\[
\gg_m \frac{X(1+\log\log X)^{K+2}}{(\log X)^{4K+2}}
\]
个不同锚 \(q\)。这些锚各可取一枚真陈左端 \(p=n-q\)，以及 \(m\) 枚从 \(q\) 开始的连续真素数
\[
q=q_1<q_2<\cdots<q_m\le q+D_m,\qquad q_i\equiv5\bmod6.
\]
连续性指在普通素数序列中连续。每个 \(q_i+2\) 有一枚素因子 \(\log X<s_i\le X^{\eta_m}\)，恰出现一次，其他素因子都大于 \(X^{\eta_m}\) 以上的另一个固定正幂。因而 \(\Omega(q_i+2)\le R_m\)，计重。\(p,p+2\) 可保留原真左转移的固定幂粗度。若另要求标签集中在 \([C_m\log X,2C_m\log X]\)，下文的直接版给较弱的数目 \(\gg_m X(1+\log\log X)^2/(\log X)^{5K+2}\)。

右簇和所有反射式的初始粗度由 Maynard 及 Bombieri–Vinogradov 对每个 \(n\) 取得。上述真陈左端的幂次例外结论使用项目的稀库真左转移。该转移所用官仓陈块依赖项目的实二次零隙输入。右簇的 \(R_m\) 是固定常数，未降到 2，间距也不受指定。[稀库真左接口](Chen39LogSparseTrueLeft.md) [官仓陈块的实零隙调用](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/699543eacb362c94bdbd646993d3e2e702ee1109/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L17873)

## 只对实际加二位置作强制合数

置 \(L=\log X,\ k=4K\)，\(W_0=\prod_{\ell\le\max(7,k)}\ell\)。取 \(h_i=(i-1)W_0,\ 1\le i\le K\)，记 \(D_m=h_K\)，而 \(K\) 将依 \(m\) 选定。在目标 \(n\) 上先选择 \(v\bmod W_0\)，使 \(v,v+2,n-v,n-v+2\) 均与 \(W_0\) 互素，且 \(v\equiv5\bmod6\)。模 2、3 可直接核对，任一其余素模最多四个禁根，故选择总存在。每个 \(h_i\) 是 \(W_0\) 倍数，基点的这一选择同时适用于所有 \(i\)。

写 \(e_i=h_i+2\)。对每个 \(i\) 逐一在 \([C_KL,2C_KL]\) 选一个新素数 \(s_i\)，避开
\[
\prod_{j=1}^K(n+e_i-h_j)(n+e_i-h_j+2)
\]
的所有素因子。此积非零且绝对值至多 \(X^{2K+o(1)}\)，所以禁素数的对数和至多 \((2K+o(1))L\)。素数定理给所选区间内素数的对数和为 \((C_K+o(1))L\)。取固定 \(C_K>4K\) 即有足够选择。再加上 \(v+e_i\equiv0\bmod s_i\)，CRT 后取一步长
\[
Q=W_0\prod_{i=1}^K s_i\ll_m L^K
\]
的 \(v\) 进程。无需用平方模。每个 \(s_i\) 最终超过所有 \(h_j+2\) 的大小。

在进程指标上应用筛的 \(k\) 条式为
\[
v+h_i,\quad (v+h_i+2)/s_i,\quad n-v-h_i,\quad n-v-h_i+2
\qquad (1\le i\le K).
\tag{1}
\]
在 \(\ell\mid W_0\) 处每条式恒为单位。模 \(s_i\) 时，除本式的粗商 \((v+h_i+2)/s_i\) 外所有式恒为单位。正侧用标签大于固定偏移，反射侧用 \(s_i\) 的选择。本式粗商的指标斜率为 \(Q/s_i\)，在模 \(s_i\) 可逆，故只禁一个类。对于 \(\ell\nmid Q\)，所有斜率可逆且 \(\ell>k\)，至多 \(k\) 个禁类。于是元组可容，每个式的常数项和斜率互素。四组的物理根分别为 \(-h_i,-h_i-2,n-h_i,n-h_i+2\)。它们不同，反射与正向的根相隔 \(\asymp X\)。

## 每个目标上的普通 BV 输入

取一个固定比例的窄段 \(I_*\) 严格位于 \((5X/6,7X/8]\) 内，使加上所有固定偏移后仍在原右窗内。令 \(v_0\) 是片段中首个所选进程点。写 \(v=v_0+Q(t-x)\)，其中 \(x\asymp X/Q\) 选得区间 \(x\le t<2x\) 包含所有 \(I_*\) 内的指标，且这整个二进指标窗的物理 \(v\) 仍和左右端保持固定比例。以 \(\mathcal A(x)\) 表示精确落在 \(I_*\) 的指标连续段，\(|\mathcal A(x)|\asymp X/Q\)。所有系数及常数项入 Maynard Proposition 6.1 的上界，例如取 \(\alpha=2,\theta=1/4,B=1\)。这条命题明确允许 \(a_i<0\)。设置 \(R=x^{\theta/5}\)，非负的实际式值在整个所取指标窗均大于 \(R\)，包括 \(X/\log X\) 尺度的商。[Maynard Hypothesis 1](https://arxiv.org/pdf/1405.2593#page=2) [Proposition 6.1](https://arxiv.org/pdf/1405.2593#page=6)

Hypothesis 1(1)、(3) 从连续整数段在各模下的 \(O(1)\) 取整误差得到。验证 (2) 时，固定 \(a_it+b_i\)，令 \(d_i=|a_i|\)。每个指标同余 \(t\equiv a\bmod d\) 对应到值域长度固定比例的实区间上的一个模 \(d_i d\) 同余，反射只交换区间的两个端点。因为 \((b_i,d_i)=1\)，当 \((a_i a+b_i,d)=1\) 时该值域类是约化类。全部未再限制的素数计数用模 \(d_i\) 的那个约化类，故模型分母为
\[
\varphi_L(d)=\frac{\varphi(d_i d)}{\varphi(d_i)}.
\]
所有 \(d_i d\le L^{O_m(1)}x^{1/4}\le X^{1/4+o(1)}\)，并且对固定 \(i\)，\(d\mapsto d_i d\) 单射。Bombieri–Vinogradov 的端点最大版本，以物理界 \(3X\) 使用，再按普通素数计数作部分求和，每条式的模误差和都是 \(O_A(X/L^A)\)，其中 \(A>0\) 可预先固定任意大。将积分主项换成模 \(d_i\) 中的实际总素数，另多付 \(\sum_{d\le x^{1/4}}1/\varphi_L(d)\ll L\) 乘单个模 \(d_i\) 的误差。模 \(d_i\) 的单项也可由同一 BV 界控制。全部误差可吸收 \(Q\ll L^K\) 和 Hypothesis 1 的所需对数节省。端点最大值使估计对 \(n\)、所用 CRT 类、标签及反射一致。对正向中心式，主项尤其给
\[
\frac{\varphi(Q)}{Q}\#\mathbb P_{L,\mathcal A}(x)
= (1+o(1))\frac{|\mathcal A(x)|}{L}.
\]
[端点最大值形式的 Bombieri–Vinogradov](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/)

## 权正量与连续性

取 Maynard 同一套非负权 \(w_t\)。记 \(\mathcal M=\mathfrak S(\mathcal L)|\mathcal A(x)|(\log R)^k I_k\)。由 Proposition 6.1(1) 得 \(\sum_t w_t=(1+o(1))\mathcal M\)。只按正向 \(K\) 个中心计素数，(2) 给其总加权计数至少为
\[
\left(c_\theta\frac{\log k}{4}+o(1)\right)\mathcal M,
\]
因为 \(\log R/L\) 有固定正下界，\(K J_k/I_k\gg (K/k)\log k\)。先取 \(K\) 使这项超过 \((m+2)\mathcal M\)。再取一个充分小的固定 \(\rho>0\)，用 (4) 对 (1) 的全部 \(k\) 条式的素因子 \(\ell<x^\rho\) 付款。各条总和加起来并乘固定 \(k\)，仍可将费用压到 \(\mathcal M/2\)。这一步 \(B=1\)，所以 \(s_i<x^\rho\) 也受约束，在正分点 \(s_i\) 恰好只除 \(v+h_i+2\) 一次。

所有不在 \(\{h_i\}\cup\{h_i+2\}\) 内的偏移 \(0\le e\le h_K\) 可直接用 Proposition 6.1(3)。对 \(L_e(t)=v+e\)，其物理根 \(-e\) 不等于 (1) 中任一物理根。因此该命题的 \(\Delta_{L_e}\ne0\)，高度至多 \(X^{O_m(1)}\)，且 \(\Delta_{L_e}/\varphi(\Delta_{L_e})\ll_m 1+\log L\)。取 \(D=1\) 和固定 \(0<\xi<\theta/10\)。任意素数 \(L_e(t)\) 都大于 \(x^\xi\)，属命题中的粗数集。于是每个 \(e\) 的素性加权上界至多
\[
O_m\bigl((1+\log L)/L\bigr)\mathcal M .
\]
待排除 \(e\) 的数目为 \(O_m(1)\)，均可从正量扣除。属于 \(\{h_i+2\}\) 的整数已由标签保证合数，不需要第三项去估它们。

具体评分取正向 \(K\) 个素数指示之和减 \((m-1)\)，再减 \(k\) 乘全部小素命中指示和与额外偏移素数指示和。由上述估计，该评分的加权和 \(\gg_m\mathcal M\)。评分正时至少 \(m\) 个正向中心是真素数，所有非候选偏移合数，全部 \(k\) 条式都通过 \(x^\rho\) 的粗筛。由于每条式为正且在 \(O(X)\) 内，每条的因子个数计重至多固定常数。权的点态上界因而为 \(O_m(L^{2k})\)。又 \(\mathfrak S(\mathcal L)\gg_m1\)，故得到至少
\[
\gg_m |\mathcal A(x)|/L^k\gg_m X/L^{5K}
\]
个不同的实际起点 \(v\)。不要求连续性时省去标签及额外偏移罚项，取 \(Q=W_0\)，基点数为 \(\gg_m X/L^{4K}\)，右伴随本身通过固定幂粗筛。[Maynard 的计数转权和额外偏移扣除](https://arxiv.org/pdf/1405.2593#page=8)

## 求和标签倒数，取得更大的实际右簇库

记 \(J=1+\log\log X\)。保留相同的四个基式、固定位置 \(h_i\) 和 \(W_0\)，现在在 \((L,X^\eta]\) 内选彼此不同的 \(s_i\)，逐一避开相同的反射判别积。让
\[
a=W_0\prod_i s_i
\]
作原来的 CRT 步长，仍只强制 \(s_i\mid v+h_i+2\) 一次同余，不用平方模。先固定 \(\theta=1/4,k=4K\)，按最坏的 \(\eta K\le1/10\) 确定正评分所需的 \(K\) 以及固定小 \(\rho>0\)，随后选 \(\eta>0\) 使
\[
\eta K\le1/10,\qquad \eta<\rho/3,\qquad \theta+\eta K<0.49 .
\]
于是 \(x\asymp X/a\)、\(\log x/L\ge1-\eta K+o(1)\)，并且 \(x^\rho>X^{\rho/2}>X^\eta\)。

将 Maynard 的素数集取成 \(\mathbb P\cap[X/2,2X]\)。对指标段 \(\mathcal A(x)\)，正向中心和两份反射式的普通素数均在这个物理范围内。待筛的正向伴随商至多 \(O(X/L)\)，它的 \(\mathbb P\) 计数恒零，故无需其斜率 \(a/s_i\) 的素数误差估计。其余三组式的斜率都是 \(\pm a\)。定义普通素数的端点误差
\[
E^*(Y,d)=\max_{t\le Y}\max_{(b,d)=1}
\left|\pi(t;d,b)-\frac{\operatorname{Li}(t)}{\varphi(d)}\right|,
\quad E_a=\sum_{d\le X^\theta}E^*(2X,ad)+cL E^*(2X,a)
\]
其中 \(c\) 取足够大的绝对常数。按前节推导，\(E_a\) 控制任一未除式在 Hypothesis 1(2) 中的完整误差和，且对 \(n\) 与具体进程类一致。

对所有可能的不同 \(a\) 求和。给定 \(ad\) 时，因 \(a\mid ad\)，该模至多出现 \(\tau(ad)\) 次。由于 \(ad\le X^{0.49}\)，基本界 \(E^*(2X,q)\ll X\tau(q)/q\)、Cauchy 与普通 BV 给
\[
\sum_{q\le X^{0.49}}\tau(q)E^*(2X,q)
\le
\left(\sum_q E^*(2X,q)\right)^{1/2}
\left(\sum_q\tau(q)^2E^*(2X,q)\right)^{1/2}
\ll_A X/L^A
\]
对每个固定 \(A>0\) 成立。第二因子的平方用 \(\sum\tau(q)^3/q\ll L^8\)；第一因子可取任意对数节省。加上 \(L\sum_a E^*(2X,a)\) 后仍得 \(\sum_a E_a\ll_A X/L^A\)。取固定 \(D>100k^2+2\)。将 \(E_a>X/(aL^D)\) 的步长称为坏步长，则
\[
\sum_{a\ {\rm bad}}a^{-1}\ \ll_A\ L^{D-A}
\]
为任意负对数幂。好步长上素数总量 \(\gg X/(aL)\)，因此这个阈值满足 Hypothesis 1 所需相对精度。备用的 \(\operatorname{Li}\) 到实际总质量归一仍用 \(E_a\) 中的第二项。

每个位置的标签素数倒数和为
\[
\sum_{L<s\le X^\eta}\frac1s=\log(\eta L)-\log\log L+O(1)\asymp J .
\]
因特定反射判别积而删除的素数，总倒数至多 \(\log|D_i(n)|/(L\log L)=O_m(1/J)\)。不同标签的要求引起的损失至多 \(O_m(J^{K-2}\sum_{s>L}s^{-2})\)。同一个步长 \(a\) 至多有 \(K!\) 种有序标签，删掉坏步长的倒数质量仍可忽略。故对每个 \(n\) 好有序标签的倒数权之和满足
\[
\sum_{\substack{(s_1,\ldots,s_K)\\ \mathrm{good}}}\frac1{W_0\prod_i s_i}
\gg_m J^K .
\]
对每个好标签元组，Maynard 和额外偏移扣除的常数一致，给 \(\gg_m X/(a L^{4K})\) 个不同基点。因伴随商均通过 \(x^\rho>X^\eta\) 粗筛，实际的 \(v\) 唯一决定 \(K\) 个标签；不同元组的好基点互不重叠。求和得每个 \(n\) 的真实连续右簇基点至少 \(\gg_m XJ^K/L^{4K}\) 个。小标签都恰出现一次。

## 预置右簇并恢复锚的左陈

对每个起点，将 \(S\subset\{1,\ldots,K\}\) 记为其实际素数位置全集。于是 \(|S|\ge m\)，在这些位置排出的真素数，按大小排列即是连续普通素数。取 \(\min S\) 的位置为锚 \(q\)，只需前 \(m\) 枚。保留位置的加二各有恰一枚标签，粗商的素因子 \(>x^\rho\ge X^{\rho/2}\)。粗商为 \(O(X)\)，在两种计数下均可取 \(R_m=2+\lceil2/\rho\rceil\)。

对每个固定 \(S\) 和右端模 1050 的类，预置 \(F_{S,b}(X)\subset I\)。它只要求实际右簇有该相对位置关系及连续性，每个保留伴随恰有一枚 \((L,X^\eta]\) 内的标签，其粗商通过 \(X^{\rho/2}\) 粗筛。也可在窄标签版中将标签限定到 \([C_KL,2C_KL]\)。具体标签和 CRT 提升无需预先固定。这个集合由 \(q,X,S,b\) 决定，不使用 \(n\)。

每个实际 \(n\) 上，有限种 \(S,b\) 中有一类保留 \(\gg_m XJ^K/L^{4K}\) 个物理起点（窄标签版为 \(\gg_m X/L^{5K}\)）。通过该类的固定平移 \(q=v+h_{\min S}\) 后仍是同样多的不同锚。对应 \(p=n-q,p+2\) 已通过 \(X^{\rho/2}\) 粗筛，因此在项目任意固定 \(T=L^{B'}\) 上给足同一 \(F_{S,b}\) 的左低筛库存 \(K_n(T)\)。取真左转移的 \(A>5K\)，对有限份 \(F_{S,b}\) 和原目标行分别运行并合并它们的幂次异常集。最后输出锚处的真陈 \(p\) 与整束真实右素簇。真左转移不对其他反射位置的素性作额外断言。[稀库转移及其异常集量词](Chen39LogSparseTrueLeft.md)

本页的 Maynard、BV 及 CRT 组合为纸面论证。最后一步沿用项目原真左块，没有新增 Lean 声明。
