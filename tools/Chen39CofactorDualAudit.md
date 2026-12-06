# 39ed 固定五支的对调切换与真双素交集

设 \(T\in W_X\)、\(T\equiv4,16\bmod30\)。取原物理窗
\[
 I_u=(\lfloor X/6\rfloor,\lfloor7X/40\rfloor],\quad
 t=5u-2,\quad q=5u-8=t-6,\quad p=T-q.
\]
以下两种结果都在这一个 \(q\equiv17\bmod30\) 支上，且用同一个 \(u\) 在原窗逐尺度求计数。

## 纸面对调给出 \(t\) 真素、\(u=P_2\)

原切换计素数 \(u\) 与 \(t=P_2\)。对调后可让 \(t\) 真素、\(u=P_2\)，并令 \(u,t,q,q+2\) 一起 \(Z=\lfloor X^\eta\rfloor\)-粗糙，右四式乘积平方自由。对调仍用这四条辅助式
\[
q=t-6,\quad q+2=t-4,\quad p=T+6-t,\quad p+2=T+8-t.
\]
取 \(u\equiv11\bmod30\) 给 \(q\equiv17\bmod30\)。对 \(T\equiv4,16\bmod30\) 依次有 \(p\equiv17,29\bmod30\)，\(p,p+2\) 都避开 \(2,3,5\)。\(q+8=5u\) 恰带一个 \(5\)。模 7 排除六条线式的至多六根，得到对每个 \(T\) 一个可用 \(u\) 行 \(u\equiv b_T\bmod210\)，对应约化 \(t\) 行 \(t\equiv5b_T-2\bmod1050\)。左端关系是 \(p=T-q\)，物理盒条件由同一个 \(u\in I_u\) 给出。 [轮和干净条件的 Lean 证明](Chen39CofactorDualTransfer.lean#L32)

对调先在约化 \(t\) 行上取实际 \(t\) 素数，待筛值是 \(u\)。筛到 \(\xi=X^{1/11}\)，半扣标记 \(\xi<r\le X^{1/3}, r\mid u\)，再半扣唯一小素因子和两枚大素因子的三素积。后项反转成 \(u=r_1r_2r_3\)，在 \(u\) 行上筛 \(t=5u-2\) 到 \(Y=X^{0.249}\)。所有合法 \(u\le X\)，所以点态权的证明逐字只需把 \(t\le X\) 换成 \(u\le X\)。相同的平方因子费用 \(O(X/Z+\sqrt X)\) 也扣除 \(u,q,q+2\) 的平方；\(t\) 已真素，\(5\nmid u\)。各右式的差只含素因子 2 或 3，因此右四式乘积也平方自由。 [可复用的点态权](Chen39CofactorParityP2.lean#L29)

两端参数完全沿用原来有理证书。设 \(\nu_\ell(T)\) 为原六式在 \(t\) 坐标的不同根数。在 \(t\) 素数端，小筛从 \(\ell-1\) 个类中删掉其余 \(\nu_\ell(T)-1\) 个根。三素 \(u\) 端把 \(u=0\) 映到 \(t=-2\)，也从 \(\ell-1\) 个类删同样数目的根。对 \(\ell>Z\) 的标记及大筛，两端各只有一约化禁类。轮模乘积按
\[
\frac{\lvert I_t\rvert}{\varphi(1050)}
 =\frac{\lvert I_u\rvert+O(1)}{\varphi(210)}
\]
消掉仿射导数 5。新三素库存的母区间是 \(I_u\)，长度小五倍，模数密度补回五倍。两端窗口端点均与 \(X\) 同阶，三素因子范围 \((\xi,X^{1/3}]\) 和 \((X^{1/3},\infty)\) 与同一个 \(X\) 比。由于 \(u\) 的整个窗口比例小于 \(1\)，其三素 PNT 积分边界相对原积分只移 \(O(1/\log X)\)。 [原有理余量及分层](Chen39CofactorParitySwitchAudit.md)

具体余项用 Heath-Brown–Li Lemma 2。直接端是约化类里 \(t\) 的实际素数，模数至多 \(1050X^{.499}\)。标记 \(r\mid u\) 转成 \(t=-2\bmod r\)，仍只有一个约化类；大筛级 \(X^{.498}/r\)，小筛级 \(X^{.001}\)。反转端用 \(u\) 的三素积，模数至多 \(210X^{.499}\)，\(t=0\bmod\ell\) 等价于 \(u=2/5\bmod\ell\) 对 \(\ell>7\) 为约化类。两个物理窗口均按上下端 BV 差处理。换边的 \(\pi_3(y;m)\) 改成总库存时，绝对加权费用是 \(O(X^{1-1/11}(\log X)^C)\)，因为每个不互素素因子 \(r>\xi\)，先对 \(r\mid m\) 求 \(\sum \tau(m)^C/\varphi(m)\ll(\log X)^{O(1)}/r\)。因此三项系数仍是 \(f(4)\)、\(\tfrac12\int_{1/11}^{1/3}F((.498-x)/(1/11))\,dx/x\)、\(e^\gamma(1/11)J/.498\)。小筛损失后严格余量 \(>.018\)，吸收一致 \(o(1)\) 后主项至少 \(M_T/100\)，\(M_T\asymp_\eta XV(T,Z)\)。这是 \(\mathtt{DualSupply}\ \eta\) 恰需要的逐目标真计数。 [Heath-Brown–Li §2、§3.5、§4.3](https://arxiv.org/pdf/1504.00533) · [有理数证书](Chen39CofactorParitySwitchConstants.py)

已编的 \(\mathtt{squarefree\_dual\_of\_supply}\) 由该入口得到真正左陈。对每个充分大 \(X\)，除 \(O(X^{1-\rho})\) 个 \(T\) 外，至少 \(cXV(T,w)\) 个不同的 \(q\) 同时有 \(p=T-q\) 真陈、\(t=q+6\) 真素、\(u\) 至多两素因子、\(q,q+2\) 固定幂粗糙，六式全积平方自由。特别是 \(\Omega(q+8)\le3\)。解析切换为纸面证明，后段的转移与点态成员均在 Lean 中显式条件化。 [Lean 转移](Chen39CofactorDualTransfer.lean)

## 同一左真见证的两个边际

对 \(u,t\) 各取一个真素，分别得到同一物理行的候选集合 \(A_T\) 和 \(B_T\)，它们都要求两者 \(P_2\)、实际 \(p\) 真陈以及六式乘积平方自由。两套解析证明可取同一个充分小 \(\eta\)。若后续转移的秩不同，将左粗糙截止取 \(w=\min(w_A,w_B)\)，将例外集合取并。原来的候选包含在放宽后的两个集合内。由 \(\nu_\ell(T)\le6\) 和 Mertens，两套 \(V(T,w_i)\) 都是 \(V(T,w)\) 的一个固定正比例下界。故在同一目标上，各有 \(\gg XV(T,w)\) 个候选。

对任意实权 \(f(q)\)，在同一个真正候选并集上有精确公式
\[
\sum_{q\in A_T\cap B_T} f(q)=
  \frac12\left[
    \sum_{q\in A_T\cup B_T} f(q)+
    \sum_{q\in A_T\cup B_T} f(q)\lambda\big(u(q)t(q)\big)
  \right].
\]
交集恰好同时有 \(u,t\) 真素。同点上 \(\lambda(ut)=+1\) 当且仅当两者都素，恰好一个素时 \(\lambda(ut)=-1\)。因此调换两端不会抵消首项所需的负奇偶项，两个互斥方向的符号相同。即使两个单项在较大的双 \(P_2\) 空间上都平均为零，符号各半的 \((-1,+1),(+1,-1)\) 仍允许交集为空，缺口位于混合符号 \(\lambda(u)\lambda(t)\)。 [Lean 的真并集恒等式](Chen39CofactorAnchorOverlap.lean)

当 \(f=1\)，记并集质量 \(M_T\) 和符号和 \(D_T\)。取任意固定 \(\beta>0\)。如果能控制
\[
 \sum_{T\in G_X} \max\big(0,-D_T-(1-\beta)M_T\big)^2
       \ll_\beta \frac{X^{3-\sigma}}{(\log X)^{12}}
\]
，其中 \(G_X\) 是两套旧例外之外的真目标，则该目标窗的空交集只有 \(O_\beta(X^{1-\sigma})\) 个。空交集强迫 \(D_T=-M_T\)，移心后至多 \(-\beta cX/\log^6X\)。本式允许 \(D_T\) 有负首项，只控制相对符号接近 \(-1\) 的一侧，左陈素数仍在每个候选中。它提取共享双素，完整冻结式在这个分支仍要求同一个 \(q=t-6\) 素、\(q+2=t-4=P_2\)。

有限整数上两个边际确会分离。取 \(X=9150,T=14026,Z=w=7\)。\(T\equiv16\bmod30\)，物理窗为 \((5490,10980]\)，且 \(T\in(13725,18300]\)。\(u\) 行只有 \(1541,1571,1601\)。\(1571\) 给 \(q=7847=7\cdot19\cdot59\)。余下两行均有左真陈、六式全积平方自由：
\[
\begin{array}{c|c|c|c|c|c|c}
u&q&q+2&t&q+8&p&p+2\\
23\cdot67&43\cdot179&7699&7703&5\cdot23\cdot67&6329&13\cdot487\\
1601&11\cdot727&19\cdot421&53\cdot151&5\cdot1601&6029&37\cdot163
\end{array}
\]
表中未作乘积分解的数都是素数。故 \(A_T=\{7997\}\)、\(B_T=\{7697\}\) 且空交集，保留的是同一 \(T\) 的两条真正见证。

## 可检索工具的精确范围

对任意有限正整数集合，同色子集 \(\lambda(2v-1)\) 中至少一边拥有过半候选权重，并且它没有任何 \(v,5v-2\) 对，因为 \(2(5v-2)-1=5(2v-1)\)。这个有限 theorem 允许任意给定的权和任意扩大的候选族。已选 \(u=11\bmod30\) 的四式族中更可保留 \(3k\) 项而删掉所有 \(k\) 个共享中心 \(5u-2\)，四类值模 5 分别为 \(1,3,2,4\)，不存在跨类重合。Maynard 定理 3.1、3.4 输出至少若干个素值，式 (6.2)–(6.10) 的得分依赖单项素性边际。对标准 simplex 的加权版本，逐项 \(J_i(F)\le I(F)\) 由长度至多 1 的 Cauchy–Schwarz 得出，所以正权总量 \(W\) 的边际评分主项至多 \((\theta/2)W\)，固定锚对之外就可有 \(W/2\) 的评分。该比较针对单项指标的标准权，不限制另行取得真正的交叉素数输入。Polymath 在 GEH 下的间距至多 6 结论也不指定 \(u,5u-2\) 这个仿射对，或原目标及左陈素数。 [Maynard, Theorems 3.1, 3.4](https://arxiv.org/pdf/1405.2593) · [DHJ Polymath, Theorem 1.4(xii) 与 §8](https://arxiv.org/pdf/1407.4897)


在 \(B_T\) 内 \(t\) 真素，有真正等式 \(\lambda(ut)=\lambda(t+2)\)，因为 \(t+2=5u\)、\(\lambda(t)=\lambda(5)=-1\)。平方自由性也给 \(\lambda(t+2)=\mu(t+2)\)。这确实把对调臂写成新论文的固定加二符号；然而候选 \(t+2\) 唯一可能低于 \(Z\) 的因子为 5。Lichtman §2 的成功区间均在 \(\exp((\log X)^\alpha)\) 与 \(\exp((\log X)^\beta)\) 间，远大于 5、远小于 \(Z\)，故这里每个 \(t+2\) 都在其 exceptional 类。定理 1.2 的未截断绝对误差 \(O_\epsilon(X/\log^{3/2-\epsilon}X)\)，即使再假定固定轮模版，也远大于实际六根质量 \(X V(T,w)\)。已验六根上界给 \(V(T,w)\ll (1+\log\log X)^6/\log^6 X\)。全集补项的符号无法用这两个估计扣掉。吕–王–吴定理 1 同样是未截断的 \(\mu(p+2)\) 平均。 [Lichtman, Theorem 1.2 与 §2](https://arxiv.org/html/2611.28392) · [吕–王–吴, Theorem 1](https://arxiv.org/html/2610.20242) · [原六根上界](ChenSixDensityUpper39.lean#L306)

## \(T\equiv16\bmod30\) 的第二条冻结分支

对 \(p,q>5\) 的真实见证，\(q\equiv23\bmod30\) 时设 \(u=(q+2)/5\)、\(v=(p+2)/5\)。两个移位因子预算分别强迫 \(u,v\) 真素，已有 \(q=5u-2\) 和 \(p=5v-2\) 真素，并且 \(q+6=5u+4\) 必须真素。故 \(T=5(u+v)-4\)。第一支的额外素数是 \(5u-8\)，第二支的是 \(5u+4\)，共享 \(u,5u-2\) 仍是强制。这也给第二支一个容量阈值：若它单独覆盖 \(\gg X\) 个目标，则在 \(O(X)\) 范围内实际 \(u,5u-2\) 双素库存至少为 \(\gg\sqrt X\)，因为 \((T+4)/5\) 落在该库存自加和中，排序后至多 \(K(K+1)/2\) 个和值。第二支上的 \(5\mid p+2\) 使未调整 \(\mathtt{Clean}\ w\ (p+2)\) 在 \(w\ge5\) 时为空。若走该支的左转移，必须用 \(v=(p+2)/5\) 的局部归一和实际分布。 [左端被迫素商](Chen39WeightedLift.lean#L37) · [旧左筛支撑不交](Chen39CofactorDualTransfer.lean#L45)

## 官仓接口

在本地官仓提交 de423746b17cfa099340988b7f9f45a04039cdf6 上，CofactorTwoLinearSieve 明确给双素上界，FiniteWeightedLiouvilleSelector 给已选 \(P_2\) 库存的精确符号恒等式。LiouvilleMultipleAverage 的两项使用加法反射，要求缩并除数整除和目标。FareyMatchedSemiprimeCofactors 计两个不同的平衡半素加项。这几项的结论均缺真并集的居中符号下尾。 [双素上筛](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/TwinPrimes/CofactorTwoLinearSieve.lean#L2969) · [有限筛选恒等式](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/FiniteWeightedLiouvilleSelector.lean#L6) · [加法反射](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/LiouvilleMultipleAverage.lean#L3) · [平衡半素数对](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/FareyMatchedSemiprimeCofactors.lean#L7676)
