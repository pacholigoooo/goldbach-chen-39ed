# 39ed 蔡评分的同点右素条件

## 局部乘法和原窗轮模

令 \(J_X=(L,U]=(\lfloor5X/6\rfloor,\lfloor7X/8\rfloor]\)，右素为 \(q\)，记 \(m=q+2,\ t=q+6,\ h=q+8\)，\(\vartheta(a)=\mathbf1_{a\ \mathrm{prime}}\log a\)。取 \(B=.115\) 的原分数
\[
 W(q)=P(q)-D(q)-\mathbf1_{\Omega(t)>11}\operatorname{tail}(q).
\]
全部求和都在同一个目标 \(n\) 的选中轮模行上。原点态式 \(W(q)\le4\mathbf1_{\Omega(m)\le2,\ \Omega(t)\le11}\) 可乘任何非负同点权，求和后的正余量需要在该权下另证。特别地，设 \(g(q)=\vartheta(t)\mathbf1_{\Omega(h)\le2}\)。原物理窗有 \(q,t\le X\) 时，已验证
\[
 \sum_{q\in Q}\log q\,W(q)g(q)
\]
这里只要 \(Q\subseteq J_X\) 的 \(m\) 平方自由、\(P^-(m)\ge X^{1/13}\)、原预算参数 \(D\le.475\)。在实际 Cai 和式中 \(Q\) 由真素 \(q\) 组成。[滑切原评分](Chen39CaiSlidingBudget.lean#L26) · [乘权接口](Chen39CaiPrimeCoupling.lean)

强制五行 \(b=347,647\) 分别给 \(h=5s,\ s\bmod210=71,131\)。准确窗口为
\[
  s\in\bigl(\lfloor(L+8)/5\rfloor,\ \lfloor(U+8)/5\rfloor\bigr].
\]
对 \(s>1\)，\(\Omega(h)\le2\Longleftrightarrow s\) 真素，因为 \(\Omega(5s)=1+\Omega(s)\)。这条等价按因子重数计，保留 \(q=5s-8,\ t=5s-2,\ m=5s-6\) 的同一个 \(s\)。轮模变为 \(210\)。由 \(\varphi(1050)=5\varphi(210)\)，窗口的 \(1/5\) 与轮模主项准确抵消。原六根在 \(5s\) 坐标中全部保留。[强制五及物理整数端点](Chen39CaiPrimeCoupling.lean)

六标权已有 \(\psi(t)=1+U_6(t)/6\)，其中 \(U_6(t)=\mathbf1_{\Omega(t)\le11}\mu(t)\min(6,d_I(t))\)。它满足 \(0\le\psi\le2\)。六标有符号部分 \(U_6\) 本身可为负，直接乘点态上界时负点必须反向。若已乘真素 \(\vartheta(t)\)，十一因子以上的尾项和六标修正均逐点消失。原因是素数 \(t\) 只有除数 \(1,t\)，而原物理窗有 \(1\le X^{1/7}<X^{1/3}<t\)。因此
\[
 \vartheta(t)\operatorname{badTail}(X,q)=0,\qquad
 \vartheta(t)U_6(t)=0,\qquad
 \vartheta(t)\psi(t)=\vartheta(t).
\]
这些恒等式适用于 \(X\ge64\) 的原整数窗。[六标非负权与带符号接口](Chen39SixCaiCorrection.lean) · [真素测试的两个零项](Chen39CaiPrimeCoupling.lean)

## 每组 Cai 项的可支付范围

| 项 | 乘入同点真素权后的确定结论 |
| --- | --- |
| \(3S_1+S_2\) | 正项的已证主量以真 \(q\) 为母变量。加 \(\vartheta(t)\) 后即要求固定差六真素相关，再加强制五条件则还要求同一个 \(s=(q+8)/5\) 真素。线性筛的原低界仍只给粗条件。 |
| \(S_3,S_4\) | 锁定原 \(m\) 的两枚标记可固定 \(q\) 的一个约化类。真 \(t\) 及真 \(s\) 仍为该实际进程内的两个素数条件。旧直接标记 BV 为一个素母变量及原除数级结算。 |
| \(S_5,S_6\) | 原一标非负扣项仍可用原上界，乘取值在 \([0,1]\) 的门控只缩小实际质量。若门控含 \(\Omega(h)\le2\)，下节联合上筛还给与较小新尺度相容的统一上界。 |
| \(S_7,S'_8,S_9,S_{10}\) | 原真母列为 \(m\) 的素积，物理窗是 \(J_X+2\)。HBL 返回该素积在约化类上的计数，可以用非负上权支付额外粗筛。保留两个精确素数测试则要控制同一素积的移位相关。 |
| \(S_{11},S_{12}\) | 原四标与余积构成的实际母列给非负扣项。可以放宽门控，也可用下节候选上界乘固定标记重数。带 \(\vartheta(t)\) 或六标 \(\mu\) 的带权主量仍缺。 |
| \(\Sigma_1,\ldots,\Sigma_4\) | 这一组要求 \(\Omega(t)>11\)。加入真素 \(\vartheta(t)\) 后严格为零。只加 \(\mathbf1_{\Omega(h)\le2}\) 时原非负上界仍可使用。 |

在已经限定 \(m\) 为真实平方自由 \(P_2\) 的分支，全部 \(S_7,\ldots,S_{12}\) 逐点为零。若只有一枚因子，双标和多标不存在。若有两枚，归一指数 \(x<y\) 给 \(x+y\ge3/4\)，所以 \(x+2y\ge9/8>1\)，排除 \(S_7,S_9,S_{10}\) 的两枚最小标记；\(S'_8\) 要三枚，\(S_{11},S_{12}\) 至少四枚。在 \(m\) 真素且 \(\Omega(t)\le11\) 时 \(W(q)=4\) 恰成立。提前加入 \(m\) 为 \(P_2\) 的条件，仍需在这块同点子库存证明正供给。[滑切点态标签定义](Chen39CaiSlidingEight.lean#L47) · [HBL Lemma 2](https://arxiv.org/pdf/1504.00533#page=10)

对六标单独加权时，按实际中段 \(D\mid t\) 换序后，每个 \(W_i\) 的修正项包含
\[
 \sum_D\mu(D)
       \sum_u\mu(u)\,\vartheta(Du-6)\,
       \Phi_{X,n}(Du-6) W_i(Du-6)
       \mathbf1_{\{\Omega(Du)\le11,\ D\text{ 是 }Du\text{ 被选的六标之一}\}},
\]
其中 \(\Phi_{X,n}\) 是实际原行和真实低根掩码。若 \(W_i\) 在 \(m\) 上还指定一个标积 \(E\)，则 \((D,E)=1\) 来自 \(t-m=4\) 和标签素数 \(>7\)。直接 \(q\) 母变量上的完整增量需支付 \(DE\) 及其余筛除数。原高筛支持允许总指数靠近 \(1/2\)，再加入最小 \(D>X^{1/7}\) 会超出原证明的模数预算。压低筛级可以支付部分裸行均值，行内随 \(u\) 变化的 \(\mu(u)\) 和实际六标排序仍需估计。若先切到 \(m=rs\) 的真余素 \(s\)，则缺口表现为 \(Du=rs+4\) 上的同点有符号联合和。两种写法均保持同一个 \(q\)。[实际行和中心化](Chen39FourLabelCofactor.md) · [带符号正余量的精确条件](Chen39SixCaiCorrection.lean)

## 一条无条件的联合上界

以下结论使用纸面的 Rosser 乘积上筛及已核过的加权 BV。设 \(Z=\lfloor X^\kappa\rfloor,\ \kappa=4\cdot10^{-17}\)。在原蔡候选点中保留 \(q\) 真素、右积平方自由、\(m\) 为 \(X^{1/13}\)-粗、\(t\) 为 \(X^{.005}\)-粗，保留左两式和剥五后 \(h\) 的原低根。对足够大的 \(X\)，逐目标及其选中轮模一致，
\[
\begin{aligned}
\end{aligned}
\]
第一式在强制五轮模可取 \(8\cdot10^{-15}\mathcal M\)。这两个界允许 \(m\) 多于两因子，故可用于 Cai 的原正负标签母集。共同尺度保持
\[
 \mathcal M=\frac{|J_X|}{\varphi(1050)\log X}V_0(n,Z)
 \frac{4e^{2\gamma_E}\log^2 Z}{d_1d_2\log^2 X},\qquad
 d_1=.475-10^{-12},\quad d_2=.025.
\]
这里 \(\gamma_E\) 是 Euler 常数。[原尺度和低权](Chen39P11QuotientOmega.md#固定参数下的归一正余量)

**母变量和实际行。** 强制五支写 \(q+8=5s\)，真素 \(s\) 及模 \(210\) 的原窗口如上。无五支写 \(q+8=rs\)，\(r=1\) 表示真素 \(q+8\)，否则 \(r<s\) 为两个真素且 \(Z<r<\sqrt X\)。这是因为右积平方自由且无五支的 \(h\) 在同一库存中为 \(Z\)-粗。每点的 \(r\) 唯一。固定 \(r\) 后
\[
 s\in(\lfloor(L+8)/r\rfloor,\lfloor(U+8)/r\rfloor],\qquad
 s\equiv(b+8)r^{-1}\pmod {1050}.
\]
两支可用 \(v=\rho s\) 统一写，其中 \(\rho=5\) 或 \(r\)，\(q=v-8,\ m=v-6,\ t=v-2\)。在 \(7<\ell\le Z\) 禁根是 \(\{0,2,6,8,n+8,n+10\}\) 再乘 \(\rho^{-1}\)。\(\rho\) 在低素数上为单位，真母素 \(s\) 自动避开零根，剩余乘积正是 \(V_0(n,Z)\)。碰根按不同根数计算。高段三个单位根 \(8,6,2\) 互异。若高素数 \(\ell\mid\rho\)，三式都自动避开它，可以从高筛中省去。

**筛除数和统一余项。** 对高段 \(q,m,t\) 用三个非负 Rosser 上权，各取截止 \(X^{.025}\)、除数级 \(X^{.075}\)，所以线性参数均为 3。若 \(t\) 只需原粗界，将其截止和级改为 \(X^{.005},X^{.015}\)。低 Farey–Brun 上权相对均值至多 \(1.001V_0\)，低除数级 \(X^{10^{-13}}\)。实际模数至多 \(1050X^{.225+10^{-13}}\)，严格低于 \(Y^{.49995}\)，其中 \(Y=\lfloor X/\rho\rfloor\) 且 \(\rho\le\max(5,\sqrt X)\)。实际母窗两端位于 \([Y/2,2Y]\)。设平方自由增量为 \(d\)。每枚素数分配到低层或三个高层，局部出现次数至多 \(5+1+1+1\)，故固定 \(d\) 的总绝对重数至多 \(8^{\omega(d)}\)。先固定 \(r\) 对所有筛展开项使用可变母窗的加权 BV，再对 \(r\) 求和。误差为 \(O_A(X/\log^A X)\)，因为 \(\sum_{Z<r<\sqrt X}1/r\) 有界，统一 \(\mathcal M\gg X/(\log X)^6\) 使它可吸收。展开项在共享高素数上有不相容根。把三份高模型分开时产生的额外绝对权由 \(\sum_{\ell>Z}(\ell-1)^{-2}\prod_{i=1}^3\prod_{\ell\le z_i}(1+1/(\ell-1))\) 支付，为 \(O((\log X)^3/Z)\)。删除可能的高素数 \(r>Z\) 改变 Euler 积 \(1+o(1)\)。[已核过的变窗加权 BV](Chen39MixedBVWheel1050.lean#L121) · [Rosser 上权的线性常数](https://arxiv.org/pdf/1504.00533#page=4)

**主项比值。** 每高层的质量 \((1+o(1))2e^{\gamma_E}\log Z/(d_{\rm level}\log X)\) 来自 \(F_0(3)=1\)。真母变量先以 \(\vartheta(s)\) 计，再除 \(\log s=(1-\alpha)\log X+O(1)\)，其中无五支 \(\alpha=\log r/\log X\)。主项相对 \(\mathcal M\) 的系数不超过
\[
 \frac{1.001\cdot 2 e^{\gamma_E} d_1d_2}{.075^3}\,
       \frac{\kappa}{r(1-\alpha)}
\]
加上可求和的统一 \(o(1)/r\)。强制五支用 \(r=1,\alpha=0\) 的数值，因为轮模和幅宽抵消已吸收 5。只保留 \(t\) 原粗时公式乘 5。以 \(2e^{\gamma_E}<6\) 放宽。无五支 Mertens 给
\[
 \sum_{Z<r<\sqrt X,\ r\ {\rm prime}}\frac1r
 \longrightarrow \log\left(\frac1{2\kappa}\right)<40 .
\]
用 \(1/(1-\alpha)\le2\) 合并时，含 \(r=1\) 的总倍数至多 \(81\)。平方自由与高上权都在同一点使用。[有理预算](Chen39CaiPrimeCoupling.lean)

这证明用 \(\vartheta(t)/\log X\) 和 \(\mathbf1_{\Omega(h)\le2}\) 乘回原评分后，整个得分至多 \(4\cdot10^{-12}\mathcal M\log X\)。强制五支若改乘 \(\vartheta(s)/\log X\)，可用同一计数上界乘以逐点系数 4。原 \(.0083\) 的下界系数无法原值继承，六标剪裁后的 \(.0013434375\) 亦然。事实上，任一已有 \(b\mathcal M\) 下界的该类真陈 \(P_{11}\) 右库存，至少保留 \((b-4\cdot10^{-12})\mathcal M\) 个 \(\Omega(h)>2\) 的点。若对单个 Cai 项需要绝对上界，可以用固定标签重数。因 \(m<X\) 且 \(P^-(m)\ge X^{1/13}\)，\(\Omega(m)\le12\)。每个正项或扣项以及整个 \(|W(q)|\) 均可粗放地封顶 \(250\)，所以上述同一联合上界也支付对应有界权。只乘 \(\vartheta(t)\) 时，可用 \(t\) 为真素母变量，原 Farey–Brun 低权及高根 \(6,4\) 给 \(\#\{q:t\text{ 素}\}<.13\mathcal M\)。这个上界仍大于原正余量。[原 \(.13\) 同尺度比较](Chen39OddMaxBands.md#同一六根与-selberg-上筛)

## 真正原窗的边际反例

取 \(X=96397,n=144796\)。原 \(J_X=(80330,84347]\)，选中轮模是 \(347\bmod1050\)。下表两点在同一 \(n\) 上，且是同一个右库存的有限子集。

| \(q\) | \(q+2\) | \(q+6\) | \((q+8)/5\) | \((p,p+2)\) |
| ---: | ---: | ---: | ---: | ---: |
| 81197 素 | 81199 素 | 81203 素 | \(109\cdot149\) | \(63599,63601\) 均素 |
| 84347 素 | 84349 素 | \(67\cdot1259\) | 16871 素 | \(60449,61\cdot991\)，前者素 |

两点的 \(q+8\) 均恰有一个 5，每点的全乘积都平方自由，去 5 后至少 61 粗。实际的两个 \(p=n-q\) 都是真陈。两点 \(m\) 为素且 \(t\) 因子数不超过 11，故各有 \(W(q)=4\)。两个边际上的评分均严格为正，交集得分为零。Lean 4.36.0 严格复编核对原目标、原轮、原窗、\(q,q+2,p\) 真素、\(p+2\) 的 \(P_2\)、两项右测试、空交集和两个实数评分。公理审计只有标准三项。[可复验的实际两点](Chen39CaiPrimeCoupling.lean)

## 官仓和已有物理模块的边界

- **GrhWindowsCenteredPrime** 的冻结签名接受全字符 GRH，正文直接使用固定模 PNT。结论是每个给定约化类的 \((X/3,2X/3)\) 至少一枚素数。**GrhProgressionError** 给单个素母变量的算术级数误差。**Chen39PhysicalPrimeAP.uniform_row** 进一步核验真实物理端点平移 \(+6\) 后，一个真素母变量在固定轮模的统一质量，允许长度尺变为 \(X/r\)。这三条可结算单素母行。[官仓单素窗](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/GrhWindowsCenteredPrime.lean#L6) · [官仓进程误差](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01bfbd42f7b68b42a969c7418fbecd3adcf72391/lean/Conjectures/Goldbach/GrhProgressionError.lean#L3897) · [本地真实端点](../Chen39PhysicalPrimeAP.lean#L65)
- **PandingEndpointBound.pan_conv_bv** 对未平移的 \(\alpha*\mathbf1_{\rm prime}\) 提供字符范数均值。它允许 \(|\alpha|\le1\) 在前缀变量上变化，素坐标必须在 \([L,U]\) 且 \(L\ge x^{1/8}/2,\ U\le L(1+\log^{-20}x)\)。这一输入可以支撑带一个自由素坐标的乘积母列。随同一自由余素变化的 \(\vartheta(rs-2)\vartheta(rs+4)\) 还需另证。**actual_reverse_stock_upper** 允许任意保留谓词，结论是固定一低两高库存的上界，并要求原行上权和两块模数预算。[官仓卷积 BV](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/PandingEndpointBound.lean#L762) · [真实逆向三素积上界](../normal-sol/Chen39TripleBVReverseSieve.lean#L73)
- **UnconditionalShort** 给移位素数短除数权的主项。对真正素的 \(t\asymp X\)，\(-\sum_{d\mid t,\,d\le X^{1/3}}\mu(d)\log d=0\)，完整 von Mangoldt 权来自长端的 \(d=t\)。**Task71981…** 则用 Chebyshev 给有限小截止下按 \(p^2\) 倍数移动的二素相关上界。**RatiosUniformPrimePairs** 的冻结结论接受比值误差与全字符 GRH。即便给出普通差六二素渐近，指定原轮的第三个真素及其他低根仍需同点控制。[短除数相关](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01bfbd42f7b68b42a969c7418fbecd3adcf72391/lean/Conjectures/TwinPrimes/UnconditionalShort.lean#L10957) · [小截止相关上界](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Task71981b7ae1000671a947a983.lean#L94) · [比值假设的独立核验](Chen39GapSixLiveAudit.md)
- **relative_true_prime_q_p2** 在实际右窗给真 \(q\) 及平方自由 \(q+6\) 至多两因子，另有 \(q+2\) 和剥五商的有限因子预算。固定五余素路径保留 \(s\) 真素并给 \(q+6\) 至多三因子。两条供给各自可接左陈转移，交集仍需独立下界。[真 \(q\) 的逐目标 \(P_2\) 供给](../../tools/Chen39PrimeQForwardP2.lean#L97) · [固定五余素支持与左陈转移](../../tools/Chen39CofactorChenCore.lean#L26)

本轮无条件结算了两个零项、实际物理转写、同点联合上界及边际反例。证明真差六和 \(h\) 为 \(P_2\) 仍需正的、按同一 \(q\) 计的联合下界。保留六标而放弃真素测试时，缺的是 \(\sum_q\vartheta(q)W(q)U_6(q+6)\) 的单边界。
