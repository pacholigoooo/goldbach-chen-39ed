# 39ed B 支的中心同点相关

## 官仓与同一个下标

这份核对使用提交 `75740829da384ed4c35c28b6f2798fcf17ae2e19` 的 `Task83b0918ec06adfbe3b67046d`。令 \(\vartheta_*(n)=\mathbf1_{n\text{ 真素}}\log n\)。在 \(u=5k+r\)、\(1\le r\le4\) 上，中心的两个权是
\[
 \vartheta_*(5k+r),\qquad \vartheta_*(25k+5r-2).
\]
模 25 的偏移依次为 \(3,8,13,18\)，都约化。限制 \(u\equiv5\pmod6\) 后，\(k\equiv r+1\pmod6\)，令 \(k=6j+r+1\) 即给两列 \((30,6r+5)\)、\((150,30r+23)\)。在已选的模 210 两行，相同 \(j\) 直接给 \((210,131/191)\)、\((1050,653/953)\)。模五零行只可能贡献 \((u,5u-2)=(5,23)\)。若先不限制 \(u\bmod6\)，还要保留 \((3,13)\)，它在原题 \(16\bmod30\) 行的小端已付过一次。[同一点、端点和真素权](Chen39CenterAP83SameIndex.lean) [固定提交源码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75740829da384ed4c35c28b6f2798fcf17ae2e19/lean/Conjectures/Cuts/Task83b0918ec06adfbe3b67046d.lean)

把 \(qj+b\in(L,U]\) 转为下标窗时，端点分别是 \((L+q-b)/q\)、\((U+q-b)/q\) 的自然数除法，并取左闭右开。该公式保留下端低于偏移时的 \(j=0\)。原物理 \(u\) 窗一旦固定，两列使用完全相同的下标窗。固定余类的加法投影含两个频率下标，各自投影再相乘有 \(1/m^2\)。对全部余类均匀求和才能消掉非对角频率。指定物理轮或随 \(n\) 加权时，这一步不能直接使用。[窗口重排](Chen39CenterAP83SameIndex.lean) [两频率投影](Chen39CoreTwoFrequency.lean)

## 固定零滞后的小弧

令 \(J=(K_0,K_1]\cap\mathbb N\)、\(H=K_1-K_0\)，并让 \(A(t),B(t)\) 分别为两列在 \(J\) 上以 \(e(jt)\) 写成的多项式。目标权和正是 \(\int_0^1 A(t)\overline{B(t)}\,dt\)。若从物理变量频谱出发，该乘积对应 \(e(-2\beta)F(5\beta)\overline{G(\beta)}\)。实际窗取 \(K_0,K_1,H\asymp X\)。两个物理模的前缀参数取 \(N=qK_i\)，因此 \(N/q=K_i\)。将 \(Q\) 取为四个前缀各自分母上界的最大值，分割宽度取 \(Q/K_0\)，便可在同一个小弧上调用 `MinorSupInput`。在官仓 `uniform_of_grh` 的入口下，每列的窗差有 \(O(H/\log^4 X)\) 的小弧上界。[共同小弧的严格接口](Chen39Center83SmallArcs.lean)

已编加性大筛还给出同一任意平移 \(\beta\) 的采样估计
\[
 2\sum_{d\le R}\sum_{c\bmod d}^{*}
 \left|A(c/d+\beta)\overline{B(c/d+\beta)}\right|
 \le (\pi H+R^2)(E_A+E_B),\qquad
 E_A=\sum_{j\in J}|\vartheta_*(qj+b)|^2
\]
并对 \(B\) 同样定义能量。这里加性大筛的模 \(d\) 与物理模 \(q\) 无关，系数的相位平移保持其平方能量。这个预算控制绝对值。归一到 \(R^2\asymp H\) 时，它仍是独立能量的量级。[混合大筛推论](Chen39Center83SmallArcs.lean)

对固定约化物理模，每列全弧能量由素数级数和分部求和给 \(\sim(q/\varphi(q))\,H\log X\)。在主弧 \(c/d+\beta\) 上，把 \(j\) 按模 \(d\) 分行。主系数在 \(d\) 平方自由且 \((d,q)=1\) 时是
\[
 \frac{q}{\varphi(q)}\frac{\mu(d)}{\varphi(d)}e(cz/d),
 \qquad qz+b\equiv0\pmod d.
\]
其余分母的主系数为零，因为约分后的加法特征在完整的末级陪集上求和为零。逐弧误差为 \(O(\sqrt X\,Q^2\log^2X)\)。平方能量的主项合计 \(O(H\log Q)\)，用到 \(\sum_{d\le Q}1/\varphi(d)\ll\log Q\)。误差平方积分是 \(O(Q^7\log^4X)\)。因此两列小弧能量各仍在 \(H\log X\) 级，分开控制无法支付固定零滞后所需的 \(H\) 级余量。中心窄窗内换用 Mangoldt 权的素数幂污染在任意弧上为 \(O(X^{3/4}\log^2 X)=o(H)\)，由幂次点平方质量 \(O(\sqrt X\log^3 X)\) 与另一列的 \(O(X\log X)\) 做 Cauchy 得到。[级数误差入口](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/GrhProgressionError.lean)

两列的根之差等于 \(-2\) 乘以模 \(d\) 的单位，故主弧实部为 \(\sigma_W H+o(H)\)，其中 \(W\) 为第一个物理模，第二个是 \(5W\)，而
\[
 \sigma_W=\frac{5W^2}{\varphi(W)\varphi(5W)}
 \prod_{\ell\nmid5W}\left(1+\frac{c_\ell(2)}{(\ell-1)^2}\right).
\]
单弧误差在乘积积分的总量是 \(O(\sqrt X\,Q^5\log^2 X+Q^7\log^4 X)\)。两列共用同一个几何窗核，截断其平方积分损失 \(O(H/Q)\)。要得到同点的正线性质量，仍需在 \(h=0\) 给 \(\operatorname{Re}\int_{\mathfrak m}A\overline B\ge-(\sigma_W-\eta)H+o(H)\) 的某个 \(\eta>0\)。等价地，要求共同小弧上的差平方至多两列自能量之和加 \(2(\sigma_W-\eta)H+o(H)\)。移动滞后的均方只控制坏滞后的数量。另有实际双线性上筛把小弧绝对预算压到 \(O(H\sigma_W)\)，以及对共同零频的两尺度残差核验。[差平方的严格等价式](Chen39Center83SmallArcs.lean) [移动滞后](../Chen39OfficialMixedPrimeShifts.lean) [实际上筛与两尺度核验](Chen39CoreTwoFrequencyAudit.md)

## 短除数与可支付的小余因子

下面用 \(W=30\) 的四个约化行或 \(W=210\) 的两个已选行。写 \(u=Wj+a,\ v=5u-2\)，端点 \(u_i=WK_i+a,\ v_i=5u_i-2\)，取 \(D=\lfloor\sqrt X/\log^5X\rfloor\)。用 \(\vartheta_*(u)\) 乘有限恒等式
\[
 \Lambda(v)=\sum_{\substack{d\mid v\\d\le D}}\mu(d)\log(v/d)
   +\sum_{\substack{m\mid v\\m>1,\ v/m>D}}\mu(v/m)\log m.
\]
\(m=1\) 的权恰为零。最终把第二个 \(\Lambda\) 换成 \(\vartheta_*\) 的总权误差为 \(O(\sqrt X\log^3X)\)。整个分解一直保留真 \(u\) 和同一个 \(v\)。[有限反转和分账](Chen39CenterReverseBudget.lean)

对短半边，\(d\mid v\) 强制 \((d,W)=1\)，且在 \(u\equiv a\pmod W\) 内选中模 \(Wd\) 的唯一约化类。因为 \(5u\equiv2\pmod d\)，这个类对奇数 \(d\) 约化。逐模级数误差乘 \(\log(v/d)\) 并分部求和，共付 \(O(D\sqrt X\log^3X)=o(H)\)。短项主部于是为
\[
 \frac{WH}{\varphi(W)}
 \left(
 \frac{\int_{u_0}^{u_1}\log(5x-2)\,dx}{WH}
   \sum_{\substack{d\le D\\(d,W)=1}}\frac{\mu(d)}{\varphi(d)}
 -\sum_{\substack{d\le D\\(d,W)=1}}\frac{\mu(d)\log d}{\varphi(d)}
 \right).
\]
令 \(G_W(s)=\zeta(1+s)\sum_{(d,W)=1}\mu(d)/(\varphi(d)d^s)\)。对 \(\ell\nmid W\) 的局部因子是 \((1-\ell^{-s}/(\ell-1))/(1-\ell^{-1-s})\)，其 Dirichlet 系数在 \(\operatorname{Re}s\ge-1/4\) 绝对可和。记其系数为 \(g_W\)，则限制后的 \(\mu/\varphi\) 是 \(g_W\) 与 \(\mu(n)/n\) 的卷积。从 \(\sum_{n\le x}\mu(n)\ll x e^{-c\sqrt{\log x}}\) 分部求和，再把卷积按 \(g_W\) 的变量是否超过 \(\sqrt D\) 拆开，得到第一项的 \(\mu/\varphi\) 和为 \(O(e^{-c'\sqrt{\log D}})\)。同样的速率允许在 \(s=0\) 按对数权求导，第二项带负号趋于 \(G_W(0)\)。计算 Euler 因子得 \(G_W(0)=(W/\varphi(W))\prod_{\ell\nmid W}(1-(\ell-1)^{-2})\)。因此短半边单独已经有带真左素权的正主项 \(H\sigma_W+o(H)\)。[级数误差](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/GrhProgressionError.lean) [Lee–Leong 的 Mertens 界](https://arxiv.org/abs/2208.06141)

同一短主项也有无条件的纸面版本。取 \(D=\lfloor\sqrt X/\log^b X\rfloor\)，其中固定的 \(b\) 足够大。Bombieri–Vinogradov 对模 \(Wd\) 的前缀误差绝对和给 \(O(X/\log^4 X)\)，再付分部求和的 \(O(\log X)\)。每个模把 \(\Lambda\) 换回真素权的误差至多 \(O(\sqrt X\log^2 X)\)，累加并乘 \(O(\log X)\) 后仍为 \(o(H)\)。有限反向余因子的估计只需固定模素数定理。从官仓逐模入口可取 \(b=5\)，从通常的 Bombieri–Vinogradov 入口则保留它给出的固定对数指数。[Bombieri 原论文](https://doi.org/10.1112/S0025579300005313)

反转后，固定 \(m>1\) 的实际内和是
\[
 T_m=\sum_{\substack{d>D,\ v_0<md\le v_1\\md\equiv5a-2\ (5W)}}\mu(d)\,
                  \vartheta_*((md+2)/5).
\]
条件强制 \((m,5W)=1\)。取 \(d_0\equiv(5a-2)m^{-1}\pmod{5W}\)，令 \(d=d_0+5Wj\)，此时 \((md+2)/5=mWj+(md_0+2)/5\)，是模 \(mW\) 的约化行。在固定 \(m\) 上，丢去 \(d>D\) 的截断只会增大绝对值上界。级数上界给
\[
 T_m\ \ge -\frac{W}{\varphi(W)}\,\frac{H}{\varphi(m)}-o(H).
\]
这可以同时支付任何指定的固定有限组。用 \(\log m\le(7/10)\lceil\log_2m\rceil\) 的有理估算，Lean 核验以下两条预算。

| 物理模 \(W\) | 已付的余因子 \(m\le B\) | \(\sum\log m/\varphi(m)\) 上界 | 扣费后线性系数下界 |
| --- | --- | --- | --- |
| 30 | 101 | \(49/16\) | \(65/64\) |
| 210 | 293 | \(31/8\) | \(133/128\) |

主项下界使用 \(\prod_{\ell\ge7}(1-(\ell-1)^{-2})\ge8/9\) 及 \(\prod_{\ell\ge11}(1-(\ell-1)^{-2})\ge47/50\)。两者只需把素数和放宽到所有偶数分母，再用平方倒数积分上界。设
\[
 L_{D,B}=\sum_{\substack{B<m\le\lfloor v_1/(D+1)\rfloor\\(m,5W)=1}}\log m\,T_m .
\]
在这些物理窗、所有足够大 \(X\) 上，由短主项与有限费用得到精确的剩余目标
\[
 \sum_{j\in J}\vartheta_*(Wj+a)\vartheta_*(5Wj+5a-2)
 \ \ge H+L_{D,B}.
\]
所以只需 \(L_{D,B}\ge-(1-\eta)H\) 就能给真中心同点质量 \(\ge\eta H\)。余项的首个可能 \(m\) 分别为 103 和 299，末端精确为 \(\lfloor v_1/(D+1)\rfloor\)。这里仍缺的是这个混合 \(\mu\) 与真素权的有号下界。官仓小弧或独立的大筛能量目前均未提供该尾项。冻题还要求真左陈及 B 支额外右条件在同一 \(u\) 上成立。[整窗重排与有理费用证书](Chen39CenterReverseBudget.lean)

共同小弧与反向余项的 Lean 文件以 `autoImplicit=false`、`warningAsError=true` 复编。导入时将 `.center83-build` 和 `.center83-build/imports` 放在工程 `LEAN_PATH` 前面，后者含固定提交与加性大筛的已编依赖。同点换元、两频率和零频模块的产物在 `.triple-switch-build`。共同小弧日志 反向余项日志
