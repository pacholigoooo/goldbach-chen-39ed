# 39ed 的同标签联合差与 A 未命中集

令 \(L=\log X,\ J=1+\log L\)。固定困难 \(n\equiv16\bmod30\) 的相容轮 \(210\mid W\)、原窗 \(p=5w-2\in(X/2,X]\)、\(v=5u-2\in(5X/6,7X/8]\)、\(p+v=n\)。目标属于原窗 \(H_X=(X+\lfloor X/2\rfloor,2X]\cap(16+30\mathbb Z)\)。令 \(\mathcal T\) 为 \(L^{40}<t\le X^\kappa\) 内的素数，\(0<\kappa<.01\) 固定且在原谱适用范围内。每个右端仍使用真实最小伴随 \(t\in\mathcal T\)。令 \(C(x)\) 为按重数定义的真陈指示，\(x\le1\) 时为零。令 \(\mathcal A\subset\{a\le2X:a\equiv17\bmod30,\ C(a)C(a+6)=1\}\)，\(m_A=|\mathcal A|\)，\(A_0(n)=\sum_{a\in\mathcal A}C(n-a)\)，\(E_A=\{n\in H_X:A_0(n)=0\}\)。可取完整 A 右族。[原窗和实际 A 子族](Chen39AUnhitCrossDebit.md#真实-b-正权在-a-命中目标上的上界)

## 在同一组格上只扣真实正权

以下各量按原 \((n,t)\) 独立计。\(P_\pm\) 为真实 \(p,w\) 均为素数时对原 \(B_{\pm,t}\) 的正权卷积，\(\Delta=P_+-P_-\)。\(T_B\) 为最终的真实 B 正权 \(\log u\log v\)，要求 \(p,w,u,v,v+6,(v+8)/t\) 都是真的素数，并保留原窗、\(v+8\) 及最小标签。\(T_B>0\) 给出真实冻结见证，因为 \(p+2=5w,\ v+2=5u,\ v+8=t((v+8)/t)\)。令 \(R=J_{\rm rest}-P_{\rm pow}\) 为原中心恢复余量，恒有 \(T_B=\Delta+R\)。[原中心恢复的逐标签权](Chen39RightSignedModel.md#同一目标二择及幂次例外)

对 \(K=6,7\) 各取同一 \(D_s=X^{.03}\) 及《精确截点》末节相应的完整表示，记
\[
 F_K=W_+-W_--Q_K^*-\bigl(f_K+1.1\cdot10^{-9}\bigr)Z_\Sigma .
\]
这里 \(W_\pm=V_\pm+C_K Z_\pm\) 随 \(K\) 取本来的常数。在固定的任意 \(\mathcal E\subset H_X\)、\(M_{\mathcal E}\asymp X^{1-\eta}\) 上，原不等式对任意格子集都成立且误差在选择前一致为 \(o(M_{\mathcal E}X/L^4)\)，沿用项目 Dirichlet GRH。取子集 \(\{F_K>2\Delta\}\) 即得
\[
 \sum_{n\in\mathcal E,t} (F_K(n,t)-2\Delta(n,t))_+
 \le e_K(\mathcal E)=o(M_{\mathcal E}X/L^4).                         \tag{1}
\]
因此可逐格选 \(F=F_K\)，也可选 \(F=\max(F_6,F_7)\)，后一情形用 \(e_6+e_7\)。这里先在各自完整的恒等式内形成 \(F_K\)，再选整项。所有负项仍用定义它们的 \(D_s=X^{.03}\) 和原正负两臂。另一个 \(D_s=X^{.06}\) 结果不进入此处。[全局新账的原充分条件](../Chen39ExactDivisorFrontier.md#同一截点下两条真实右臂的差)

任取 \(\mathcal S\subset\mathcal E\times\mathcal T\)，写 \(\mathcal S_0=\mathcal S\cap(E_A\times\mathcal T)\)、\(\mathcal S_A=\mathcal S\setminus\mathcal S_0\)。记 \(e_F=e_K\) 或 \(e_6+e_7\)。有
\[
 F(\mathcal S_0)\ge F(\mathcal S)-2\sum_{(n,t)\in\mathcal S_A}\Delta(n,t)_+
      -e_F(\mathcal E)
 \ge F(\mathcal S)-2 P_+(\mathcal S_A)-e_F(\mathcal E).                \tag{2}
\]
这是 \(F(\mathcal S_A)\le2\Delta(\mathcal S_A)+e_F\) 的直接应用。若两边 \(F\) 换成 \(F_+\)，用同一证明。被删格上的 \(Q_K^*,Z_+,Z_-\) 均已包含在 (1)，其单独的符号或大小无需另估。所有求和仍用 \(\mathcal S\) 内的实际 \(t\)。

## 逐标签的实际交叉预算

对每个真实标签 \(t\)，有无条件估计
\[
 \sum_{n\in H_X}A_0(n)P_{+,t}(n)
 +\sum_{n\in H_X}A_0(n)T_{B,t}(n)
 \ll_W \frac{m_A X^2 J}{tL^6}.                                     \tag{3}
\]
故若 \(D_A\) 是 \(P_+(\mathcal S_A)\) 或 \(T_B(\mathcal S_A)\)，可取
\[
 D_A\ll_W \frac{m_A X^2 J}{L^6}\sum_{t\in\pi_t(\mathcal S_A)}\frac1t . \tag{4}
\]
这里 \(\pi_t(\mathcal S_A)\) 仅取实际出现于被删格的标签。旧总界来自把该倒数和换成 \(O(J)\)。

固定 \(a,v\) 后，B 左端 \(p,w\) 真素，A 左端 \(p+h\) 真陈，其中 \(h=v-a\equiv6\bmod30\)。沿以前四根证明，省去 \(w\) 的半素标签，给 \(p+h+2\) 留至多一个小真素标签，左端交叉数为 \(O_W(XJ C_4(h)/L^4+X^{.6})\)。其中 \(C_4(h)=\prod_{\ell\ge17,\,\ell\,\mathrm{prime},\,\ell\mid h(h-2)(h+2)}(1-1/\ell)^{-2}\)。\(h=6\) 也合法，四个整数根仍异。若另把小端见证 \(a=5\) 加入 A 删除条件，则 \(h\equiv18\bmod30\)，同一证明适用，右边 \(m_A\) 加一。[原四根交叉计数](Chen39AUnhitCrossDebit.md#固定一个-a-右端和一个-b-正点)

设 \(B_{0,t}(v)\) 是 \(T_B\) 的实际右权。对 \(j\in\{+,0\}\)、任意平方自由 \(d\le X^{1/8}\) 且其素因子在 \([17,Y]\)，\(Y=\exp(L/J^4)\)，以及任意 \(c\bmod d\)，有
\[
 \sum_{v\equiv c\bmod d} B_{j,t}(v)
 \ll_W \frac{Xg(d)^4}{[d,t]L^2}+X^{.75},
 \qquad g(d)=\prod_{\ell\mid d}(1-1/\ell)^{-1}.                      \tag{5}
\]
对正臂固定升序中心的前两因子之积 \(k_0\)，有 \((k_0,d)=1,\ t\nmid k_0\) 且 \(\sum_{k_0}1/k_0\ll1\)。末一真素、\(u,v+6,(v+8)/t\) 在模 \([5W,k_0,d,t]\) 上作四根筛，主项乘 \(\log u\log v\ll L^2\)。右端 \(v\) 自身是真素的 \(j=0\) 情形直接取 \(k_0=1\)，筛同四根。进程步长至多 \(O_W(X^{2/3+1/8+\kappa})<X\)，覆盖行数的取整可吸收。筛限 \(X^{1/200000}\) 的逐行余项为 \(O(X^{4128/200000})\)，至多 \(O(X^{2/3})\) 行，足以给 (5)。[原正臂的实际排序倒数和](Chen39AUnhitCrossDebit.md#在真实-b-正库上支付碰根) · [已验有限进程上筛](../../tools/ChenEightSieve39.lean#L278)

在 \(C_4(v-a)\) 展开细分 \(\ell\le Y\)，\(\ell>Y\) 的局部乘积统一为 \(1+O(L/Y)\)。小 \(d\le X^{1/8}\) 的碰根 \(v\) 至多 \(3^{\omega(d)}\) 类。将 (5) 的 \([d,t]^{-1}\) 写为 \((d,t)/(dt)\)，得到有界的 Euler 和
\[
 \sum_{\substack{d\ {\rm squarefree}\\\ell\mid d\Rightarrow\ell\ge17}}
 \frac{\gamma(d)3^{\omega(d)} g(d)^4(d,t)}{d}\ll1,\quad
 \gamma(\ell)=g(\ell)^2-1 .
\]
普通单素修正为 \(O(\ell^{-2})\)，仅 \(\ell=t\) 一项是 \(O(1/t)\)。\(d>X^{1/8}\) 的 Rankin 半次尾逐 \(v-a\) 为 \(X^{-1/16+o(1)}\)，因为碰根整数非零且 \(O(X^3)\)，其不同素因子的 \(\ell^{-1/2}\) 和为 \(O(\sqrt L)\)。小 \(d\) 的取整只乘 \(L^{O(1)}\)，而 \(\kappa<.01\) 足以吸收进 \(X/(tL^2)\)。因此 \(\sum_v B_{j,t}(v)C_4(v-a)\ll_W X/(tL^2)\)。回乘固定 \((a,v)\) 的左端费用得 (3)。同一个 \(v\) 永远使用同一个真实 \(t\)。

## 同一 u 的 A 右端可从恢复余项精确剥离

用固定右掩码 \(\chi(v)=\mathbf1_{v-6\in\mathcal A}\)。\(\chi=1\) 时，\(v=(v-6)+6\) 是真陈，尤其是真素，所以 \(B_{+,t}=B_{-,t}=0\) 于该点。所有 \(V_\pm,Z_\pm,Q_K^*\) 都与原实际 \(B_{\pm,t}\) 配对，故无须改变这些权的表示。将实际中心恢复恒等式按 \(\chi\) 拆开，在 \(\chi=1\) 的点上 \(R\) 恰等于 \(T_B\) 的对应正权 \(T_B^\chi\)，包括 \(d=1\) 给出的原 \(\log v\)。定义
\[
 R^\circ=R-T_B^\chi,\qquad \Delta+R^\circ=T_B-T_B^\chi\ge0.          \tag{6}
\]
如果 \(n\in E_A\) 且 \(\chi(v)=1\)，就有 \(C(p+6)=0\)，因为 \(n-(v-6)=p+6\)。这一掩码条件只涉及真 A 右端。它允许实际 B 成功留在 \(E_A\)。

在所有原目标、原标签上，尚可不依 \(m_A\) 支付这部分完整质量。记
\[
 \mathfrak B_8(n)=
 \prod_{\substack{\ell\ge17,\ \ell\ {\rm prime}\\
       \ell\mid \prod_{c\in D}(n-c)}} (1-1/\ell)^{-2},
 \qquad D=\{6,4,2,0,-2,-4,-6,-8,-10\}.
\]
逐目标逐标签有
\[
 T_{B,t}^\chi(n)\ll_W \frac{XJ}{t L^6}\mathfrak B_8(n)+X^{1/8},
 \qquad
 \sum_t T_{B,t}^\chi(n)\ll_W \frac{XJ^4}{L^6}=o(X/L^4).              \tag{7}
\]
在 \(v\) 坐标，六个右端根是 \(0,-2,6,-6,4,-8\)。它们依次对应 \(v,u,v-6,v+6,v-4,v+8\)，其中 \(v-4=(v-6)+2\) 为真 \(P_2\)，\(v+8\) 仍保留原真实标签 \(t\) 和真素商。\(p,w\) 给两个移动根 \(n,n+2\)。对每个 \(\ell\ge17\)，六个固定根互异，两个移动根也不同，因此最多损失两个根。发生碰根当且仅当 \(n\bmod\ell\) 落入 \(D\bmod\ell\)。商的根在所标素数以外不变。

给 \(v-4\) 的小最小素因子一个实际标签 \(r\le X^{1/32}\)，超过阈值或 \(v-4\) 为素时取 1。非平凡 \(r=t\) 会使 \(t\mid12\)，故不可能。CRT 行步长含 \(tr\)，跳过 \(t,r\) 和有限轮模素数。所有实际素数与真素商均通过固定小幂筛。每行八根上盖 \(O_W(X\mathfrak B_8(n)/(trL^8)+X^{1/16})\)。乘原权的 \(O(L^2)\) 后按真实 \(r\) 求和，倒数和为 \(O(J)\)，取整小于 \(X^{1/8}\)。因 \(\prod_{c\in D}(n-c)\) 是非零 \(O(X^9)\) 整数，Mertens 与 \(\ell>\log X\) 的尾给 \(\mathfrak B_8(n)\ll J^2\)。标签的倒数和为 \(O(J)\)，取整合计也可吸收进 (7)。这个上筛只要求真 B 和同 \(u\) 的真 A **右端**，无需假设另一条 A 左端成功。[完整 A/B 同点成功的原十根估计](Chen39HardUnion.md#不设幂粗条件的同点重叠上界) · [八根有限进程上筛](../../tools/ChenEightSieve39.lean#L278)

所以可在待估的 \(R^\circ\) 中统一去掉 \(\chi\) 右端，先前的 \(F_K\) 完全保留。这个同 \(u\) 子库即使在完整 A 的 \(E_A\) 上也不含所需主量。若已有实际正例，\(T_B^\chi\) 可以单独加入真实命中。

## 一个联合正下界的测试式

令 \(r^\circ(n,t)\) 为任一对 \(R^\circ\) 的单侧估计，在同一格族上满足 \(\sum(r^\circ-R^\circ)_+\le e_R\)。取一次联合测试
\[
 \Phi(n,t)=[F(n,t)+2r^\circ(n,t)]_+ + 2T_B^\chi(n,t).
\]
由 (1)、(6) 和正部单调性，\((\Phi-2T_B)_+\) 的总和至多 \(e_F+2e_R\)。因此
\[
 2T_B(\mathcal S_0)\ge
 \sum_{(n,t)\in\mathcal S}\Phi(n,t)
 -2T_B(\mathcal S_A)-e_F-2e_R .                                   \tag{8}
\]
这里交叉费 \(T_B(\mathcal S_A)\) 直接用 (3)–(4)，无需再给 A 命中格的中心有号余量一条上界。也可以按 (7) 忽略 \(\Phi\) 中的 \(T_B^\chi\)，其总量为 \(o(M_{\mathcal E}X/L^4)\)。式 (8) 只要求留下的格有联合正量。正部可逐标签取，减少某些标签的负净值侵蚀同一目标的另一条真命中。任意一个 \(\Phi\) 下界、对 \(r^\circ\) 的真实单侧误差、和 \(\mathcal S_0\) 均须在同一批原格成立。

在相容物理窗上还有 \(T_{B,t}(n),P_{+,t}(n)\ll_W X\mathfrak B_6(n)/(tL^4)+X^{.75}\)，其中 \(\mathfrak B_6(n)=\prod_{\ell\ge17,\,\ell\,\mathrm{prime},\,\ell\mid n(n+2)(n+4)(n+6)(n+8)(n+10)}(1-1/\ell)^{-2}\)。理由是六根 \(0,-2,-6,-8,n,n+2\)，对 \(P_+\) 固定 \(k_0\) 并沿 (5)，对 \(T_B\) 直接取 \(k_0=1\)。因此若记删去的目标数为 \(h\)，两种正权交叉费用也都至多
\[
 O_W\!\left(\frac{X}{L^4}
       \sum_{n\in\pi_n(\mathcal S_A)}\mathfrak B_6(n)
          \sum_{t:(n,t)\in\mathcal S_A}\frac1t
       +h X^{.77}\right).
\]
可与 (4) 取小值。这里 \(\mathfrak B_6(n)\ll J^2\)，且 \(\sum_{n\in H_X}\mathfrak B_6(n)^2\ll X\)。后者将平方乘积按平方自由除数展开，每个素数至多六个 \(n\) 根，\(X/d\) 项由绝对收敛 Euler 积支付，取整项只乘 \(L^{O(1)}\)。若 (8) 右下界为 \(D>0\)，则不同的 A 未命中真 B 目标数至少
\[
 \gg_W \max\left( \frac{DL^4}{XJ^3},\ 
                  \frac{D^2L^8}{X^3J^2} \right),
\]
分别用逐目标容量和真 \(T_B\) 二阶矩。这只需检验一个联合下界，并无需求把 \(W_+/W_-\) 与 \(Q_K^*\) 分别卡进前稿的两个常数门槛。现有输入仍缺对剩余联合测试的正比例下界。

## 有限整数校验

取 \(X=6231,v=5303,u=1061,t=47,\ (v+8)/t=113\)，\(\mathcal A=\{5297\}\)。\(v-6=5297\) 和 \(v=5303\) 都是真陈，伴随为 \(5299=7\cdot757\)、\(5305=5\cdot1061\)。\(v+6=5309\) 也是真陈，伴随为 \(5311=47\cdot113\)。同一右端配 \(p=4703,w=941,n=10006\) 给真 B，相应 \(p+6=4709=17\cdot277\)，所以落在这个实际 A 子族的未命中集。配 \(p=5303,w=1061,n=10606\) 仍是真 B，此时 \(p+6=5309\) 给同一 \(u\) 的 A 命中。两组都在原物理窗。例中的 \(t\) 仅用于检验精确支撑，渐近估计使用原标签带。整数上另复跑了两套整项选最大值、正部、真实删格预算的有限代数检查。以上解析估计为纸面推导。
