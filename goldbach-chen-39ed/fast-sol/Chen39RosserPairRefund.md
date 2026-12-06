# 同一个左端的双标记把粗筛截点推过四分之一

仍用 39ed 困难 B 行的原物理窗、\(p=5w-2\) 真素指示 \(P_0\)、原目标 \(i+j=k(n)\) 和真实非负右库 \(B=B_+\) 或 \(B_-\)。也允许右变量上预先固定的 \(0\le B\le B_++B_-\)。沿用实际双根参考 \(\mathcal Z_B\) 及完整伴随单位 \(\Xi\)。设 \(L=\log X,\ J=1+\log L\)，并记 \(S_c(w)=\mathbf1_{P^-(w)\ge X^c}\)。本文谱转移沿用原稿的 Dirichlet GRH，实际四标记上界是无条件的。[原两根参考、真实右库和单标记上界](../Chen39RosserLeast.md)

任给固定 \(\kappa>0\)，可以选足够小的固定 \(0<\varepsilon\le1/20\) 和固定 \(\eta>0\)。令

$$
\theta=\frac12-\frac{\varepsilon^3}{10000},\qquad
a=\frac{\theta}{4+\varepsilon},\qquad
b=\frac14+\frac{\varepsilon^3}{10000}.
\tag{1}
$$

对任意原目标集 \(|E|\asymp X^{1-\eta}\) 若 \(\mathcal Z_B(E)\ge\kappa\Xi(E)\)，则在所有充分大的 \(X\) 上有

$$
\sum_{n\in E}((P_0 S_b)*B)(k(n))
\ \ge\ \frac{\varepsilon^3}{32}\mathcal Z_B(E).
\tag{2}
$$

原窗的 \(w\ll_W X\)，故 \(b>1/4\) 保证 \(\Omega(w)\le3\)，各素因子均至少 \(X^b\)。由实际平方尾的整数上界，式 (2) 也可要求 \(w\) 平方自由。这是在同一个 \(w\) 及同一个真实右端上的计数。

## 重复命中的逐点折扣

写 \(s=\theta/a=4+\varepsilon,\ u_b=b/a\)。更一般地，下面系数计算适用于 \(4<s\le4.05\) 及 \(\theta/2\le b<\min(1/3,\theta-a)\)。称 \(X^a\le\rho<X^b\) 的不同素因子为标记。令 \(k(w)\) 数所有标记，令 \(m(w)\) 数其中指数不超过 \(\theta-3a\) 的早期标记。另记 \(P_2(w)\) 为无序不同标记对 \(\rho<\sigma\) 且 \(\log_X(\rho\sigma)\le\theta-2a\) 的个数。由于每枚标记至少为 \(X^a\)，进入 \(P_2\) 的两枚都在早期范围，而且该范围完全在 \(b\) 以下。按原除数的平方自由支撑计重，重复素因子只给一枚标记。

实际逐点不等式为

$$
S_b(w)\ \ge\ S_a(w)
\left(1-k(w)+\frac23 P_2(w)-32\,\mathbf1_{m(w)\ge4}\right).
\tag{3}
$$

若 \(k=0\) 则精确相等。若 \(k\ge1\) 且 \(m\le3\)，有 \((2/3)P_2\le(2/3)\binom m2\le k-1\)，其中恰有三枚早期标记且三对都可用时取到 2。取 (1) 时 \(a>.12\)，原窗每点最多九枚标记，故剩余情形 \(m\ge4\) 的额外正项最多 24，被 32 覆盖。点态折扣只涉及同一个 \(w\)。以非负 \(B\) 乘上该式不会改变方向。

## 双标记下权可在同一真右库上转移

以下用一维线性筛函数 \(f,F\)，Euler 常数记 \(\gamma_{\rm E}\)。记基础粗筛下系数、单标记上系数和双标记下系数为

$$
\begin{aligned}
C_0&=\frac{e^{-\gamma_{\rm E}}}{a}f(s),\\
I_1(b)&=\frac{e^{-\gamma_{\rm E}}}{a}\int_1^{u_b} F(s-x)\frac{dx}{x},\\
I_2&=\frac{e^{-\gamma_{\rm E}}}{2a}
\iint_{\substack{x,y\ge1\\x+y\le s-2}}
f(s-x-y)\frac{dx\,dy}{xy}.
\end{aligned}
\tag{4}
$$

它们分别给 \((P_0S_a)*B\) 的下界、\((P_0S_a k)*B\) 的上界和 \((P_0S_aP_2)*B\) 的下界。三者各乘同一实际 \(\mathcal Z_B(E)\)，并各许 \(o(MX/L^4)+o(\Xi(E))\) 绝对余项，\(M=|E|\)。基础权沿用原 Rosser 支撑。单标记权的支撑与原式 (6) 一致，这里保留实际的 \(F(s-x)\)。因 \(a<\theta/4\)，最早一段深度可超过 3，必须计入其真正的附加费用。[原物理谱转移及截点约定](../Chen39RosserLeast.md#从模型回到真实窗) · [线性筛函数、延迟方程与上下界](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/weighted-sieves-with-switching/986429394BA969687D48224E177E2F1C)

对双标记 \(\rho,\sigma\) 设实际幂指数 \(x_0=\log_X\rho,\ y_0=\log_X\sigma\)，在 \(w/(\rho\sigma)\) 上取截止 \(X^a\)、级 \(X^{\theta-x_0-y_0}\) 的普通 Rosser 下权。标签本身均不被筛，所以下权针对的是同一点的真实 \(S_a(w)\)。先以非负共同小素上权代替实际小素块，再夹高素指示。小素替换发生在真实指标上，每个 \(w\) 至多多花 \(\binom92\) 的倍数。乘积除数中恰好最大的两素因子是 \(\rho,\sigma\)，因此所有标签对并起来后，每个联合除数的系数仍在 \([-1,1]\)，不产生标签求和的额外次数损失。

分裂只需检查联合指数 \(S_i+\alpha_i\le\theta+o(1)\) 的 \(i\ge2\) 行。两枚按降序放在前面。第二位有 \(\alpha_2\le(1+\varepsilon)a<2a\)，且前两位和不超过 \(\theta-2a\)。第三位是余因子下权的首项，虽未受检，\(\alpha_3<a\) 和剩余筛级至少 \(X^{2a}\) 使其也满足。后面的受检项或前一项受检由普通 Rosser 条件保证。最大标签 \(<1/3\)，小素块总指数 \(o(1)\)。原分裂因此对每个 Vaughan 长边给合法的两模数，第二模数上的物理类仍固定为 \(-2\)。用 Shao–Teräväinen 命题 6.6 付实际小弧。主弧取 \(Q=X^\lambda\)，固定 \(0<\lambda<(1/2-\theta)/10\)，真素进程 GRH 误差以 \(X^{1/2+\theta+\lambda+o(1)}\) 的上确界计。对原 \(B\) 及 \(E\) 作 Bessel 配对和两根主字符反演。目标指数 \(\eta>0\) 在这些固定参数之后选择。[实际两模数的原条件](https://arxiv.org/pdf/2006.05954#page=29) · [原真窗的两根反演](../normal-sol/39ed-原光滑高壳的补弧与增长双根轮.md#主字符在小轮外的有号谱)

同一 CRT 中两枚标签给 \(1/[(\rho-1)(\sigma-1)]\)，剩余筛深介于 \(2\) 和 \(2+\varepsilon\)。一维模型在这个紧区间的一致下界，乘同一轮的 Mertens 因子，给 \(e^{-\gamma_{\rm E}} f(s-x-y)/a\)，其中 \(x=x_0/a,\ y=y_0/a\)。素数倒数的两次部分求和给 (4) 的 \(I_2\)，交换两个标签付 \(1/2\)。对角素数的倒数平方和是 \(O(X^{-a})\)。参数区间内对数差和模型误差均可用固定正幂窗口内的一致收敛处理。这里从未用深度 \(<2\) 的普通下权作正下界。

## 额外单标记费用精确等于半份双标记

写 \(t=s-x-y\)。先固定 \(x+y=s-t\)，剩余一维积分满足

$$
\frac12\int_1^{s-t-1}\frac{dx}{x(s-t-x)}
=\frac{\log(s-t-1)}{s-t},
$$

故

$$
I_2=\frac{e^{-\gamma_{\rm E}}}{a}
\int_2^{s-2} f(t)\frac{\log(s-t-1)}{s-t}\,dt.
\tag{5}
$$

为比较 \(C_0\) 与 \(I_1\)，用 \((u f(u))'=F(u-1)\) 及
\(uF(u)=2e^{\gamma_{\rm E}}+\int_2^{u-1}f(t)\,dt\) 于 \(u>3\)。在 \(C_0\) 中，超出首段 \((2/\theta)\log(s-1)\) 的附加项为

$$
\frac{e^{-\gamma_{\rm E}}}{\theta}
\int_2^{s-2} f(t)\log\frac{s-1}{t+1}\,dt.
$$

在 \(I_1\) 中，超出原单标记公式的附加项是在 \(t\in[2,s-2]\) 上积分 \(f(t)\)，乘 \(e^{-\gamma_{\rm E}}/a\) 及 \(\int_1^{s-t-1}dx/[x(s-x)]\)。该内积分为
\(\theta^{-1}a[\log(s-t-1)+\log((s-1)/(t+1))]\)。两附加项之差因此为

$$
\frac{e^{-\gamma_{\rm E}}}{\theta}\int_2^{s-2}f(t)\log(s-t-1)\,dt
=\frac12 I_2 .
\tag{6}
$$

最后一步用 \(f(t)=2e^{\gamma_{\rm E}}\log(t-1)/t\) 和 \(t\leftrightarrow s-t\) 对称化，准确地把 \(1/t\) 换成 \((s/2)/[t(s-t)]\)。计入 (3) 的双标记抵扣后，净系数精确为

$$
C_0-I_1(b)+\frac23 I_2
=\frac{2}{\theta}\log\frac{\theta-b}{b}+\frac16 I_2 .
\tag{7}
$$

实际 \(s=4+\varepsilon\) 时，以 \(t=2+v\) 及 \(\log(1+v)\ge v/(1+\varepsilon)\) 得

$$
I_2=
\frac2a\int_0^\varepsilon
\frac{\log(1+v)\log(1+\varepsilon-v)}{(2+v)(2+\varepsilon-v)}\,dv
\ \ge\
\frac{\varepsilon^3}{3a(2+\varepsilon)^2(1+\varepsilon)^2}
\ \ge\ \frac{\varepsilon^3}{2}.
\tag{8}
$$

对 (1)，从 \(b=\theta/2\) 到新 \(b\) 的距离是 \(3\varepsilon^3/20000\)。在该区间，对 \(b\) 的导数绝对值 \(2/[b(\theta-b)]<40\)，故 (7) 大于 \(\varepsilon^3/16\)。

## 四枚早期标记的实际费用低一阶

设 \(H_0=\sum_{X^a\le r\le X^{\theta-3a},\ r\ {\rm prime}}1/r\)。由素倒数部分求和，\(H_0\ll\varepsilon+1/L\)，因为指数比为 \(1+\varepsilon\)。若有四枚不同的早期标记，取它们的真积 \(d_4\)。其倒数总和至多 \(H_0^4\)，且

$$
d_4\le X^{4(\theta-3a)}\le X^{.52}.
$$

允许积略过半级。以下逐目标上界用真实整数行和六根筛，不调用超过半级的素数进程渐近：

$$
((P_0S_a\,\mathbf1_{m\ge4})*B)(k(n))
\ll_W \bigl[\varepsilon^4(1+\log(1/\varepsilon))+J/L\bigr]\Xi(n)
+O_W(X^{.90}).
\tag{9}
$$

先处理原左标记与右中心或伴随的共因子。每个这样的真标记整除 \((n+2)(n+10)\)，大于 \(X^{.12}\)。逐目标只有有界个，按实际步长直接花 \(O_W(X^{.88}L^2)\)。余下固定右伴随的小标签 \(t\le z_s=X^{1/200000}\)，其余伴随一并过粗筛。左根仍是真 \(p\) 和真 \(X^a\)-粗的 \(w\)，右四根及原对数权照旧。

负库中心 \(v=qP\) 在 \(q\le X^{1/20}\) 时同时固定 \(d_4,q\)，否则不需固定 \(q\)。按 \(\sum_q\log q/q\ll L\) 给 \(O_W(H_0^4\Xi(n))\)。正库中心 \(v=r_1r_2r_3\) 取 \(\tau=\min(1/20,\max(\varepsilon^4,1/L))\)。在 \(r_1\le X^\tau\) 的部分，可暂放宽四标记，只保留 \(S_a\) 并固定 \(r_1r_2\)。原端点和排序给 \(\sum 1/(r_1r_2)\ll_W\tau+J/L\)，因 \(V_0/(D r_1)<r_2\le\sqrt{V_1/r_1}\)。在 \(X^\tau<r_1\le X^{1/20}\) 固定 \(d_4,r_1\)，其余两枚真素大于行筛限。该项按 \(H_0^4(1+\log((1/20)/\tau))\) 付主量。更大的 \(r_1\) 只固定 \(d_4\)。行数与单行余项的指数至多 \(\max(.525,.52+.05)+4129/200000<.60\)。每个 \(d_4\) 唯一恢复无序标记四元组。结合前述共因子即得 (9)，常数对 \(0<\varepsilon\le1/20\) 一致。[原三段界及真实伴随](../Chen39LeastComposite.md#最小素因子接近平方根的费用) · [原整数进程上筛](../../tools/ChenEightSieve39.lean#L278)

把 (4)、(7) 和 (9) 代入 (3)，用原活跃尺度的 \(\Xi(E)\gg_W MX/L^4\) 付幂次余项。若 \(\mathcal Z_B(E)\ge\kappa\Xi(E)\)，先选 \(\varepsilon\) 使 \(32\) 倍 (9) 的固定项不超过 \((\kappa\varepsilon^3/64)\Xi(E)\)，再取 \(X\) 大让所有余项合计也低于这笔费用。原净系数 \(>\varepsilon^3/16\)，得到 (2)。在 \(S_b(w)=1\) 时，非平方自由点至少有一枚 \(r\ge X^b\) 满足 \(r^2\mid w\)。由 \(X\sum_{r\ge X^b}r^{-2}\ll X^{1-b}\) 和真实权上界 \(O_W(L^2)\)，每目标可将这笔费用并入已有的 \(o(\Xi(E))\)。

## 原目标上的含义

若在某些原目标上已有逐点 \(\mathcal Z_B(n)\ge\kappa\Xi(n)\)，则这些目标除 \(O(X^{1-\eta})\) 个外，各有
\(((P_0S_b)*B)(k(n))\ge(\varepsilon^3/64)\mathcal Z_B(n)\)。否则从违反者中取一个大小 \(\asymp X^{1-\eta}\) 的 \(E\)，与 (2) 矛盾。右端全程是原来的实际 \(B_+\) 或 \(B_-\)，或预先固定的真实子库。由于每点权至多 \(O_W(L^2)\)，此处的加权下界也可换成几何上不同的真 \(w\) 个数下界。

原有号差 \(C=B_+-B_-\) 仍需两臂相互比较。式 (2) 保住一臂内的真 \(p\) 与 \(w\) 的高粗糙性，仍包含真半素和真三素的 \(w\)。待证的是这些实际二、三素分量与有号右库在同一个目标及同一个右端上的净比较。

已独立检查 385 组逐点计数、22,400 组合格双标记支撑和四组系数积分。渐近与真实权转移为纸面推导。[上轮实际长尾](Chen39SuffixLongTail.md)
