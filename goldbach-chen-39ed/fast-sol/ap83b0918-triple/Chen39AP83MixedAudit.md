# 39ed 共同素数谱的混合弧与全小弧

记 \(e(t)=e^{2\pi it}\)，\(I=\mathbb Z\cap(L,U]\) 为模五两支共用的原窗，\(H=U-L=X/120+O(1)\)。三条仿射式记为 \(f_i(v)=b_i v+c_i\)。其中一条为 \(v\)，其余两条为 \(5v-8,5v-2\) 或 \(5v-2,5v+4\)。设 \(w(m)=\mathbf 1_{m\text{ prime}}\log m\)，\(F_i(t)=\sum_{v\in I}w(f_i(v))e(vt)\)。在 \(\mathbb T=\mathbb R/\mathbb Z\) 上取概率 Haar 测度。正交性给出

\[
\int_{\mathbb T^2} F_1(s)F_2(t)F_3(-s-t)e(-hs-kt)\,ds\,dt
=\sum_v w_{1,I}(v+h)w_{2,I}(v+k)w_{3,I}(v),
\tag{1}
\]

其中 \(w_{i,I}\) 在 \(I\) 外取零。原问题取 \(h=k=0\)。对三相位任选两条作坐标是行列式绝对值为 1 的换元。

## 共用弧与精确输入

令 \(\lambda=\log X\)，\(Q=(\operatorname{Nat.log}_2(5U+6))^{12}\)，\(P=3Q\)，\(W=Q/(L-4)\)。令 \(\mathfrak M\) 由所有分母 \(d\le P\) 的约分有理点的圆周 \(W\) 邻域组成，\(\mathfrak m=\mathbb T\setminus\mathfrak M\)。对充分大的 \(X\)，这些弧不交，弧总长 \(O(P^3/X)\)。圆周上的 0 弧在 \([0,1]\) 端点处用两个区间表示，按周期性拼接。

固定模五的大小估计在这套较宽的弧上仍成立。模一谱按 \(v\equiv1,2\pmod3\) 拆成两个模三谱。在端点 \(E\in\{L,U\}\)、类 \(a\in\{1,2\}\)，令 \(M=\lfloor(E-a)/3\rfloor\)、\(N=3M+a\)。分解的因子为 \(e(at)\)，定理内相位是 \(3t\bmod1\)，参数 \(N/3=M\)。模三主弧中心 \(c/d\) 拉回到 \((c+jd)/(3d)\)，\(j=\lfloor3t\rfloor\)；分母至多 \(3Q\)，半宽至多 \(Q/(3M)\le W\)。窗口下沿已大于 3。由已核验的 `InsideProgression.uniform_of_grh`，三谱统一有

\[
\|\mathbf1_{\mathfrak m} F_i\|_\infty\ll X/\lambda^4,
\qquad \|F_i\|_2^2\ll X\lambda,\qquad
\sum_{k\in\mathbb Z}|\widehat F_i(k)|^4\ll X\lambda^3.
\tag{2}
\]

后两式以 Chebyshev 上界乘上 \(\log p\) 或 \((\log p)^3\)，分别控制二阶、四阶系数矩。`InsideProgression.MinorSupInput` 的入口假设是 \(q\ge3\)。如从 GRH 显式假设调用，这里以及下面的级数主项都是条件推导。[已核验模五应用](../ap83b0918/README.md) · [固定提交的级数误差](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75740829da384ed4c35c28b6f2798fcf17ae2e19/lean/Conjectures/Goldbach/FrontierGrhMediumZones.lean#L5306)

置 \(V(\eta)=\int_L^U e(v\eta)\,dv\)。对约分后 \(a/d\)、\(d\le P^2\)、\(|\eta|\le2W\)，同一 GRH 级数估计给

\[
F_i(a/d+\eta)=B_i(d,a)V(\eta)+E_i(d,a,\eta),\qquad
|E_i|\ll d\sqrt X\lambda^2(1+H|\eta|)+\log(5d).
\tag{3}
\]

按 \(v\bmod d\) 拆行，\(b_iv+c_i\) 落在模 \(b_i d\) 的单一类。互素类前缀的主项为物理长度除以 \(\varphi(b_i d)\)，非平凡素数幂的总对数权为 \(O(\sqrt X\lambda^2)\)。非互素类的素数只可能整除 \(b_i d\)，这些素数在全部类的合计权至多 \(\log(5d)\)。互素类分别分部求和，得到式 (3)。这些式子里的 \(f_i(v)\) 全在正的 \(\asymp X\) 区间。

若 \(d\) 平方自由且 \((d,b_i)=1\)，则

\[
B_i(d,a)=\kappa_i\frac{\mu(d)}{\varphi(d)}e(ar_i(d)/d),
\quad \kappa_i=b_i/\varphi(b_i),\quad b_i r_i(d)+c_i\equiv0\pmod d.
\tag{4}
\]

其余分母的 \(B_i\) 为零。若 \(p^2\mid d\)，允许类按投影的末一级陪集完整出现，原始特征沿陪集求和为零。若 \(p\mid(d,b_i)\)，该素因子上的所有相位类允许，也给零。其余情形的每个局部完整特征和剔除一个根，得到式 (4)；式中也包括 \(d=1\)。当 \(d\le P\) 时，式 (3) 的误差统一为 \(O(\sqrt X P^2\lambda^2)\)；当 \(d\le P^2\) 时可用 \(O(\sqrt X P^3\lambda^2)\)。

## 恰两相位在主弧上的有符号估计

取这两个相位为坐标，中心分别为 \(a/d,b/e\)，偏移为 \(\eta,\xi\in[-W,W]\)。第三相位的中心为 \(-a/d-b/e\bmod1\)，约分分母 \(r\le de\le P^2\)，偏移为 \(-\eta-\xi\)。第三中心到任一不同的旧中心的圆周距离至少 \(1/P^3\)。对充分大的 \(X\) 有 \(3W<P^{-3}\)。因此恰两相位在主弧上的条件精确为 \(r>P\)，或 \(r\le P\) 且 \(|\eta+\xi|>W\)。对固定三分母，偏移域与分子无关。这对分母 1 的端弧也成立。

在此区域把三谱都换为式 (3) 的主项。两坐标各落在 \(\mathfrak M\)，替换误差的积分绝对值至多

\[
O\bigl(X^2\sqrt X P^3\lambda^2\,|\mathfrak M|^2\bigr)
=O(\sqrt X P^9\lambda^2)=o(X).
\]

置

\[
K(d,e,r)=\sum_{a/d+b/e+c/r=0\ (\bmod1)}^{*}
 B_1(d,a)B_2(e,b)B_3(r,c).
\]

星号要求三分数分别约分。先在固定分母上求这个有符号和，再取绝对值。由 CRT，各 \(p\ge7\) 的三个禁根两两不同。恰两个非零频率时，局部相位和为 \(-1\)，加上式 (4) 的局部权是 \(-1/(p-1)^2\)。恰三个非零时，先自由求两非零频率和得到 \((-1)^2=1\)，再扣去相反的非零频率对，其相位和为 \(-1\)。局部权为 \(-2/(p-1)^3\)。恰一个非零的模式无法满足频率总和为零。\(p=2,3,5\) 各只给有限局部因子。于是

\[
\sum_{d,e,r}|K(d,e,r)|<\infty,
\qquad \sum_{d,e,r}|K(d,e,r)|r^{1/2}<\infty.
\tag{5}
\]

第二式用 \(p^{1/2}(p-1)^{-2}=O(p^{-3/2})\) 支付每个含第三分母的双活权，三活权更小。对任何一分母同理。式 (5) 使用分子间的相消。逐项对各三分子取绝对值的 Euler 因子有 \(1/p\) 量级贡献。

\(|V(\eta)|\ll H/(1+H|\eta|)\)。对 \(g(x)=1/(1+|x|)\)，将卷积积分按 \(y\) 近 0、近 \(x\)、远离两者三段拆分，得 \((g*g)(x)\ll\log(2+|x|)/(1+|x|)\)。例如在 \(|y|\le |x|/2\) 提取第二因子 \(O((1+|x|)^{-1})\) 后积分第一因子；在 \(|x-y|\le |x|/2\) 对称处理；剩下两侧按 \(|y|^{-2}\) 积分。于是整平面上的 \(\int |V(\eta)V(\xi)V(-\eta-\xi)|\ll X\)，在 \(|\eta+\xi|>W\) 的部分至多 \(O(X\log(2+Q)/Q)\)。式 (5) 付掉 \(r>P\) 处的 \(O(XP^{-1/2})\)。相加得到恰两相位在主弧上的**有符号零滞后**积分为 \(o(X)\)。这可对三种选择分别应用。

## 恰一相位在主弧上的内外薄带

### 有限共同半宽遮罩的四次 Fourier 系数

令 \(0<\omega\le W\)，任取分母集合 \(D\subseteq[1,P]\)，以同一个 \(\omega\) 为半宽、各分母取全部约分分子，得到有限弧窗 \(M_{D,\omega}\)。在每条弧用式 (3)，该模型的第 \(k\in\mathbb Z\) 个 Fourier 系数为

\[
\kappa_i J_\omega(k)T_D(k),\qquad
J_\omega(k)=\int_L^U\frac{\sin(2\pi\omega(v-k))}{\pi(v-k)}\,dv,
\quad T_D(k)=\sum_{\substack{d\in D\text{ squarefree}\\(d,b_i)=1}}
 \frac{\mu(d)c_d(b_i k+c_i)}{\varphi(d)}.
\tag{6}
\]

在每条弧先换元到 \(\eta\in[-\omega,\omega]\)，相位常数为 \(e(-ka/d)\)，再交换长度有限的两次积分。对约分分子求和是 Ramanujan 和 \(c_d(r_i-k)\)，由 \(b_i\) 是单位，等于式 (6) 的值。0 弧的两个端片按整数周期性得到同一个 \(J_\omega\)。连续延拓被积函数于 \(v=k\)。正弦积分全轴有界，故 \(|J_\omega(k)|\ll1\)；当 \(|k|\ge2(1+|L|+|U|)\) 时，\(|v-k|\ge |k|/2\)，故 \(|J_\omega(k)|\ll X/|k|\)，同时适用于正、负整数尾部。这两个常数都与 \(\omega\) 无关。

对任意 \(N\) 个连续整数 \(k\)，定义 \(h_p(m)=1\) 若 \(p\mid m\)，否则为 \(1/(p-1)\)。\(|T_D(k)|\le \sum_{d\in D,\,d\text{ squarefree},\,(d,b_i)=1}\prod_{p\mid d}h_p(b_i k+c_i)\)。展开四次方。四个分母的每个乘积是周期至多 \(P^4\)、值在 \([0,1]\) 的函数。该函数在这段整数上的和等于 \(N\) 乘周期均值加 \(O(P^4)\)；四元组至多 \(P^4\) 个。周期均值一律非负，可在 CRT 展开中加上所有 \(p\le P\)、\(p\nmid b_i\) 的平方自由组合。因为 \(b_i\) 在这些 \(p\) 是单位，恰一个 \(k\bmod p\) 使 \(p\mid b_i k+c_i\)。因而

\[
\sum_{\text{block}} |T_D(k)|^4\ll N\prod_{p\le P,\ p\nmid b_i}
\left[(1-1/p)(1+1/(p-1))^4+16/p\right]+P^8
\ll N(1+\log P)^{19}+P^8.
\tag{7}
\]

最后的因子为 \(1+19/p+O(p^{-2})\)，用 Mertens 上界。中央 \(|k|=O(X)\) 用式 (7)，两侧的二进块 \(|k|\asymp 2^j X\) 乘上 \(2^{-4j}\)。全部整数上的模型四次系数和为 \(O(X(1+\log P)^{19}+P^8)\)。式 (3) 的误差 Fourier 系数 \(\ell^4\) 范数由 \(\ell^2\) 范数控制，Parseval 给该误差 \(\ell^2\ll \sqrt X P^2\lambda^2\sqrt{P^3/X}=P^{7/2}\lambda^2\)。由 \(\log P=O(\log\log X)\)，得到统一的有限窗估计

\[
\|\widehat{\mathbf1_{M_{D,\omega}}F_i}\|_{\ell^4(\mathbb Z)}
\ll (X\lambda^3)^{1/4}.
\tag{8}
\]

不遮罩时由式 (2) 有同样估计。补集、两套这类有限弧窗的差也可由三角不等式继承。乘以整数频率的因子只平移 \(\ell^4\) 的下标。两个这种遮罩谱的卷积在 \(L^2(\mathbb T)\) 的范数由 Fourier Parseval 与 Hölder 控制为 \(O(\sqrt X\lambda^{3/2})\)。

### 薄带积分

令内沿为 \(|\eta|\le\lambda^{-4}/X\)，外沿为 \(\lambda^4/X\le|\eta|\le W\)，另收下全部 \(B_i(d,a)=0\) 的弧。内、外沿分别有 \(\int|V|^2\ll X/\lambda^4\)，前一条用 \(|V|\le H\)，后一条积分 \(O(\eta^{-2})\)。由 \(\sum_{d\le P}1/\varphi(d)\ll1+\log P\)，这三种掩码每种均有

\[
\|\mathbf1_{\mathrm{skirt}}F_i\|_2^2\ll X(1+\log P)/\lambda^4+P^7\lambda^4.
\tag{9}
\]

这里可将 \(d/\varphi(d)=\sum_{j\mid d}\mu^2(j)/\varphi(j)\) 代回并交换求和，利用 \(\sum_j\mu^2(j)/(j\varphi(j))<\infty\)，得到分母和。零模型弧只需式 (9) 的误差项。

恰一相位在主弧上且落在上述任一掩码时，另外两谱各取 \(\mathfrak m\)。以式 (9) 和卷积 \(L^2\) 范数应用 Cauchy–Schwarz，得到有符号积分的绝对值

\[
O\!\left(X\lambda^{-1/2}\sqrt{1+\log P}+\sqrt X P^{7/2}\lambda^{7/2}\right)=o(X).
\tag{10}
\]

这同样适用于另外两谱各自用式 (8) 的独立遮罩，且对两个整数滞后统一。薄带证明只使用有限弧窗。式 (6)–(8) 的求和下标仍必须包括全部正、负整数。

## 移动滞后的范围

在某一相位指定取 \(\mathfrak m\)，其余两相位分别用式 (8) 的掩码。选含指定相位的两个坐标，固定另一坐标的滞后，用 Fourier Parseval 对指定相位的整数滞后求平方和。式 (2) 乘上平方后的卷积界，得

\[
\sum_{h\in\mathbb Z}|R(h,k)|^2\ll X^3/\lambda^5.
\]

故对固定 \(k,\varepsilon>0\)，\(|R(h,k)|>\varepsilon X\) 的 \(h\) 至多 \(O_\varepsilon(X/\lambda^5)\) 个。若改为对两个滞后求平方和，将至少一相位在小弧的域拆成至多三块，每块挑一条小弧谱取上确界，然后用另两条作坐标。Bessel 给平方和 \(O(X^4/\lambda^6)\)，异常滞后对至多 \(O_\varepsilon(X^2/\lambda^6)\) 个。此分布的自变量是式 (1) 的滞后。原问题的零滞后是固定点。

## 全小弧的一侧障碍

以下给出模型，保留稀疏的非负对数权、式 (2)、所有逐渐纳入的小素数禁根、两两独立的随机波动和原窗的正三重主弧。全小弧的有符号积分等于负的主项，误差 \(o(X)\)。模型的作用是检验依赖这些输入的推断。

取 \(z=\lfloor(\log\log X)/(16\log4)\rfloor\)、\(R=\prod_{p\le z}p\)。Chebyshev 给 \(R\le\lambda^{1/16}\)。每路用周期权

\[
g_i(v)=\kappa_i\prod_{\substack{p\le z\\p\nmid b_i}}
 \frac{\mathbf1_{p\nmid f_i(v)}}{1-1/p},
\quad v\in I,
\]

在窗外取零。周期上的均值为 \(\kappa_i\)，故 \(\sum_{v\in I}g_i(v)=O(X)\)，Mertens 给 \(\max g_i\ll\log(2z)\)。令 \(\sigma_z\) 为 \(g_1g_2g_3\) 的周期均值，则

\[
\sum_{v\in I}g_1(v)g_2(v)g_3(v)
=\sigma_z H+O(R(\log(2z))^3),\qquad
\sigma_z\longrightarrow \sigma=\frac{225}{32}\prod_{p\ge7}\frac{1-3/p}{(1-1/p)^3}>0.
\tag{11}
\]

式 (11) 中，模 2 三根重合、模 3 有两个禁根、模 5 只有 \(v\) 有禁根，后者被 \(g_i\) 分母里的 \(1-1/5\) 抵消。两条模五谱保留因子 \((5/4)^2\)。其它素数上三根各不同，积因子为 \(1+O(p^{-2})\)。

在每个 \(v\) 独立抽三个 Bernoulli 变量 \(B_i(v)\)，置 \(p_i=g_i(v)/\lambda\)。对只开 \(i,j\) 的原子赋概率 \(p_i p_j\)，对只开 \(i\) 的原子赋概率 \(p_i(1-p_j-p_k)\)，对全关原子赋剩余概率，对全开原子赋零。充分大的 \(X\) 下所有概率非负，因为 \(\sum_i p_i=o(1)\)。每个边际为 \(p_i\)，每对边际独立。令 \(A_i(v)=\lambda B_i(v)\)、\(Z_i(v)=A_i(v)-g_i(v)\)。逐点有 \(A_1A_2A_3=0\)，而

\[
\mathbb E Z_i=0,\qquad \mathbb E Z_iZ_j=0\ (i\ne j),\qquad
\mathbb E(Z_1Z_2Z_3)=-g_1g_2g_3.
\tag{12}
\]

令 \(D_i(t),N_i(t)\) 分别为 \(g_i,Z_i\) 的指数多项式。对每路每个固定 \(t\)，\(N_i(t)\) 是独立中心和，实部和虚部的方差各 \(\le\lambda\sum_v g_i(v)=O(X\lambda)\)，单项绝对值 \(O(\lambda)\)。Bernstein 乘上精度 \(X^{-3}\) 网格的点数给出同时 \(\sup_t|N_i(t)|\ll\sqrt X\lambda\) 的事件，概率趋于 1。网格外用导数绝对值 \(O(X^2\lambda)\)。同样用 Bernstein 控制每路实际开灯次数为 \(O(X/\lambda)\)。对 \(\sum_v Z_1Z_2Z_3\) 用 Hoeffding，因为单项绝对值 \(O(\lambda^3)\)，误差可取 \(O(\sqrt X\lambda^4)\)。因此存在确定实现同时满足

\[
\|N_i\|_\infty\ll\sqrt X\lambda,\quad
\sum_v A_i(v)^2\ll X\lambda,\quad \sum_v A_i(v)^4\ll X\lambda^3,
\quad \sum_v Z_1(v)Z_2(v)Z_3(v)=-\sigma H+o(X).
\tag{13}
\]

小弧上也要付掉各 \(D_i\)。对有限周期 \(g_i\) 作离散 Fourier 展开后，\(D_i\) 是平移到 \(a/R\) 的 Dirichlet 核之和。系数绝对和至多 \(G=O(\sqrt R\log(2z))\)，由 Cauchy–Schwarz 和离散 Parseval。每个平移中心属于 \(\mathfrak M\)，由几何级数公式得到

\[
\|D_{i,\mathfrak m}\|_\infty\ll G/W,\qquad
\|D_{i,\mathfrak m}\|_2\ll G/\sqrt W,\qquad
\|D_i\|_1\ll G\lambda.
\tag{14}
\]

第一条和式 (13) 给模型同样的式 (2) 的上确界。\(D_i,N_i\) 不遮罩的 \(L^2\) 都为 \(O(\sqrt{X\lambda})\)。以 \(\mathfrak m\) 或 \(\mathfrak M\) 遮罩后，任何这两类函数的 Fourier 系数上确界仍为 \(O(G\lambda+\lambda)\)。对 \(D_i\) 用 \(L^1\)；对 \(N_i\) 用未遮罩系数的绝对值 \(O(\lambda)\)，加上 \(|\mathfrak M|\|N_i\|_\infty=o(1)\)。因此只要三重积分的展开有一个 \(D_{i,\mathfrak m}\)，用式 (14) 和另外两函数的卷积 \(L^2\le O((G+1)\lambda\sqrt{X\lambda})\)，该项为

\[
O\!\left(X G(G+1)\lambda^{3/2}Q^{-1/2}\right)=o(X).
\]

三条 \(N_i\) 的完整积分是式 (13) 的最后一项。删去至少一相位在 \(\mathfrak M\) 的部分只损失 \(O((\sqrt X\lambda)^3|\mathfrak M|)=o(X)\)。于是三条谱 \(D_i+N_i\) 的**全小弧积分为 \(-\sigma H+o(X)\)**。它们的全主弧积分为 \(+\sigma H+o(X)\)：在全主弧上含 \(N_i\) 的项用任意两主相位作坐标，误差 \(O(X^2\sqrt X\lambda|\mathfrak M|^2)=o(X)\)；只含 \(D_i\) 的积分按式 (14) 从整平面限制到全主弧，误差 \(o(X)\)，再用式 (11)。模型边际周期谱在所有最终纳入的素数上有真谱的局部因子。模型未假定覆盖真素数的 GRH 级数前缀误差或所有频率上的逐点算术。它证明上述范数和这些局部条件允许正主项被全小弧抵消。

## 恰一主相位的中带与真素数所需输入

给不带素数算术的中带一个单独检验。令 \(T(t)=\sum_{v\in I}e(vt)\)，取 \(R_0(t)=\sum_{v\in I}\epsilon_v e(vt)\)，其中 \(\epsilon_v\in\{-1,1\}\) 选择使 \(\|R_0\|_\infty\ll\sqrt{X\lambda}\)（同一网格证明）。三条非负系数谱取 \(T,(T+R_0)/2,(T-R_0)/2\)。对第一相位用 \(\mathfrak M\)，另两相位用 \(\mathfrak m\)，Fourier 正交后所得为

\[
\tfrac14\sum_k \widehat{T_{\mathfrak M}}(k)
 \bigl(\widehat{T_{\mathfrak m}}(k)^2-\widehat{(R_0)_{\mathfrak m}}(k)^2\bigr)
=-H/4+o(X).
\]

第一项绝对值 \(\ll\lambda\|T_{\mathfrak m}\|_2^2=O(\lambda X/Q)\)。在第二项，\(\widehat{(R_0)_{\mathfrak m}}^2\) 替成 \(\mathbf1_I\) 的 \(\ell^2\) 误差至多 \(O(\|(R_0)_{\mathfrak M}\|_2)=O(P^{3/2}\lambda^{1/2})\)，因 \(\widehat R_0^2=\mathbf1_I\) 且小弧和完整系数的上确界 \(O(1)\)。\(\sum_{k\in I}\widehat{T_{\mathfrak M}}(k)=H+O(X/\sqrt Q)\)。从第一主相位剔除内外薄带只给 \(o(X)\)：靠 0 处沿用式 (9) 的 Dirichlet 核估计；其它主弧有 \(\|t\|\gg 1/P\)，合计 \(L^2\) 范数平方 \(O(P^5/X)\)。另两谱小弧卷积的 \(L^2\) 范数 \(O(\sqrt X\lambda)\)，由系数上确界 \(O(\lambda)\) 与 Parseval。这表明恰一主相位的中央带也需要关联信息。

在真素数模型中，用三条实指数多项式并取固定原窗，留待控制的是全小弧和三个恰一主相位中央带之和。记为 \(R_{\mathrm{crit}}(X)\)。若全主弧代入 \(\sigma H+o(X)\)，一个足够的估计是存在常数 \(\delta>0\)，对每个充分大的 \(X\) 有

\[
\Re R_{\mathrm{crit}}(X)\ge-\sigma H+\delta X.
\tag{15}
\]

式 (15) 将直接给这组共用 \(u\) 的真素数加权三重数 \(\gg X\)，因每个三重权至多 \(O(\lambda^3)\)，也给 \(\gg X/\lambda^3\) 个右端库存。尚须把右端库存与同一目标的左陈素数相接。对 \(\alpha,\beta\in\mathfrak m\)，第三相位可在主弧，例如 \(\beta=-\alpha\)，故这类约束本身不足以代替三小弧域。

现有的 GRH 单式级数误差适用于式 (3)，另一个官仓 `GoldbachSharpMinor.grh_minor_fourth` 给一维原始谱的四阶积分，量纲为 \(X^{5/2}(1+\log X)^5\)，移除固定滞后的抵消需要跨谱的有符号信息。官仓 `Cutf05544caa9c2264a3063667b` 把所用二点小弧单侧下界显式作为假设，而且对象是可变的二进位移。Green–Tao 的有限复杂度线性式结果要求没有仿射相关对。这里三式共用一变量并两两仿射相关。另外，只有 \(u\) 与 \(5u-2\) 同时为素，对两支而言就已是必要条件。现有检查未取得式 (15) 或够强的真素数固定滞后联合估计。[官仓未证相关性输入](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Cutf05544caa9c2264a3063667b.lean#L28) · [Green–Tao 原文](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n3-p08-p.pdf#page=11)

## Lean 核验范围

`Chen39AP83ArcGeometry` 核验整数 lift 下的有理中心相加、两个不同中心的距离下界，以及第三相位排除其它旧弧。`Chen39AP83MixedAudit` 核验实际窗口的普通素数谱精确等于两条模三谱之差的组合、旧弧包含、相位拉回、从 `ModThreeMinorSup` 转出的物理小弧上确界，以及真实普通素数系数的二次能量。`ModThreeMinorSup` 是官仓输入专用到 \(q=3\) 的命题。两个模块均以 Lean 4.36.0 和 `warningAsError=true` 编译，打印的公理只有 `propext`、`Classical.choice`、`Quot.sound`。式 (3)–(15) 的混合积分估计和反例在本文中给出纸面证明。[几何源码](Chen39AP83ArcGeometry.lean) · [模三源码](Chen39AP83MixedAudit.lean) · 模三严格日志
