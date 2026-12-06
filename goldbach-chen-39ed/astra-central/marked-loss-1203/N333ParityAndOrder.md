# 全 \(P_3\) 真实见证的最小素因子与共同乘法阶

取 39ed 原目标 \(X+\lfloor X/2\rfloor<n\le 2X,\ n\equiv4\pmod6\)，固定原轮的一支。在 \(\lfloor5X/6\rfloor<q\le\lfloor7X/8\rfloor\) 内保留真素 \(q\)、真陈 \(p=n-q\)、原左粗筛、原标签真素 \(L^K<s\le X^\theta,\ \theta=1/10000,\ L=\log X\)。三条余式与两个方向为

\[
 (z_1,z_2,z_3)=(t,u,v)=\left(q+6,\frac{q+\gamma_0}{5},\frac{q+\gamma}{s}\right),
 \qquad (\gamma,\gamma_0)=(2,8)\ \text{或}\ (8,2).
\]

记 \(\mathcal N_n\) 为原 \((4,4,7)\) 库，\(\mathcal T_n\) 是其中三个 \(\Omega(z_i)\le3\) 的点，\(H_n\) 是三条 \(z_i\) 同时为素的点数。三个数大于 1、平方自由且两两互素，各素因子 \(>X^{c}\)，其中 \(c=.024\)，预定的两强轴还满足 \(c_i=.076\)。\(\Omega\) 按重数计。标签在固定轮、固定 \(q\) 上唯一，因为第二枚同范围标签会整除 \(v\) 且小于其粗筛限。所有计数均数不同的 \(q\)。已有结论对除 \(O(X^{1-\delta})\) 个以外的每一目标给出 \(|\mathcal N_n|\gg A_n=\mathfrak S_T(n)X(1+\log L)/L^6\)。本页新增的误差对每个 \(n\) 成立，任意继续限制真实点集也适用。[原库存及全部 175 个目标轮类](MixedTwoP4.md) · [进入全 \(P_3\) 一支的二择](ActualTwoWeakMarks.md#收回到原来的两个-p4)

## 一个原模数的有号和

设 \(M=tuv,\ E=(t-1)(u-1)(v-1),\ K_q=q^E-1\)，\(c_m(k)=\sum_{a\bmod m,\,(a,m)=1}\exp(2\pi i ak/m)\) 为 Ramanujan 和。定义 \(I(q)=\prod_i\mathbf1_{\mathbb P}(z_i)\)。对每个固定 \(\varepsilon>0\)，有

\[
 \begin{split}
 \sum_{q\in\mathcal T_n}\left|
  \frac{c_M(K_q)}{\varphi(M)}-I(q)\right|
       &\ll_\varepsilon X^{.8889+\varepsilon},\\
 \sum_{q\in\mathcal N_n}\left|
  \frac{c_M(K_q)}{\varphi(M)}-I(q)\right|
       &\ll_\varepsilon X^{\,1-(1-\theta)/21+\varepsilon}.
 \end{split}                                                     \tag{1}
\]

第二个指数为 \(.952385714285\ldots+\varepsilon\)。若同时采用原稿可选的七阶限制（最小三因子积 \(<X^{.21}\)），则七阶的最大因子 \(\gg X^{(.79-\theta)/4}\)，六阶与更低阶的最大因子 \(\gg X^{(1-\theta)/6}\)，可把第二个指数改为 \(1-(1-\theta)/18=.94445\)，仍另加 \(\varepsilon\)。同样的绝对误差分别适用于一次同余 \(q^E\equiv1\bmod M\) 的通过数与 \(H_n\) 之差，而且通过数总是 \(\ge H_n\)。所以在全 \(P_3\) 一支，只要用同一批右端证出有号和 \(\gg X^{.89}\)，便得到真三素。若在原 \(\mathcal N_n\) 上证得该和 \(\gg X^{.953}\)，也已足够。若以原物理量 \(A_n\) 为下界，所得真三素保持同阶和原例外量词。通过数或有号和的这项正下界仍缺。[已证的半级内真实二择](N333HalfLevel.md)

还有一个能逐轴识别的整数
\[
       D(q)=\gcd(M,K_q).
\]
除 \(O_\varepsilon(X^{.992+\varepsilon})\) 个不同 \(q\) 外，在原 \(\mathcal N_n\) 上有
\[
\]
对两个强轴单独作相同分类的误差为 \(O_\varepsilon(X^{1-.076/3+\varepsilon})\)。从而 \(D>1,\ D>X,\ D>X^2\) 依次检测同一点至少一条、至少两条、全部三条为素。这里用各 \(z_i<X\)、任意两条之积 \(\gg X^{2-\theta}>X\) 及 \(M\gg X^{3-\theta}>X^2\)。例如 \(D>1\) 的正比例仍需要在此库内证明至少一条真素的正供给。

## 真除数的计数

设 \(A_i z_i=q+h_i\)，即 \((A_i,h_i)=(1,6),(5,\gamma_0),(s,\gamma)\)。只计合数轴的真素因子 \(P\ge c_0 X^\nu\)，其中 \(c_0>0\) 固定且 \(\nu\ge c\)。令 \(g=\operatorname{ord}_P(-h_i)\)。以下关键估计对固定轴、固定轮按不同右端求和，

\[
            P\ge c_0 X^\nu,\ g\mid E\}
       \ll_\varepsilon X^{1-\nu/3+\varepsilon}.                  \tag{3}
\]

本文使用的 \(\nu=.024,\ .076,\ (1-\theta)/k\ (k=3,6,7)\) 均有 \(.5+\theta<1-\nu/3\)。取 \(G=X^{\nu/3}\)。因为 \(q\equiv-h_i\bmod P\)，有 \(P\mid K_q\) 当且仅当 \(g\mid E\)。若 \(g\le G\)，则 \(P\) 整除 \(\prod_{j\le G}|(-h_i)^j-1|\)，其对数为 \(O(G^2)\)。候选 \(P\) 至多 \(O(G^2/L)\) 枚。固定一枚 \(P\) 后，所有 \(q\) 在同一个模 \(P\) 类里，小阶段的不同 \(q\) 合计 \(O(X^{1-\nu}G^2)\)。这一步可在全部标签的并集上直接计 \(q\)。

若 \(g>G\)，写
\[
 5sE=(q+C_1)(q+C_2)(q+C_3),\qquad
 (C_1,C_2,C_3)=(5,\gamma_0-5,\gamma-s).
\]
令 \(\Delta_s=\prod_{i<j}|C_i-C_j|\)。两轮分别为 \(2(s+3)(s+1)\) 与 \(8(s-3)(s-11)\)。充分大 \(X\) 时 \(s>11,\ (s,\Delta_s)=1\)。令 \(g'=g/(g,\Delta_s)\)。对每一 \(\ell^e\parallel g\)，选 \(\ell\)-进赋值最大的 \(q+C_j\)。另两项的赋值分别至多为相应根差的赋值，两数之和至多 \(v_\ell(\Delta_s)\)。故 \(q\equiv-C_j\bmod\ell^{(e-v_\ell(\Delta_s))_+}\)。合并可见 \(q\) 只在至多 \(3^{\omega(g)}=X^{o(1)}\) 个模 \(g'\) 类中。

**当 \(P\le\sqrt X\)**，并入两个实际同余 \(q\equiv-h_i\bmod P,\ q\equiv-\gamma\bmod s\)。有 \(P\nmid g\) 且 \(P>s\)。每个模 \(g'\) 类至多贡献
\[
           \frac{X\,(g,\Delta_s)(s,g')}{Psg}+1 .
\]
固定 \(s\)，分子中的两个最大公因数之积至多是 \((P-1,s\Delta_s)\)，因为 \(g\mid P-1,\ (s,\Delta_s)=1\)。对任意正整数 \(V\)，有
\[
 \sum_{P\le\sqrt X,\ P\ {\rm prime}}\frac{(P-1,V)}P
 \le\sum_{e\mid V}\varphi(e)\sum_{1\le j\le X}\frac1{1+je}
 \le(1+L)\tau(V).
\]
对 \(V=s\Delta_s\ll X^{3\theta}\) 使用此式，外标签只付 \(\sum_{s\le X^\theta}1/s\ll L\)。此段合计 \(X^{1+o(1)}/G+O(X^{.5+\theta+o(1)})\)。

**当 \(P>\sqrt X\)**，改数 \(d=z_i/P\le X/(A_i\sqrt X)\)。因为 \(z_i\) 真合且粗，\(d>X^{.024}\gg s\)。模 \(g\) 有 \(P\equiv1,\ q\equiv A_i d-h_i\)，故
\[
 g\mid\prod_{j=1}^3(A_i d-h_i+C_j).
\]
右边三个因子均正，乘积至多 \(O(X^3)\)。固定 \(s,d\) 时，候选 \(g\) 共 \(X^{o(1)}\) 个。对 \(i=v\)，\(P\equiv1\bmod g\) 给至多 \(X/(sdG)+1\) 个候选 \(P\)。对 \(i=t,u\)，额外有 \(A_i dP\equiv h_i-\gamma\bmod s\)，右边在两轮都非零。若 \(s\nmid g\)，用 CRT 得至多 \(X/(A_i d sG)+1\) 个候选。若 \(s\mid g\)，则 \(A_i d\equiv h_i-\gamma\bmod s\)。这一非零类中 \(d>X^{.024}\) 的倒数和 \(\ll (1+L)/s\)，由等差数列求和即可。此时每个 \(d,g\) 至多给 \(X/(A_i dG)+1\) 枚 \(P\)。最后对 \(s,d\) 求和，整个长 \(P\) 段仍为 \(X^{1+o(1)}/G+O(X^{.5+\theta+o(1)})\)。平衡两个阶段即得 (3)。文中 \(3^{\omega(g)}\le\tau(g)^2\) 与 \(\tau(b)=O_\varepsilon(b^\varepsilon)\) 为初等除数界，可逐素幂比较 \(e+1\) 与 \(\ell^{\varepsilon e}\)，有限个小素数并入常数。

## 推出有号界与最小标分类

若所有 \(z_i\) 为素，\((q,M)=1\) 且每个 \(z_i-1\mid E\)，所以 \(M\mid K_q\)。若一轴合数且 \(\Omega(z_i)\le k\)，其最大素因子 \(P\ge z_i^{1/k}\gg X^{(1-\theta)/k}\)。在 (3) 的例外以外，这枚 \(P\) 不整除 \(K_q\)。由于 \(M\) 平方自由，
\[
 \frac{c_M(K_q)}{\varphi(M)}
       =\prod_{\ell\mid M,\,\ell\nmid K_q}\frac{-1}{\ell-1}.
\]
在一个失败的大素因子处绝对值已为 \(O(X^{-(1-\theta)/k})\)。在 (3) 的例外点上至多为 1。对所有合数轴取并得到 (1)，同样给出一次同余的误通过上界。若要恢复每个轴的全部素因子，只需在 (3) 取 \(\nu=c\)。这时每一合数轴的每个真素因子通常都不整除 \(K_q\)，而每一素数轴都整除 \(K_q\)，即得 (2)。

\[
 I(q)=\prod_i\frac{1-\mu(z_i)}2
             \prod_i\mathbf1_{P^-(z_i)>z_i^{1/3}}\qquad(q\in\mathcal T_n).
\]
允许短标通过较弱条件 \(q^E\equiv1\bmod r\) 时，仍只有 \(O_\varepsilon(X^{.992+\varepsilon})\) 个假点通过。更精确地，记 \(W_n\) 为同一 \(\mathcal O_n\) 中存在该最小标、\(\operatorname{ord}_r(-h_i)>X^{.008}\) 且 \(q^E\not\equiv1\bmod r\) 的不同 \(q\)，记 \(B_n\) 为 \(\mathcal T_n\) 中至少一轴恰为二素积的点数。由 (3) 及其小阶段有
\[
       0\le |\mathcal T_n|-B_n-W_n-H_n
                         \ll_\varepsilon X^{.992+\varepsilon}.    \tag{4}
\]
这给出正库存的原级别分流。例如若 \(|\mathcal T_n|\ge\eta|\mathcal N_n|\) 且 \(H_n=o(|\mathcal N_n|)\)，则 \(B_n,W_n\) 至少一种达到 \((\eta/2-o(1))|\mathcal N_n|\)。其中 \(W_n\) 的最小素标在原半级以内，另一个分支有一条实际严格二素积。若三轴都为三素积，(2) 还给出除上述例外外 \(D=1\) 且有号核精确为 \(-1/\varphi(M)\)。

## 仍需哪一种正量

按原 \(n\) 计，设 \(U_n=\sum_{q\in\mathcal T_n}\sum_i\mathbf1_{\mathbb P}(z_i)\)。由 (2)，\(\#\{D>1\}\ge U_n/3-O_\varepsilon(X^{.992+\varepsilon})\)，\(\#\{D>X\}\ge (U_n-|\mathcal T_n|)_+/2-O_\varepsilon(X^{.992+\varepsilon})\)。现有边际下界所在的较大母集尚未给 \(U_n\) 的同库下界。一旦在 (1) 的原有号和上得到正供给，同一点保留 \(p\) 真陈、\(q\) 真素、\(q+6\) 真素，且 \(q+\gamma_0=5u\)、\(q+\gamma=sv\) 各有两枚真素因子。

直接对 \(\mathbf1_{M\mid K_q}\) 作加性正交展开也能定位缺口。归一为 \(M^{-1}\sum_{a\bmod M}\exp(2\pi i aK_q/M)\) 后，所有既约分母 \(d\mid M,\ d\le\sqrt X\) 的项，在 \(\mathcal T_n\) 对每个 \(q\) 的总绝对上界为 \(2^9\sqrt X/M\)。因 \(M\gg X^{3-\theta}\)、\(|\mathcal T_n|\le X\)，逐目标合计 \(O(X^{-3/2+\theta})\)。这只界定该正交展开的小分母部分。要从 (1) 推出原题，仍需同点真掩码上的高分母有号下界，或另一条真实下界。

## 有限原窗的核验

在 \(X=10^{10},\ n=17005137466,\ q\equiv647\bmod1050\) 的 A 支，有两组同标签的真、假见证。四行均有真实左陈、真 \(q\)、三个实际粗截点、平方自由以及 \((\mu(t),\mu(u),\mu(v))=(-1,-1,-1)\)。三素积假点 \(q=8400966647\) 与 \(8360908097\) 的最小标分别为 17 与 11，两标都通过短同余。其 \(D\) 分别为 \(572101=17\cdot73\cdot461\) 与 \(583=11\cdot53\)，全模 \(M\) 同余都失败。相同 \(s=541,557\) 各另有一枚三条全素的 \(q\)，其 \(D=M\)。两枚外标签均大于这个有限 \(X\) 的 \(X^{.0001}\)，只能检验原整数式、原窗、同标签和奇偶推理。这里没有给出满足完整渐近标段且全库存见证缺失的目标。[四个点的素数分解](bilinear/N333PhysicalFibre.md)

在本目录复算。第一个程序逐项试除核四个物理见证，第二个以整数与有理数核验真实最大公因数、素因子迹、两轮根差、模下降以及指数平衡。

~~~powershell
python -I -B bilinear/CheckN333PhysicalFibre.py
python -I -B CheckN333ParityAndOrder.py
~~~
