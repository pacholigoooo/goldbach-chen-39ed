# 原真权的除数带可取任意固定指数小于三分之一

沿用 B 支的原物理窗。设 \(w=b+Wi\)，\(p=5w-2=b_0+m_0i\)，其中 \(W\) 是固定的 210 的倍数，\(m_0=5W\)，\((b,W)=(b_0,m_0)=1\)。只在原左窗 \(p,w\asymp_W X\) 上定义非零值。令

$$
F(i)=\mathbf1_{p\ {\rm prime}}\!
  \sum_{\substack{X^\theta<d\le X^\kappa\\d\mid w}}\mu(d),
\qquad 0<\theta<\kappa<1/3,\qquad L=\log X .
$$

原来的 \(P^+(d)<y\asymp X^{1/3}\) 在这一带自动满足。\(C=B_+-B_-\) 始终为原有符号右权，包括原窗、真素、半素或三素中心的标签和同一点的真伴随，\(\|C\|_2^2\ll_W X(1+\log\log X)\)。对物理目标 \(n\) 使用原来的单射 \(k(n)\)。[原卷积、真实右权和量词](../normal-sol/39ed-真左长除数的双线性切片.md#原-möbius-权的双线性窗及净预算)

在同一个 Dirichlet GRH 输入下，任取 \(0<\lambda<\min(\theta,1/2-\kappa)\)。令 \(c_{\rm ST}>0\) 是 Shao–Teräväinen 定理 4.3 对一次、维数上界 2、分布裕量 \(\epsilon_{\rm ST}=(1/3-\kappa)/2\) 给的指数。定义

$$
s_0=\min\left\{\frac{\lambda c_{\rm ST}}8,\ \frac12-\kappa-\lambda,\ \frac{\theta-\lambda}2\right\}>0 .
$$

则 \(\|\widehat F\|_\infty\ll_{W,\theta,\kappa,\lambda,\sigma}X^{1-\sigma}\) 对每个固定 \(0<\sigma<s_0\) 成立。以下证明中，小弧部分完全无条件。主弧沿用项目的 Dirichlet GRH 和相应的 \(\zeta\) RH 推论。[Shao–Teräväinen，定理 4.3](https://arxiv.org/pdf/2006.05954#page=13) · [项目的 GRH 进程误差接口](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/51accf7d3b274610843de61a60e002ca42c67176/lean/Conjectures/Goldbach/GrhProgressionError.lean#L3897)

## 小弧上按实际模数取绝对平均

令 \(Q=X^\lambda\)。主弧为既有的 \(\|\alpha-a/r\|_{\mathbb R/\mathbb Z}\le Q/(rX)\)，取所有约化 \(a/r\) 且 \(r\le Q\)。小弧上，对于所有整数 \(1\le j\le Q\)，有

$$
\|j\alpha\|>Q/X .
\tag{1}
$$

若不等式不成立，把最近整数除以 \(j\) 约分即落入主弧。取 \(\alpha\in[0,1)\) 为代表并置 \(\omega=\alpha/m_0\)，则 \(\|j\omega\|\ge\|j\alpha\|/m_0\)。设 \(\delta=X^{-\lambda/8}\)。对任一实际素数前缀高度 \(x\asymp_W X\)，旋转 \(n\omega\) 在整数 \(1\le n\le10x\) 上完全 \(\delta\)-等分布。

具体地，任取这段内长度至少 \(10\delta x\) 的等差进程，步长 \(h\ll_W\delta^{-1}\)。对所有 \(1\le |k|\le H=\lceil\delta^{-2}\rceil\)，有 \(|k|h\ll_W\delta^{-3}<Q\)。用 (1) 和几何和，进程上 \(e(kn\omega)\) 的平均绝对值至多 \(O_W(\delta^{-1}Q^{-1})\)。对任意圆周 Lipschitz 函数取第 \(H\) 阶 Fejér 平均，一致逼近误差 \(\ll \|G\|_{\rm Lip}(\log H)/H\)，来自 Fejér 核的一阶距离矩。非零 Fourier 项的总误差 \(\ll_W \|G\|_{\rm Lip}H\delta^{-1}/Q\)。二者都是 \(o(\delta)\|G\|_{\rm Lip}\)。这对每个 \(x\asymp_W X\) 及所有这些进程一致。

定理 4.3 的关键是 \(\psi(p)\) 对全部模数共用一个相位。取标准圆环一次旋转和固定归一后的 \(e(\omega p)\)，其 Haar 均值为零，Lipschitz 范数归一到至多 1。对每个有贡献的 \(d\)，因 \((d,m_0)=1\)，两个条件 \(p\equiv b_0\bmod m_0,\ p\equiv-2\bmod d\) 给模 \(m_0d\) 的一个约化类 \(a_d\)。不同 \(d\) 对应不同模数。固定轮长使得 \(m_0X^\kappa\le x^{1/3-\epsilon_{\rm ST}}\) 对所有物理前缀成立。故小弧上一致有

$$
\sum_{\substack{d\le X^\kappa\\(d,m_0)=1}}
\left|\sum_{\substack{t\le x\\t\equiv a_d\ (m_0d)}}
\Lambda(t)e(\omega t)\right|
\ll_{W,\kappa} X^{1-\lambda c_{\rm ST}/8}L^2 .
\tag{2}
$$

此处使用定理 4.3 对实际模数的绝对平均，故原 \(\mu(d)\) 和截断可直接保留，无需良因子分解。相位 \(e(\alpha i)=e(-\omega b_0)e(\omega p)\) 的共同常数不改变估计。

在原 \(p\) 窗的上下前缀相减。在区间内逐项按 \(1/\log t\) 部分求和，先按 \(d\) 取绝对和，再用 (2) 的统一前缀界。去掉高次素幂每个 \(d\) 粗付 \(O_W(X^{1/2}L^{O(1)})\)。所以对 \(\alpha\) 在小弧上有

$$
|\widehat F(\alpha)|
\ll_{W,\theta,\kappa,\lambda}
X^{1-\lambda c_{\rm ST}/8}L^{O(1)}
+X^{1/2+\kappa}L^{O(1)} .
\tag{3}
$$

真右权没有进入此处的进程平均。输入只涉及单个真素数的裸相位，所以没有隐含固定差素数对、真右商或物理 Type II 的假设。[定理 4.3 的实际相位、模数范围和总等分布定义](https://arxiv.org/pdf/2006.05954#page=13)

## 主弧的原物理进程和尾系数

写 \(\alpha=a/r+\xi\)，\(|\xi|\le Q/(rX)\)。固定 \(d\)，拆成 \(i\bmod r\) 的相容类，最多 \(r\) 条，每条使用物理模 \(m_0[d,r]\)。真 \(p\asymp X\) 大于该模，非约化行不含真素。项目 GRH 误差给每条真实素数前缀误差 \(O_W(X^{1/2}L^{O(1)})\)，已在这一步去高次素幂并除回 \(\log p\)。乘平滑相位 \(e(\xi(t-b_0)/m_0)\) 只多 \(O_W(1+X|\xi|)\)。全部 \(d\) 和物理类的误差因此为

$$
O_W(X^{1/2+\kappa+\lambda}L^{O(1)})
\tag{4}
$$

因为 \(r(1+X|\xi|)\le 2Q\)。连续项的共同积分取原物理窗，为 \(\int e(\xi(t-b_0)/m_0)\,dt/\log t\)，模 \(\ll_W X\)。

为核对放宽后的系数，取平方自由 \(d\)，令 \(g=(d,r)\)，\(e'=d/g\)，故 \((e',m_0r)=1\)。给定一个兼容的 \(i\bmod r\)，加 \(e'\mid w\) 只多一条 \(e'\) 模条件，其真素 \(p\equiv-2\bmod e'\) 是单位。CRT 相位不变，连续密度多 \(1/\varphi(e')\)。因此主项的完整有号系数是

$$
\sum_{\substack{g\mid\operatorname{rad}(r)\\(g,m_0)=1}}
\mu(g)b_{r,a}(g)
\bigl[S_{m_0r}(X^\kappa/g)-S_{m_0r}(X^\theta/g)\bigr],
\qquad
S_N(u)=\sum_{\substack{j\le u\\(j,N)=1}}\frac{\mu(j)}{\varphi(j)} .
\tag{5}
$$

\(b_{r,a}(g)\) 是可行 \(i\bmod r\) 的相位和除以 \(\varphi(m_0r)\)。用 \(|b_{r,a}(g)|\le r/\varphi(m_0r)=X^{o(1)}\) 即够。两端 \(u\) 至少 \(X^{\theta-\lambda}\)。\(\zeta\) RH 给 \(\sum_{j\le u}\mu(j)/j=O_\epsilon(u^{-1/2+\epsilon})\)。将 \(\mathbf1_{(j,N)=1}\mu(j)/\varphi(j)\) 写成它的原系数 \(\mu(j)/j\) 与乘法函数 \(h_N\) 的卷积。\(h_N(\ell^j)=\ell^{-j}\) 若 \(\ell\mid N\)，否则 \(h_N(\ell^j)=-\ell^{-j}/(\ell-1)\)，故 \(\sum_j|h_N(j)|j^{1/2-\epsilon}\ll_\epsilon N^\epsilon\)。这给 \(S_N(u)\ll_\epsilon N^\epsilon u^{-1/2+\epsilon}\)。所以 (5) 乘连续积分后为 \(O_W(X^{1-(\theta-\lambda)/2+o(1)})\)。该法在 \(\kappa<1/3\) 不需要修改。合并 (3)–(5) 得到全频率估计。[原主弧分解与 Euler 卷积](../Chen39GrhDivisorBand.md#主弧上的实际进程序列)

## 真实目标集上的幂余量

取 \(|E|\asymp X^{1-\eta_E}\)，其中 \(E\) 可是原窗实际坏集的任意子集。\(k(n)\) 单射，因此 Cauchy–Schwarz 和 Bessel 对实际 \(C\) 给

$$
\begin{aligned}
\sum_{n\in E}|(F*C)(k(n))|
&\le |E|^{1/2}\|\widehat F\,\widehat C\|_{L^2(\mathbb R/\mathbb Z)}\\
&\le |E|^{1/2}\|\widehat F\|_\infty\|C\|_2\\
&\ll |E|X^{1-\sigma+\eta_E/2}(1+\log\log X)^{1/2}.
\end{aligned}
\tag{6}
$$

若 \(0<\eta_E\le\sigma\)，相对 \(|E|X/L^4\) 的误差为 \(O(X^{-\sigma/3})\)。一般只需 \(\eta_E<2\sigma\)，任何比 \(\sigma-\eta_E/2\) 小的正数都是归一后的幂次节省。整个壳来自原卷积的同一项，可在具有 \(\Xi(E)\gg |E|X/L^4\) 的轮上按这个量扣除。

例如固定 \(\theta=6/25,\ \kappa=33/100,\ \lambda=1/8\)，实际支付 \(X^{.240}<d\le X^{.330}\)。主弧的两个节省分别为 \(9/200\) 和 \(23/400\)，小弧为 \(c_{\rm ST}/64\)（可取任意严格较小指数以吸收对数）。可取 \(\sigma=\tfrac12\min(9/200,c_{\rm ST}/64)\)，此处 \(c_{\rm ST}=c(1,2,1/600)>0\)。同法对任意固定 \(\kappa<1/3\) 有效。\(c_{\rm ST}\) 随距三分之一的裕量而定，以上范围只覆盖固定指数，剩余逼近 \(y\) 的活动端带和独立的真半素切换项仍需估计。这是纸面推导。
