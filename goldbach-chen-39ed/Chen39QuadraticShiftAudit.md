# 二次移位的真陈素数

记 \(A_i=i(i+1)\)，\(K=\lfloor X^\kappa\rfloor\)。这里讨论的是从原整数 \(q\) 出发，在 \(q+A_i\) 中找实际真陈素数。\(P_2\) 始终按重数计。

## 兼容行与固定差

可取的普通粗陈行是 \(q\equiv3,5\bmod6\)。偶数 \(q\) 的全部 \(q+A_i\) 都偶。若 \(q\equiv1\bmod6\)，则 \(q+A_i\) 模 3 只可能为 0 或 1。真素且大于 3 时只能为 1，于是陈条件迫使 \(q+A_i+2=3r\)，其中 \(r\) 也是实际素数。若在这个单独行上声称除 \(O(X^{1-\delta})\) 个 \(q\) 外均至少命中一次，将推出每个大整数尺度有 \(\gg X/K\) 个真正仿射素数对 \(r,3r-2\)。因为每个命中整数 \(t\) 只对应至多 \(K\) 个 \(q=t-A_i\)。在 \(q\equiv3\bmod6\) 可取 \(i\equiv1\bmod3\)，在 \(q\equiv5\bmod6\) 可取 \(i\equiv0,2\bmod3\)，两种情况都使 \(t=q+A_i\equiv5\bmod6\)。

固定差六要求 \((j-i)(j+i+1)=6\)。非负指标上仅 \((i,j)=(0,2),(2,3)\)，正指标上只有 \((2,3)\)。因此 \(K\) 的增长只帮助单点和可变间距问题。若用两束 \(q+A_i,q+A_i+6\) 并要求两个伴随都真正满足 \(P_2\)，全体 \(q\) 上的正项平均就恰为原固定差真实右库与三角移位序列的卷积。在内部物理窗每个真实右点被计 \(K\) 次，仍需要这个预置真实库的正供给。

固定一枚预先指定的素数 \(s\mid q+A_i+2\) 又多一层限制。若 \(t+2=sF(i)>s\)，则 \(\Omega(t+2)\le2\) 强迫 \(F(i)\) 是真素数。固定 \(s\) 时，\(i^2+i+q+2\equiv0\bmod s\) 至多有两个根类。若 \(s>K\)，所有 \(i\) 合起来在 \(q\bmod s\) 上至多允许 \(K\) 个剩余类。大素标签不能为逐 \(q\) 生成自由整数位置。

## 任意固定小幂上的正比例真陈下界

对任意固定 \(0<\kappa<1/2\)，在两条兼容行**各自**有 \(\gg_\kappa X\) 个 \(q\in[X,2X]\)，每个有 \(\gg_\kappa K/(\log X)^2\) 个不同 \(i\in[1,K]\) 使 \(q+A_i\) 是真陈素数。还可要求 \(q+A_i+2\) 的每枚素因子大于 \(X^\rho\)，其中 \(\rho>0\) 固定，例如 \(\rho=1/9\)。

令 \(C(t)\) 为这样的粗真陈指示，限制于 \([X,3X]\)。用 Lewulis 定理 1.3 取 \(x=2X\)，在 \([X,2X]\) 有 \(\gg X/\log^2 X\) 枚这样的真素，真素幂误收可删去。删掉 \([X,X+2K^2+2]\) 内至多 \(O(K^2)\) 个整数，余量仍为原量级。每个这样 \(t\) 在每条兼容行均有 \(\asymp K\) 个合法 \(i\) 使 \(q=t-A_i\in[X,2X]\)。因此 \(T(q)=\sum_{i\le K}C(q+A_i)\) 在每条行上一阶和 \(\gg XK/\log^2 X\)。[Lewulis 定理 1.3](https://arxiv.org/pdf/1601.02873#page=1)

对第二矩，\(i\ne j\) 考虑四条互异仿射式 \(q+A_i,q+A_i+2,q+A_j,q+A_j+2\)。取小固定正幂粗筛截止，四根 Selberg 上筛给每一对的上界
\[
 \ll\frac{X}{(\log X)^4}
 \prod_{\substack{\ell>3\\\ell\mid d(d-2)(d+2)}}(1+B/\ell),
 \qquad d=A_j-A_i .
\]
无局部可行类时该对贡献为零。标准整数进程余项可取固定幂次节省，因为所有仿射斜率为一、每素禁根至多四枚。碰根的稀疏因子可以实算平均。将积展开成平方自由 \(r\mid d(d^2-4)\) 的 \(B^{\omega(r)}/r\) 和。对 \(r\le K\)，固定 \(i\)，每个素模最多六个 \(j\) 根，故共有 \(\ll6^{\omega(r)}(K^2/r+K)\) 个 \((i,j)\)。所得两项为 \(O(K^2+K(\log K)^{O(1)})\)。对 \(r>K\)，每个 \((i,j)\) 的系数和至多 \(K^{-1+o(1)}\)，因为非零整数 \(d(d^2-4)\) 的大小 \(O(K^6)\)。对角只需两根上筛，贡献 \(\ll KX/(\log X)^2\)。故 \(\sum T(q)^2\ll XK^2/(\log X)^4\)。柯西不等式给出所述逐行正比例。这项证明可同时要求每个好 \(q\) 有 \(\gg K/\log^2X\) 对实际相邻选中指标，且每对指标差 \(O(\log^2X)\)。所有对应真陈整数的间距是 6 的倍数且至多 \(O(K\log^2X)\)。

更一般，固定 \(B_0>0\)，对任意 \(W\le(\log X)^{B_0}\) 和 \(b,i_0\bmod W\)，若 \(a=b+A_{i_0}\) 满足 \((a(a+2),W)=1\)，则在 \(q\equiv b\bmod W\) 上至少 \(\gg_{B_0,\kappa} X/W\) 个底数各有 \(\gg_{B_0,\kappa} K/(\varphi_2(W)\log^2 X)\) 枚来自 \(i\equiv i_0\bmod W\) 的真陈点。此处 \(\varphi_2(W)\) 计模 \(W\) 上使 \(a,a+2\) 均为单位的剩余类数。Lewulis 给 \(\gg_{B_0} X/(\varphi_2(W)\log^2 X)\) 枚内窗粗陈点，每枚对应 \(\asymp K/W\) 个指标。四根上筛先剥 \(W\)，给 \((X/W)(W/\varphi(W))^4\) 除以 \(\log^4X\) 的基础上界，碰根平均照旧，只展开与 \(W\) 互素的除数。枚举 \(i\) 或 \(j\) 时有效区间为 \(K/W\)，相应二次首项 \(W^2\) 在每个所枚举素模上可逆。结合 \(\varphi_2(W)\asymp W(\varphi(W)/W)^2\) 得所述柯西量级。模六兼容条件若有需要可先并入 \(W\)。

仅有真库密度、上筛容量及多对数模的真陈进程下界无法将该证明提升至幂次例外。取素数 \(\ell\asymp\exp(\sqrt{\log X})\)。对 \(v\bmod\ell\)，删除全部使 \(1+4(t-v)\bmod\ell\) 为平方（包括 0）的真陈 \(t\)。对任一合规进程 \(a\bmod W\)（\(W\le(\log X)^{B_0}\)），其真库质量 \(M\gg X/(\varphi_2(W)\log^2 X)\)，各模 \(\ell\) 子类质量 \(m_h\ll X/(W\ell)+1\) 可按整数直接数。二次特征满足
\[
 \ell^{-1}\sum_v\left|\sum_h m_h\left(\frac{1+4(h-v)}{\ell}\right)\right|^2
 =\sum_hm_h^2-M^2/\ell
 \ll M^2(\log X)^2/\ell .
\]
删除的零类至多 \(\max m_h\)。Chebyshev 在全部 \(O((\log X)^{2B_0})\) 个约化类上并界后，可选同一个 \(v\) 保留每个合规进程至少三分之一的实际真库。对全部 \(q\equiv v\bmod\ell\)，因 \(1+4A_i=(2i+1)^2\)，剩余真库没有任何命中。每条模六行因此都有 \(X^{1-o(1)}\) 个例外。该构造删过真库，不断言完整陈素库有这么多例外。

## 圈法在二次短样上的实际门槛

设一个带号余项 \(g\) 支持于长度 \(O(X)\) 的物理整数区间，\(\sum_n|g(n)|^2\le X^{1+o(1)}\)，且 \(\|\widehat g\|_\infty\ll X^{1-\sigma}\)。若 \(\kappa+\sigma>1/2\)，则有常数 \(c,\delta>0\)，对除 \(O(X^{1-\delta})\) 个 \(q\) 外的原整数，
\[
 \left|\sum_{i\le K}g(q+A_i)\right|\ll K X^{-c}.
\tag{A}
\]

证明取 \(R=X^\eta\)，主弧 \(a/r+\xi\) 满足 \(r\le R\)、\(|\xi|\le 2R/(rK^2)\)。二次 Weyl 界在余弧给 \(|S_K|\ll K R^{-1/2} X^{o(1)}\)，由分母截到 \(K^2/R\) 的 Dirichlet 逼近即可。主弧逐模分组给
\[
 S_K(a/r+\xi)=r^{-1}G_r(a)\int_0^K e\bigl(\xi(x^2+x)\bigr)\,\mathrm dx
              +O(r(1+|\xi|K^2)).
\]
有 \(|G_r(a)|\le\sqrt{2r}\)，积分 \(\ll K(1+|\xi|K^2)^{-1/2}\)。故主弧上的 \(\int |S_K|^2\ll R(\log R)+R^4/K^2\)，取 \(3\eta<2\kappa\) 即为 \(R X^{o(1)}\)。Parseval 对阈值 \(KX^{-c}\) 给出例外上界
\[
 X^{1+2c-\eta+o(1)}
 +X^{2-2\sigma-2\kappa+\eta+2c+o(1)} .
\]
取 \(\eta,c\) 足够小便证 (A)。\(i\) 的一个固定剩余类可作同样估计，二次首项常数只改隐常数。

(A) 可重用已有陈氏小权的真 Fourier 余项，但需要先证明同一带号权在二次样上的结构化主项及绝对误差。Grimmelt–Teräväinen 的定义 2.4 使用两个预筛伴随权上盖和线性卷积尺度 \(X\)。其定理 7.9 将 Fourier 幂省和一个 \(H_R\) 控制的结构化余项分开。论证并未给出后一个余项在 \(q+A_i\) 上相对实际二次局部积的估计，故不直接满足这里的输入。即使备齐该项，单以现有小 \(\sigma\) 用 (A) 也只涵盖 \(\kappa\) 接近 \(1/2\)。[Grimmelt–Teräväinen 定理 7.9](https://arxiv.org/html/2508.16400v1#S7.SS4)

二次粗筛主项本身可逐 \(q\) 支付。在兼容 \(i\bmod3\) 后，对素数 \(\ell>3\) 用 \(q+A_i,q+A_i+2\) 的实际根数 \(\nu_\ell(q)\le4<\ell\)。若筛至 \(X^{\rho'}\) 且 \(\rho'\) 相对 \(\kappa\) 足够小，平方自由 \(r\) 的余项至多 \(4^{\omega(r)}\)，基本引理给
\[
 \gg K\prod_{3<\ell<X^{\rho'}}(1-\nu_\ell(q)/\ell)
 \gg K/(\log X)^4
\]
个粗点，保留每条式至多 \(O_\kappa(1)\) 个素因子。这个点态输入仍缺把一个中心从粗筛提升到真素、把其伴随降低到 \(P_2\) 的有号算术。

## 原始文献与官仓的适用边界

- 蔡迎春和卢明高原文的推论在每个长度 \(x^{.972}\) 的实际整数区间给 \(\gg x^{.972}/\log^2 x\) 枚陈素数。即使 \(K^2\) 达到该尺度，也只控制连续区间。Baier–Zhao 与 arXiv:2610.41356 的 \(n^2+h\) 定理只含一个真素轴。后者定理 1.2 的主要下界具有 \(X^{2/5}\le H\le X/2\)、\(n^2+h\le X\)、对 \(h\le H\) 取 \(O_C(H/\log^C X)\) 例外。不能直接用于底部 \(q\asymp X\)、而平方变量只到 \(X^\kappa\) 的 \(q+A_i\) 真陈样本。经典 prime-plus-square 幂次例外也只控制一个素轴。[蔡–卢推论](https://bibliotekanauki.pl/articles/1216105.pdf#page=1) [Baier–Zhao](https://arxiv.org/abs/math/0701577) [二次论文定理 1.2](https://arxiv.org/pdf/2610.41356#page=2) [Zaccagnini 原文](https://doi.org/10.1112/S0025579300015114)
- Li–Xue–Zhang 的 Piatetski–Shapiro 陈结果在 \(\gamma>1-0.03208/(2^{38}+17)\) 时有真陈稀序列，取 \(\lfloor j^{1/\gamma}\rfloor\)。该指数范围不含二次，也无可变整数常项的例外结论。[原文定理 1.3、1.4](https://arxiv.org/pdf/2305.00864#page=5)
- 官仓的混合 Piatetski–Shapiro 主声明用双素加法和 \(\gamma_1,\gamma_2\in[.9,1]\)，例外量词为对每个固定 \(\epsilon>0\) 的 \(\epsilon X\)。该范围不含二次，也没有移位伴随 \(P_2\) 的掩码。公开二次路线的初始下筛任务处理固定 \(4k^2+1\) 的粗数，并把局部积渐近写为输入。两处都不提供几乎所有常项上的二次真陈下界。[官仓混合声明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0036fd16b98e7dd3b7e709da2a49c3930996fa83/lean/Conjectures/Goldbach/MixedPiatetskiShapiroAsymptotic.lean#L1353) [固定二次式下筛任务](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/32649827cbf25b70bd25370b74005194cc9fd4e5/research/problems/quadratic-primes/routes/levent-prime-value-sieve/tasks/L-quadratic-primes-sieve-initial-lower-bound.json#L3)
