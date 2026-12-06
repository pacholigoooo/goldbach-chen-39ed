# 项目 Dirichlet GRH 与真长除数的四分之一级别

沿用 39ed 困难支中的 $w=b+Wi,\ p=5w-2=b_0+m_0 i$，$m_0=5W$ 固定，$(b,W)=(b_0,m_0)=1$，$W$ 为 210 的倍数。在原宏观左窗 $p,w\asymp X$ 中取
$$
 F(i)=1_{p\ {\rm prime}}\sum_{\substack{X^\theta<d\le X^\kappa\\d\mid w}}\mu(d),
 \qquad 0<\theta<\kappa<1/4 .
$$
外层分解中的 $P^+(d)<y\asymp X^{1/3}$ 在此段自动满足。$C$ 是原有符号右权，右素数、伴随和因子标签仍在同一个点上，$\|C\|_2^2\ll X(1+\log\log X)$。记 $e(t)=\exp(2\pi i t)$。[原物理和式 (1) 与右权](normal-sol/39ed-真左长除数的双线性切片.md)

取 $0<\lambda<\theta$。用官仓调用的 Dirichlet GRH，有 $\|\widehat F\|_\infty\ll X^{1-\sigma}$，其中可任取固定的
$$
0<\sigma<\min\{1/4-\kappa,\lambda,(\theta-\lambda)/2,1/2-\kappa-\lambda\}.
$$
特别取 $\theta=.150,\ \kappa=.240,\ \lambda=.020,\ \sigma=.009$。对 $|E|\asymp X^{1-\eta},\ 0<\eta\le.01$，Cauchy 和 Bessel 给
$$
 \sum_{n\in E}|(F*C)(k(n))|
 \le |E|^{1/2}\|\widehat F\|_\infty\|C\|_2
 =o(|E|X/\log^4 X).
$$
$k(n)$ 在这一行单射。这是原真权的正宽除数段。剩余高段和真实半素切换仍待证明。下文的圆法论证采用纸面证明，项目已提供 GRH 输入和普通素数进程误差的 Lean 声明。[官仓调用 GRH 的位置](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/51accf7d3b274610843de61a60e002ca42c67176/lean/Conjectures/Goldbach/RedTeamBCircleSignedMiss.lean#L56) · [普通进程误差](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/51accf7d3b274610843de61a60e002ca42c67176/lean/Conjectures/Goldbach/GrhProgressionError.lean#L3897)

两个异常近似相等的判据、物理模数的 Euler 函数分解和示例参数的余量已通过 Lean 4.36 严格核验，峰值 3.09 GiB。整数复算另覆盖 10,858 组约化分母平均、4,293 组物理余类和 126 个 Euler 局部卷积系数。[三个有限引理](Chen39GrhDivisorBand.lean) · [可重跑的核验脚本](../tools/CheckChen39GrhDivisorBand.py)

## 小弧上的同一个有理数

令 $D=X^\kappa,Q=X^\lambda$，主弧取到分母 $s\le Q$、半宽 $Q/(sX)$。固定平方自由的 $d$，只有 $(d,m_0)=1$ 的项可能出现。将 $p$ 的物理进程用加法正交展开，得到 $m_0d$ 个裸素数和的相位 $\gamma_j=\alpha/m_0+j/(m_0d)$，每项系数的模为 $1/(m_0d)$。

对每个 $\gamma_j$ 取约化 $h/q$ 使 $q\ll_W\sqrt X,\ |\beta|=|\gamma_j-h/q|\ll_W 1/(q\sqrt X)$，取整和前缀高度常数可并入隐常数。Baker–Harman 引理 12 的估计给
$$
 \left|\sum_{p'\ {\rm prime}\atop p'\ \text{在原左窗}}e(\gamma_jp')\right|
 \ll (\log X)^{O(1)}
 \left(X^{3/4}+\frac{X}{q(1+X|\beta|)}\right).
$$
具体地，原 $\Lambda$ 和的两项误差为 $\sqrt{Xq}$ 和 $X\sqrt{q|\beta|}$，各至多 $O(X^{3/4})$。在两个物理前缀取差，剔除素幂，并在原窗上用 $1/\log p'$ 部分求和即可。也可把 Dirichlet 的截点取足够大的固定倍数 $\sqrt X$，以满足所有宏观前缀的 $|\beta|\le x^{-1/2}$。[文献中引理的精确形式及用法](https://backoffice.biblio.ugent.be/download/596692/598848#page=26)

仅当 $q\ll X^{1/4},\ |\beta|\ll X^{-3/4}/q$ 时，第二项才可能大于 $X^{3/4}$。每个这样的近似映回原频率的候选 $m_0h/q-j/d$。若两个候选不同，它们相距至少 $1/(dd'qq')$；而两项距离之和乘这个分母为 $O_W(D^2X^{-1/2})=o(1)$。故所有这些候选都是同一个 $A/s$，且 $s\ll DX^{1/4}$。固定 $d$，$q$ 至少是 $A/s+j/d$ 的约化分母。在所有 $j$ 上平均该约化分母的倒数，至多为 $2^{\omega(d)}/[s,d]$。逐素来看，可能约去一个素因子 $\ell\mid d$ 时，恰有一个模 $\ell$ 的 $j$ 产生这种约分，平均乘数小于 2；若 $v_\ell(s)>1$，该处无约分。由 $\sum_{d\le D}(d,s)/d\le \tau(s)(1+\log D)$，所有特殊近似的总费用至多
$$
 \frac{X^{1+o(1)}}{s(1+X|\alpha-A/s|)}.
$$
对小弧 $\alpha$，要么 $s>Q$，要么 $|\alpha-A/s|>Q/(sX)$。连同全部普通项，得到 $X^{o(1)}(DX^{3/4}+X/Q)$。

## 主弧上的实际进程序列

写 $\alpha=a/r+\xi,\ (a,r)=1,\ r\le Q,\ |\xi|\le Q/(rX)$。对每个 $d$，用物理模 $m_0[d,r]$，按 $i\bmod r$ 分出至多 $r$ 个进程。真素数 $p\asymp X$ 大于该模，非约化的类没有贡献。官仓的真素进程前缀误差为 $O_W(\sqrt X(\log X)^{O(1)})$，这是 $\Lambda$ 误差剔除素幂后的结果。乘 $e(\xi i)$ 并除回 $\log p$，每类至多多付 $O(1+X|\xi|)$。因此原段总误差为 $O_W(DQ\sqrt X(\log X)^{O(1)})$。

各进程的连续主项有共同积分 $\int e(\xi(t-b_0)/m_0)\,dt/\log t$，绝对值 $\ll X$，积分端点是原 $p$ 窗。令 $g=(d,r),\ e'=d/g$。因 $d$ 平方自由，$(e',m_0r)=1$。对每个可行的 $i\bmod r$，条件 $e'\mid b+Wi$ 唯一确定 $i\bmod e'$，且 $p\equiv-2\bmod e'$ 为单位。所以主项中 $e'$ 的依赖恰是 $1/\varphi(e')$，而 $e(ai/r)$ 的相位不变。主项系数合为
$$
 \sum_{\substack{g\mid{\rm rad}(r)\\(g,m_0)=1}}\mu(g)b_{r,a}(g)
 \left[S_{m_0 r}(X^\kappa/g)-S_{m_0r}(X^\theta/g)\right],\qquad
 S_N(t)=\sum_{j\le t,\ (j,N)=1}\frac{\mu(j)}{\varphi(j)} .
$$
$b_{r,a}(g)$ 为相容 $i\bmod r$ 上相位和除以 $\varphi(m_0r)$，故模至多 $r/\varphi(m_0r)\ll_W X^{o(1)}$。物理区间若以 $i$ 为积分坐标，固定因子 $m_0$ 进入同一积分。

RH 给 $\sum_{j\le t}\mu(j)/j=O_\epsilon(t^{-1/2+\epsilon})$，由 Mertens 函数的 RH 界部分求和并用 $\sum_{j\ge1}\mu(j)/j=0$ 即得。将 $\mathbf1_{(j,N)=1}\mu(j)/\varphi(j)$ 写成 $\mu(j)/j$ 与乘法函数 $h_N$ 的 Dirichlet 卷积。对 $k\ge1$，其系数为 $h_N(\ell^k)=\ell^{-k}$ 若 $\ell\mid N$，否则为 $-\ell^{-k}/(\ell-1)$。于是 $\sum_j |h_N(j)|j^{1/2-\epsilon}\ll_\epsilon N^\epsilon$。其中不整除 $N$ 的素数给绝对收敛乘积，整除 $N$ 的素数给 $\prod_{\ell\mid N}(1-\ell^{-1/2-\epsilon})^{-1}\ll_\epsilon N^\epsilon$。相应地 $|S_N(t)|\ll_\epsilon N^\epsilon t^{-1/2+\epsilon}$。对上式有 $g\le Q$，两个 Mertens 截点都至少是 $X^{\theta-\lambda}$，故主项为 $O_W(X^{1-(\theta-\lambda)/2+o(1)})$，这里 $o(1)$ 表示可用任意固定正指数吸收。合并两部分得到所述全频率上界。[Mertens 函数与 RH 的关系](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/B01C7628DF4D57CAE8410901FD6A9321/S0305004124000306a.pdf#page=2)

独立复核还给出更紧的主项。仅 $g\mid b+Wi$ 一条限制就将相容类数降至 $r/g$，因此 $|b_{r,a}(g)|\ll_W X^{o(1)}/g$。每个 Mertens 截点的 $g^{1/2}$ 与其合并，再用 $\sum_{g\mid r}g^{-1/2}\le\tau(r)$，主项可改为 $O_W(X^{1-\theta/2+o(1)})$。示例中限制 $\sigma$ 的一项仍是 $1/4-.240$。

后续直接在实际模数上应用共同相位估计，上界已达任意预定的 $\kappa<1/3$。[三分之一级别与独立复核入口](Chen39DivisorThird.md)
