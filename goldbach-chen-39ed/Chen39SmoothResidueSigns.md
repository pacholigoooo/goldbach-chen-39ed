# 原光滑高段在固定余类上的符号

取 39ed 困难 B 支的 $w=b+Wi,\ p=5w-2=b_0+m_0i,\ m_0=5W$，保留原左窗及有符号右权 $C(j)=B_+(j)-B_-(j)$。记 $L=\log X,\ J=1+\log L,\ A=2/5,\ B=9/20,\ y\asymp X^{1/3}$，左权为
$$
 F(i)=\mathbf1_{I_L}(i)\mathbf1_{p\ {\rm prime}}
      \sum_{d\mid w,\ X^A<d\le X^B,\ P^+(d)<y}\mu(d).
$$
以下估计对这个完整光滑段成立，使用经典 Bombieri–Vinogradov 定理、素数定理和无条件 Möbius 和估计。取固定平方自由 $H$，$(H,m_0)=1$，可含任意预定的有限组轮外素数。[原完整光滑段与分母 1 的计算](normal-sol/39ed-真左长除数的双线性切片.md#越过筛限的真素零频反例) · [Bombieri 的定理](https://www.cambridge.org/core/journals/mathematika/article/abs/on-the-large-sieve/4AE92826645F6F3393D30AF0D2767346) · [Lee–Leong 的 Mertens 函数界](https://arxiv.org/abs/2208.06141)

记 $k=k(n)$，原右点为 $v(j)$，两侧相配时 $p(i)=n-v(j)$。定义
$$
\mathcal Z_H(E)=\frac{m_0\nu_{m_0}}{\varphi(m_0)}
 \sum_{n\in E}\ \sum_{i+j=k(n)}
 \frac{\mathbf1_{I_L}(i)C(j)}{\log p(i)\log w(i)}
 \prod_{\ell\mid H}\frac{\ell}{\ell-2}
 \mathbf1_{\gcd((n-v(j))(n-v(j)+2),H)=1}.
$$
两个对数只在原宏观左窗内取值。分母整除 $H$ 的有理点周围各取半宽 $L^K/X$，组成弧集 $\mathfrak M_H$，$K$ 为充分大的固定数。以 $e(z)=\exp(2\pi iz)$ 和正号 Fourier 变换记，对任意原目标集合 $E$ 有
$$
 \sum_{n\in E}\int_{\mathfrak M_H}\widehat F(\alpha)\widehat C(\alpha)
              e(-k(n)\alpha)\,d\alpha
   =-\frac5{18}\mathcal Z_H(E)+O_H(|E|XJ/L^5).                 \tag{1}
$$
每个 $\ell\mid H$ 对同一见证剔除 $v\equiv n,n+2\bmod\ell$ 两类。其余类的倍数 $\ell/(\ell-2)$ 精确。式 (1) 保留任意 $E$ 和真 $C$ 的符号，当前还需要这个实际右端和与其他弧的单侧比较。

## 原余类的系数

固定 $i\equiv a\bmod H$，写 $N=m_0H,\ q_a=b_0+m_0a,\ w_a=b+Wa$。若 $(q_a,N)>1$，该类在宏观窗内没有实际素数。其余类令 $G=(w_a,H)$。对原平方自由 $d$，设 $g=(d,H), e'=d/g$。相容条件为 $g\mid G,\ (e',N)=1$。真素数在模 $N$ 取 $q_a$，在模 $e'$ 取 $-2$，两者唯一合成一个模 $Ne'$ 的约化类。对 $g\mid G$，任给平方自由 $e'$ 与 $N$ 互素便得到相应 $d=ge'$，原光滑性恰要求 $P^+(e')<y$，这里 $g$ 固定且 $X$ 充分大。

记
$$
 T_N(z)=\sum_{\substack{j\le z,\ (j,N)=1\\P^+(j)<y}}\frac{\mu(j)}{\varphi(j)},
 \quad K_a=\sum_{g\mid G}\mu(g)
        [T_N(X^B/g)-T_N(X^A/g)] .                             \tag{2}
$$
无实际素数的类置 $K_a=0$。在任一共同物理前缀内，$\sum_{i\equiv a\bmod H}F(i)$ 的主项精确为 $(K_a/\varphi(N))\int dt/\log t$，积分在原 $p$ 窗与前缀的交上。对模 $Ne'\ll_H X^{.45}$ 用普通 BV，固定 $N$、每个模数的标记重数至多 $\tau(H)$，故总误差为 $O_{H,D}(X/L^D)$，$D$ 可任取。下文涉及的前缀使用同一上界。

## 主项的任意固定阶展开

令 $S_N(z)=\sum_{j\le z,\,(j,N)=1}\mu(j)/\varphi(j)$。对固定 $N$ 和任意 $D$ 有 $S_N(z)\ll_{N,D}(1+\log z)^{-D}$。这由经典 Mertens 界部分求和得到 $\sum_{j\le z}\mu(j)/j$ 的同阶界，再与带绝对正阶矩的 Euler 修正卷积即可。对 $s>0$，$S_N$ 的级数为 $\zeta(1+s)^{-1}H_N(s)$，其中
$$
 \nu_N=H_N(0)=
 \prod_{\ell\mid N}(1-1/\ell)^{-1}
 \prod_{\ell\nmid N}\left(1-\frac1{(\ell-1)^2}\right)>0.
$$
这里 $2\mid N$，轮外乘积绝对收敛。分部求和后用支配收敛得 $\int_1^\infty S_N(v)\,dv/v=\nu_N$。[Euler 卷积的各素幂系数](Chen39GrhDivisorBand.md#主弧上的实际进程序列)

对 $z=X^t/g,\ t\in\{A,B\},\ g\mid H$，有 $z<y^2,\ z/y\gg_H X^{.06}$。非光滑项恰有一枚素数 $P\ge y$，其余因子小于 $P$。由 $\mu(P)=-1$，
$$
 T_N(z)=S_N(z)+\sum_{h\le z/y,\,(h,N)=1}\frac{\mu(h)}{\varphi(h)}
                 \sum_{y\le P\le z/h}\frac1{P-1}.
$$
固定 $N$ 的素因子都小于 $y$。在内和用素数定理，以 $\int_y^{z/h}du/(u\log u)$ 替代，误差可任取对数幂。端点若恰好是素数，单项 $O(1/y)$ 也可吸收。外层绝对和 $O(L)$。交换积分与求和，得
$$
 T_N(z)=\int_1^{z/y}\frac{S_N(v)}{v(\log z-\log v)}\,dv+O_{H,D}(L^{-D}).
$$
因为 $\log v/\log z$ 一致小于 1，展开分母并用 $S_N$ 的任意阶对数衰减。对任意固定 $m\ge0$，
$$
 T_N(z)=\sum_{j=0}^m\frac{M_{j,N}}{(\log z)^{j+1}}+O_{H,m}(L^{-m-2}),
 \qquad M_{j,N}=\int_1^\infty S_N(v)(\log v)^j\,\frac{dv}{v},\quad M_{0,N}=\nu_N.
$$

取 $m=\omega(G)$。式 (2) 中的 $\sum_{g\mid G}\mu(g)f(\log g)$ 正好是在 0 处以 $\log\ell,\ \ell\mid G$ 为步长的 $m$ 阶前向差分乘 $(-1)^m$。对每步用微积分基本定理。施于 $(tL-s)^{-j-1}$ 时，$j\ge1$ 的项均为 $O_H(L^{-m-2})$。故
$$
 K_a=
 \frac{(-1)^m m!\,\nu_N}{L^{m+1}}
 \left(B^{-m-1}-A^{-m-1}\right)\prod_{\ell\mid G}\log\ell
 +O_H(L^{-m-2}).                                             \tag{3}
$$
未强制轮外小素数时，系数为 $-5\nu_N/(18L)+O_H(L^{-2})$。若只强制一枚 $\ell\mid w$，系数变成 $+425\nu_N\log\ell/(324L^2)+O_H(L^{-3})$。强制 $m$ 枚时首项符号为 $(-1)^{m+1}$。这是未取右权前真素数在各固定整类中的渐近符号。对 $E$ 内每个点的真右权仍使用 (1)。[有限余类与差分复算](../tools/CheckChen39SmoothResidueSigns.py) · [一阶符号及常数的 Lean 引理](Chen39SmoothResidueSigns.lean)

## 从固定整类回到任意目标

构造原整数格上的参考权
$$
 U(i)=\mathbf1_{I_L}(i)\,\frac{N}{\varphi(N)}
                         \frac{K_{i\bmod H}}{\log p(i)} .
$$
每类的格距在 $p$ 上是 $N$。积分换为该格上的和只需有界端点误差。由前缀 BV 和部分求和，在 $a'/H+\beta,\ |\beta|\le L^K/X$ 上，$\widehat F-\widehat U=O_{H,K,D}(XL^{-D})$，$D$ 可在固定 $K$ 后任取。替换误差乘 $\|\widehat C\|_\infty\le\|C\|_1\ll XJ/L^2$，再乘总弧长 $O_H(L^K/X)$，对每个原目标可做到 $O_{H,D'}(XL^{-D'})$。

参考权可以逐点去掉截弧。把 $K_{i\bmod H}$ 展成固定的有限 Fourier 和，$\mathbf1_{I_L}(i)/\log p(i)$ 由部分求和写成区间指示的线性组合，系数绝对和 $O(1/L)$。对任意一个整数区间，其 Fourier 核是两个端点相位之差除以 $1-e(\beta)$。在上述弧的补集，距当前谐波原点至少 $h=L^K/X$。对每个非零端点距离 $j$ 积分一次分部，逆变换的该端点贡献 $\ll_H 1/(h|j|)$，$j=0$ 时 $\ll_H\log X$。这里的有限个区间边界和分母导数的总积分均 $\ll_H1/h$。在相关的 $O(X)$ 个原整数格点上求绝对和，至多 $O_H(h^{-1}\log X)$。乘原 $\|C\|_\infty\ll L^2$，取足够大的固定 $K$ 后，尾项逐目标为 $O_H(X/L^6)$。于是所选弧的贡献可直接写为 $(U*C)(k)$ 加该误差。

最后用 (3)。有任一 $\ell\mid G$ 的全部项已多省一个 $1/L$。由于 $\|C\|_1\ll XJ/L^2$，连同其余类的二阶项，对每个目标费用 $O_H(XJ/L^5)$。不强制任何 $\ell$ 的实际条件是 $(p(i)(p(i)+2),H)=1$。在原窗可用 $1/\log w(i)$ 替换 $1/L$，差是 $O(1/L^2)$。每个 $\ell\mid H$ 在 $(N/\varphi(N))\nu_N$ 中相对原轮增加的因子为 $\ell/(\ell-2)$。这些恒等式给出 (1)。特别地，若再加入一枚新素数 $\ell$，写 $\mathcal Z_{H,\mathrm{bad}}(E)$ 为原 $\mathcal Z_H(E)$ 限制在 $v(j)\equiv n$ 或 $n+2\bmod\ell$ 的同一有符号和，则
$$
 \mathcal Z_{H\ell}(E)-\mathcal Z_H(E)
 =\frac{2\mathcal Z_H(E)-\ell\mathcal Z_{H,\mathrm{bad}}(E)}{\ell-2}.
$$
这给出了额外有理弧的实际增量，且可对原右支分别代入。上面的无条件证明按固定 $H$ 取常数。

## 同一有符号式对增长轮的一致估计

在项目的 Dirichlet GRH 下，对所有平方自由的 $H\le X^{.001},\ (H,m_0)=1$，取以 $a/H$ 为中心、半宽 $h=X^{-.99}$ 的全部 $H$ 条弧。它们互不相交。此时 (1) 的余项可一致取为 $O_W(|E|X L^{-5+o(1)})$。例如可同时把所有不属原轮、且 $\ell\le c\log X$ 的素数加入 $H$，其中 $0<c<.001$ 固定。这个估计保留整个光滑壳、任意 $E$ 和原有符号右端。

**素数进程和截弧。** 每个 $a$ 的每个相容 $d$ 只占一个模 $Ne'$ 的约化类，模至多 $m_0X^{.451}$。GRH 给单类共同物理前缀误差 $O_W(\sqrt X L^{O(1)})$，所以每个 $a$ 的总误差 $\ll X^{.95+o(1)}$。此处固定 $a,d$ 后 $g=(d,H)$ 唯一。乘 $\exp(2\pi i\beta i)$ 部分求和至多再乘 $O(1+Xh)$，跨 $H$ 行相加。弧长至多 $2Hh$，配回 $\|\widehat C\|_\infty\ll XJ/L^2$ 后，每个目标的替换余项 $\ll X^{.972+o(1)}$。参考格点积分的误差也在此界内，因为 $|K_a|\ll \tau(H)L^{O(1)}=X^{o(1)}$。参考核去弧时每个谐波最多 $O(H)$ 个积分边界，每个非零端点距离 $j$ 的界为 $O(H/(h|j|))$。全部 $H$ 个谐波的系数均为 $X^{o(1)}$。按上节在物理格上求绝对和并乘 $\|C\|_\infty$，余项至多 $H^2h^{-1}X^{o(1)}\le X^{.992+o(1)}$。[项目的普通素数进程估计](Chen39GrhDivisorBand.md#主弧上的实际进程序列)

**随轮变化的 Möbius 和。** 记 $b_H$ 为非负乘法系数，级数为 $\prod_{\ell\mid H}(1-\ell^{-s}/(\ell-1))^{-1}$。则 $S_N(v)=\sum_{b\le v} b_H(b)S_{m_0}(v/b)$。对任意固定 $j$，
$$
 \sum_b b_H(b)(1+\log b)^j\ll_j (\log L)^{O_j(1)}.
$$
在 $s=0$ 的级数值由素数倒数和控制。其对数各阶导数的绝对值受 $\sum_{\ell\mid H}(\log\ell)^j/\ell$ 的固定倍数控制。$\ell\le L^2$ 用素数 Mertens 估计，$\ell>L^2$ 用 $\sum_{\ell\mid H}\log\ell\le .001L$ 和 $(\log x)^{j-1}/x$ 的单调性。对指数函数求固定阶导数即得上界。因此 $\int_1^\infty |S_N(v)|(1+\log v)^j\,dv/v\le L^{o(1)}$，且对任何固定 $D$、$z\asymp X^\gamma$、$.05\le\gamma\le .45$，$|S_N(z)|\ll_D L^{-D+o(1)}$。后一式可用 $1+\log z\le(1+\log b)(1+\log(z/b))$ 直接推出。

所有 $g\mid H$ 的 $X^t/g$ 仍大于 $yX^{.06}$。上节积分展开到 $j=7$，各项系数 $|M_{j,N}|\le L^{o(1)}$，每个截断的余项一致为 $O(L^{-9+o(1)})$。写 $a_\ell=\log\ell/L,\ s_g=\log g/L$。对 $k\ge1,\ t\in\{A,B\}$，分母幂的交替和满足精确式
$$
 D_k(t,G)=\sum_{g\mid G}\frac{\mu(g)}{(t-s_g)^k}
 =\frac{(-1)^{\omega(G)}}{(k-1)!}
     \int_0^\infty u^{k-1}e^{-tu}\prod_{\ell\mid G}(e^{a_\ell u}-1)\,du .
$$
由 $0\le e^x-1\le e^x$ 且 $\sum_{\ell\mid G}a_\ell\le .001$，可统一取 $|D_k(t,G)|\le(t-.001)^{-k}$。若一枚 $\ell\mid G$ 满足 $\ell\le L^9$，对该因子用 $e^x-1\le xe^x$，进一步得到 $|D_k(t,G)|\le k a_\ell(t-.001)^{-k-1}\ll_k\log L/L$。这些界避免逐个因子绝对相加造成的 $\tau(G)$ 损失。

**配回真右端。** 对 $G=(w(i),H)$，展开余项为 $O(\tau(G)L^{-9+o(1)})$。在原左窗有
$$
\sum_i \tau((w(i),H))\ll_W X\prod_{\ell\mid H}(1+1/\ell)+\tau(H)
 \ll_W X L^{o(1)} .
$$
这由 $\ell\nmid W$ 及逐个 $g\mid H$ 数 $g\mid w(i)$ 得到。乘以参考权公因子 $N/(\varphi(N)\log p)\ll L^{-1+o(1)}$ 和 $\|C\|_\infty\ll L^2$，余项逐目标 $\ll X L^{-8+o(1)}$。级数中的 $j\ge1$ 各项已有 $L^{-2}$ 和有界的 $D_{j+1}$，可用较强的 $\|C\|_1\ll XJ/L^2$，逐目标 $\ll X L^{-5+o(1)}$。

对 $j=0$，$G=1$ 给 $D_1(B,1)-D_1(A,1)=-5/18$。若 $G$ 含 $\ell\le L^9$，上述额外的 $\log L/L$ 已足以给同一逐目标误差。余下 $G>1$ 的每个点强制某枚 $\ell\mid H,\ \ell>L^9$ 整除 $w(i)$，这样的 $i$ 至多
$$
 \ll_W \sum_{\ell\mid H,\ \ell>L^9}(X/\ell+1)\ll_W X/L^8+L.
$$
对这些点用 $\|C\|_\infty\ll L^2$ 与 $D_1$ 的一致上界即可。最终只有 $(p(i)(p(i)+2),H)=1$ 的首项留在主量中，且可将 $1/L$ 换回 $1/\log w$，完成增长轮的 (1)。它所控制的是这组实际有理弧，对全部其他频率和真实 $\mathcal Z_H(E)$ 的大小还要另行估计。

增长轮去掉大素因子的误差是配回原 $C$ 以后才小的。例如取轮外素数 $\ell$，令 $X=\ell^{1000},\ H=\ell$。在 $\ell\mid w(i)$ 的整类，$\log_X\ell=.001$，截点差给 $K_a\sim (1415/1074906)\nu_{m_0\ell}/L>0$。这个类的真系数仍有 $1/L$ 量级，其格点少使逐目标卷积中的费用足够小。整数复算还对照了 477 组真实同余系数、864 组有号差分和两个有限窗中的 1,450 个实际素数左点。四个代数与有限积引理已经由 Lean 4.36 严格核验，峰值 3.10 GiB。[可重跑的整数检查](../tools/CheckChen39SmoothResidueSigns.py) · [Lean 引理](Chen39SmoothResidueSigns.lean)
