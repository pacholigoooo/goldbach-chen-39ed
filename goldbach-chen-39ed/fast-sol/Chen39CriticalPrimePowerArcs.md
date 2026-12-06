# 近筛限三因子的素幂分母与扩大主弧

沿用原相容 B 行 \(p=b_0+m_0i=5w-2\)，原真素窗 \(I_p\)、原右权 \(C=B_+-B_-\) 和目标下标 \(k(n)\)。固定 \(0<c_1<c_2<1\)，只取

$$
c_1y<P<c_2y,\ P\ {\rm prime},\ \mu(d)^2=1,\ (d,m_0)=1\},
\qquad y\asymp X^{1/3}.
$$

左权仍为 \(F(i)=\mathbf1_{p\in I_p,\ p\ {\rm prime}}\sum_{d\in\mathcal D,\,d\mid w}\mu(d)\)。\(\mathfrak M(Z)\) 表示原 \(\alpha\) 圆上约化分母 \(r\le Z\)、半宽 \(Z/(rX)\) 的主弧并。取 \(Q_0=X^{.02}\)，\(Q_1=X^{.172}\)。无条件有某个固定 \(\sigma>0\) 使

$$
\sup_{\alpha\in\mathfrak M(Q_1)\setminus\mathfrak M(Q_0)}
|\widehat F(\alpha)|\ll X^{1-\sigma}.
\tag{1}
$$

原频率 \(\alpha\) 的整个主弧环都在 (1) 内，包括所有素幂分母、所有分子和小分母的较宽两侧。此前 \(\omega=\alpha/m_0=A/q+\beta\) 的 \(X^{.140}\le q\le X^{.165}\)、\(|\beta|\le X^{-.994}\) 也可撤掉平方自由条件。四阶 Heath–Brown 分解所得普通 I、II 型仍由原小弧估计支付。下面只讨论三个自由变量的余箱，逐项给出原 \(0.9988\) 检查和扩圈的 \(0.99985\) 计算。[物理和式、三因子分解和旧频段](Chen39CriticalTypeIII.md)

## 两个频率参数和实际截窗

取 \(\alpha\in\mathfrak M(Q_1)\setminus\mathfrak M(Q_0)\)，选大弧中心 \(a/r\) 并选取与 \(\alpha\) 相邻的实数提升。写 \(\omega=\alpha/m_0=A/q+\beta\)，其中 \(A/q\) 是 \(a/(m_0r)\) 的约分。于是 \(r=q/(q,m_0)\)，\(r\le q\le m_0r\)，并且 \(\beta=(\alpha-a/r)/m_0\)。令 \(B=1+X|\beta|\)，有

$$
Q_0/m_0\le qB\le(m_0+1)Q_1 .
\tag{2}
$$

上界来自大弧的半宽。下界分两种。若 \(r>Q_0\) 则 \(q>Q_0\)，否则小弧条件给 \(m_0|\beta|>Q_0/(rX)\)。在已知固定宽度频段，也有 \(q<P\) 及 \(qB\gg X^{.140}\)。

临界余箱仍由 \(s x_1x_2x_3=p\)，\(s\le X^{8\epsilon_H}\)，\(\epsilon_H=.0001\) 构成。三个自由变量的尺度 \(N_i\) 在 \(X^{1/3-2\epsilon_H+o(1)}\) 与 \(X^{1/3+\epsilon_H+o(1)}\) 之间，其系数为 \(1\) 或 \(\log\)。保留除数标签 \(d\) 和小盒合并系数 \(a_s\ll X^{o(1)}\)。以相对宽度 \(X^{-\zeta}\)，\(\zeta=.0004\)，平滑因子窗和物理积前缀的两端。可取固定单调平滑阶跃的差，变化只在边条内，且全变差有固定界。

物理积边条至多 \(O(X^{1-\zeta}+1)\) 个整数。每个 \(p\) 的因子组合以及 \((p+2)/5\) 的除数标签不超过 \(X^{o(1)}\)。对单个因子边条，先按 \(s\) 分倍增尺度 \(S\)，则 \(S N_1N_2N_3\asymp X\)；一条边至多 \(O(N_i X^{-\zeta}+1)\) 个格点，乘其余变量和标签后也是 \(O(X^{1-\zeta+o(1)})\)。几处平滑的总差为 \(O(X^{.9996+o(1)})\)，对原窗口的各物理前缀一致。去掉高次真素幂付 \(O(X^{1/2+o(1)})\)，然后按实际 \(\log p\) 部分求和还原真 \(p\)。

## 素幂完整周期和零向量

固定 \(d=P h\) 与 \(s\)，记

$$
D_0=m_0h,\qquad D=PD_0,\qquad
q_s=q/(q,s),\qquad L_0=[D_0,q_s],\qquad {\cal L}=P L_0 .
$$

实际 \(p\) 的约化 CRT 类为 \(c_d\bmod D\)。若 \((D,s)>1\)，该项为空。否则乘积条件是 \(x_1x_2x_3\equiv c_d/s\bmod D\)。相位的有理部分化为 \(e(A_s x_1x_2x_3/q_s)\)，其中 \(A_s=A s/(q,s)\) 与 \(q_s\) 互素。由 \(q\le m_0Q_1<P\)，\(P\) 不出现在 \(q_s\)，并且与 \(L_0\) 互素。定义有效分母

$$
q_{\rm eff}=L_0/D_0=q_s/(q_s,D_0)=q/(q,sD_0).
\tag{3}
$$

最后一式由逐素赋值的 \(\min(v_\ell(q),v_\ell(s)+v_\ell(D_0))\) 得到。公共素数不能一律从 \(q_s\) 删掉。它在 \(q_s\) 中超出 \(D_0\) 的幂次仍在 \(L_0\) 中处理。

对 \(\ell\mid L_0\)，记 \(e_\ell=v_\ell(D_0), f_\ell=v_\ell(q_s), u_\ell=\max(e_\ell,f_\ell)\)。记 \(B_\ell(\mathbf k)\) 为模 \(\ell^{u_\ell}\) 的三变量完备和。它含 \(x_1x_2x_3\equiv c_d/s\bmod\ell^{e_\ell}\)，当 \(f_\ell>0\) 时还含分母 \(\ell^{f_\ell}\) 的原始加法相位，及模 \(\ell^{u_\ell}\) 的线性 Fourier 相位。所有 CRT 线性缩放是单位。对任意 \(e_\ell,f_\ell\)，有限 Parseval 给整周期平均

$$
\frac{1}{\ell^{3u_\ell}}\sum_{\mathbf k\bmod\ell^{u_\ell}}
 |B_\ell(\mathbf k)|^2
=
\begin{cases}
\ell^{3u_\ell},&e_\ell=0,\\
\ell^{3(u_\ell-e_\ell)}\varphi(\ell^{e_\ell})^2,&e_\ell>0.
\end{cases}
\tag{4}
$$

理由是系数在允许乘积的支撑上模为 1。单位乘积在模 \(\ell^{e_\ell}\) 有 \(\varphi(\ell^{e_\ell})^2\) 个分解，每个坐标有 \(\ell^{u_\ell-e_\ell}\) 个提升。公式 (4) 含全部非本原频率和零坐标。乘起各素幂，整个 \(L_0\) 上的完备和 \(B_0\) 有平均平方 \(L_0^3\varphi(D_0)^2/D_0^3\le L_0^3/D_0\)。这些素幂不需要有限域点态估计。

零向量的三个局部情形可逐条核算。

- \(0\le f_\ell\le e_\ell,\ e_\ell>0\)。有理相位在被指定乘积类上恒定，故绝对值恰为 \(\varphi(\ell^{e_\ell})^2\)。
- \(f_\ell>e_\ell>0\)。每个允许的单位乘积提升 \(v\equiv c_d/s\bmod\ell^{e_\ell}\) 有同样的 \(\varphi(\ell^{f_\ell})^2\) 个分解。对该等差列求原始加法和恰为零，整个零向量随之消失。
- \(e_\ell=0<f_\ell\)。设 \(f=f_\ell\)。先求和 \(x_3\)，得到 \(\ell^f\) 乘模 \(\ell^f\) 满足 \(x_1x_2=0\) 的对数。每个 \(v_\ell(x_1)=j<f\) 的层给 \((1-1/\ell)\ell^f\) 对，另有 \(x_1=0\) 的 \(\ell^f\) 对。故完备和恰为 \(\ell^{2f}[1+f(1-1/\ell)]\)。

在素数 \(P\) 上，零向量恰有 \((P-1)^2\) 个分解。记 \(K(\mathbf k)\) 为模 \({\cal L}\) 的完整 CRT 和。结合以上三种情形，

$$
\frac{|K(\mathbf 0)|}{{\cal L}^3}
\le \frac{1}{D}\frac{\tau(q_{\rm eff})}{q_{\rm eff}} .
\tag{5}
$$

凡有共享素幂 \(f_\ell>e_\ell>0\) 时左边为零。否则 \(q_{\rm eff}\) 仅由第三类素幂组成。

## 非零 Poisson 频率的周期平均

在真正的素数 \(P\) 上，使用 \(x_1x_2x_3=c_d/s\ne0\bmod P\) 的有限域完备和。三个频率非零时用 Deligne 的三重 Kloosterman 界 \(3P\)；恰一个或两个非零时，直接求和分别给 \(-(P-1)\) 或 \(1\)。三个全零已在 (5) 处理。[有限域界及其规范](https://people.math.ethz.ch/~kowalski/moment-theory.pdf#page=54)

令 \(\Phi\) 为三个平滑因子窗与物理积窗、三组系数和真实 \(e(\beta s x_1x_2x_3)\) 的乘积。以 \(e(-\mathbf u\cdot\mathbf x)\) 定义 Fourier 变换，则精确 Poisson 公式为

$$
{\cal L}^{-3}\sum_{\mathbf k\in\mathbb Z^3}
 K(\mathbf k)\widehat\Phi(\mathbf k/{\cal L}).
$$

取 \(\nu=.0007>\max(\zeta,\epsilon_H)\)，只留

$$
|k_i|\le K_i=\left\lceil{\cal L} B X^\nu/N_i\right\rceil .
\tag{6}
$$

在标准化盒上，任意固定阶混合导数由 \(X^\zeta B\) 的相应幂支付，对数权只多对数幂。逐坐标反复分部积分，超过 (6) 的坐标有任意固定幂的余量 \(X^{-(\nu-\zeta)}\)。配 \(|K|\le{\cal L}^3\) 仍可使截尾为任意固定的负幂。两条几何关系为

$$
K_i/L_0\gg_W X^{\nu-\epsilon_H+o(1)},\qquad
\max_i K_i\ll_W X^{.370+.172+\nu-1/3+2\epsilon_H+o(1)}<P .
\tag{7}
$$

第二条使用 \({\cal L}\le D q\) 和 (2)。因此非零 \(\mathbf k\) 在 \(P\) 上至少一坐标非零，即便在任意多个 \(L_0\) 素因子处全退化，仍可用 \(P\) 的 \(3P\) 界。每个 \(L_0\) 频率类在盒 (6) 中最多出现 \(O(\prod K_i/L_0^3)\) 次，正好能套完整周期的 (4)。所以

$$
\sum_{\substack{\mathbf k\ne0\\|k_i|\le K_i}}
 |K(\mathbf k)|^2
\ll P^2\frac{L_0^3}{D_0}\prod_i K_i
=D^2 q_{\rm eff}^{\,3}\prod_i K_i .
\tag{8}
$$

物理支持在各坐标都短于 \({\cal L}\)，因为 \({\cal L}\ge D\gg X^{.360}\) 而 \(N_i\le X^{1/3+\epsilon_H+o(1)}\)。故按 \({\cal L}\) 周期化的 Fourier Parseval 正好给

$$
\sum_{\mathbf k}|\widehat\Phi(\mathbf k/{\cal L})|^2
={\cal L}^{3}\|\Phi\|_2^2
\ll{\cal L}^{3}(N_1N_2N_3)X^{o(1)} .
$$

和 (8) 作 Cauchy 后，非零向量每对 \(d,s\) 的费用至多 \(D(q_{\rm eff} B X^\nu)^{3/2}X^{o(1)}\)。利用 \(q_{\rm eff}\le q\) 与 (2)，对 \(d,s\) 取绝对和给

$$
X^{2(.370)+8\epsilon_H+\frac32(.172+\nu)+o(1)}
=X^{.99985+o(1)} .
\tag{9}
$$

这仍保留每个原 \(d,s\) 和物理根条件。对旧固定宽窗口，用旧频率截断乘数 \(X^{.007}\) 替代 \(B X^\nu\) 即重得 \(2(.370)+\frac32(.165)+\frac32(.007)+.0008=.9988\)，同样容纳任意素幂。旧窗口任一充分大尺度都包含在新两组主弧之差内。其 \(rX|\alpha-a/r|\ll_W qX|\beta|\le O_W(X^{.171})\)，而 \(r\ge q/m_0\gg_W X^{.140}\) 使中心与所有旧主弧中心的距离远大于二者的弧宽。

## 大弧厚尾的零频和真实目标

对任意固定 \(x_2,x_3\) 在盒内，乘积窗的平滑权在 \(x_1\) 方向全变差为 \(O(L^{O(1)})\)，其中 \(L=\log X\)，因 \(s x_2x_3>0\) 且平滑边为单调阶跃。其线性相位步速为 \(|\beta|s x_2x_3\asymp|\beta|X/N_1\)。分部积分给

$$
|\widehat\Phi(\mathbf0)|
\ll X^{o(1)}\frac{N_1N_2N_3}{1+X|\beta|}
\ll X^{1+o(1)}/(s B).
\tag{10}
$$

这个 \(1/B\) 来自区间权的全变差，端点梯度的高度不会额外乘 \(X^\zeta\)。由 (5)、(10) 及 (3)，全部零向量费用至多

$$
\frac{X^{1+o(1)}}{q B}\!
\sum_{P}\frac1P
\sum_{h\ll X^{.370-1/3}}\frac{(q,h)}h
\sum_{s\le X^{.0008}}\frac{|a_s|(q,s)}s .
$$

这里 \((q,sD_0)\le m_0(q,h)(q,s)\)，并把 \(\tau(q_{\rm eff})\le X^{o(1)}\) 并入。对任意 \(M\ll X^{O(1)}\)，\(\sum_{v\le M}(q,v)/v\le(1+\log M)\sum_{t\mid q}\varphi(t)/t\)，所以三个和全为 \(X^{o(1)}\)。由 (2)，最终零频费用为 \(O(X^{.98+o(1)})\)。这个平均也涵盖 \(q_{\rm eff}=1\) 的行，小分母厚尾不需要逐行强行从 \(\tau(q_{\rm eff})/q_{\rm eff}\) 取幂次节省。

合并 (9)、(10)、平滑边费以及原 I、II 型，可例如取 \(\sigma=\min(.00005,.001/A_*)\)，其中 \(A_*\) 是原完全等分布指数，得到 (1)。对 \(|E|\asymp X^{1-\eta_E}\) 的真实目标，利用 \(k(n)\) 单射及原 \(\|C\|_2^2\ll X(1+\log L)\)，有

$$
\sum_{n\in E}\left|
\int_{\mathfrak M(Q_1)\setminus\mathfrak M(Q_0)}
 \widehat F(\alpha)\widehat C(\alpha)e(-k(n)\alpha)\,d\alpha\right|
\ll |E|X^{1-\sigma+\eta_E/2}\sqrt{1+\log L}.
\tag{11}
$$

归一到 \(|E|X/L^4\) 后，只要 \(\eta_E<2\sigma\) 就是固定幂省。任何固定 \(.02<\rho<13/75\) 也可用 \(Q_1=X^\rho\)，先将 \(\epsilon_H,\zeta,\nu\) 取到满足
\(2(.370)+8\epsilon_H+\tfrac32(\rho+\nu)<1\) 且 \(\nu>\max(\zeta,\epsilon_H)\)。实际大主弧互不交，因为相邻中心间距至少 \(1/(rr')\)，两宽乘 \(rr'\) 至多 \(2Q_1^2/X=o(1)\)。式 (11) 直接用于整圈联合积分。

剩余小弧是 \(\mathfrak m_{Q_1}\) 上合并且除回 \(\log p\) 的三因子谱与真实 \(\widehat C\) 的乘积。已付大弧总测度 \(O(Q_1^2/X)\)。对某些 \(\alpha\)，改选有理逼近也不能把 \(qB\) 降到该范围。例如取 \(\alpha=(\sqrt5-1)/2\)，则 \(\omega=\alpha/m_0\) 的二次整系数方程给 \(|\omega-A/q|\gg_W q^{-2}\)，故 \(qB\gg_W\sqrt X\)。目前从 \(\|T^*\|_2\ll X^{1/2+o(1)}\)、\(\|C\|_2\ll X^{1/2}\sqrt{1+\log L}\) 和 \(\|\widehat E_z\|_\infty\le |E|\) 只得到 \(|E|X^{1+o(1)}\) 的余区上界。直接用 \(\|\widehat E_z\|_2\le |E|^{1/2}\) 与 \(\|\widehat C\|_\infty\le\|C\|_1\) 也只给 \(|E|^{1/2}X^{3/2+o(1)}/L^2\)。余区还需真实 \(\|\mathbf1_{\mathfrak m_{Q_1}}\widehat {T^*}\widehat C\|_2=o(X^{3/2-\eta_E/2}/L^4)\) 或等效的有符号估计。[原余项的准确分账](Chen39CriticalTypeIII.md#原卷积上的已付投影和精确剩余)

用整数枚举及素幂分圆多项式归约核验了 143 组局部支撑和零向量，包括 34 组共享高幂的精确消失，并复算了 57,600 组 (3) 的分母恒等式。\(0.9988\) 和 \(0.99985\) 均按十万分整数复核。上述为纸面估计。
