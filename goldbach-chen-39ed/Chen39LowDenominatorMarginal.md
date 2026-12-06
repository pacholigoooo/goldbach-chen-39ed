# 分块下筛权的小分母系数

沿用[同点筛的约分分母展开](astra-central/Chen39CentralTargetGram.md)。固定一条轮类、一个窗口和同一份真实右端集合。记 $L=\log X$，$Z=\lfloor X^\kappa\rfloor$，$P=\prod_{7<p\le Z}p$，$D=\lfloor\sqrt X\rfloor$。这里只用该文构造的分块点态下权。其加法 Fourier 系数是 $a_k s_k(j)$，其中

$$
$$

约定 $\lambda_d=0$ 当 $d>D$。对充分大的 $X$ 和 $11\le Y\le Z$，有

$$
 \sup_{k\mid P,\ k\le Y}|k a_k|
 \ll_\kappa \frac{(1+\log Y)^4}{L^2}. \tag{1}
$$

### 对较大素数所在的块取平均

块的边界 $z_i=Z^{2^{-i}}$ 满足 $z_{i+1}=\sqrt{z_i}$。取边界 $T=z_j$ 使 $Y\le T\le Y^2$。将素数块分成 $H=\{i<j\}$ 和 $S=\{i\ge j\}$，前者的素数全部大于 $T$。对一组块 $A$，记 $U_A=\prod_{i\in A}U_i$，$E_A=\sum_{i\in A}D_i\prod_{h\in A\setminus\{i\}}U_h$，$M_A=U_A-E_A$，其中 $U_i,D_i$ 是原构造的偶数阶上权与下一项。完整下权满足精确恒等式

$$
 M_{H\cup S}=U_H M_S-E_H U_S .
$$

在均匀 CRT 模型里对高块的命中变量取期望，各个素数以概率 $2/p$ 独立命中。设 $V_H=\prod_{T<p\le Z}(1-2/p)$。原分块估计给出 $0\le\mathbf E U_H\ll V_H$、$0\le\mathbf E E_H\ll V_H$，常数与所取边界无关。具体地，令 $V_i$ 为块内的避开概率，由 $\mathbf E U_i/V_i\le 1+e_i$、$\mathbf E D_i/V_i\le e_i$ 和 $\sum_i e_i=O(1)$，对全部高块乘积以及单个带标记的块求和即可。

以各素数的命中指示量为变量。$M_S,U_S$ 的每个单项式系数的绝对值至多为 1，因为选定的素数唯一确定各块的标签数，至多一个块能超出其偶数截断一项。因此对高块取完期望后，低块多项式的每个单项式系数 $c_e$ 满足 $|c_e|\ll V_H$。它也精确等于 $\sum_{h\mid P_H}\lambda_{eh}2^{\omega(h)}/h$，这里 $P_H$ 为高块素数积。

对于 $k\le Y$，$k\mid P$ 的全部素因子都在低块。将原式中的 $m$ 按低、高素因子分解，就有

$$
 \ll V_H\prod_{7<p\le T}(1+2/p).
$$

Mertens 乘积估计给 $V_H\ll(\log T/\log Z)^2$，最后一个乘积为 $O((\log T)^2)$。代入 $T\le Y^2$ 即得 (1)。这里的 CRT 期望仅用于计算筛权系数，右端的素性和筛选条件仍取在实际整数上。

### 真实右库需要的同余误差

令 $F$ 为原轮类的实际右库指示，$N=\sum F$，$\nu_d$ 为逐素避开 $0,-2,-6,-8$ 的 CRT 概率，记

$$
 \Delta_d=\max_{b\bmod d}\left|\sum_{q\equiv b\ (d)}F(q)-N\nu_d(b)\right|.
$$

在 $k\le Y$ 的展开中，用 $N\widehat\nu_k$ 代替 $\widehat F$。对每个目标 $n$，由 Ramanujan 和的除数公式和 CRT 边际相容性，误差至多为 $\sum_{k\le Y,k\mid P}|a_k|2^{\omega(k)}\sum_{d\mid k}d\Delta_d$。先对 $d$ 求和，再用 $\sum_{m\le Y}2^{\omega(m)}/m\le(1+\log Y)^2$，得到一致界

$$
 \big|S_{F,\le Y}(n)-S^{\rm model}_{F,\le Y}(n)\big|
 \ll_\kappa L^{-2}(1+\log Y)^6
       \sum_{d\mid P,\ d\le Y}2^{\omega(d)}\Delta_d . \tag{2}
$$

取原分界 $Y=\exp(20(\log\log X)^2/\log\log\log X)$。若 $N\gg X V_4(Z)$，只需再证明

$$
 \sum_{d\mid P,\ d\le Y}2^{\omega(d)}\Delta_d
       \ll \frac{N}{(\log\log X)^{12}}. \tag{3}
$$

于是 (2) 是 $o(N/L^2)$，因为 $(1+\log Y)^6/(\log\log X)^{12}\to0$。原模型对每个目标的下界是 $N V_6(n,Z)/(2V_4(Z))$，且 $V_6(n,Z)/V_4(Z)\gg L^{-2}$。分母大于 $Y$ 的模型尾部也是 $o(N/L^2)$，两项误差合计只消耗上述逐目标主项的 $o(1)$ 比例。用 $N\gg XV_4(Z)$，再结合原稿对实际大分母的 $O_\kappa(L^6)$ 例外估计，供给仍至少为常数乘 $XV_6(n,Z)$，可以使用原窗的真陈左端转移。若要用于 39ed，$F$ 需保留同一右端上真素 $q,q+6$ 以及原题两个真实伴随条件。这个 $F$ 的总量下界和式 (3) 均待证明。[模型和 Ramanujan 展开](astra-central/bilinear-part/RightLowAPCriterion.md) · [逐目标主项的独立复核](队员进展/独立复核-Astra.md) · [左端转移的精确假设](../tools/Chen39DHRSevenTransfer.lean)

有限复算将 8 个素数分成 3 块，逐一试过每个块的 3 个截断深度和 4 个分界。在 108 组设置中，直接对高素数的全部命中状态取期望，再以有理数核对了 8,019 个边际系数和 8,019 个约分系数。[精确复算程序](../tools/CheckChen39LowMarginal.py)
