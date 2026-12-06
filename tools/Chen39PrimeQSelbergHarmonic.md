# 真素数母列的三色 Selberg 分母

取 \(X\to\infty\)，固定三个截点指数 \(A_i>0\)、余半级 \(B>0\) 与 \(0<\kappa<\min A_i\)。记
\[
 Z=\lfloor X^\kappa\rfloor,\qquad Y_i=\lfloor X^{A_i}\rfloor,\qquad R=\lfloor X^B\rfloor.
\]
固定有限数量的已标记素数可以随 \(X\) 移动，每一个都大于 \(Z\)。令 \(\mathcal L\) 为这些素数。对 \(p>Z\) 记 \(k_p=\#\{i:p\le Y_i\}\)。高筛真实密度在 \(p\notin\mathcal L\) 处为 \(g(p)=k_p/(p-1)\)，截断 Selberg 分母及 Euler 积是
\[
 G(R)=\sum_{\substack{d\mid \prod_{p>Z,\ k_p>0,\ p\notin\mathcal L}p\\d\le R}}
          \prod_{p\mid d}\frac{g(p)}{1-g(p)},\qquad
 V=\prod_{\substack{p>Z,\ k_p>0\\p\notin\mathcal L}}(1-g(p)).
\]
以下给出这两个真实有限量的上筛系数 \(1/(VG(R))\) 的渐近上界。误差对 \(\mathcal L\) 一致，且可同时用于任意固定有限组余级与截点。

## 正系数压缩

设 \(h(n)\) 为 \(\prod_i n_i=n\) 且各 \(n_i\) 的素因子至多 \(Y_i\) 的有序三元组数。逐素数分配指数给出 \(h\) 是乘法函数。\(k_p>0\) 时 \(h(p^e)={e+k_p-1\choose e}\)。\(k_p=0\) 时，正指数的系数为零。

对每个 \(n\le R\)，令 \(d\) 包含 \(p>Z,\ p\notin\mathcal L\) 且 \(v_p(n)=1\) 的全部素数，并设 \(m=n/d\)。在 \(h(n)>0\) 的项上，\(d\) 属于 \(G\) 的真实支撑。由于 \((d,m)=1\)，
\[
 \frac{h(n)}{n}=\prod_{p\mid d}\frac{k_p}{p}\,\frac{h(m)}m,\qquad
 \frac{k_p}{p}\le \frac{g(p)}{1-g(p)}.
\]
映射 \(n\mapsto(d,m)\) 单射。放开配对的乘积约束并利用非负性，得到
\[
 \sum_{n\le R}\frac{h(n)}n \le G(R)\!
 \prod_{p\le Z}\bigl(1-\tfrac1p\bigr)^{-3}
 \prod_{p\in\mathcal L}\bigl(1-\tfrac1p\bigr)^{-k_p}
 \prod_{\substack{p>Z,\ k_p>0\\p\notin\mathcal L}}
     \left(\bigl(1-\tfrac1p\bigr)^{-k_p}-\tfrac{k_p}{p}\right).
\]
这里最后一个 Euler 因子只允许指数 0 或至少 2。对 \(1\le k\le3,\ p\ge2\)，它位于 \([1,1+22/p^2]\)。把正指数幂级数的系数上界为 \({e+2\choose2}\)，再用 \(p^{-1}\le1/2\) 得到 22。于是末积为 \(1+O(1/Z)\)，标记积同样为 \(1+O(\#\mathcal L/Z)\)。

对 \(p>Z\)，\(1-k_p/(p-1)=(1-1/p)^{k_p}(1+O(p^{-2}))\)。去掉标记素数使积只变化 \(1+O(\#\mathcal L/Z)\)。因此
\[
 VG(R)\ \ge\ (1-O_{\#\mathcal L}(1/Z))\,
     \left(\prod_i\prod_{p\le Y_i}(1-1/p)\right)
       \sum_{\substack{n_1n_2n_3\le X^B\\P^+(n_i)\le Y_i}}\frac1{n_1n_2n_3}.
 \tag{1}
\]
所有整数端点已包含在有限式中。母列的小筛只改变前置单位 \(V_0(T,Z)\)。式 (1) 自身没有目标 \(T\) 的限制。换端时只需按实际高筛修改三个 \(A_i\)。

## 最窄余级

若 \(B\le\min_i A_i\)，式 (1) 的每个三元组自然满足对应的素因子上限。把连续区域 \(x_i\ge1,\ \prod_i x_i\le X^B\) 按 \(n_i=\lfloor x_i\rfloor\) 划分。每块的 \(dx_1dx_2dx_3/(x_1x_2x_3)\) 积分不超过 \(1/(n_1n_2n_3)\)，所以实对数坐标下的单纯形体积给出
\[
 \sum_{n_1n_2n_3\le X^B}\frac1{n_1n_2n_3}
       \ge \frac{(B\log X)^3}{6}.
\]
由 Mertens 乘积公式，式 (1) 给出
\[
 \liminf_{X\to\infty} VG(R)\ \ge\
  e^{-3\gamma}\frac{B^3}{6A_1A_2A_3}.
 \tag{2}
\]
在原真 \(q\) 母列中 \(A_1=.091,\ A_2=A_3=.0019\)，最窄余级 \(2B=.0036\)，所以适用 (2)。对于全部 \(.0036\le 2B\le.0038\)，上筛系数上界仍是原有理证书的 \(48A_1A_2A_3 e^{3\gamma}/(2B)^3+o(1)\)。此段原来的六标已在 \(X^{.0019}\) 之上，因此没有任何已标记素数进入半级 \(R\) 的整数支撑。

## 其余余级的初等上界

令 \(L=\log X\)，\(P(Y)=\prod_{p\le Y}(1-1/p)\)。固定一色截点 \(A>0\) 和 \(Y=\lfloor X^A\rfloor\)，在所有 \(Y\)-光滑整数 \(n\) 上赋质量 \(P(Y)/n\)，记录变量 \(S=\log n/L\)。有限个素数的几何级数给出总质量恰为 1，各指数独立且 \(v_p(n)\) 的期望是 \(1/(p-1)\)。因此
\[
 {\mathbb E}S=\frac1L\sum_{p\le Y}\frac{\log p}{p-1}=A+o(1).
\]
最后一步来自第一 Mertens 公式及收敛的素数平方误差。式 (1) 右边正是三个这样选取的独立变量满足 \(S_1+S_2+S_3\le B\) 的概率，乘因子 \(1-O(1/Z)\)。

对 \(0\le u<v\)，整个调和质量为 \((v-u)L+O(1)\)。这个误差对 \(u,v\) 一致，因为 \(H_{\lfloor X^w\rfloor}=L(w)_++O(1)\) 对任意实数 \(w\) 成立。坏素数 \(p>Y\) 的并集费用至多
\[
 \sum_{Y<p\le X^v}\frac1p
   \left(H_{\lfloor X^v/p\rfloor}-H_{\lfloor X^u/p\rfloor}\right).
\]
若 \(\xi=\log p/L\)，括号为 \(L((v-\xi)_+-(u-\xi)_+)+O(1)\)。固定 \(u,v,A\) 时，坏素数倒数总和有界。素数倒数的 Mertens 公式在固定分箱给出 \(\sum_{X^r<p\le X^s}1/p\to\log(s/r)\)。于是将坏项除以 \(L\) 后取极限，再交换两个普通积分，得到
\[
 \limsup\frac{\text{并集费用}}{L}\le
   \int_A^v ((v-\xi)_+-(u-\xi)_+)\frac{d\xi}{\xi}
     =\int_u^v\log_+(x/A)\,dx .
\]
将区间与 \([0,eA]\) 相交并用真实质量非负，便得到固定分箱的下界
\[
 \liminf {\mathbb P}(u<S\le v)
     \ \ge\ \frac{e^{-\gamma}}{A}\int_u^v \rho_0(x/A)\,dx,\qquad
 \rho_0(t)=(1-\log_+ t)_+ .
\]
这里 \(\rho_0(0)=1\)。这条不等式只用一次坏因子并集扣费。任意移动窗口 \(0\le u\le v\) 的质量另有一致上界 \(P(Y)(L(v-u)+O(1))\)，直接放开光滑条件即可。

取第一色的截点 \(A_1=a\)，其余两色为 \(A_2=A_3=c\)。设 \(F_{1,X}\) 是第一色的分布函数。用移动窗口上界逐点控制 \(F_{1,X}(B)-F_{1,X}(B-S_2-S_3)\)。若 \(S_2+S_3>B\)，也可用全窗口 \([0,B]\)，同一不等式仍成立。\(n=1\) 的端点质量为 \(P(Y_1)\)，计入 \(O(1)\) 项。于是
\[
 \liminf VG(R)\ \ge\
 e^{-\gamma}\left(\int_0^{B/a}\rho_0(t)\,dt -\frac{2c}{a}\right).
 \tag{3}
\]
切换时 \(B=a=D/2\)，积分为 1，切换的数值保持原样。

若 \(B\le a\)，在 \(S_2+S_3\le B\) 时，第一色的 \(n\le X^{B-S_2-S_3}\) 都合法。精确调和下界给出 \(F_{1,X}(B-S_2-S_3)\ge P(Y_1)L(B-S_2-S_3)\)。在伴随两色内取有限个完全落在 \(x+y\le B/c\) 的矩形并使用固定分箱下界，然后细分网格。由 (1) 得
\[
 \liminf VG(R)\ \ge\
 e^{-3\gamma}\!
 \int_{\substack{x,y\ge0\\x+y\le B/c}}
  \rho_0(x)\rho_0(y)\bigl(B/a-(c/a)(x+y)\bigr)\,dx\,dy .
 \tag{4}
\]
在 \(B\le c\) 的区段，(4) 恢复精确的单纯形系数 (2)。对其余固定余级，用 (3)、(4) 及既有线性上权取好的上界。分箱右端点的 \(\rho_0\) 下界和所有矩形积分均用有理数。保持原窗口、筛参数及 447 的点态分母，复算扣费为 \(<.792797670686\)、\(<.180250834509\)、\(<.024985810421\)。基项 \(>.998667848818\)，净余量 \(>.00063353\)。[初等分箱复算](Chen39PrimeQSelbergElementaryCertificate.py)

## 核验范围

Lean 验证了真实 Selberg 最优权的 \(VG\) 归一化以及带截积的标签和最小公倍数重数。最窄余级的 \(\tau_3\) 有限压缩、Euler 校正 \(\exp(22/Z)\)、精确三重调和体积、三色实际局部密度的 \(10/Z\) 误差和 Mertens 归一均已编译。出口 prime_q_lowest_band_siftedSum 在所有充分大的整数 \(X\) 上同时覆盖 \(.0036\le 2B\le.0038\)，保留真实的加权余项 \(\sum_{m\le R^2}3^{\omega(m)}|\operatorname{rem}(m)|\)。上述 (3)、(4) 及高上界的合并为纸面证明和有理数核算。 [真右窗](Chen39PrimeQTwoCompanions.md) · [有限 Selberg 权](Chen39PrimeQSelbergFinite.lean) · [调和压缩](Chen39PrimeQSelbergHarmonic.lean) · [精确体积](Chen39PrimeQSelbergLogVolume.lean) · [三色实际 Euler 积](Chen39PrimeQSelbergPhysical.lean) · [Mertens 与最窄余级](Chen39PrimeQSelbergMertens.lean)
