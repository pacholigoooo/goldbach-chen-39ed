# 39ed 恰一主频的真素对投影

## 物理窗和精确符号

沿用共同物理整数窗 \(I=(L,U]\)、\(H=U-L=X/120+O(1)\)，
\(Q\asymp(\log X)^{12}\)、\(W=Q/(L-2)\)，以及原一维主弧 \(\mathcal M\)。
同一推导适用于半宽 \(W\asymp Q/X\) 的扩大分母覆盖。若从旧 \(Q_0\)
改用分母 \(3Q_0\) 和半宽 \(Q_0/(L-4)\)，下文的 \(Q\) 取实际分母上界。
A 支取 \((c,d)=(-8,-2)\)，B 支取 \((-2,4)\)。把三式写成
\(f_0(u)=u,\ f_1(u)=5u+c,\ f_2(u)=5u+d\)，设第 \(i\) 式的斜率为 \(A_i\in\{1,5\}\)，
\(\kappa_i=A_i/\varphi(A_i)\)。令 \(a_i(u)=\mathbf1_{f_i(u)\text{ 素}}\log f_i(u)\)，
\(F_i(\theta)=\sum_{u\in I}a_i(u)e(u\theta)\)。
[主盒、物理窗及归一](MajorBoxNormalization.md#L3)

固定 \(i\)，令 \(j,k\) 为另两个下标。\(E_i\) 是
\(\theta_i\in\mathcal M,\ \theta_j,\theta_k\notin\mathcal M\) 上的二维积分，
取 \(\theta_i+\theta_j+\theta_k=0\)；\(P_i\) 是只保留
\(\theta_i\in\mathcal M\) 的整条主弧带积分。
主弧对取负对称，源系数为实，因此这两个积分均为实数。
以 \((\theta_i,\theta_j)\) 作坐标，内层全周正交给出精确恒等式
\[
 P_i=\int_{\mathcal M}F_i(t)
         \sum_{u\in I}a_j(u)a_k(u)e(-ut)\,dt .
\]
它使用的是两个素数在同一个 \(u\) 的乘积权。Lean 中的
`strip_projects_same_index` 对任意可测外频遮罩和有限谱证明此式。
若全窗上两对手没有同点真素对，则整条主弧带积分精确为零。
[线性投影与零质量证书](source/Chen39OneMajorProjection.lean)

从 \(P_i\) 扣掉三主频区的 \(\sigma H+o(X)\) 以及含 \(i\) 的两种恰两主频区，
便得 \(E_i=P_i-\sigma H+o(X)\)。恰两主频的估计能对每个指定主频对分别使用。
在扩展盒中，该限制由约分分母和偏移确定，与分子无关，所以组内求和保持完整。
这样使用的是分区本身的 \(o(X)\)，无需假设几个补区之间的取消。
[两主频扩展盒的误差](MajorBoxNormalization.md#L192)

对 \(F_i(a/q+\beta)\) 用一维进程展开。单谱误差
\(O(\sqrt X Q^2(\log X)^2)\) 乘主弧总长 \(O(Q^3/X)\)，再乘内层对手谱的
\(O(X\log X)\) 上界，得到 \(O(\sqrt X Q^5(\log X)^3)=o(X)\)。
对手谱的粗界来自 Cauchy–Schwarz 和各自素权的二阶范数。
也可以在同一模数范围用经典 Siegel–Walfisz，得到所需的 \(o(X)\)。
[一元 GRH 进程误差](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75740829da384ed4c35c28b6f2798fcf17ae2e19/lean/Conjectures/Goldbach/GrhProgressionError.lean#L3897) ·
[Siegel–Walfisz 真素权版本](https://arxiv.org/pdf/2108.10878#page=3)

在分母 \(q\) 上汇总所有分子，令 \(c_q\) 为 Ramanujan 和，得到主弧核
\[
 S_i(Q,u)=\kappa_i\!\sum_{\substack{q\le Q\\(q,A_i)=1}}
       \frac{\mu(q)c_q(f_i(u))}{\varphi(q)} .
\]
例如 \(A_i=5\) 时，单根 \(r\) 满足 \(5r+c_i\equiv0\bmod q\)，
汇总后 \(c_q(r-u)=c_q(f_i(u))\)，因为 \(-5\) 是模 \(q\) 单位。
实窗口核为
\[
 D_W(u)=\int_{-W}^W\int_L^U e(\beta(x-u))\,dx\,d\beta
 =\frac{\operatorname{Si}(2\pi W(u-L))+\operatorname{Si}(2\pi W(U-u))}{\pi}.
\]
因此 \(P_i=\sum_{u\in I}a_j(u)a_k(u)S_i(Q,u)D_W(u)+o(X)\)。
下一节用实际真素对的上筛去掉 \(D_W\) 的端点误差。

## 真素对的标记上界和端点

记 \(\mathcal L=\log X\)，令 \(J\subset I\) 为任意子区间、实长度 \(Y\)。
对 \(d_0\le Q^2,\ (d_0,A_i)=1\)，有一致上界
\[
 \sum_{\substack{u\in J\\d_0\mid f_i(u)}}a_j(u)a_k(u)
 \ll \frac{Y}{d_0}\left(\frac{d_0}{\varphi(d_0)}\right)^2
      +X^{1/8}\mathcal L^3.                                             \tag{1}
\]
证明是先固定唯一的 \(u\bmod d_0\) 行。对 \(\ell>5,\ \ell\nmid d_0\)，
对手两式有两个不同的根，沿整数行可以逐素数剔除。
所有真素值 \(\asymp X\)，故能上筛至 \(z=X^\xi\)，其中 \(\xi>0\) 固定充分小。
对支持的每个平方自由筛除数 \(h<X^{1/8}\)，有 \(2^{\omega(h)}\) 个根，
每个根的区间余项为 \(O(1)\)。基本引理的总计数误差
\(O(X^{1/8}\mathcal L)\)，因为 \(\sum_{h<D}2^{\omega(h)}\ll D\log D\)。
Mertens 给主项局部积 \(\ll\mathcal L^{-2}(d_0/\varphi(d_0))^2\)。
恢复两枚真素的对数权至多乘 \(O(\mathcal L^2)\)。
该估计允许退化的小区间，因为进程计数统一为区间长度除以步长再加 \(O(1)\)。
[整数筛基本引理的余项](https://arxiv.org/pdf/1504.00533#page=4)

对平方自由 \(q\)，把素因子分成整除 \(f_i(u)\) 的 \(d_0\) 和其余 \(m\)，
绝对 Ramanujan 权正好给 \(1/\varphi(m)\)。故
\[
 |S_i(Q,u)|\ll \log(2Q)\sum_{\substack{d_0\le Q\\d_0\mid f_i(u)\\
                                         (d_0,A_i)=1}}\mu^2(d_0).
\]
这里用 \(\sum_{m\le Q}1/\varphi(m)\ll\log(2Q)\)。
乘 (1) 求和，并用
\(\sum_{d_0\le Q}d_0^{-1}(d_0/\varphi(d_0))^2\ll\log(2Q)\)，得
\[
 \sum_{u\in J}a_j(u)a_k(u)|S_i(Q,u)|
 \ll Y(\log(2Q))^2+QX^{1/8}\mathcal L^3\log(2Q).                          \tag{2}
\]
上述两个倒数和可把 \((n/\varphi(n))^b\) 展开为正的平方自由除数和。
平方自由素项为 \((1-1/\ell)^{-b}-1=O_b(1/\ell)\)，
多一枚 \(1/\ell\) 后 Euler 乘积收敛。

\(D_W\) 在 \(I\) 上一致有界，在距两端至少 \(H/\sqrt Q\) 时满足
\(D_W=1+O(Q^{-1/2})\)，由 \(\operatorname{Si}\) 的积分尾 \(O(1/t)\)。
两条端点带用 (2) 的 \(Y=H/\sqrt Q\)，内部用 (2) 全窗界乘 \(Q^{-1/2}\)。
误差为 \(o(X)\)。所以恰一主频的有符号余项得到实际有限式
\[
 E_i=\sum_{u\in I}a_j(u)a_k(u)S_i(Q,u)-\sigma H+o(X).                      \tag{3}
\]

把 (2) 的点态除数界平方。每个标签对的联合条件是
\([d_0,d_1]\mid f_i(u)\)，其中平方自由 \(\ell_0=[d_0,d_1]\le Q^2\)，
固定 \(\ell_0\) 至多 \(3^{\omega(\ell_0)}\) 个有序标签对。
把 (1) 的主项求和所需的积为
\[
 \sum_{\substack{\ell_0\le Q^2\\\ell_0\text{ 平方自由}}}
       \frac{3^{\omega(\ell_0)}}{\ell_0}
          \left(\frac{\ell_0}{\varphi(\ell_0)}\right)^2
   \ll(\log(2Q))^3 .
\]
这是 Mertens，因为对应的展开素项为 \(3/\ell+O(\ell^{-2})\)。
粗余项数量至多 \(Q^2\)，所以
\[
 \sum_{u\in I}a_j(u)a_k(u)|S_i(Q,u)|^2
 \ll X(\log(2Q))^5+Q^2X^{1/8}\mathcal L^3(\log(2Q))^2
 \ll X(\log(2Q))^5 .
\]
由 Cauchy–Schwarz，若 \(E_i\ge-\sigma H+\eta X\) 对某固定 \(\eta>0\)，
则在该尺度的原物理窗已有
\[
     \gg \frac{\eta^2 X}{(\log X)^2(\log(2Q))^5}.
\]
\(i=0\) 要求固定差六对，\(i=1,2\) 要求 \(u\) 与一条指定的 \(5u+c_i\) 真素。
Lean 的 `support_count_of_signed_moment` 核验从签名质量、二阶矩和点权上界到实际支持计数。
[Lean 支持计数](source/Chen39OneMajorProjection.lean#L88)

## Selberg 权的真实 CRT 余项

令
\[
 M_b(Y)=\sum_{\substack{m\le Y\\(m,b)=1}}\frac{\mu^2(m)}{\varphi(m)},\qquad
 A_{jk;i}(d_0)=\sum_{\substack{u\in I\\ d_0\mid f_i(u)}}a_j(u)a_k(u).
\]
由 \(c_q(n)=\sum_{d_0\mid(q,n)}d_0\mu(q/d_0)\) 并写 \(q=d_0m\)，得到
\[
 \sum_{u\in I}a_j(u)a_k(u)S_i(Q,u)=
 \kappa_i\sum_{\substack{d_0\le Q\\(d_0,A_i)=1}}
     \frac{\mu(d_0)d_0}{\varphi(d_0)}M_{A_i d_0}(Q/d_0)A_{jk;i}(d_0).       \tag{4}
\]
这就是未平方的 Selberg 除数权。取 \(g(\ell)=1/\ell\)，
官仓 `SelbergLambdaAbsSumGeneral` 对任意素数有限集 \(P\)、\(0\le g(\ell)<1\)
\(M_{A_i}(Q)\)，(4) 中外系数的绝对值和为
\[
 \sum_{\substack{n\le Q\\(n,A_i)=1}}\mu^2(n)
             \prod_{\ell\mid n}\frac{\ell+1}{\ell-1}\ll Q .
\]
最后的上界把每个素因子写成 \(1+2/(\ell-1)\) 后按除数展开。
本例还可见实际负系数。取物理 \(X=427,u=75\)，A 支的两枚对手
\(367,373\) 都是真素，且 \(u\) 在共同窗 \((72,75]\)；当展示用的有限截断取 \(Q=6\) 时，
\(S_0(6,75)=1+1-1-1-1=-1\)。这一例检验有限核的符号。
[新 Selberg 系数恒等式](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9dd595451259c00083e7a049b22d670cf049a2b9/lean/Conjectures/Goldbach/SelbergLambdaAbsSumGeneral.lean#L213)

明确可用的真素对模型如下。记对手局部根数为 \(\nu_{jk,\ell}\)，其
Hardy–Littlewood 乘积为 \(\sigma_{jk}\)。对每个 \(\ell\nmid A_i\)，设
\[
 \omega_\ell=
 \frac{\mathbf1_{\ f_i\text{ 的根避开对手二式的根}}}{\ell-\nu_{jk,\ell}} .
\]
平方自由标记 \(d_0\) 的 CRT 模型是
\[
 A^{\rm model}_{jk;i}(d_0)=H\sigma_{jk}\prod_{\ell\mid d_0}\omega_\ell .
\]
把模型代回 (4)，拆 \(q=d_0m\) 后得到 Euler 和，非平凡素因子为
\((1-\ell\omega_\ell)/(\ell-1)\)。
其好素数值 \(-2/((\ell-1)(\ell-2))=O(\ell^{-2})\)，故截断尾
\(O(Q^{-1/2})\)。每个 \(\ell\nmid A_i\) 的完整局部乘子为
\[
 1+\frac{1-\ell\omega_\ell}{\ell-1}
     =\frac{\ell}{\ell-1}(1-\omega_\ell).
\]
乘对手局部密度后恰得三式局部密度。
当 \(\ell\mid A_i\) 时，该式恒为单位，缺少的 \(1/(1-1/\ell)\)
由 \(\kappa_i\) 补回。因此 CRT 模型给 \(\sigma H+o(X)\)。

结合 (3) 与 (4)，真正的恰一主频量等于
\[
 E_i=
 \kappa_i\sum_{\substack{d_0\le Q\\(d_0,A_i)=1}}
      \frac{\mu(d_0)d_0}{\varphi(d_0)}M_{A_i d_0}(Q/d_0)
      \bigl(A_{jk;i}(d_0)-A^{\rm model}_{jk;i}(d_0)\bigr)+o(X).             \tag{5}
\]
要证明 \(E_i\ge-o(X)\)，足以给 (5) 的带符号行误差相应单侧估计。
更强而直接的充分条件是对全部 \(d_0\le Q\)，有一致的
\(A_{jk;i}(d_0)=A^{\rm model}_{jk;i}(d_0)+O(X/(\log X)^{14})\)。
实际只需 (5) 的一个符号和。

还有一个直接的实际子区。若把唯一主频的中心限制为零，整带投影只留下
\(\kappa_i\sum_{u\in I}a_j(u)a_k(u)+o(X)\)。
三主频交集中 \(q_i=1\) 强迫其余两个中心互为负数，
该组主项为 \(\kappa_i\sigma_{jk}H\)。恰两主频扩展余项仍可控，
因为 \(q_i=1\) 是分母限制。于是零中心子区的有符号值为
\[
 E_{i,0}=\kappa_i\Big(\sum_{u\in I}a_j(u)a_k(u)-\sigma_{jk}H\Big)+o(X).
\]
\(i=0\) 时 \(\sigma_{jk}=(75/16)\prod_{\ell\ge7}(1-(\ell-1)^{-2})\)；
\(i=1,2\) 时 \(\sigma_{jk}=(15/8)\prod_{\ell\ge7}(1-(\ell-1)^{-2})\)，
所有积均取素数。该子区已经直接需要物理窗上的同点真素对下界。

## 官仓可用边界与 Lean 状态

- `CofactorTwoLinearSieve` 给 \(Y<s\le2Y\)、\(r>2\) 为素时
  \(s,rs-2\) 同素的统一 \(O(Y/\log^2Y)\) 上界。取 \(r=5\) 可覆盖相关对手之一，
  方向和 (5) 中的真素对下尾不同。[精确结论](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75740829da384ed4c35c28b6f2798fcf17ae2e19/lean/Conjectures/TwinPrimes/CofactorTwoLinearSieve.lean#L2969)
- 新 `ShiftedChenSwitching` 接受 \(\varepsilon=\pm1,\ h\in\mathbb Z,\ 2\le z\le y\)，
  所有 \(p\le x\) 满足 \(\varepsilon p+h<y^3\)，以及任意非负 \(w\)。
  它在真素 \(p\) 上将 \(z\)-粗的 \(\varepsilon p+h\) 质量扣去半个小素标记和、
  半个指定三素层及非平方自由质量，给平方自由且 \(\Omega(\varepsilon p+h)\le2\)
  的下界接口。取 \(h=6,\varepsilon=1\) 仍允许两素乘积，系数 \(5\) 也不在该仿射写法内。
  [源文件与签名](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9dd595451259c00083e7a049b22d670cf049a2b9/lean/Conjectures/TwinPrimes/ShiftedChenSwitching.lean#L73)
- `SelbergLambdaAbsSumGeneral` 支付的是系数绝对和，单素进程与 BV 支付单枚素数的常数测试。
  (5) 的 \(A_{jk;i}\) 行中两次真素测试都保留在同一点。适用的固定差六或指定仿射素对
  带符号下尾仍缺。对 \(i=0\)，两支分别需要较小差六真素在模 5 的固定 2 类或 3 类，
  并带标记 \(d_0\mid u\)。若只有所有模 5 类相加的普通差六渐近，仍需这些进程的定向输入。
  上述估计也未加入随目标 \(n\) 变化的左陈权。

Lean 4.36.0 用 `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` 重编。
该文件核验有限投影、空对手行、带符号质量的支持计数和小截断实例。
解析上筛、端点及 (5) 的模型估计是上面的纸面推导。
复编在 `goldbach-two-sol-1130/lean` 中调用 `lake env lean`，把
`goldbach-chen-39ed/fast-sol/ap83b0918-triple/olean` 和
`goldbach-chen-39ed/fast-sol/ap83b0918/olean` 置于 `LEAN_PATH` 前缀。
[Lean 源码](source/Chen39OneMajorProjection.lean)
