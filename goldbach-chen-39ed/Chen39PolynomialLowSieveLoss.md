# 多项式稀疏右库的一项非负低筛条件

写 \(L=\log X\)。存在固定 \(\beta,\gamma,\varepsilon,c,\delta>0\) 及一个固定偶数 \(b\)，有如下条件定理。令 \(T=X^\beta\)。对每个充分大的 \(X\)，在 \(0\le q\le2X\) 内事先任选 \(F\)，可取全部满足 \(C(q),C(q+6)\) 的真实右端。对原窗目标 \(n\) 记 \(p=n-q\)，只计 \(p\ge2\) 且 \(p,p+2\) 避开 \(2,3,5,7\) 的 \(q\)。定义
\[
 K_n=\sum_{q\in F}\mathbf1_{\{p,p+2\ {\rm 均避开}\ \ell\le T\}},
 \qquad E_n=\sum_{q\in F}D_0(p)\,W_{\le T}(p),\qquad
 W_{\le T}(p)=\prod_{\ell\le T}(1+v_\ell(p))^4(1+v_\ell(p+2))^4 .
\]
这里和以下素数均记 \(\ell\)。\(D_0\ge0\) 是下一节给出的低筛截断误差，它只看 \(7<\ell\le T\) 的整除标签。除 \(O(X^{1-\delta})\) 个目标外，凡
\[
                    K_n\ge X^{1-\gamma},\qquad E_n\le\varepsilon K_n       \tag{1}
\]
就在同一个 \(F\) 中有至少 \(cK_n\) 个不同的 \(q\) 给出真陈 \(p\)，且 \(p,p+2\) 都通过一个固定正幂的粗筛。常数 \(c\) 包括 \((\beta/\alpha)^2\) 的固定损失。异常集可依赖 \(F,X\)。这把对原题真右库的未决输入写成两个非负实数的比较；第二项核算只需小素数的命中和赋值。

原无附加条件版本能处理 \(K_n\ge X\exp(-c\sqrt{L\log L})\)。另一个多项式库存定理假定实际右库在所有 \(d\le X^\lambda\) 和所有可行类上的加权 BV 精度。本页的 (1) 直接在所用实际库存上测试。[次指数库存](Chen39SubexponentialTrueLeft.md) · [前期的多项式库存和全进程条件](astra-central/bilinear-part/SparseActualChenTransfer.md)

## 低素标签的有限多项式

在 \(7<\ell\le T\) 内按 \((T^{2^{-j-1}},T^{2^{-j}}]\) 分块，最后一块在 7 截断，\(j=0,1,\ldots\)。令 \(h_j(p)\) 为第 \(j\) 块中整除 \(p(p+2)\) 的不同素数数，取 \(m_j=2b(j+1)\)。令
\[
 U_j=\sum_{i=0}^{m_j}(-1)^i{h_j\choose i},\quad
 D_j={h_j\choose m_j},\quad U_0^*=\prod_j U_j,\quad
 D_0=\sum_j D_j\prod_{i\ne j}U_i.
\]
这些 \(U_j,D_j\) 均非负。逐块的奇偶截断和望远镜不等式给
\[
        0\le U_0^*-\mathbf1_{\mathrm{clean}(T)}\le D_0 .
\]
因此 \(\sum F U_0^*\) 在 \(K_n\) 与 \(K_n+E_n\) 之间，且 \(\sum F D_0\le E_n\)。两个低权均由平方自由两根同余组成，模数至多 \(T^{8b}\)，因为 \(\sum_{j\ge0}2b(j+1)2^{-j}=8b\)。系数绝对值分别至多 1 和块数 \(O(1+\log L)\)。每个实际 \(p\) 上 \(U_0^*(p)\le2^{\omega(p(p+2))}=X^{o(1)}\)，是一致上界。

## 物理块中的投影与扣项

先在一个相容的 1050 固定轮、一个 \((N,2N]\) 左块内证明。允许 \(X^{1-o_\gamma(1)}\ll N\ll X\)，具体只用 \(N\gg X^{1-2\gamma}\)。原秩为 \(Q\)，\(\alpha=Q^{-3}\)、\(w=\lfloor(3N)^{2\alpha}\rfloor\)、\(\sigma=\alpha/2^{28}\)。在本块把门槛写作 \(X^{1-\gamma_1}\)，其中 \(\gamma_1>0\)、\(4\gamma_1<\beta\)。最后取全窗 \(\gamma\le\gamma_1/8\)。

平方自由两根多项式的模级不超过 \(\sqrt X\)、系数 \(\ll L^{O(1)}C^{\omega(d)}\) 时，弃去约分分母有任一素因子 \(>T\) 的部分，等价于对这些高素坐标取独立平均。把所弃部分与预置的 \(1_F\) 卷积。在绝对阈值 \(X^{1-2\gamma_1}\) 上，原相关核不等式给
\[
  (E X^{1-2\gamma_1})^2\ll X^2\{ E L^{O(1)}+ E^2 L^{O(1)}/T\}.
\]
除至多 \(O(X^{4\gamma_1+o(1)})\) 个目标，误差在该阈值内。所有实用的权的数目为 \(O(1+\log X)\)。[相关核、短分母和平方和](Chen39LogSparseTrueLeft.md#有除数权的两根筛)

对 \((T,y]\) 的原几何分块上下权记 \(U_+,M_+\)，均值分别 \(\ll V_y,\gg V_y\)，其中 \(V_y=\prod_{T<\ell\le y}(1-2/\ell)\asymp(\log T/\log y)^2\)。在 \(y=w\) 用下权 \(M_+U_0^*-U_+D_0\)。因低高坐标不交，上述投影及 (1) 给至少 \(c_1 V_w K_n\) 个 \(p,p+2\) 同时通过 \(w\) 的同点 \(q\)；\(\varepsilon\) 可取小于两个高权常数之比的四分之一。

给定秩端点 \(T\le u\le w\)，对 \(\mathrm{clean}(u)\) 上的 \(W(p)=\tau(p)^4\tau(p+2)^4\)，平方自由时沿用原稿的分组上界
\[
 W(p)\ll \sum_{\substack{d\mid p(p+2),\,d\le X^{1/8}\\
             d\ {\rm squarefree},\, P^-(d)>u}} C_0^{\omega(d)} .
\]
在此处小于等于 \(u\) 的平方已排除；大素数平方造成 \(O((X/T+\sqrt X)X^{o(1)})\) 的总量，因为 \(\tau(p)^4\tau(p+2)^4=X^{o(1)}\) 一致成立。合并此除数权、\(U_0^*\) 和 \((T,u]\) 上权后，总模级不超过 \(T^{8b}X^{1/8+1/4}<\sqrt X\)。投影后原高除数倒数和 \(\ll((1+L)/(1+\log u))^{D_1}\)，与 \(Q,\beta,b\) 无关。由 \(\sum F U_0^*\le(1+\varepsilon)K_n\) 即得
\[
 \sum F\mathbf1_{\mathrm{clean}(u)}W
      \ll K_n V_u ((1+L)/(1+\log u))^{D_1} .
\]
对 \(y<T\)，逐点有
\[
 U_0^*\mathbf1_{\mathrm{clean}(y)}W
 \le\mathbf1_{\mathrm{clean}(T)}W+D_0 W_{\le T}\exp(12/\beta).
\]
确实大于 \(T\) 的素因子总重数至多 \((2+o(1))/\beta\)，而每枚重因子的除数权至多付 \(2^4\)。故只需 \(\varepsilon e^{12/\beta}\le1\)。当 \(y\ge T\) 时 \(U_0^*=1\) 于该粗支撑。对所有 \(0\le y\le w\) 统一得到
\[
 \sum F U_0^*\mathbf1_{\mathrm{clean}(y)}W
 \ll K_n V_w\left(\frac{1+L}{1+\log(1+y)}\right)^{D_2},\qquad D_2=D_1+2
\]
（必要时增大 \(D_2\)）。在 \(y<T\) 时右边至少为常数倍 \(K_n\)；在 \(y\ge T\) 用 \(V_y/V_w\ll((1+L)/(1+\log y))^2\)。该上界的常数与初选的低截止、低秩无关。

项目原子的不等式为 \(\nu\ge m+U-v\)，\(\nu\) 是实际过 \(w\) 的陈素数指示乘 \(\log(3N)\)，\(m\) 在同一粗支撑给 \(c_0\alpha^2\log(3N)\) 的常数下界。\(U_0^*\) 在两个支撑上恒为 1。乘它后，原 Fourier 项的连续频率上界为
\[
 \|\widehat{U_0^* U}\|_\infty
       \ll X^{1-\sigma}\!\sum_{d\le T^{8b}}2^{\omega(d)}
       \ll X^{1-\sigma}T^{8b}L^{O(1)} .
\]
取 \(8b\beta<\sigma/8\)，用 Parseval，在上述多项式阈值外的异常目标 \(O(X^{1-7\sigma/4+4\gamma_1+o(1)})\) 个。原 \(v\) 的大平方项总量乘 \(U_0^*\) 后至多 \(LX^{1-1/16+o(1)}\)。其余端点用刚证明的 \(D_2\) 次幂界和原秩几何和，至多
\[
       C C_Q^3 L V_w K_n\alpha^{-D_2}(\delta_Q+18\,2^{-Q}) .
\]
先固定原 Chen 块的底秩 \(b_{\rm Chen}\) 和高筛深度及 \(D_2\)，再选横秩 \(Q\) 使上式能被模型主项吸收。最后独立选择低素分块阶数 \(b=b_{\rm low}\) 以及 \(\beta,\gamma_1\)。这避免用针对全母集的余项替代稀库自身的费用。[原点态模型和有号误差](../tools/QuantRowsToJoint39ExplicitFourier.lean#L203) · [末块条件和系数](Chen39SubexponentialTrueLeft.md#把上权乘回点态陈不等式)

全窗取段长 \(\lfloor X^{1-2\gamma}\rfloor\)。每目标丢掉更近的 \(p\) 至多 \(O(X^{1-2\gamma})\)，其余每对段可纳入同一个上述物理块。各右段里门槛低于 \(X^{1-\gamma_1}\) 的 \(K\) 合计 \(O(X^{2\gamma+1-\gamma_1})\)。若本段的 \(E\) 超过局部容差乘 \(K\)，按全局 (1) 再丢掉至多四分之一的总 \(K\)，只须把全局容差定为局部的四分之一。固定轮和所有段对合计 \(O(X^{4\gamma})\) 份例外，取 \(\gamma,\gamma_1\) 足够小后仍节省固定正幂。对余下不交右段求和得到结论。

## 低筛损失与独立素坐标比较

在标准独立 CRT 参考分布中，也可以预先排掉原右四根。此时每个 \(\ell>7\) 的一阶左命中概率至多 \(2/(\ell-4)\)，赋值从第二次起每次再付 \(1/\ell\)。对任一几何块 \(j\)，其无命中概率 \(v_j\gg1\) 一致成立。对该块的 \(W_j\) 有 \(\mathbb E W_j=O(1)\)，且单素的 \(\mathbb E[W_\ell\,\mathbf1_{\ell\mid p(p+2)}]/\mathbb E W_\ell\ll1/\ell\)。因而平方自由标记展开给
\[
    \mathbb E(D_j W_j)/v_j\ll C_1\, C_2^{m_j}/m_j!,\qquad
    \mathbb E(U_j W_j)\le v_j+\mathbb E(D_j W_j).
\]
按块独立并对一个差额块求和即得 \(\mathbb E(D_0 W_{\le T})/\prod_j v_j\ll\exp(-c b\log b)\)。这是参考分布上的比较，没有假设真实右库各素坐标独立。

例如可在固定 \(\sigma\) 后取极大的 \(b\)，令 \(\beta=\sigma/(128b)\)，再取固定 \(\varepsilon\) 为一个充分小常数乘 \(e^{-12/\beta}\)。只要 \(\log b>C/\sigma\)，参考分布里的损失就严格小于这个容差。尚需在原题真正的右库上证明 (1)，或提供其他支付这笔低筛损失的依据。
