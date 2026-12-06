# 真右库在长素数标签上的原目标计数

设 \(X\) 充分大，\(1/2<\mu<1\)，固定 \(0<\zeta<\mu-1/2\)。在长度 \(O(X)\) 的区间预置权 \(0\le F(u)\le1\)，其质量为 \(M=\sum F(u)\ge X^\mu\)。目标 \(n\) 走原冻结窗。固定个数 \(k\) 的标签各自指定移位 \(j_i\)；标签 \(\ell_i\) 是互异素数。允许任意预置的复权 \(|b(\boldsymbol\ell)|\le1\)，可以依赖整组标签的次序、大小及乘积。要求各 \(\ell_i\ge X^{1-\mu+\zeta}\)，且 \(\prod_i\ell_i\le X^{\mu-\zeta}\)。存在 \(\tau,\delta>0\) 使除 \(O(X^{1-\delta})\) 个目标外，
\[
\sum_uF(u)\sum_{\boldsymbol\ell} b(\boldsymbol\ell)
                  \prod_i{\bf1}_{\ell_i\mid n-u+j_i}
  =M\sum_{\boldsymbol\ell}\frac{b(\boldsymbol\ell)}{\prod_i\ell_i}
            +O(MX^{-\tau}).                                          \tag{1}
\]
常数统一于 \(F,b\)，例外可随所选的两份权变化。尤其取 \(F(q)\) 为任意中央原右窗中 \(q,q+6\) 同时真陈的实际权时，所有左端标记都和同一个真实 \(q\) 配对。此处仅以该库的总质量为条件，无需逐个低轮的分布。

例如若该真实库有 \(M\ge X^{.85}\)，除有幂次节省的原目标外，至少固定正比例的这批 \(q\) 满足 \(p=n-q\) 有一枚 \(X^{.51}<\ell_1\le X^{.55}\) 的素因子，且 \(p+2\) 有一枚 \(X^{.18}<\ell_2\le X^{.20}\) 的素因子。第一枚是 \(p\) 的最大素因子，第二类标记每点至多五枚。故式 (1) 可用的比例为任何严格小于
\[
 \tfrac15\log(.55/.51)\log(.20/.18)
\]
的正数。去掉第二个标签，单独的第一项比例趋于 \(\log(.55/.51)\)。两种结论均保留原始 \(q,q+6\) 的真素性和两个按重数的陈伴随；本题对 \(M\) 的所需下界仍开放。此例测量真右库上实际合成左端的一笔费用。

反向取上一稿盒内固定的真陈左库 \(G_r\)，有 \(M\gg X/(L^2(1+\log L)^4)\)，其中 \(L=\log X\)。这时 (1) 无条件适用任何固定区间、固定阶、乘积 \(\le X^{1-\epsilon}\) 且单素 \(\ge X^a\) 的标签，\(a,\epsilon>0\) 任意固定。只需固定足够接近 1 的 \(\mu\)。对 \(X^{o(1)}\) 个实际低轮取例外之并仍有固定幂省。[真实左库的下界与物理窗](Chen39SignedPhysicalBand.md) · [先前专用双短权达到近一级的范围](fast-sol/Chen39DoubleShortAudit.md#乘积上限-x1-varepsilon-与固定指数网格)

## 按分母大小核算大筛费用

展开每个标签同余条件的有限 Fourier 级数。固定分母 \(d\) 后，进入分母的素标签对应非空下标集，按照素数到各根的赋值图 \(v\) 分开。其余标签取零频，故
\[
 \widehat B_d(a)=d^{-1}\sum_v w_{d,v}
     \prod_{\ell\mid d}e\!\left(a_\ell j_{v(\ell)}/\ell\right),\quad
 |w_{d,v}|\ll_k(1+\log X)^k,
\]
其中 \(a_\ell\) 为 \(a/d\) 的 CRT 局部非零分子。系数 \(w_{d,v}\) 是未进分母的标签倒数和，和 \(a\) 无关。图数仅依赖 \(k\)，使用互异性即可；不同有序组可能具有同一分母，先归并再平方。零分母频率 \(0/1\) 恰给 (1) 右端的主项。

看 \(R\le d<2R\) 一段。在 \({\cal J}=\{j_1,\ldots,j_k\}\) 的差集之外设 \(g(h)=\prod_{i,j\in{\cal J}}|h+i-j|\)，这是一个 \(1\le g(h)\ll X^{O_k(1)}\) 的整数。两个图的局部频率求和是 Ramanujan 和 \(c_\ell(h+j_{v(\ell)}-j_{v'(\ell)})\)。其模不超过 \((\ell,g(h))\)。逐 \(d\) 先把非零分子相加，非退化差上的壳核因此满足
\[
 |G_R(h)|\ll X^{o(1)}\sum_{R\le d<2R}\frac{(d,g(h))}{d^2}
       \ll \frac{X^{o(1)}}{R}.
\]
最后一步展开 \((d,g)=\sum_{f\mid(d,g)}\varphi(f)\)，只用 \(f<2R\)，其倍数不超过 \(R/f+1\ll R/f\)。可用 \(\tau(g)=X^{o(1)}\) 一致支付所有 \(f\)。若 \(h\in{\cal J}-{\cal J}\)，改用每个局部和的平凡界 \(\ell\)，得到 \(|G_R(h)|\ll X^{o(1)}\)。每个目标只有固定多个其他目标构成这种差。

令 \(E\) 为壳残差大于 \(M X^{-2\tau}\) 的目标数。逐目标选相位，既约频率间隔 \(\gg R^{-2}\)，且 \(\sum_u F(u)^2\le M\)。加法大筛与 Cauchy 不等式给
\[
   (EMX^{-2\tau})^2
     \ll (X+R^2)M X^{o(1)}\big(E+E^2/R\big).
\]
壳只须留到 \(X^{1-\mu+\zeta}/2\ll R\le X^{\mu-\zeta}\)。因 \((X+R^2)/(MR)\ll X^{-\zeta}\)，可选 \(4\tau<\zeta/2\) 吸收平方费用。于是 \(E\ll X^{4\tau+o(1)}(X+R^2)/M\ll X^{1-\delta'}\)。求和 \(O(\log X)\) 壳并适当缩小 \(\delta',\tau\) 得 (1)。证明也允许任意复 \(F\) 且 \(\sum|F|^2\le M\)，只需把主项 \(M\) 换为 \(\sum F\)。[加法大筛原文](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)
