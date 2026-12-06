# 三个固定底数的素阶标与谐和下尾

固定 \(h\in\{2,6,8\}\) 以及有限素数集 \(S\subset(11,W]\)。对 \(r\nmid h\prod_{\ell\in S}\ell\) 的素数 \(r\)，记
\[
 I_\ell(r)={\bf1}_{r\equiv1\bmod\ell}\,
 {\bf1}_{(-h)^{(r-1)/\ell}\not\equiv1\bmod r},\qquad
 T_h(r)=\sum_{\ell\in S}I_\ell(r),\qquad m=\sum_{\ell\in S}1/\ell .
\]
第二个条件只在第一个条件成立时求值。一次命中强制 \(\ell^{v_\ell(r-1)}\mid\operatorname{ord}_r(-h)\)。

**单场。** 置 \(a=-h,\ F_\ell=\mathbb Q(\zeta_\ell),\ K_\ell=F_\ell(a^{1/\ell})\)。2 在 \(F_\ell\) 中不分歧，每个 2 上赋值的 \(v(a)\) 为 1 或 3，同 \(\ell\) 互素。因此 \(a\) 不是 \(F_\ell\) 中的 \(\ell\) 次幂。因已含全部 \(\ell\) 次单位根，扩张 \(K_\ell/F_\ell\) Galois，其群嵌入 \(\mu_\ell\)，非平凡故阶恰为 \(\ell\)。整场是 \(x^\ell-a\) 的分裂域。根上仿射作用忠实，且群阶正好是 \(\ell(\ell-1)\)，故为满仿射群 \(G_\ell=\mathbb F_\ell\rtimes\mathbb F_\ell^\times\)。除 \(\ell h\) 的素因子外无分歧，这也直接来自该多项式判别式。

Frobenius 的乘数等于 \(r\bmod\ell\)。乘数为 1 时，在 \(\mathbb F_r^\times\) 的循环群中 \(a\) 是 \(\ell\) 次幂恰好当 \(a^{(r-1)/\ell}=1\)，此时 Frobenius 的平移为零。故命中对应 \(\ell-1\) 个非零平移；它们构成一个共轭类，密度 \(1/\ell\)。

**不同辅助素数的共同独立。** 任一非平凡正规子群 \(N\lhd G_\ell\) 含全部平移群。若 \(N\) 含乘数异于 1 的元素，将其与平移取交换子便得到非零平移；若全是平移，结论由平移群的素数阶得出。因此 \(K_\ell\) 的每个非平凡 Galois 子域，要么为整场，要么是 \(F_\ell\) 的非平凡子域。两者都在 \(\ell\) 分歧，因为 \(\ell\) 在 \(F_\ell\) 中全分歧。其它 \(k\in S\setminus\{\ell\}\) 的 \(K_k\) 及其合成都在 \(\ell\) 不分歧。两边交是 Galois 子域，只能为 \(\mathbb Q\)。逐场归纳给合成场直积群，故这些标签不但两两独立，任意固定有限个的联合 Frobenius 分布都独立。对与所有 \(\ell\in S\) 互素的固定模数，还可先合成其分圆域得到同样的条件独立性。

**真实素数及谐和区间。** 固定 \(S,h\) 后，对任一标签模式的共轭类并 \(C\)，Chebotarev 给 \(\pi_C(x)=\delta_C\operatorname{Li}(x)+o_{S,h}(x/\log x)\)，其中 \(\delta_C\) 是上述有限直积的事件概率。分别对有限类应用分部求和，
\[
 \sum_{\substack{X^{.024}<r<\sqrt X\\r\in C}}\frac1r
 =\delta_C\log\frac{1/2}{.024}+o_{S,h}(1).
\]
这里用固定场的自然密度形式；原始出处为 Tschebotareff, Math. Ann. 95 (1926), 191–228，固定场素数计数亦见 Lagarias–Odlyzko 的引言及无条件定理。 [Tschebotareff 原文 DOI](https://doi.org/10.1007/BF01206606) · [Lagarias–Odlyzko 原文](https://aareyanmanzoor.github.io/assets/articles/lagarias-odlyzko.pdf)

在有限直积中 \(\mathbb E T_h=m\)，\(\operatorname{Var}T_h=\sum(1/\ell)(1-1/\ell)\le m\)，直接得到 \(\Pr(T_h<m/2)\le4/m\)（\(m>0\)）。完全独立还给出
\[
 \Pr(T_h<m/2)\le 2^{m/2}\mathbb E\,2^{-T_h}
 =2^{m/2}\prod_{\ell\in S}(1-1/(2\ell))
 \le \exp\bigl(-\tfrac12(1-\log2)m\bigr).
\]
用此概率乘上述固定对数区间长度，即为真实素数倒数和的上界，另加 \(o_{S,h}(1)\)。可先指定所需常数余量，再固定 \(W\)，最后取 \(X\) 足够大；未证对任意 \(W=W(X)\) 一致的 Chebotarev 余项。

三个 \(h\) 若要求同时成立，可对坏事件取并，费用最多三倍。同一 \(\ell\) 的不同底数不能套用独立性，尤其 \(-8=(-2)^3\)，对 \(\ell>11\) 两者标签完全相同，因而三底坏事件的并实际至多两倍单底上界。从素数 \(r\) 的这个谐和估计到目标上的物理点数，还须使用保留原真谓词的逐标上价。

## 单场完全分裂素数的一致上界


\[
 D_\ell\le \ell^{\ell(\ell-2)}
       (\ell^\ell h^{\ell-1})^{\ell-1},\qquad
 n_\ell(\log D_\ell)^2\ll \ell^6\log^2(2\ell h).
\]

右侧为 \(O(L^{3/10}\log^2 L)\)。所以所有充分大的 \(X\)、上述全部 \(\ell,h\) 和 \(A\le y\le B\)，同时满足 \(\log y\ge10n_\ell(\log D_\ell)^2\)。用 Lagarias–Odlyzko 的无条件定理 1.3，式 (1.6)–(1.7)。完全分裂对应单位共轭类，计数偏差中的可能例外零项为 \(\operatorname{Li}(y^{\beta_0})/n_\ell\)，其中 \(\beta_0<1\)；它可直接上放到 \(\operatorname{Li}(y)/n_\ell\)。故有绝对常数 \(c_0>0\)，使

\[
 \pi_{\rm split}(y)\le 2\operatorname{Li}(y)/n_\ell
       +O\bigl(y\exp(-c_0L^{9/20})\bigr),
\]

因为 \(\sqrt{\log y/n_\ell}\gg L^{9/20}\)。这里 \(\pi_{\rm split}\) 只计不分歧的素数；在该区段内已避开一切整除 \(\ell h\) 的素数。[Lagarias–Odlyzko，定理 1.3 与式 (1.7)](https://aareyanmanzoor.github.io/assets/articles/lagarias-odlyzko.pdf#page=5)

区间分部求和时，舍去负的左端项 \(-\pi_{\rm split}(A)/A\)，保留 \(\pi_{\rm split}(B)/B+\int_A^B\pi_{\rm split}(y)\,dy/y^2\) 作为上界。主项为 \(O((1+\log(\log B/\log A))/n_\ell)=O(1/n_\ell)\)，误差最多乘 \(1+\log(B/A)=O(L)\)。稍减指数常数，得到一致估计

\[
 \sum_{\substack{A<r\le B\\r\ \mathrm{splits\ completely\ in}\ K_\ell}}\frac1r
 \ll \frac1{\ell(\ell-1)}+\exp(-c_1L^{9/20})
 \ll \frac1{\ell(\ell-1)}+\exp(-c_2L^{2/5}).
\]

这是增长范围内逐个单场的上界，不使用排除例外零，也不声称相同的误差控制整个合成场。
