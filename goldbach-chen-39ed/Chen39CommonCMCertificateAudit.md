# 固定差六的共同 CM 证书

设 \(q\ge17\)、\(q\equiv5\pmod6\)、\(N=q(q+6)\) 且 \(5\nmid N\)。记 \(m=q+2\)、\(D=1-4q=f^2d_K\)，其中 \(d_K\) 是虚二次域 \(K\) 的基本判别式，\(\mathcal O_D\) 是判别式恰为 \(D\) 的阶。本文的计数和等价均为纸面定理。具体合数示例可用试除复核。

## 同阶曲线与精确计权

在两个真素域分别取迹 \(-1\)、\(5\)。两群阶均为 \(m\)，两 Frobenius 判别式均为 \(D\)。Waterhouse 定理 4.1 第一项给出普通同源类。有限域曲线点群的较小不变量 \(d\) 给出全有理 \(E[d]\)，Weil 配对推出 \(d\mid(t-1)\)，其中 \(t\) 是域大小且 \(d\mid m\) 与 \(t\) 互素。对 \(t=q,q+6\)，\((t-1,m)=(3,m)=1\)，所以两个群均循环。[Waterhouse 定理 4.1 原文](https://www.numdam.org/article/ASENS_1969_4_2_4_521_0.pdf#page=17) [Rück 的群结构定理](https://www.numdam.org/item/10.24033/bsmf.2107.pdf#page=2)

以短 Weierstrass 模型 \(E_{A,B}:y^2=x^3+Ax+B\) 计数，要求 \(4A^3+27B^2\) 在模 \(N\) 下为单位。若曲线上 \(P\) 满足 \([m]P=O\)，且对每枚素数 \(r\mid m\) 有 \([m/r]P\) 的射影 \(Z\) 坐标为单位，则 \(P\) 在每个 \(\ell\mid N\) 的素域约化恰有阶 \(m\)。若任一中心合数，其最小素因子 \(\ell\le\sqrt{q+6}\)，而 Hasse 上界 \((\sqrt\ell+1)^2<m\)，矛盾。若两中心素，则 Hasse 区间内 \(m\) 的正倍数仅 \(m\)，两个约化必有上述迹。每条所需循环曲线有恰 \(\varphi(m)\) 枚生成元，CRT 可独立选择两套系数和两枚约化点。[Goldwasser–Kilian](https://doi.org/10.1145/320211.320213) [Morain 的证书定理 3](https://algo.inria.fr/seminars/sem97-98/morain.html)

定义
\[
 H(D)=\sum_{\substack{e^2\mid D\\D/e^2\ {\rm discriminant}}}
 \frac{h(D/e^2)}{|\mathcal O_{D/e^2}^{\times}|}.
\]
Deuring 质量公式在每个固定迹上给 \(\sum_{[E]}|\operatorname{Aut}_{\mathbb F_t}E|^{-1}=H(D)\)。短模型参数在 \(\mathbb F_t^\times\) 的尺度作用下每轨恰 \((t-1)/|\operatorname{Aut}_{\mathbb F_t}E|\) 个。故当两中心素，模 \(N\) 上合格的 \((A,B,P)\) 恰有
\[
 (q-1)(q+5)H(D)^2\varphi(m)^2
\]
个，至少一中心合数则为零。若两端都固定恰有几何端环 \(\mathcal O_D\)，以 \(h(D)/2\) 替换 \(H(D)\)。这时每个 \(j\) 对应一对二次扭曲，由于迹为指定非零值，只取其中一个，且 \(D<-4\) 时 \(\mathcal O_D^\times=\{\pm1\}\)。[David–Smith 式 (6) 和定理 4](https://arxiv.org/pdf/1108.3539#page=7) [Sutherland 命题 1](https://arxiv.org/pdf/0903.2785#page=3)

## 无需分解伴随的单根证书

以 \(\mathcal H_D\) 记精确阶的 Hilbert 类多项式，则
\[
 \begin{cases}
 h(D)^2,&q,\ q+6\text{ 均素},\\
 0,&\text{其余}.
 \end{cases}
\]
任一 \(\ell\mid N\) 为大于 5 的素数，且 \(D\equiv1\) 或 \(25\bmod\ell\)，所以 \(\ell\nmid D\) 且在 \(K\) 分裂。Cremona–Sutherland §2.2 与命题 4 给出 \(\mathcal H_D\bmod\ell\) 平方自由，每个根在代数闭包内的普通约化保有几何端环恰 \(\mathcal O_D\)。若根在 \(\mathbb F_\ell\)，取具有该 \(j\) 的 \(\mathbb F_\ell\) 曲线，Frobenius 是 \(\mathcal O_D\) 中范数 \(\ell\) 的元素。由
\[
 4\ell=u^2+|D|v^2,\qquad v\ne0,
\]
得到 \(\ell\ge q-\tfrac14\)，排除任一中心为合数时 \(\ell\le\sqrt{q+6}\) 的最小因子。反向对两枚真素使用同一个精确阶。元素 \(\pi_0=(-1+\sqrt D)/2\) 与 \(\pi_1=(5+\sqrt D)/2\) 的范数分别为 \(q,q+6\)。Sutherland 的全分裂条件和命题 1 分别给出 \(h(D)\) 个不同根，随后用 CRT。两个点群生成理想还由 \(\pi_1-1=-\overline{(\pi_0-1)}\) 相关联。[Cremona–Sutherland §2.2 与命题 4](https://lucant.org/papers/2023/230123-Cremona.pdf#page=5) [Sutherland 式 (2) 和命题 1](https://arxiv.org/pdf/0903.2785#page=3)

基本阶会发生误收。例如 \(q=527=17\cdot31\)，\(q+6=533=13\cdot41\)，但 \(q+2=23^2\) 和 \(q+8=5\cdot107\) 都是计重 \(P_2\)。此时 \(D=-43\cdot7^2\)，基本判别式 \(-43\) 的类数为一，其类多项式线性，在每个模数都有根。精确阶多项式在此例没有模 \(N\) 的根。

## 有安全范围的导子降次

若 \(e\mid f\) 且 \(e^2\sqrt{q+6}<q-\tfrac14\)，可用较大阶的判别式 \(D'=D/e^2\) 构造证书。对每个 \(\ell\mid N\)，仍是分裂良约化，新的范数下界是 \(\ell\ge |D'|/4=(q-\tfrac14)/e^2>\sqrt{q+6}\)。反向两枚真素在 Sutherland 的范数方程处用 \(v=e\)。因而 \(\mathcal H_{D'}\bmod N\) 有根当且仅当两中心素，根数恰 \(h(D')^2\)。该条件亦可与下节合并，使安全界变为 \(e^2R\sqrt{q+6}<q-\tfrac14\)。

例如 \(q=4643\)、\(q+6=4649\) 均素，\(q+2=5\cdot929\)、\(q+8=4651\) 都满足伴随掩码。取 \(e=7\)，\(D'=-379\) 的类数为 3，原 \(D=-18571\) 的类数为 24，均可通过遍历约化二次型严格验证。若能取 \(e\asymp q^{1/4-\varepsilon}\)，类多项式次数可达 \(q^{1/4+\varepsilon+o(1)}\)。不过在 \(q\in[X,2X]\) 存在 \(e\ge X^\alpha\) 的候选数至多 \(O(X^{1-\alpha}+\sqrt X)\)，直接按 \(e^2\mid(1-4q)\) 的等差类求和即得。因此幂次降度依赖候选本身有中等大小的导子因子。

## 用小范数理想类降低相对次数

设 \(G\le\mathrm{Cl}(\mathcal O_D)\) 的每个类都可由一个范数至多 \(R\) 的整可逆理想 \(\mathfrak a\) 代表，且 \((\operatorname{Norm}\mathfrak a,N)=1\)。若
\[
 R\sqrt{q+6}<q-\tfrac14,
\]
则可将单根证书降为分辨 \(G\) 的陪集。一个统一构造是取 \(r\mid d_K\)、\(r\nmid f\) 的互异小分歧素数，令 \(G\) 由范数 \(r\) 的分歧理想类生成，取 \(R=\prod r\)。每个类由相应子积代表，因为单枚分歧类的平方为主类。事实上在上述范围内这些类独立。任一非空子积若为主理想，其范数是小于 \(q-\tfrac14\) 的平方自由整数，与 \(\mathcal O_D\) 范数式矛盾。若 \(q\equiv2\bmod7\)、\(v_7(D)=1\)、\(q>100\)，取 \(r=7\) 已使相对次数减半。这一行的右四式均不固定被 7 整除。

类群单传递作用于 \(\mathcal H_D\) 的根。对根集合的每个 \(G\)-陪集 \(C\) 写
\[
 P_C(Z)=\prod_{j\in C}(Z-j)
       =Z^{g}+\sum_{i=0}^{g-1}c_{C,i}Z^i,\qquad g=|G|,
 \quad
 \mathcal R_{D,G}(U,V)=\prod_C\left(V+\sum_{i=0}^{g-1}c_{C,i}U^i\right).
\]
Galois 群的类群作用与复共轭均置换陪集，共轭在类群上作取逆。系数为代数整数，故 \(\mathcal R_{D,G}\in\mathbb Z[U,V]\)，在 \(V\) 上次数为 \(h(D)/g\)。准确条件为存在 \(a_i\bmod N\)，使
\[
 \mathcal R_{D,G}\left(U,-\sum_{i=0}^{g-1}a_iU^i\right)=0
 \quad\text{于 }(\mathbb Z/N\mathbb Z)[U].
\]
每个 \(\ell\mid N\) 上，约化后在 \(\overline{\mathbb F}_\ell[U]\) 中消去一个整因子，因而某完整的系数向量落在 \(\mathbb F_\ell\)。原类多项式在该素数无重根，故可恢复唯一的陪集，该陪集须被 Frobenius 固定。由于 \(\ell\) 在 \(K\) 分裂，Frobenius 在环类域上就是素理想 \(\mathfrak l\) 的类，故 \([\mathfrak l]\in G\)。取其小范数代表 \(\mathfrak a\)，可知 \(\mathfrak l\overline{\mathfrak a}=(\alpha)\) 且 \(\operatorname{Norm}(\alpha)=\ell\operatorname{Norm}(\mathfrak a)\)。范数因互素及 \(\ell\) 为素数而非平方，所以至少 \(q-\tfrac14\)。这排除了小 \(\ell\)。反向两中心为素时各自所有陪集均固定，CRT 给 \((h(D)/g)^2\) 个不同系数向量。这里只降低一变量的次数，构造量及总多项式大小尚无相应节省。[Cremona–Sutherland §2.3–2.4](https://lucant.org/papers/2023/230123-Cremona.pdf#page=4)

随意取低次数商仍会误收，即使保留整条属二次特征。取 \(q=10493=7\cdot1499\)，\(q+6=10499\) 是素数，\(q+2=5\cdot2099\)，\(q+8=10501\) 是素数。此时 \(D=-19\cdot47^2\)，\(K=\mathbb Q(\sqrt{-19})\) 类数一，47 在 \(K\) 分裂。环类群是 \((\mathcal O_K/47)^\times/(\mathbb Z/47)^\times\simeq\mathbb F_{47}^\times\)，以分裂两坐标之比识别。对每个 \(\ell\mid N\)，其 \(\mathcal O_K\) 素理想有生成元 \(\alpha\) 的范数 \(\ell\)。坐标之比在 \(\mathbb F_{47}\) 是否平方，与坐标之积 \(\ell\bmod47\) 是否平方相同。\(7,1499,10499\) 模 47 分别为 \(17^2,18^2,21^2\)，故全体 Frobenius 在唯一非平凡二次商中均为单位。该商的陪集系数证书有根，但第一中心是合数。

## 计数边界

\(\pi_0,\pi_1\) 两个范数恒等式对每个候选整数 \(q\) 都成立。类数 \(H(D)\) 或 \(h(D)\) 的正性也逐点成立。复合模证书的平均要控制的是带真实伴随掩码的实际根数。除以 \(h(D)^2\) 后，该平均恰是原本要找的双素中心计数。David–Smith 的固定群阶平均把素域 \(t\) 遍历整个 Hasse 区间。在这里需要同时取 \(t=m-2,m+4\)，因而其平均不能给出所需两点质量。[David–Smith 命题 5 中的素域量词](https://arxiv.org/pdf/1108.3539#page=7)

固定有限 CM 曲线库覆盖的 \(q\) 至多 \(O(\sqrt X)\) 个，因为固定 CM 域时 \(4q=1+|d_K|v^2\)。若同时保留 \(q,q+6\) 素性，可进一步在 \(v\) 的固定奇偶行上对这两个二次式用二维上筛，得 \(O_{d_K}(\sqrt X/(\log X)^2)\)。除 \(2,3,5,d_K\) 的因子外，在 \(K\) 分裂的素数各有四个不同根，惰性素数无根，故筛维数为二。固定非 CM 单曲线的对应输入是指定非零迹的 Lang–Trotter 计数，Zywina 定理 1.2 在数域 GRH 下给 \(O_E(X^{4/5}/(\log X)^{3/5})\) 的上界。这些界用作固定曲线库的数量限制。[Zywina 定理 1.2](https://arxiv.org/pdf/1508.07682#page=1)
