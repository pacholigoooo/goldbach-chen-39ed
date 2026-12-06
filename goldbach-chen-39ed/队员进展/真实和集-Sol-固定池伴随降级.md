# 固定 128 右池的真素遮罩与左伴随降级

沿用 [128 枚实际右端及精确中心变分证书](真实和集-Sol-固定池复核.md#128-枚右端的-p_29)、原 \(n\equiv16\bmod1050\) 和子窗 \(H\ge X^{.99975}\)。记 \(p_i=n-q_i\)、\(m_i=p_i+2\)，\(k=128\)。保留原素数预算 \(R=X^r\)、\(r=.24987\)，及 \(\sum J_i(F_c)/I(F_c)>102/25\) 的有理中心形状。以下给同一池两个真素左中心、两个真陈右端，两枚左伴随均为真 \(P_{23}\)。每个上述子窗有 \(\gg H/(\log X)^{256}\) 个不同目标。

## 总伴随宽度和保留真素边界的延拓

用中心预算 \(1-\varepsilon\)，令 \(\varepsilon=23/2500=.0092\)。用光滑径向伴随核 \(G(\mathbf t)\) 逼近 \((1-\sum t_i/\varepsilon)_+^6\)，支撑在 \(\sum t_i\le\varepsilon\)。全导核 \(F\) 是缩放中心核与 \(G\) 的乘积，分数权为 \(V=\bigl(\sum\lambda_{\mathbf d}\bigr)^2\)。记 \(I=\int F^2\)、\(J_i=\int(\int F\,dt_{i,\mathrm{center}})^2\)、\(\mathcal J=\sum_i J_i/I\)。中心边际不受伴随形状影响，\(\mathcal J>(1-\varepsilon)102/25\)。对每个伴随坐标 \(t_j\)，Beta 积分给未平滑核的商
\[
 \frac{\int t_j|\partial_jG|^2}{\int G^2}
 = \frac{6(k+12)}{2(2\cdot6-1)\varepsilon}
 = \frac{420}{11\varepsilon}<\frac{39}{\varepsilon}.
\]
例如按径向和 \(s=\sum t_j/\varepsilon\) 积分，体积密度为常数倍 \(s^{k-1}\)，且每坐标的条件均值为 \(\varepsilon s/k\)。可在 \(G\) 的边界光滑截断，保持 \(39/\varepsilon\) 的严格上界。

对每个 \(p_i\) 分别延拓。取 \(a=8/25\)，令平滑 \(\phi\) 支撑 \([0,1]\)、\(\int\phi=1\)、\(\int\phi^2<101/100\)。记 \(\ell_i=a+1-\varepsilon-\sum_{j\ne i}t_{j,\mathrm{center}}\)。在非零截面上 \(\ell_i\ge a\)，且它只由其余中心坐标决定。令
\[
 \widetilde F_i(\mathbf t)=\frac{\phi(t_{i,\mathrm{center}}/\ell_i)}{\ell_i}
 \int_0^\infty F(\mathbf t)\,dt_{i,\mathrm{center}}.
\]
用全坐标上端积分恢复 \(\widetilde f_i\)，其在中心 \(i\) 的零截面和原 \(f\) 完全相同。若 \(p_i\) 为真素，该坐标只取 \(d_i=1\)，故 \(V(n)=\widetilde V_i(n)\) 点态成立。可用全整数上的非负 \(\tau(m_i)\widetilde V_i\) 上界 \(1_{\mathbb P}(p_i)\tau(m_i)V\)。延拓支撑总和 \(\le1+a\)，实际指数 \(r'=(1+a)r=.3298284<1/3\)。这是 Bin Chen §3.5 的素边界延拓在固定池上的用法。 [Bin Chen §3.5](https://arxiv.org/html/2402.00748v2#S3.SS5)

延拓的平方范数增加量由中心面上的一个逆宽度矩给出。对原未缩放中心核记 \(\Gamma_i=\int F_c\,dt_i\)、\(S=\sum_{j\ne i}t_j\)。以 \(\Gamma_i^2/\int\Gamma_i^2\) 为概率，\(\Xi=\mathbb E[(a+(1-\varepsilon)(1-S))^{-1}]\)。设 \(\rho=(1-\varepsilon)/(a+1-\varepsilon)\)，则
\[
 \Xi\le \frac1{a+1-\varepsilon}\sum_{j=0}^{19}\rho^j\mathbb E[S^j]+\frac{\rho^{20}}a<\frac{223}{100}.
\]
最后的不等式用原有理向量核算。先将原 \(v_{bc}(1-\sum t)^b(\sum t^2)^c\) 对第 \(i\) 坐标积分：每个 \(h\le c\) 在基函数 \((1-S)^{b+2(c-h)+1}(\sum_{j\ne i}t_j^2)^h\) 上的系数为 \(v_{bc}\binom ch b!(2(c-h))!/(b+2(c-h)+1)!\)。卷积平方的系数后，在原 127 维矩的 \((1-S)\) 项加次数，得到 \(\mathbb E[(1-S)^j]\)。二项式展开 \(S^j\) 得到上式，分数运算的尾界为 \(\rho^{20}/a\)。原见证 SHA-256 为 76a9cad58b5b4c0f94822ed4d5fc47a8dcdd96e241ab5ea4042da8b3ad015bcb。逆宽度有界，故原中心核及伴随核的光滑化保留严格有理界。 [原矩阵和坐标积分](CheckFixedChenPoolM105.py)

## 短窗除数误差、模 25 与严格余量

延拓权的成对除数模记 \(Q=uD\)，其中 \(u\) 为伴随 \(m_i\) 的平方自由整除部，\((u,D)=1\)，\(m_i\) 在模 \(D\) 的类为单位。以后者包含原模 25。用
\[
 \tau(ut)=\sum_{d\mid(u,t)}\mu(d)\tau(u/d)\tau(t/d)
\]
将端点的和化为多个模 \(D\) 的单位类除数和，端点 \(Y/(ud)\)。Murty–Vatwani §1 记述的 Selberg–Hooley 逐模误差为 \(O_\delta(D^{-1/4}(Y/(ud))^{1/2+\delta})\)，适用合数模。伴随坐标的剩余支撑仍不超过 \(\varepsilon\)，故 \(u\le X^{2r\varepsilon}\)，这些单位模仍在 \(2/3\) 范围内。主角色平均用 \(\prod_{\ell\mid D}(1-\ell^{-s})^2/\varphi(D)\) 与普通除数和展开，误差 \(O_\delta(D^{-1+\delta}(Y/(ud))^{1/2+\delta})\) 可吸收。局部主角色因子恰为
\[
 \prod_{\ell\mid u}(2\ell^{-s}-\ell^{-2s})
 \prod_{\ell\mid D}(1-\ell^{-s})^2/\varphi(D),
\]
与原短窗核对一致，模 25 已确切进入 \(\varphi(D)\)。汇总各 \(d\mid u\) 后的余项为 \(O(X^{1/2+o(1)}Q^{-1/4})\)。对相同 \(Q\) 的除数元组数至多 \(X^{o(1)}\)，总误差为 \(X^{1/2+(3/2)r'+o(1)}=X^{.9947426+o(1)}\)，可在指定子窗吸收。不需要把仅有对数节省的全窗误差移入幂次短窗。 [Murty–Vatwani §1、Lemma 5.10](https://projecteuclid.org/journals/functiones-et-approximatio-commentarii-mathematici/volume-57/issue-2/A-higher-rank-Selberg-sieve-with-an-additive-twist-and/10.7169/facm/1622.pdf#page=22)

因此原短窗 Mellin 局部主项可直接用于 \(\widetilde f_i\)，给出 \(\alpha_i/r-\beta_{1,i}-4\beta_{2,i}\)；两个端点统一在 \(X\) 量级，归一化仍用原 \(R\)。由于 \(\beta_{1,i}\ge0\) 且伴随坐标积分分部给 \(\beta_{2,i}=-\frac12\int\widetilde F_i^2\)，有
\[
 \frac{\sum_{n,i}V(n){\bf1}_{\mathbb P}(p_i)\tau(m_i)}{S_0}
 \le \Bigl(\frac{39}{r\varepsilon}+2\Bigr)\frac{101}{100}\frac{223}{100}\mathcal J+o(1).
\]
其中 \(S_0\) 为原整数权主量，\(\int\widetilde F_i^2=(\int\phi^2)\Xi J_i\)。逆宽度独立于伴随坐标，取该坐标导数时仍只作用于 \(G\)。平方自由删点只在原 \(V\) 的正分上收费，原平方分裂和四次矩对固定光滑新形状同样成立。 [Li–Pan 正式勘误](https://doi.org/10.1093/imrn/rnw047) · [原平方与短窗处理](真实和集-Sol-固定池复核.md)

取 \(C=2^{24}\)，分数为 \(\sum_i{\bf1}_{\mathbb P}(p_i)(1-\tau(m_i)/C)-1\)。其标准单位的下界为
\[
 \left(r-\frac{(101/100)(223/100)}{C}\left(\frac{39}{r\varepsilon}+2\right)\right)
 (1-\varepsilon)\frac{102}{25}-1 > .000882 .
\]
括号系数为正，故只需原变分下界。平方自由时，正分至少含两项真素且 \(\Omega(m_i)<24\)。原四次矩和低轮类计数给所述目标数。延拓用于各项扣费，正素边际继续用半级以内的原权。

## 固定真陈锚点的双坐标边际

已知真陈左锚点 \(p_0=n-q_0\) 且 \(P^-(p_0+2)>X^\alpha\)，\(\alpha=.155\) 可用已有锚点法。若 Maynard 的核支撑于 \(\sum t_j\le1\)、实际指数 \(r<\alpha\)，在锚点的中心、伴随两个坐标，除数都只能为 1。令 \(G_0\) 为全导核对这两个坐标的普通积分；保持锚点的平方权确实只由这份双零截面决定。若要用标准边际主项把另一批 \(k'\le127\) 枚中心的加权素数数推过 1，所需的条件分布须给 \(r\sum_jJ_j(G_0)/I(G_0)>1\)。逐坐标的加权 Cauchy 界给
\[
  \sum_jJ_j(G_0)/I(G_0)\le k'\log k'/(k'-1).
\]
在直接模积预算 \(D+2r<1/2\) 下，锚点前向线性下筛需 \(D>2\alpha\)，所以 \(\alpha=.155\) 时 \(r<.095\)，上述边际至多 \(0.464\)。若同时调整 \(\alpha\)，仍须 \(r<\min(\alpha,1/4-\alpha)\le1/8\)，故相同 127 位的上限仍小于 \(0.611\)。这两个数约束采用该预算和假设标准边际形状的方法。实际锚点上另一枚素性的主项本身还需混合分布。

另有含原核分母的绝对上界。以 \(S=\sum t\) 为双截面积分后的剩余坐标之和，平面面积给 \(2\int |G_0|^2/(1-S)^2\le I(F)\)。对槽 \(j\) 的可积长度 \(s_j\)，在其积分内用权 \(((k'-1)t_j+s_j)/(s_j-t_j)^2\) 作 Cauchy。倒数积分至多 \(\int_0^1(1-u)^2/(1+(k'-1)u)\,du\)，所有权相加至多 \(k'/(1-S)^2\)。因此
\[
 \sum_j J_j(G_0)\le
 \frac{k'}2\left(\int_0^1\frac{(1-u)^2}{1+(k'-1)u}\,du\right)I(F).
\]
该不等式不依赖核对称性。Baker–Irving 所给的是光滑模上单一个真素 minorant 的分布，不能提供固定真陈锚点的另一个中心所需的混合主项。 [Baker–Irving Lemma 1–2](https://arxiv.org/pdf/1505.01815#page=2) · [原同点锚点缺口](固定右池真陈和真素同权审计.md)
