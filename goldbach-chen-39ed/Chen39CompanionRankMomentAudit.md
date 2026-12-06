# 连续真素簇的伴随因子数

## 公开结果的量词

- Li–Pan 的 Theorem 1.1 陈述，对每个 \(m\ge1\) 有无穷多组 \(m+1\) 枚素数，直径 \(O(m^4 e^{8m})\)，每个加二的 \(\Omega\) 至多 \(16m/\log 2+5\log m/\log 2+37\)，按重数。原文陈述的两点特例是 \(\Omega\le59\)、直径不超过 \(3\cdot10^9\)。其 Theorem 2.1 的伴随 \(\tau\) 矩不加真素掩码。作者随后刊发勘误，改正这一矩的 \(4\beta_2\) 符号和平方自由非约化类中的 \(\tau\) 主项。这里按原文报告门槛，未按勘误重算 59 的数值，也未用该矩证明下文结果。[Li–Pan Theorem 1.1 与 Theorem 2.1](https://arxiv.org/pdf/1403.4527#page=2) [作者勘误](https://academic.oup.com/imrn/article/2016/21/6732/2563831)
- Bin Chen 的 Theorem 1.2 对充分大的 \(m\) 给无穷多组 \(m+1\) 枚素数，直径 \(O(e^{7.63m})\)，每个加二的 \(\Omega\) 至多 \(7.36m/\log 2+4\log m/\log 2+21\)。其 §3.5 采用 Tao 的办法估计同一点一枚真素掩码乘另一枚 \(\tau\) 的权，给出较 Li–Pan 更小的上界。§4 把真实陈素数的有界间距列为现有方法仍未达到的结论。这里的 \(m\) 门槛不能代 \(m=1\) 得出一个新的小常数。[Bin Chen Theorem 1.2、§3.5 及 §4](https://arxiv.org/pdf/2402.00748#page=20)
- 公开检索没有找到给两枚 \(\Omega(p+2)\le2\) 的真陈素数无条件有界间距的更新论文。Grimmelt–Teräväinen 的双陈定理给的是几乎所有目标有二元加和，目标和的存在量词没有固定两加数之差。[Grimmelt–Teräväinen Theorem 1.1](https://arxiv.org/html/2508.16400v1#S1)

## 可变标签版本可将每个右伴随降为 \(O(m)\)

采用此前的真实连续右素簇构造。\(m\) 是所需素数个数，取 \(K=\exp(O(m))\) 并令 \(k=4K\)。选择粗轮 \(W_0\) 时把所有 \(\ell\le2k^2\) 放入，步长的其余素因子为 \(L<s_i\le X^\eta\)，\(L=\log X\)，取 \(\eta K\le1/20\)。原左右四式及反射选择保持。将 \(\rho=c k^{-3}/\log k\) 取足够小，再取 \(\eta<\rho/3\)。在每个好 CRT 步长上，指标窗长 \(x\asymp X/a\)，且 \(\log x\ge(0.95+o(1))L\)。取 Maynard 的 \(R=x^{1/20}\) 及 \(B=1\)。以下短除数矩可加入既有正性评分，并保留原来的 \(\gg X(1+\log\log X)^K/L^{4K}\) 个实际预筛锚。左转移仍给相同幂次例外和 \(\gg X(1+\log\log X)^{K+2}/L^{4K+2}\) 个真陈左端匹配的锚。

结论中右伴随可统一取
\[
\Omega(q_i+2)\le \frac{28}{\log 2}\log k+O(\log\log(3k))
\]
并按需将上界取整。隐常数可固定选成使以下加权扣除有严格余量。这是 \(O(m)\) 上界，适用对象仍包括前文的逐目标连续素数、精确一枚小标签和真陈左端。这里没有宣称数值系数优于只求全局右簇的公开结果。[连续右簇的输入和计数](Chen39ConsecutiveRightPrimesAudit.md)

### 同一 Maynard 权的短除数条件界

在每个 \(\ell>2k^2\) 处，Maynard §§7–8 对每一不同禁根只保留一个位置，记其位置集合为 \(J_\ell\)，大小 \(\omega_\ell\le k\)。\(X_{\ell,j}\) 是指标落在该根上的指示。独立 CRT 模型中，同一素模的这些指示互斥，每个均值 \(1/\ell\)。记 \(Z_{\ell,j}=1-\ell X_{\ell,j}\)，则这一组中心变量的协方差矩阵为
\[
C_\ell=\ell I-\mathbf1\mathbf1^{\mathsf T},
\qquad(\ell-\omega_\ell)I\preceq C_\ell\preceq\ell I .
\]
所有不大于 \(2k^2\) 的素数已经由 \(W_0\) 避开。对 Maynard (7.9) 的权应用 Möbius 展开，平方内部精确为
\[
U(t)=\sum_{\mathbf r}
\frac{y_{\mathbf r}}{\varphi_\omega(r)}
\prod_{\ell\mid r_j}Z_{\ell,j}(t),
\quad
r=\prod_j r_j,\quad
\varphi_\omega(r)=\prod_{\ell\mid r}(\ell-\omega_\ell).
\tag{1}
\]
这里 \(r\) 平方自由且 \(r\le R\)。Maynard (7.10) 的 \(F\) 非负、逐坐标不增，所以 \(y_{\mathbf r}\ge0\)，而在允许新加一枚素因子到某位置时 \(y_{\mathbf r\ell_j}\le y_{\mathbf r}\)。不同底素支集在平方中正交。固定同一个底素支集时，局部协方差矩阵按素数张量相乘。因此记 \(\mathcal V=\mathbb E_{\rm CRT}U^2\)，有
\[
\mathcal V\ge
\sum_{\mathbf r}\frac{y_{\mathbf r}^2}{\varphi_\omega(r)} .
\tag{2}
\]
[Maynard (7.6)–(7.11)](https://arxiv.org/pdf/1405.2593#page=13)

固定一个伴随粗商 \(u_i=(v+h_i+2)/s_i\)，和任一平方自由 \(d\le x^{3/4}\) 且所有素因子 \(>x^\rho\)。这些素数均不除 \(a\)，故 \(d\mid u_i\) 是指标的一个模 \(d\) 类。在模型中逐个固定 \(\ell\mid d\) 的根。写 \(\mathbf r\) 为不含这些素数的剩余标签，固定后把每个 \(\ell\mid d\) 的“不加标签”项和 \(\omega_\ell\) 个“加标签”项并入新系数。由于恰一个根指示为 1，其绝对系数和为
\[
1+\frac{\ell-1+\omega_\ell-1}{\ell-\omega_\ell}
=\frac{2(\ell-1)}{\ell-\omega_\ell}.
\]
同一个基向量上所有附加标签的 \(y\) 值不超过 \(y_{\mathbf r}\)。用绝对值一次合并全部受固定坐标。因为 \(\omega(d)\le 3/(4\rho)\) 且 \(\ell>x^\rho\)，新系数的平方至多 \((1+o_k(1))4^{\omega(d)}y_{\mathbf r}^2\)，一致于 \(d\) 和实际各行。

在剩余坐标上用协方差的上界 \(\ell I\) 得
\[
\mathbb E_{\rm CRT}(U^2\mid d\mid u_i)
\le (1+o_k(1))4^{\omega(d)}
\sum_{\mathbf r}\frac{y_{\mathbf r}^2}{\varphi_\omega(r)}
\prod_{\ell\mid r}\frac{\ell}{\ell-\omega_\ell}.
\tag{3}
\]
最后多出的乘积无需逐 \(\mathbf r\) 作大上界。令 \(M_0=\sum_{\mathbf r}y_{\mathbf r}^2/\varphi_\omega(r)\)。对任意平方自由 \(e\)，从左边标签向量删去其中的素数，逐坐标单调性给
\[
\sum_{\substack{\mathbf r\\e\mid r}}\frac{y_{\mathbf r}^2}{\varphi_\omega(r)}
\le M_0\prod_{\ell\mid e}\frac{\omega_\ell}{\ell-\omega_\ell}.
\]
因此展开 (3) 的额外乘积后，较 \(M_0\) 多付的总因子至多
\[
\prod_{\ell>2k^2}\left(1+\left(\frac{\omega_\ell}{\ell-\omega_\ell}\right)^2\right)
\ll 1 .
\]
最后是绝对常数，因为 \(\omega_\ell\le k\)，并且 \(k^2\sum_{\ell>2k^2}\ell^{-2}=O(1)\)。结合 (2)，得到 \(\mathbb E_{\rm CRT}(U^2\mid d\mid u_i)\ll4^{\omega(d)}\mathcal V\)。这一推导允许移动判别式在某些大素处使原式碰根，因为只在每一不同根上保留一个坐标。

### 搬回物理短除数和并从权中扣除高秩

展开 \(w_t=U(t)^2\) 最初的 Selberg 除数和。给定每两个除数标签及 \(d\mid u_i\)，若 CRT 相容只有一个类，实际点数与长度除以模相差 \(O(1)\)。不相容的项在两边均为零。Maynard 的 \(\lambda_{\mathbf d}\) 按底素乘积 \(d_1\cdots d_k\le R\) 支持，也有 \(\sum_{\mathbf d}|\lambda_{\mathbf d}|\ll_k R(\log X)^{O_k(1)}\)。从其定义可见，单系数用 \(y\) 的奇异积上界、\(\prod_{\ell\le R}(1+O_k(1/\ell))\) 和 \(d/\varphi_\omega(d)\) 控制，再按 \(\tau_k(d)\) 计标签分配。随 \(n,a\) 移动的非通用素数整除固定次数的非零斜率和行列式积，积高 \(X^{O_k(1)}\)，所以对应奇异因子至多为多重对数幂。这个上界对所有移动行一致。

对 \(d\le x^{3/4}\) 求和，端点费用总共
\[
O_k\bigl(x^{3/4}R^2 L^{O_k(1)}\bigr)
=x^{0.85+o(1)}=o(\mathcal M).
\]
同样展开无外加标记的 \(\sum w_t\)，得到 \(|\mathcal A(x)|\mathcal V=(1+o_k(1))\mathcal M\)，也可与 Proposition 6.1(1) 对照。由 \(\Pr(d\mid u_i)=1/d\) 和上面的条件估计，
\[
\sum_{t\in\mathcal A(x)} w_t
\sum_{\substack{d\mid u_i(t),\,d\le x^{3/4}\\ d\ {\rm squarefree}\\ \ell\mid d\Longrightarrow\ell>x^\rho}}1
\ll
\mathcal M\prod_{x^\rho<\ell\le x^{3/4}}(1+4/\ell)+o(\mathcal M)
\ll \rho^{-4}\mathcal M .
\tag{4}
\]
此处 \(\mathcal M\) 是原完整 Maynard 权单位，均未改换素数掩码。

在原筛保留的粗点上，可先删掉 \(u_i\) 有平方因子的点。若 \(\ell^2\mid u_i\)，\(\ell>x^\rho\) 且 \(\ell\nmid a\)，每个模 \(\ell^2\) 只禁一类；实际点数至多 \(O(x^{1-\rho}+\sqrt X)\)。粗点上的 \(w_t=O_k(L^{2k})\)，从而每个位置的删点权是 \(o(\mathcal M)\)，对所有好标签步长一致。

在平方自由粗点上，\(\log u_i/\log x\le1.1\) 最终一致成立。先去掉至多一枚大于 \(x^{3/4}\) 的素因子。其余因子的归一对数可以分入两个容量 \(3/4\) 的组。按降序依次放入任一能放的组。若某件大小 \(z\le3/8\) 的因子已不能放入两组，则先前两组及此件的总量超过 \(1.5-z\ge1.125\)，矛盾；若 \(z>3/8\) 且两组均非空，已经有三件大于 \(3/8\)，也矛盾。因此至少一组拥有 \((\Omega(u_i)-1)/2\) 枚因子。它的所有平方自由除数组合都出现在 (4)。

加入评分的高秩扣项取 \(k\) 乘所有 \(K\) 个伴随中超阈值的指示。在已经通过粗条件的点上，(4) 给费用
\[
\ll kK\,\rho^{-4}2^{-(R_{\mathrm{rank}}-1)/2}\mathcal M+o(\mathcal M).
\]
取 \(R_{\mathrm{rank}}=(28/\log 2)\log k+O(\log\log(3k))\)，并将二阶项常数取足够大，费用小于原正量的固定一部分。因为 \(\rho^{-4}=O(k^{12}(\log k)^4)\)，主系数正由 \(kK\) 及 \(k^{12}\) 得出。加回唯一标签只增加一枚因子。所用权仍是原 \(w_t\)，每个好步长的点态除权、标签唯一恢复以及汇总例外全部沿用，粗点集合的定义额外要求这个因子数门槛即可。

## 要得到实际双陈，尚需何种同权估计

在一枚小标签被精确固定后，\(q_i\) 为真陈当且仅当 \(q_i\) 和 \(u_i\) 都为素数。因为 \(u_i\gg X^{1-\eta}\)，它不会等于 1。平方自由已由上面的微小扣除处理。对固定两枚位置 \(i,j\)，写 \(I_i=1_{\mathbb P}(q_i)\)，则逐点有
\[
1_{\{q_i,q_j\ {\rm both\ Chen}\}}
\ge I_i I_j\frac{6-\tau(u_i)-\tau(u_j)}2 .
\tag{5}
\]
当两商都是素数时右侧为 1，任何一个平方自由商合数时其 \(\tau\ge4\)，右侧非正。对于未指定位置的计数也有
\[
\#\{i:q_i\ {\rm Chen}\}\ge
\frac12\sum_i I_i(4-\tau(u_i)).
\tag{6}
\]
于是 (5) 所需的是在两枚真实中心都为素数的同一权、同一低筛条件上，伴随 \(\tau\) 之和平均严格小于 6，并有足够的双中心权质量。没有平方自由时，将 (5) 改为 \(I_iI_j(5-\tau(u_i)-\tau(u_j))\) 即成立。可用 (6) 如果能在同一权上获得超过 \(r-1\) 倍权质量的正量，进而强制至少 \(r\) 枚真陈。现有短除数矩和公开 \(\tau\) 估计没有给这一数值门槛。

按重数写还有平方自由假设之外的同权准则。对固定两枚位置，可将 (5) 的右侧换成 \(I_iI_j(3-\Omega(u_i)-\Omega(u_j))\)，对未指定位置的 (6) 可换为 \(\sum_i I_i(2-\Omega(u_i))\)。任一商合数时 \(\Omega\ge2\)，所以相应逐点不等式成立。固定两点于是需要条件平均 \(\Omega(u_i)+\Omega(u_j)<3\) 的定量形式，仍须直接估计真素掩码上的同权矩。

本构造的固定候选差是 \(W_0\) 的倍数，固定差六还需要另一套相容的真实候选位置。尤其在困难行 \(n\equiv16\bmod30\)，若三枚中心 \(p,q,q+6\) 都是大素数，则 \(q\equiv2\) 或 \(3\bmod5\)。分别有 \((q+8)/5\) 或 \((q+2)/5\) 必须是真素数，且对应的 \(5u-2\) 本身和另一固定差六中心都必须是真素数，自由右伴随仍需 \(P_2\)。改变上面的伴随数目上界本身无法指定这一个差。

本页是纸面推导。旋转的 CRT 行、同一点精确标签和左端转移均使用上一页的真实量词，没有新增 Lean 声明。
