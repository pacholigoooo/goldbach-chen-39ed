# 39ed 真陈右库存的 Liouville 符号与最大因子窄带

## 实际纤维和所需估计

设 \(J_X=(\lfloor5X/6\rfloor,\lfloor7X/8\rfloor]\)，
\(t=q+6\)，\(g=\operatorname{stripFive}(q+8)\)，
\(a=1/200\)，\(b=1/13\)，\(Z=\lfloor X^\eta\rfloor\)，\(\eta=4\cdot10^{-17}\)。
在每个实际轮模类 \(u\bmod1050\) 内令 \(A_n\) 为真陈右库存。
其中 \(q\in J_X\) 为素数，\(\Omega(q+2)\le2\)，\(P^-(q+2)\ge X^b\)，
\(t\) 平方自由且 \(P^-(t)\ge X^a\)、\(\Omega(t)\le11\)，
\(g\) 保留仓内的 \(P_{127}\) 条件，六根粗糙掩码随 \(n\) 取值。
式中的计数上界也适用于再要求左端为真陈的子库存。
\(C_n=\sum_{q\in A_n}\lambda(t)\) 在这个库存中等于相同的 Möbius 和。
若采用素权，\(\sum_{q\in A_n}\lambda(t)\log q=(\log X)C_n+O(|A_n|)\)，
因为 \(q/X\) 落在固定正区间。

固定比例窗可以用两个普通部分和端点取得。
较难的量词是固定移位 \(6\)、真实 \(\Omega(q+2)\) 条件、六根与逐尺度目标分布。
对裸素数的 \(o(\pi(X))\) 以及 \(O(X/\log^{3/2-\varepsilon}X)\) 都允许整个
\(X/\log^6X\) 量级的子族具有同号。
对 \(n\) 平均时，\(q+6\) 的移位仍为 \(6\)。平方展开同时出现
\(\lambda(q+6)\lambda(q'+6)\) 与两份素条件、陈条件和共用的 \(n\) 掩码，
所以对可变 Liouville 移位的平均定理不能直接支付这一均方。
现成 BV 控制裸素数各 CRT 行偏离 \(|J_X|/\varphi(M)\) 的绝对余项。
在同一行插入 \(\lambda(t)\) 后，三角不等式只返回无符号质量的上界。
[原库存和共同归一量](Chen39P11QuotientOmega.md)
[现有两项矩端口](Chen39GapSixParityRows.lean)

## Lü–Wang–Wu 的实际支撑

arXiv:2610.20242v2 定理 1 是
\(\sum_{p\le x}\mu(p+2)=o(\pi(x))\)，在裸素数上使用 \(+2\)。
Remark 1 讨论可能推广至满足 BV 型估计的其他乘法函数。
Remark 3 写的是 Quasi-RH 下可能推广到 \(h_1\asymp x\)，且细节未写。
这两条备注均未给出这里的固定 \(6\) 筛后结论。
[定理 1 与备注，原 PDF 第 3 页](https://arxiv.org/pdf/2610.20242v2#page=3)

§2.3 的 (2.12)–(2.13) 取
\[
 \qquad 1/10<a_1<\cdots<a_K<1/5,\qquad
 W(m)=\prod_i\frac{\rho^{\omega_i(m)-1}\omega_i(m)}{V_i}.
\]
这里的乘积仅在每个 \(\mathcal P_i\) 中都有 \(m\) 的素因子时可能非零。
§5.3 (5.31) 的 Type I/II 对象是 \(F(v)=\mu(v+2)W(v+2)\)。
当 \(x\asymp X\) 时，所有 \(\mathcal P_i\) 最终低于 \(X^{1/200}\)。
因此把同一种辅助权代入 \(t\) 时，实际库存每一点上 \(W_j(t)=0\)。
同理，实际 \(q+2\) 的 \(X^{1/13}\) 粗性使 \(W_j(q+2)=0\)。
[权的定义与 Proposition 2.3，原 PDF 第 7 页](https://arxiv.org/pdf/2610.20242v2#page=7)
[式 (5.31)，原 PDF 第 69 页](https://arxiv.org/pdf/2610.20242v2#page=69)

移除辅助权的 Proposition 2.3，式 (2.16)，仅在全部 \(x<p\le2x\) 的
素数上控制
\[
 \frac1x\sum_{x<p\le2x}(\log p)
 \left(\frac1B\sum_{j=1}^B\frac{W_j(p+2)}{m_j}-1\right)^2
 \le C_{K,\rho}/B+o(1).
\]
§5.3 先固定 \(B\) 令 \(x\to\infty\)，再令 \(B\to\infty\)。
在本库存逐点替换时，括号平方恰为 \(1\)，按库存素权归一也是 \(1\)。
§6 Proposition 6.1 对任意固定非零 \(h\) 给
\(\sum_{p\le x,\ p+h\ge1}(\log p)\mu^2(p+h)=
x\prod_{\ell\nmid h}(1-1/[\ell(\ell-1)])+O_{B,h}(x/\log^B x)\)。
这是平方自由密度，本库存早已有此点态性质。
[余权移除，原 PDF 第 70 页](https://arxiv.org/pdf/2610.20242v2#page=70)
[Proposition 6.1，原 PDF 第 71 页](https://arxiv.org/pdf/2610.20242v2#page=71)

## Lichtman 及其他相关定理

- Lichtman arXiv:2611.28392v1 引言定理 1.2 在每个截点给
  \(\sum_{p\le X}\mu(p+2)\ll_\varepsilon\pi(X)/(\log X)^{1/2-\varepsilon}\)。
  该版给出这条裸素结论的陈述并指向同一方法。全文展开的证明为定理 1.1 的
  原文并未在这里陈述任何含真实陈筛掩码的定理 1.2 扩张。
  [引言定理 1.1、1.2，HTML 82–94 行](https://arxiv.org/html/2611.28392v1)
  [§7，原 PDF 第 21 页](https://arxiv.org/pdf/2611.28392#page=21)
- 具体地，在 §4 的 (4.1)–(4.3) 中，令 \(\mathcal L=\log x\)，
  \(0<\alpha<\beta<1/2\)，\(\sigma_j=2^{j-1}\mathcal L^\alpha\)，
  \(\mathcal P_j=\{\ell:e^{\sigma_j}<\ell\le e^{2\sigma_j}\}\)。
  \(T(m)=1\) 要求 \(m\) 命中至少 \(3k\) 个区间，\(E=1-T\)。
  Corollary 7.4 的任意对数节省乘有 \(T(v+1)\) 或反向的 \(T(v-1)\)，
  允许的任意有界权也仅依赖 \(v\) 的指定光滑部分。
  在 39ed 的同一尺度上，\(e^{2(\log x)^\beta}<X^a\) 最终成立。
  \(q\) 为窗内大素数且 \(P^-(t)\ge X^a\)，所以 \(T(q)=T(t)=0\)。
  若把二元固定移位算子迁到 \(6\)，全部原库存都在 (7.9) 的
  \(E(q)E(t)=1\) 支撑内。缩小这个方法的 \(\beta\) 只会压低因子区间。
  直接把图论辅助素数换成 \(X^a\) 幂段也会破坏 §9.1 的尺度，
  因其辅助乘积含 \(k\lfloor(\log x)^\jmath\rfloor\) 枚素数，
  在幂段会超过任何固定次幂的 \(X\)。
  [§4 (4.1)–(4.3)，HTML 320–334 行](https://arxiv.org/html/2611.28392v1#S4)
  [Corollary 7.4、(7.9)，HTML 784–832 行](https://arxiv.org/html/2611.28392v1#S7)
  [辅助标签规模 §9.1，原 PDF 第 24 页](https://arxiv.org/pdf/2611.28392#page=24)
  corrected Elliott 版本要求两个原因子均为 1 有界乘法函数，其中至少一个
  一致非伪装。真素指标在互素的 \(2,3\) 上已违背乘法性，
  \(\Lambda\) 也不满足有界乘法条件。固定同余类版本同样针对全整数。
  Tao 的早期对数平均另用 \(x/\omega<m\le x\) 且 \(\omega\to\infty\)，
  本窗的端点比趋于 \(21/20\)。
  [普通二元相关原文](https://github.com/openai/math/tree/main/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026)
  [Tao 的对数平均原文](https://arxiv.org/abs/1509.05422)
- Lichtman–Teräväinen 的 Theorem 1.2(i)、(ii) 与 Corollary 1.4
  确实含 \(\Lambda\) 和 Liouville/Möbius，但至少一个带符号移位 \(h_1\)
  在长度 \(H\ge(\log X)^{\ell+\varepsilon}\) 的范围内平均。
  Corollary 1.4 的 \(\ell=1\) 只确保除 \(o(H)\) 个移位外的结论。Lichtman 的
  更早 shift 平均要求 \(\log H/\log\log X\to\infty\)。
  两条结果都允许 \(h_1=6\) 永远处于例外。
  [平均 HLC，定理 1.2，原 PDF 第 2 页](https://arxiv.org/pdf/2111.08912#page=2)
  [Lichtman 的早期移位平均](https://arxiv.org/abs/2009.08969)
- Tao–Teräväinen 的 Siegel 零点结果 Corollary 1.8(iii) 涵盖任意固定
  \(h\ne0\) 的裸素 Liouville，但在存在零点品质 \(\eta_\chi\) 时只给
  \(q_\chi^{21/2+\varepsilon_0}\le x\le q_\chi^{\sqrt{\eta_\chi}}\)
  以及 \(O((\log\eta_\chi)^{-1/10})\) 的素数平均。
  Carella arXiv:2206.12956 的 Theorem 1.2 亦有明确的 Hypothesis 2.1，
  其中原假设已要求在包括模数 \(1\) 的素数同余类中控制
  \(\lambda(p+h)\)。日常的裸素 BV 并不提供这项。
  [Tao–Teräväinen Corollary 1.8，原 PDF 第 4 页](https://arxiv.org/pdf/2109.06291#page=4)
  [Carella Hypothesis 2.1，原 PDF 第 6 页](https://arxiv.org/pdf/2206.12956#page=6)

## 指定奇偶的非负权

OpenAI 的《Prime Predecessors with an Even Number of Prime Factors》
定理 1.1 给的是 \(\mu(p-1)=1\) 的无穷性。
§5 (5.1)–(5.5) 的权对每个普通带必须取 \(r_0\) 枚素数（计重数），
共有 \(j_x+1\to\infty\) 个普通带，另要求在每个标记群中出现一个素因子。
所以只看它的有限支撑，已经有 \(\Omega(u)\ge r_0(j_x+1)\)，最终超过 11。
标记群的素数上限也是次幂 \(e^{(\log x)^{2/5}}\)。
因而无论能否把其线性式 \(2u+1\) 中的常数改成 39ed 的常数，
这批权的支撑都与同点 \(t\) 库存不相交。
[原始论文 PDF，§5 第 22–23 页](https://mathcommunity.github.io/oai-math-revised/papers/Prime-Predecessors-with-an-Even-Number-of-Prime-Factors-September-17-2026/paper.pdf#page=22)

Inozemtsev 对 Green 第 64 题的已登记陈述是
`Green64.green_64`，
\(\{p:p\ {\rm prime},\,\operatorname{Odd}(\Omega(p-2))\}\) 无穷。
其公开证明把筛支撑放在 \(u+2\)，每个普通带取 20 枚素数，
而且只对指定的真素或粗数差权证明双线性替换。
仅普通带一项就有 \(\Omega(u)\ge20\)。
这个结论也没有 \(+6\) 的真实库存或其中的 \(\Omega\le11\) 端口。
开发资料所引 Guo 同题扩展的源链接本次返回 404。
即便仅有固定移位裸素的双方同号量级下界，也不足以限制筛后 \(C_n\)。
[公开定理声明](https://github.com/inozemtsev/formal-math/tree/main/proofs/green64)
[权的精确支撑](https://github.com/inozemtsev/formal-math/blob/main/proofs/green64/docs/weights.md)

## 可从真实负号类删去的幂次因子带

固定 \(0<\beta\le 1/200000\)，设
\[
                  P^+(t)>X^{1-(k-1)a-\beta}\},\qquad
 k\in\{3,5,7,9,11\}.
\]
令 \(u=P^+(t)\)，\(R=t/u\)。在真实物理窗中 \(t<X\) 最终成立。
因此 \(R<X^{(k-1)a+\beta}\)。平方自由性给 \(R\) 恰有 \(k-1\) 枚不同素因子。
对每个 \(r\mid R\)，其余 \(k-2\) 枚各至少 \(X^a\)，故
\(X^a\le r<X^{a+\beta}\)。这个 \(R\) 是可由实际 \(q\) 唯一取出的整模标签。
若只给 \(\Omega(t)\ge3\) 及 \(P^+(t)>X^{1-2a-\beta}\)，其中 \(\beta<a\)，
则 \(R<X^{2a+\beta}<X^{3a}\)，故恰回到三因子情形。
[这两个有限几何步骤的 Lean 文件](Chen39LiouvilleFactorBand.lean)

记 \(\delta=10^{-13}\)、\(\varepsilon=10^{-12}\)、
\(D_1=X^{d_1}\)、\(d_1=.475-\varepsilon\)、\(D_2=X^{1/40}\)。
用低 Farey 非负上权 \(U_0\) 与两个高线性 Rosser 上权，对每个 \(R\) 取
\[
 q\text{ 真素},\quad q\equiv u_0\pmod{1050},\quad R\mid q+6,\quad
 P^-(q+2)\ge X^b,\quad P^-(q+6)\ge X^a .
\]
低 \(d_0\) 支持在 \(\ell\le Z\)，\(d_0\le Z^{2064}<X^\delta\)。
两个高筛严格取 \(Z<\ell<X^b\) 与 \(Z<\ell<X^a\)。
分别将级别设为 \(D_1/R\) 和 \(D_2\)。
所有同点真陈候选满足这些粗条件，故此权对目标集给上界。
[低 Farey 主模型和高线性筛参数](Chen39P11QuotientOmega.md#固定参数下的归一正余量)
[高筛一致公式，Heath-Brown–Li 式 (7)–(9)](https://arxiv.org/pdf/1504.00533#page=4)

展开时，四个标签取 \((R,d_0,d'_1,d'_2)\)。
若 \(d'_1\) 和 \(d'_2\) 共享素数，或 \(d'_1\) 与 \(R\) 共享素数，
对应 CRT 交集为空，因为该素数将同时整除 \(q+2\) 与 \(q+6\)，但它大于 \(7\)。
\(R\) 与 \(d'_2\) 因区间分离互素，和 \(d_0\) 也互素。
其余项的综合模数为 \(1050R d_0d'_1d'_2\)，其上界为
\(1050 X^{1/2-\varepsilon+\delta}\)。
任取 \(\theta\in(1/2-\varepsilon+\delta,1/2)\) 即在原两端点的亚半次级别。
每个标签值整除平方自由增量，标签元组在展开行上单射。
\(d_0\) 恢复各不交低块内的选择。
高行的根是 \(-2\) 或 \(-6\)，低行为实际约化六根子集。
因此对所有 \(R\) 一次调用原窗真素行 BV，参数 \(k_{\rm label}=4,c=1\)，
便得到任意 \(O_A(X/\log^A X)\) 的加权余项，对 \(n\) 和轮模类统一。
在原窗有 \(\log q\ge\log(5X/6)\)，可先用真素对数权上界，再除以这一下界。
[实际加权行的 Lean 定理](Chen39MixedBVWheel1050.lean#L49)

在模型中去掉相交的高除数后，分开的两个高筛主项只有
\(O((\log X)^2/Z)\) 的绝对变化，每个标签另有 \(1/\varphi(R)\)。
具体地，写 \(g_\ell=1/(\ell-1)\)。两高除数共享高素的绝对和，
可在各自的无符号欧拉积之前乘 \(\sum_{\ell>Z}g_\ell^2=O(1/Z)\)。
高除数和 \(R\) 相交的绝对和改乘
\(\sum_{\ell\mid R}g_\ell\le10/(X^a-1)\)。
两个无符号积各 \(O(\log X)\)，低模型均值可独立提出。
故这些变化相对共同主尺度 \(\mathcal M\) 为 \(o(\mathcal M)/\varphi(R)\)。
令 \(\tau=\log R/\log X\le .050005\)。两个高权允许使用紧区间上的一致余项，
因为第一坐标 \(s_1=(d_1-\tau)/b\in[5.52,6.18]\)，第二坐标 \(s_2=5\)。
归一后，一个 \(R\) 的主项系数上界是
\[
 \frac{e^{e_K}(1+o(1))}{\varphi(R)}
 \frac{d_1}{d_1-\tau}F_0((d_1-\tau)/b)F_0(5)
 \le \frac{35}{\varphi(R)} .
\]
这里 \(F_0(s)=sF(s)/(2e^\gamma)\le s\) 对 \(s\ge1\)，
高权的裸乘积常数至多 \(5d_1/b<30.875\)，低权损耗 \(e_K<10^{-26}\)。
这里的归一量为
\[
 \mathcal M=\frac{4e^{2\gamma}(\log Z)^2}{(\log D_1)(\log D_2)}
    \frac{|J_X|\,V_0(n,Z)}{\varphi(1050)\log X},
 \qquad
 V_0(n,Z)=\prod_{7<\ell\le Z}\left(1-\frac{\nu_\ell(n)-1}{\ell-1}\right).
\]
其中 \(\nu_\ell(n)\le6\) 包含实际移动碰根，素数处母变量的一个零根被删除。
\(\mathcal M\gg X/\log^6X\) 均匀成立。更换分母
\(\log X\) 为 \(\log(5X/6)\) 只乘 \(1+o(1)\)。
[共同主尺度与高权归一](Chen39P11QuotientOmega.md#固定参数下的归一正余量)

写 \(S_X(\beta)=\sum_{X^a\le r\le X^{a+\beta},\,r\ {\rm prime}}(r-1)^{-1}\)。
无序的平方自由标签主项和至多 \(S_X(\beta)^{k-1}/(k-1)!\)，所以每一带满足
\[
 |E_{n,k}(\beta)|
 \le 35\mathcal M\,\frac{S_X(\beta)^{k-1}}{(k-1)!}
      +O_A(X/\log^{A+1}X).
\]
任意对数节省的实际行余项统一于标签集合。
当固定 \(\beta=1/200000\) 时，Mertens 给
\(S_X(\beta)\to\log(1+\beta/a)=\log(1.001)<0.001\)。
五带一起扣去少于 \(0.00002\,\mathcal M\)，因为
\(35\sum_{j\in\{2,4,6,8,10\}}10^{-3j}/j!<0.00001751\)。
阶乘已经去序，无需另除去一个 \(2\)。
若让 \(\beta\) 缩小，用已编译的素数带倒数和，
\(S_X(\beta)\ll_a\beta+1/\log X\)，上式给
\(|E_{n,k}(\beta)|\ll_a(\beta+1/\log X)^{k-1}\mathcal M\)。
取 BV 指数 \(A=16\) 即能把余项吸收到这个统一上界。
所有删项的符号均为 \(-1\)，删去它们会将 \(C_n\) 增加恰好删项数。
[素数带和的 Lean 定理](ChenPrimeBandHarmonics.lean)

## 用同一扣项预算扩宽因子带

取 \(\beta=1/50000\) 时，前述级别仍成立，两高筛参数仍至少为 \(5\)。
Iwaniec 的上筛函数 \(F\) 单调递减，所以对 \(s\ge5\)，
\(F_0(s)\le s F_0(5)/5\)。
标准延迟微分方程给
\[
 F_0(5)=1+\int_1^3\frac{\log x}{x+1}\,dx <1.412 .
\]
积分函数在 \([1,3]\) 凹。其一阶导数是
\((1+1/x-\log x)/(x+1)^2\)，分子正且递减。四个长度 \(1/2\)
的中点分别为 \(5/4,7/4,9/4,11/4\)，相应对数上界
为 \(0.2232,0.5597,0.8110,1.0117\)。
这些有理上界可用 \(v=(x-1)/(x+1)\) 及
\(2\sum_{i=0}^4 v^{2i+1}/(2i+1)+2v^{11}/[11(1-v^2)]\) 直接核算。
中点上积分小于 \(0.411027\)。
所以高系数从 \(35\) 降到 \(2.49\)，因为
\(30.875(1.412/5)^2<2.463\)，低 Farey 与渐近余量已有空间。
此时 \(S_X(\beta)\to\log(1.004)<.004\)，五带仍一起扣去
少于 \(0.00002\mathcal M\)，因为
\(2.49\sum_{j=2,4,6,8,10}.004^j/j!<0.00001993\)。
[上筛函数单调性，Iwaniec《Rosser's sieve》](https://www.impan.pl/shop/publication/transaction/download/product/102606?download.pdf=#page=2)
[延迟微分方程，Matomäki–Zúñiga-Alterman (2.4)](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/weighted-sieves-with-switching/986429394BA969687D48224E177E2F1C)

在这五带之外，仍需对固定 \(+6\) 的真实陈库存取得筛后签名估计，
或非平凡地支付剩下的因子区域。
这里的窄带引理在保持同点右端和原窗的条件下支付了明确的一部分负号项；
其高线性筛渐近与数字常数是纸面推导，Lean 文件只核几何和有限标签接口。
