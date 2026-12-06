# 同一目标上的短双陈等差进展

## 输入和结论

本页以项目已有的粗双陈二元下界为输入。设 \(L=\log X\)。在原窗 \(X+\lfloor X/2\rfloor<n\le 2X,\ n\equiv4\bmod6\) 内，除原输入至多 \(O(X^{1-\delta_0})\) 个目标外，有至少
\[
cX S_4(n)/L^4
\]
个实际 \(q\)，使 \(q,p=n-q\) 都是真陈素数，且 \(q,q+2,p,p+2\) 都没有不超过 \(X^\alpha\) 的素因子，其中 \(c,\alpha>0\) 固定。真陈条件为中心是素数且伴随的素因子计重至多二。保留原输入的 \(q,p\) 物理区间和全部掩码，记这批实际 \(q\) 为 \(\mathcal G_n\)。

给定固定 \(k\ge3\) 与 \(0<\theta<1\)，\(H=\lfloor X^\theta\rfloor\)。对上述每个好 \(n\)，至少有
\[
\gg_{k,\theta,c,\alpha} XH\left(S_4(n)/L^4\right)^k
\]
组不同的 \((q,h)\)，其中 \(1\le h\le H\)，而所有 \(q+6jh\) 都在 \(\mathcal G_n\)，\(0\le j<k\)。因此同一 \(n\) 上，右端 \(q+6jh\) 与反向左端 \(p-6jh\) 都是真陈。至少 \(\gg_{k,\theta,c,\alpha}H\) 个不同的 \(h\) 出现，其中也有 \(\gg H\) 个 \(h\asymp H\)。没有增加目标例外。

端点 \(\theta=1\) 可取 \(H=\lfloor c_k X\rfloor\)，常数小到 \(6(k-1)H<n/2\)，给同阶的组数和 \(\gg X\) 个不同 \(h\)。\(\theta>1\) 沿用该端点。公差的个数受物理窗长限制。此结论允许公差随 \(n,X\) 变化，对 \(h=1\) 没有下界。

下文的滑盒法可把上限降到 \(H=(\log X)^A\)，其中任意固定 \(A>(k-1)2^k\) 均可。此时同样有 \(\gg XH(S_4/L^4)^k\) 组和 \(\gg H\) 个不同公差，其中每个公差本身有 \(\gg X(S_4/L^4)^k\) 组。若要求两侧所有 \(2k\) 枚中心互异，先删 \(q=n/2\)，再只保留 \(n/2\) 一侧的较多库存。所用下界只损失固定比例。

## 原始文献的适用边界

- Bienvenu–Shao–Teräväinen 的 Proposition 4.3 及 §4.2–4.3 已将同一有限复杂度母式的几个平行平移合在一起，并将循环群回绕拆成有限多个仿射区域。其平移及系统参数固定。这里两侧相对平移随 \(n\) 变，需要另核 Green–Tao 附录 D 的 Euler 乘积相对误差。[原文 §4](https://arxiv.org/html/2106.09001v2#S4)
- 可沿 Green–Tao Theorem D.3 的除数展开、CRT、Mellin 截断及 Proposition D.4 的素因子分解证明。原刊给的坏素误差直接含 \(\exp(O(\sum_{\ell\mid D_n}\ell^{-1/2}))\)，可借本页的坏素高度和相对乘积计算换掉。[原文附录 D](https://arxiv.org/pdf/math/0606088#page=67)
- 循环群用 Conlon–Fox–Zhao 的 Definition 2.2 和 Theorem 2.4，只需其 \(k\)-线性式条件。给定密度和 \(k\)，原文的 \(1+o(1)\) 叙述蕴含存在固定容差 \(\epsilon>0\) 及阈值，使全部相关矩在 \(1\pm\epsilon\) 时有固定正下界。若无此 \(\epsilon\)，取容差 \(1/j\) 和环境长逐次趋于无穷的反例，即与定理矛盾。[原文第 2 节](https://arxiv.org/pdf/1305.5440#page=4)
- Henriot 的一般判别式均匀上界属于一侧估计。下面每个 \(h\) 的上筛和对坏素因子求二阶矩已足以得到不同公差个数。[原论文](https://arxiv.org/abs/1102.1643) [修订](https://doi.org/10.1017/S0305004114000280)

公开 PR 检索中，最接近的 #6287 保留同一项而改变目标，#5007 是预设两个加项的剩余类，#5014 把局部条件与剩余解析异常估计分开。这几条给出的量词不同于本页按每个好 \(n\) 计数的同目标 \(k\) 项进展。公开检索没有查到这一相同陈述。[#6287](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6287) [#5007](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/5007) [#5014](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/5014)

## 粗双陈输入的两条来源

项目的直接输入采用官仓两强陈权卷积。由逐点下界、\(X^{0.000056}\) 的四根因子及单端权 \(O(L^2)\)，可提取原物理窗约 \(XS_4(n)/L^4\) 个实际粗双陈。由 \(D_n\) 的高度，四根奇异积在此固定正幂外的素数尾为 \(1+o(1)\)，故可用完整 \(S_4\)。保留原审计的 \(O(X^{0.9999})\) 例外。官仓证明装配调用《ChenForcedThree》中的复半平面非零条件，源码通过 Main 的 LFunction_ne_zero_of_half_lt_re 接到 New.grh。后者有 Lean 证明体，本页未复编其传递公理。[项目的输入提取](Chen39ShiftedRows.md#官仓证明中带粗糙条件的候选数) [官仓装配](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/699543eacb362c94bdbd646993d3e2e702ee1109/lean/Conjectures/Goldbach/ChenForcedThree.lean#L43723) [复半平面接口](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/699543eacb362c94bdbd646993d3e2e702ee1109/lean/Conjectures/Goldbach/ChenForcedThree.lean#L27879) [接口证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/699543eacb362c94bdbd646993d3e2e702ee1109/lean/Conjectures/Goldbach/ChenForcedThree.lean#L43108) [New.grh](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/699543eacb362c94bdbd646993d3e2e702ee1109/lean/ResearchSupport/GRHSource/New/Main.lean#L174)

另一条纸面输入只借官仓独立的实二次零隙 FrontierNoSiegelZero。该文件只导入 Mathlib，结论中 \(r\) 为导子时，零隙为 \(c/\log(r+2)\)。Grimmelt–Teräväinen 的 Definition 7.1 所用质 \(\lambda\delta_1^2\)、级 \(P=R_0^2\) 的异常零，所对应的特征必为二次且导子 \(r\le P\)。先选固定 \(\delta_1\) 使 \(\lambda\delta_1^2<c/2\)，这类异常零便被排除。论文 §8.1 最后一式给固定正系数的 \(m\mathfrak S(m)\) 双端加权下界。式 (3.6) 的 \(\Lambda_2\) 预先保留 \(N^{1/10}\) 粗度，每对权至多 \(O(L^4)\)。再去掉任一中心为高次素幂的 \(O(X^{1/2}\log X)\) 对，便得真粗双陈库存。在固定比例的有限多个尺度上应用，可合并覆盖原目标窗，并保留该论文给出的某个固定幂次节省。此来源的物理支集与例外指数按论文取用。若只引论文的无条件 Theorem 1.1，§8.2 的困难字符支只保证含 \((1-\widetilde\beta)\log N\) 的下界，无法由那条存在结论恢复本页所需的固定密度。[真实权定义](https://arxiv.org/html/2508.16400v1#S3) [异常零参数](https://arxiv.org/html/2508.16400v1#S7) [两种卷积下界](https://arxiv.org/html/2508.16400v1#S8) [独立实二次零隙](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/699543eacb362c94bdbd646993d3e2e702ee1109/lean/Conjectures/Goldbach/FrontierNoSiegelZero.lean#L8957)

完全不借官仓零隙也有无条件对数例外版。若有异常导子 \(r\)，原文 Proposition 6.6 的 \(\sigma_1=S_3/S_1\) 是在四式均为单位的模 \(r\) 位置上对 \(\chi(b)\chi(n-b)\) 的归一平均。按 CRT 分素数幂，每一个局部绝对值至多一。对奇素 \(\ell\ge11\) 且 \(\ell\mid r,\ \ell\nmid n\)，其局部特征是非主二次特征，完整和为 \(\sum_b\chi_\ell(b)\chi_\ell(n-b)=-\chi_\ell(-1)\)。这从非零判别式的二次和得出。四根中 \(b=0,n\) 的项本为零，另两枚最多共付 2，故局部绝对值至多 \(3/(\ell-4)<1/2\)。这样 \(\sigma_1<-1/2\) 的目标只能满足 \(\prod_{\ell\ge11,\,\ell\mid r}\ell\mid n\)，该积至少 \(r/(8\cdot3\cdot5\cdot7)\)，因为原始二次导子的奇部平方自由。丢掉这 \(O(X/r)\) 个目标后，§8.2 的另一支有固定正的卷积主系数。原文 (7.3) 的有效 \(r\gg L^2/(1+\log L)^2\) 给出 \(O(X(1+\log L)^2/L^2)\) 的有效例外。使用一般 Siegel 不等式 \(1-\widetilde\beta\gg_\eta r^{-\eta}\)，可对每个固定 \(B>0\) 得到 \(O_B(X/L^B)\) 例外，常数无效。本页两种公差范围与各自的计数对这些剩余目标均适用。[原文的归一字符平均及两支卷积](https://arxiv.org/html/2508.16400v1#S6.SS3) [有效导子下界](https://arxiv.org/html/2508.16400v1#S7) [固定正主系数分支](https://arxiv.org/html/2508.16400v1#S8.SS2)

## 固定低轮与短盒线性式计数

令 \(w\) 是稍后一次固定的常数，\(W=\prod_{\ell\le w}\ell\)，\(U=W/\varphi(W)\)，保证 \(6\mid W\)。四根为 \(0,-2,n,n+2\)，不同根模 \(\ell\) 的个数记 \(\nu_{\ell,n}\)。令
\[
\rho_n=\prod_{\ell\le w}(1-\nu_{\ell,n}/\ell),\qquad
\beta_{\ell,n}=\frac{1-\nu_{\ell,n}/\ell}{(1-1/\ell)^4},\qquad
M_n=\prod_{\ell>w}\beta_{\ell,n}.
\]
原奇异因子分为 \(S_4(n)=U^4\rho_n M_n\)。当 \(n\equiv4\bmod6\) 时低轮可行，\(\rho_n W\) 是正整数。对 \(\ell>w>8\)，\(\nu_{\ell,n}\le4\) 给出 \(\beta_{\ell,n}\ge1-O(\ell^{-2})\)，故 \(M_n\gg1\) 一致。允许 \(M_n\) 随 \(n\) 增长。

把 \(q\) 的物理区间切成长 \(H\) 的盒，末盒补足但新增位置的实际函数取零。每盒的每个可行 \(W\) 行写成 \(q=b+Wt\)，调整 \(b\) 令 \(1\le t\le J\)，其中 \(J=H/W+O(1)\)。选素数 \(P\in[2J,4J]\) 且 \(P>2J\)，在 \(\mathbb Z/P\mathbb Z\) 的代表元 \(1\le t\le P\) 上使用四条整数式
\[
b+Wt,\quad b+Wt+2,\quad n-b-Wt,\quad n-b-Wt+2 .
\]
在实际支集以外也可按整数整除定义下述有限除数和。尤其外侧代表元的多项式取负或取零时，CRT 展开仍成立。

取固定足够小的 \(\gamma>0\)，令 \(R=P^\gamma\)，使全部展开模数满足下文边界要求，并使 \(R<X^\alpha\)。取支集 \([-1,1]\) 的偶光滑函数 \(\chi\)，\(\chi(0)=1\)，按 Green–Tao 的记号记 \(c_\chi=\int_0^\infty |\chi'(u)|^2\,du>0\)，以及
\[
\Lambda_{\chi,R}(m)=(\log R)
\left(\sum_{d\mid m}\mu(d)\chi(\log d/\log R)\right)^2 .
\]
定义
\[
\nu(t)=\frac{\prod_{i=1}^4\Lambda_{\chi,R}(L_i(t))}
{U^4c_\chi^4 M_n}.
\]
每个真粗点上，\(\nu\) 等于
\[
v=\frac{(\log R)^4}{U^4c_\chi^4M_n}
\asymp_{k,\theta,\alpha}\frac{L^4}{U^4M_n}.
\]
最后的比较对每个固定 \(w\) 都成立，比较常数可统一选取，只需阈值 \(X_0\) 随 \(W\) 调整。

### 局部相对误差

对 \(k\)-线性式条件的任一子乘积，设有 \(s\) 个出现的母式。以 \(1,\ldots,P\) 取代表元的回绕只产生 \(O_k(1)\) 个多面体，各母式同一块的四条整数式仍共享同一个整数坐标。不同母式的齐次向量成对不平行，且为固定有界整数向量。把它们的非零二阶子式所涉素数并进 \(w\) 即可。每个块内的碰根只可能在
\[
D_n=2n(n+2)(n+4)
\]
的素因子处。将中心改记 \(m=n+2\) 时，同一表达式为 \(2m(m^2-4)\)。

若 \(\ell>w\)，单个母式的避根概率为 \(1-\nu_{\ell,n}/\ell\)。不同母式内任取各一条式的共同整除概率为 \(\ell^{-2}\)，由二阶子式可逆得到。固定条数的联合避根概率于是为
\[
(1-\nu_{\ell,n}/\ell)^s+O_k(\ell^{-2}).
\]
除以主项仍是 \(1+O_k(\ell^{-2})\) 的相对比较。低素 \(\ell\le w\) 上所有式恒为单位，归一前的局部因子精确为 \((1-1/\ell)^{-4s}\)。因此静态的全局因子是 \(U^{4s}M_n^s(1+O_k(1/w))\)。

以下验证动态 Fourier 因子与静态因子的相对误差。沿 Green–Tao 附录 D 的证明展开各个平方，写 \(E_\ell(z)\) 为实际的局部乘积，\(E'_\ell(z)\) 为其 (D.11) 竖因子。在 \(\lvert\Im z_i\rvert\ll(\log R)^{-1/2}\)、\(\Re z_i=1/\log R\) 的范围，每个非空的整除集合的局部概率至多 \(1/\ell\)。若 \(\ell>w\) 且 \(\ell\nmid D_n\)，非空非竖集合的概率至多 \(O_k(\ell^{-2})\)，因为跨母式时秩二，同母式的四个不同根时概率为零。于是 (D.10) 和 (D.12) 分别给 \(E_\ell/E'_\ell=1+O_k(\ell^{-2})\) 与 \(1+O_k(\ell^{-1})\)。

设 \(B=(\log R)^2\)。在 \(\ell\le B\) 时把实际和竖因子一同移到 \(z=0\)。每个非空项的变化至多 \(O_k(\log\ell/(\ell\sqrt{\log R}))\)。\(\ell>w\) 时两种静态因子均离零一致有界，低 \(\ell\le w\) 时实际因子精确为 1 且竖因子显式非零，所以相除后仍为相对误差。累积为
\[
O_k\!\left(\frac{1}{\sqrt{\log R}}\sum_{\ell\le B}\frac{\log\ell}{\ell}\right)
=O_k\!\left(\frac{\log\log R}{\sqrt{\log R}}\right).
\]
在 \(\ell>B\) 时，大坏素部分的绝对偏差和满足
\[
\sum_{\substack{\ell>B\\\ell\mid D_n}}\frac1\ell
\le \frac{\log |D_n|}{B\log B}=o(1),
\]
余下普通素数的 \(\ell^{-2}\) 尾也趋零。于是全 \(E/E'\) 乘积是其 \(z=0\) 值乘 \(1+o(1)\)，对 \(n\) 与短盒一致。全程对局部因子的商做相对估计，\(M_n^s\) 的增长不损失均匀性。

空间展开控制同样只需坏素高度以外的基本参数。各除数不超过 \(R\)，固定条数的 CRT 模数不超过 \(R^{O_k(1)}\)。在各回绕多面体内，逐类格点计数与体积之差相加至多 \(P^{d-1}R^{O_k(1)}\)，其中 \(d\) 为变量数。足够小的 \(\gamma\) 使其为 \(o(P^d)\)，各偏移项可为 \(O(X)\)。Mellin 截去大 \(\xi\) 的绝对误差只用每个非空项概率 \(\le1/\ell\) 与 \(\chi\) 的快降，为 \(O_{k,A}(P^d(\log R)^{-A})\)。保留区间内的误差在标准化 \(z\) 变元下可积，因为竖因子按 (D.13) 全乘后每个平方只余固定阶的 \(\xi\) 因子，乘以 \(\chi\) 的快降。这使 \(1+o(1)\) 的局部乘积近似在积分后仍给相对 \(o(1)\)。除以 \(U^{4s}M_n^s\) 后两类绝对误差也仍为 \(o(P^d)\)。

因此所有所需线性式矩为 \(1+O_k(1/w)+o(1)\)。上述推导也涵盖一个母式的平均值 \(\mathbb E\nu=1+O_k(1/w)+o(1)\)。

### 密度、计数及合并

令 \(f(t)=v1_{\mathcal G_n}(b+Wt)\) 于原盒及原行内，盒外取零。则 \(0\le f\le\nu\)。由于可行行在每盒共有 \(W\rho_n\) 条，所有可行格的 \(P\) 之和 \(\asymp X\rho_n\)。另一方面 \(\sum_{\mathrm{格}}\sum_t f(t)\gg (L^4/(U^4M_n))\,XS_4/L^4=X\rho_n\)，常数独立于 \(w\)。各格内的平均至多 2，且各 \(P\) 可比。这给固定正比例的格满足 \(\mathbb E f\ge\delta>0\)，其中 \(\delta\) 独立于 \(w\)。

先按 \(\delta,k\) 选定 \(w\) 使 \(O_k(1/w)\) 小于 CFZ 所需容差，再取足够大的 \(X\)。每个好格给 \(\gg P^2v^{-k}\) 组真点 \(k\) 项进展。退化公差至多 \(P\) 组，因 \(v\ll L^4\)，可吸收。由于全部点在长度 \(J<P/2\) 的区间，任意两连续项的普通整数差均在 \((-J,J)\) 内，代表同一个模 \(P\) 公差，因而普通整数差相同。利用反向配对取递增进展，每个最多丢一半。原整数公差为 \(W\) 乘以行内正公差，故是 \(6h\)，且 \(h\le H\)。

各格的实际位置互不重叠。好格数至少常数倍 \((X/H)W\rho_n\)，每格组数至少常数倍 \((H/W)^2(U^4M_n/L^4)^k\)。合并为
\[
\gg XH(S_4/L^4)^k\,\rho_n^{1-k}/W
\gg_{k,\theta,c,\alpha} XH(S_4/L^4)^k .
\]
最后用 \(W\) 固定且 \(\rho_n\le1\)。取好格的步骤将随 \(n\) 的整个高素因子 \(M_n\) 从归一密度中消掉。

## 不同短公差的个数

记 \(N_n(h)\) 为全物理窗内具有真粗点性质的递增 \(k\) 项进展数，公差为 \(6h\)。已证
\[
\sum_{h\le H} N_n(h)\gg XH(S_4/L^4)^k .
\]
在固定 \(h\) 的上界中，仅保留粗条件。筛变量 \(q\) 时，根集合来自
\[
r-6jh,\qquad r\in\{0,-2,n,n+2\},\quad 0\le j<k.
\]
实际整数根都不相同。同一侧差为 \(6(j-j')h\) 或再加减 2，异侧差的主部 \(n\asymp X\) 超过 \(6(k-1)H+2\)。定义
\[
F_n(h)=\prod_{\substack{0\le j<j'<k\\r,r'\in\{0,-2,n,n+2\}}}
(6(j-j')h+r'-r).
\]
它非零且 \(|F_n(h)|\le X^{O_k(1)}\)。每个 \(\ell>w>6k+8\) 至多有 \(O_k(1)\) 个 \(h\bmod\ell\) 使 \(\ell\mid F_n(h)\)，因为每个关于 \(h\) 的系数都可逆。

设 \(\nu_{\ell,n,h}\) 是全体根在 \(\mathbb F_\ell\) 中的个数。不发生跨 \(j\) 碰撞时是 \(k\nu_{\ell,n}\)。统一有
\[
\frac{1-\nu_{\ell,n,h}/\ell}{(1-\nu_{\ell,n}/\ell)^k}
\le (1+C_k/\ell^2)\bigl(1+(C_k/\ell)1_{\ell\mid F_n(h)}\bigr).
\]
用维数 \(4k\) 的普通上限筛，筛到 \(X^\xi\)，取 \(\xi>0\) 充分小于 \(\alpha\)，以便水平可取 \(X^{1/8}\)。每个模的根数至多 \((4k)^{\omega(d)}\)，CRT 区间边界和为 \(X^{1/8+o(1)}\)，可吸收在 \(X/L^{4k}\) 内。素数 \(\ell\le w\) 可省略，代价固定；\(X^\xi\) 以上的 \(D_n\) 的素因子倒数和趋零。Mertens 乘积及上式给
\[
N_n(h)\ll_k X(S_4/L^4)^k\,\Xi_n(h),
\qquad \Xi_n(h)=\prod_{\substack{\ell>w\\\ell\mid F_n(h)}}(1+C_k/\ell),
\]
其中隐常数也可依赖 \(w,\xi\)。允许 \(N_n(h)=0\)。

展开 \(\Xi_n(h)^2\) 为平方自由 \(d\mid F_n(h)\) 的正项和，系数不超过 \(C_k'{}^{\omega(d)}/d\)。每个这样的 \(d\) 排出至多 \(C_k'{}^{\omega(d)}\) 个模 \(d\) 的 \(h\) 类，因此
\[
\sum_{h\le H}\Xi_n(h)^2
\ll_k H\sum_{d\ \mathrm{squarefree}}\frac{C_k''{}^{\omega(d)}}{d^2}
   +\prod_{\ell\le X^{O_k(1)}}(1+C_k''/\ell)
\ll_{k,\theta} H.
\]
首项的积收敛，边界积为 \(L^{O_k(1)}\)。故 \(\sum_{h\le H}N_n(h)^2\ll H[X(S_4/L^4)^k]^2\)。和一阶下界合用 Cauchy–Schwarz，即得至少常数倍 \(H\) 个不同 \(h\)。

## 将公差上限降到多对数

用滑动短盒代替不交盒。取素数 \(M\asymp H/W\)，且 \(WM\le H\)，\(H=L^A\)。现让 \(R=X^\gamma\) 是长尺度的固定小幂，保证 \(R<X^\alpha\)，每次在长自变量上展开所需模数也小于 \(X^{1/2}\)。在固定可行 \(W\) 行上写 \(q=a+Wj\)，取所有可能的滑动起点 \(B\) 从 \(-M\) 到 \(\lceil 2X/W\rceil\)。定义
\[
\nu_B(t)=\nu_{\rm long}(B+[t]_M),\qquad
f_B(t)=v\,1_{[M/4,M/2]}([t]_M)\,1_{\mathcal G_n}(a+W(B+[t]_M)),
\]
其中 \([t]_M\) 为 \(0,\ldots,M-1\) 的代表元，长权 \(\nu_{\rm long}\) 沿用上文四根归一，\(v\asymp L^4/(U^4M_n)\)。滑窗保护带使每个实际点恰由 \(\asymp M\) 个起点的核心段覆盖。

### 长变量的条件平均

固定一个 CFZ 子乘积，其局部矩为 \(Z_B=\mathbb E_{\mathbf x}\prod_i \nu_B(\psi_i(\mathbf x))\)。对一阶和二阶均将 \(B\) 放在内层先平均。二阶用两份独立 \(\mathbf x\)。在不重复的代表元 \(t_1,\ldots,t_s\) 上，长变量 \(B\) 有 \(4s\) 条不相同的整除式，而包间仍有可能模大素平行碰根。物理偏移 \(W(t_i-t_j)\) 不可能等于 \(\pm2\)，异侧需要 \(n+O(1)\) 大小的偏移，现有 \(WM\le H=X^{o(1)}\)，故无实际整数重根。

每次长平均可用上文的改写 D.4。其坏素取全部非零根差乘积，绝对值为 \(X^{O_k(1)}\)。归一后，局部静态乘积以 \(1-O_k(1/w)\) 为下界，上界为
\[
(1+O_k(1/w))\prod_{i<j}\prod_{\ell>w,\ \ell\mid F_n(W(t_i-t_j))}
(1+C_k/\ell),
\]
其中此处 \(F_n(u)\) 表示固定个数的因子 \(u+r-r'\) 的乘积，\(r,r'\) 取四个根。该乘积只在 \(u\ne0\) 且没有实际整根重合的场合使用。大于 \(L\) 的素因子统一付 \(1+O_k(1/\log L)\)。小素部分用固定阶 Hölder 降为每对代表元的单独固定阶平均。

在同一 CFZ 测试的不同母式之间，或独立测试副本之间，任意两母式在 \(\mathbb F_M\) 上成对秩二。因此两代表值独立均匀。对 \(\ell>w\)，每个关于 \(t_i-t_j\) 的线性因子在模 \(\ell\) 有至多一个根。对平方自由 \(d\) 的 CRT 约束，先固定 \(t_i\)，再用 \(t_j\) 为 \(M\) 个连续整数，概率至多 \(C_k^{\omega(d)}(1/d+1/M)\)。展开小素乘积后，其通常的 \(1/d\) 主和为 \(1+O_k(1/w)\)，边界和为 \(O_k((1+\log L)^{C_k}/M)\)。为用 Hölder，可令任一对的因子在该对重复时取 1，再仅在全局无重复事件用上界。由此无重复区域的一阶、二阶主项均为 \(1+O_k(1/w)+o(1)\)。

若代表元重复，将各包按共同值分组。设 \(s\) 包有 \(u\) 个互异代表元。重数为 \(m\) 的权可写成 \((\Lambda_{\chi,R,2})^m=(\log R)^{m-1}\Lambda_{\chi,R,2m}\)。在 \(4u\) 条具有不同有理根的整除式上应用同一 D.4 长平均，给任一模式的平均上界
\[
\ll L^{4(s-u)}(1+\log L)^{C_k}.
\]
此处静态因子的坏素修正至多为后面的多重对数幂，源是坏根差非零且高度 \(X^{O_k(1)}\)。Mellin 竖因子对应固定次数 \(2m\)，仍只有固定阶的可积权。长变量的格点误差统一可取 \(o(1)\)，只需让 \(\gamma\) 对全部有限测试足够小。

### 重复模式的秩和所需短窗长度

对一个规定的重复分组，令 \(V\) 为同组内母式系数向量之差张成的子空间，\(r=\dim_{\mathbb F_M}V\)。模式的概率至多 \(M^{-r}\)。在全部变量坐标中选 \(r\) 个，使 \(V\) 到这些坐标的投影单射。于是任何一个重复组至多有一个母式在这些坐标全零，因为若有两枚，其差既在 \(V\) 内又投影为零。

CFZ Definition 2.2 的每个克隆变量 \(x_j^{(\varepsilon)}\) 只用于一个测试副本。满测试中，它对每个 \(i\ne j\) 在 \(2^{k-2}\) 个母式中出现，故最多影响 \((k-1)2^{k-2}\) 个母式。将上述 \(r\) 个坐标作并集即给
\[
s-u\le r(k-1)2^{k-2}.
\]
所以所有真正重复的模式对任一矩的总贡献为
\[
\ll_k (1+\log L)^{C_k}\sum_{r\ge1}
\left(\frac{L^{(k-1)2^k}}{M}\right)^r=o(1)
\qquad\text{当 }A>(k-1)2^k.
\]
单一等式 \(x_j^{(0)}=x_j^{(1)}\) 已在满测试中造成 \((k-1)2^{k-2}\) 枚重复，说明这个模式对上面的普适秩界能取等。[CFZ 线性式的精确系数](https://arxiv.org/pdf/1305.5440#page=4)

### 扣除坏盒并恢复物理计数

一阶、二阶合用给 \(\mathbb E_B(Z_B-1)^2=O_k(1/w)+o(1)\)。有限个 CFZ 测试一起由 Markov 控制。另对 \(G_B=\mathbb E_t\nu_B(t)\) 作同一两包计算，得 \(\mathbb E_B G_B^2\ll1\)。坏盒内的真实加权总质量因此按 Cauchy–Schwarz 为全部盒容量的 \(O_{k,\epsilon}(w^{-1/2})+o(1)\)。该控制在每个可行行一致。

把所有可行行和起点合并。滑盒核心的真实质量总计 \(\asymp v\,M|\mathcal G_n|\)，归一每盒容量 \(M\) 后除以盒数 \(\asymp X\rho_n\)，得到固定正平均，下界独立于 \(w\)。先按这一密度与 \(k\) 取 CFZ 容差 \(\epsilon\)，再取固定 \(w\) 大到坏盒损失低于上述质量的一半。每个余下的盒有 \(G_B\le1+\epsilon\)，于是正比例的全部可行盒既满足测试也有 \(\mathbb E f_B\) 固定正下界。

每个好盒给 \(\gg M^2v^{-k}\) 个实际进展。\(A>(k-1)2^k>4k\) 使 \(M^2v^{-k}\gg M\)，可去掉不超过 \(M\) 个退化公差组。核心段长度小于 \(M/2\)，可将模 \(M\) 的公差唯一还原为普通有向公差，取递增时最多丢一半。全局的每组至多被 \(M\) 个起点计到，故实际组数 \(\gg XM\rho_n v^{-k}\gg XH(S_4/L^4)^k\)，其中 \(W\) 固定。上节的公差二阶矩只须在 \(\ell\le L\) 展开，\(\ell>L\) 的余因子为 \(1+O_k(1/\log L)\)，边界和变为 \((1+\log L)^{O_k(1)}=o(H)\)。去掉 \(N_n(h)\) 小于适当常数倍 \(X(S_4/L^4)^k\) 的公差，按数目至多 \(H\) 计仍保留至少一半总组数。于是 Cauchy 给至少常数倍 \(H\) 个各自达这一阈值的公差。

此页是纸面推导。它沿用粗双陈二元下界的真实位置、异常集、有效范围和常数。推导没有给预定公差的正性。
