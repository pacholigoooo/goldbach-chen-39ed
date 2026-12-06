# 固定差六的公开输入与分支加权必要条件

## 公开源码与原论文

末次提交列表中较 `abee5ff2` 新的一条是 `db90ddcd`，标题对应奇完全数的红方平方超额。本轮下面的源码固定在各自所引的提交。[末次检索的新提交](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/db90ddcd9259be3721c7d56116041e54773f5755)

本轮核对的官仓头为 `abee5ff2914c222308cc1b5fcc46696a5ec8f3eb`。近期三条最接近的已合并结论仍沿同一反射方向。平方层控制对偶数 \(N\) 的素数前缀，在小奇数 \(d\) 上求 \(d^2\mid N-p\) 的 \(\mu((N-p)/d^2)\) 有号和之绝对值。阻尼前缀控制 \(\sum_{p\le u,\ p\text{ 素}}\mu(N-p)t^{\omega(N-p)}\) 在 \(u\le N,\ 1/2\le t\le1\) 的范围。另一条前缀允许小模的素数同余项。三份实现均经 `tight_half_plane_of_pinned_GRH` 调用 `New.zeros_on_line New.grh`。其中 `New.grh` 是迁移导入包中有证明体的定理，声明的是狄利克雷 \(L\) 函数右半平面非消失。本轮只读核对了源码，未重跑该头的传递公理审计。三个声明都保留单枚真素 \(p\) 与同一反射坐标 \(N-p\)，没有原题的同向两素正项及独立伴随。新切题 `Task601166c75b136066768c6290` 的变动是若干小奇模的解析与有限证书。[平方层](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/007da9a1865efb904b817b5f0834b4f03aa20015/lean/Conjectures/Goldbach/BlueMoebiusSquareLayerSum.lean#L14) · [阻尼前缀](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/540fe9e663498a3af748c2f31658e5d741e7c02c/lean/Conjectures/Goldbach/BlueReflectedDampedMoebiusPrefixes.lean#L195) · [带进程的反射前缀](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/eb511f0fb08cf7fa94cbb4716fbb654aa4a4dd9b/lean/Conjectures/Goldbach/BlueMoebiusReflectedPrefixes.lean#L13) · [半平面调用](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/007da9a1865efb904b817b5f0834b4f03aa20015/lean/Conjectures/Goldbach/LiouvilleReflectedMoments.lean#L25561) · [GRH 定理体](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/007da9a1865efb904b817b5f0834b4f03aa20015/lean/Migrated/lsernau/grh-lean/grh_show_term/src/New/Reduction/OneSidedBound.lean#L239) · [新切题源码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/abee5ff2914c222308cc1b5fcc46696a5ec8f3eb/lean/Conjectures/Cuts/Task601166c75b136066768c6290.lean#L1)

开放 PR #7270 用另一共享平移窗命题作输入，推出普通差六素对至少有 \(\log X/[4(\log4+1)]\) 个。其窗口假设本身含有两个精确差六的真中心。PR #6953 是另一短目标陈窗的阶段性模块，说明中明确还有两处频区待闭合。[#7270](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7270) · [#6953](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6953)

- Zheng 的定理 1.3 无条件给无穷多个陈素数 \(q\) 满足 \(P^+(q+6)>q^{0.217}\)。Li Zhu 的定理 1.1 无条件给数量 \(\gg X/(\log X)^3\) 的 \((1,2,11)\) 三元组，对应 \(q,q+2,q+6\) 的因子数门槛。两条都允许中心 \(q+6\) 合数。[Zheng 定理 1.3](https://arxiv.org/html/2512.22798v1#S1.SS2) · [Li Zhu 定理 1.1](https://doi.org/10.1142/S1793042125500071)
- Matomäki–Merikoski 推论 1.1 可取 \(h=6\)，给两枚 von Mangoldt 的同向相关。其输入为本原二次特征模 \(Q\) 上的实零 \(1-1/(\eta\log Q)\)，第一段是 \(Q^{10}\le X\le Q^{10\log\eta}\)，第二段取 \(X=Q^V\)、\(10\log\eta\le V\le\eta^{1-\varepsilon}\)；在误差小于主项处，去掉 \(O(X^{1/2}\log^3X)\) 的真素数幂成本可得到无其他掩码的真差六正项。[推论 1.1](https://arxiv.org/pdf/2112.11412#page=2)
- Tao–Teräväinen 定理 1.6 允许固定相异平移及任意固定数量的 Liouville 因子，但 von Mangoldt 因子数 \(k\le2\)，且尺度须在 \(Q^{10k+1/2+\varepsilon_0}\le X\le Q^{\sqrt\eta}\) 内。同一伴随的奇偶符号无法区分 \(\Omega=2\) 与 \(4,6,\ldots\)，或 \(\Omega=1\) 与 \(3,5,\ldots\)。下节困难行还要求整除 5 后的第三枚指定真素。两篇异常零相关均没有覆盖冻结窗的所有充分大尺度。[Tao–Teräväinen 定理 1.6](https://arxiv.org/html/2109.06291#S1.SS1)

## 固定困难行的分支加权必要条件

固定 \(30\mid D\) 和 \(a\equiv16\pmod{30}\)。在 \(n\equiv a\pmod D\) 的原窗真见证中，令 \(\mathcal A,\mathcal B\) 分别是至少见证一次且 \(p,q>5\) 的右端 \(q\)，按 \(q\equiv17,23\pmod{30}\) 分支。见证可从任意整数尺度的原窗取得，一个右端在本集合内只计一次。记 \(A(Y),B(Y)\) 为集合截至 \(Y\) 的计数，\(L=\log Y, J=1+\log\log Y\)。如果 39ed 冻结命题成立，则对所有充分大 \(Y\)，

\[
  J A(Y)+B(Y)\gg_{D,a} L^2 . \tag{1}
\]

取 \(X=\lfloor Y/2\rfloor\)。该固定进程在冻结窗有 \(\asymp_D Y\) 个目标，去掉 \(O(X^{1-\delta})\) 个异常目标及小端点后还余 \(\gg_D Y\) 个。两个端点均大于 5 时，\(p,q\equiv5\pmod6\)。由 \(n\equiv16\pmod{30}\)，可首先排掉 \(q\equiv5,11,29\pmod{30}\)，对应 \(q,p,q+6\) 之一是大于 5 的 5 的倍数。余下两支分别给下列同点条件：

| 支 | 右端真素三元组 | 自由右伴随 | 左端 |
| --- | --- | --- | --- |
| \(\mathcal A\) | \(u,5u-8,5u-2\) | \(5u-6\in P_2\) | \(p\equiv29\pmod{30}\)，真陈 |
| \(\mathcal B\) | \(u,5u-2,5u+4\) | \(5u+6\in P_2\) | \(p\equiv23\pmod{30}\)，且 \(p+2=5v\) 中 \(v\) 真素 |

\(u\equiv5\pmod6\) 且各支内 \(q\mapsto u\) 注入。这里 \(P_2\) 按重数允许一枚或两枚素因子，故整除 5 的伴随除以 5 后必为素数，包括商等于 5 的代数情形。

一般陈左端的容量为 \(O(YJ/L^2)\)，而 B 支左端可按两条真素线性式 \(v,5v-2\) 上筛，为 \(O(Y/L^2)\)。前者的简证是取 \(z=Y^{1/20}\) 并先支付 \(p\le z^2\)。如果 \(p+2\) 无素因子 \(\le z\)，对 \(p,p+2\) 作二根上筛。如果有素因子 \(s\le z\)，则 \(p+2=sv\) 且 \(v\) 真素，\(p,v>z\)。固定 \(s\)，对 \(v,sv-2\) 作二根上筛，跳过 2 和 \(s\)，二根主系数因跳过这一枚奇素只变有界倍数。形如 \(O(Y/(sL^2)+z^{4+o(1)})\) 的粗余项足够，因 Selberg 平方的两个除数各至多 \(z\)，各模的 CRT 根数与截断筛系数为 \(z^{o(1)}\)，随后对所有 \(s\le z\) 累加也仅为 \(z^{5+o(1)}\)。质数倒数和给 \(O(J)\)。固定小 \(p\) 或小 \(q\) 涉及的另一端点是陈素，同一上界可吸收这些目标。对每个真右端应用相应左容量即得 (1)。[原来按进程的容量与核心去重](fast-sol/Chen39SharedCoreNecessity.md)

现在以 \(t\ge t_0>e^e\) 作分部求和。函数 \(w_A(t)=1/(\log t)^2\) 的负导数为 \(2/(t(\log t)^3)\)；\(w_B(t)=w_A(t)/(1+\log\log t)\) 的负导数至少为 \(2/(t(\log t)^3(1+\log\log t))\)。两个边界主项均非负，用 (1) 进入积分得到

\[
\sum_{\substack{q\in\mathcal A\\q\le Y}}\frac1{(\log q)^2}
\;+
\sum_{\substack{q\in\mathcal B\\q\le Y}}
   \frac1{(\log q)^2(1+\log\log q)}
\gg_{D,a}\log\log\log Y. \tag{2}
\]

因此每条固定困难进程上，至少有一条指定仿射真素三元组支，在保留自由右伴随 \(P_2\) 和真实见证的条件下，对应的加权级数发散。允许固定分支随所选进程而异。此必要条件来自冻结命题对所有充分大尺度的覆盖；仅有无穷多普通差六素对不足以给 (1) 或 (2)。

## 单一正权上的二点边际和 Gauss 二次型

在任一预先选择的兼容行，把同一确定的正权归一成概率。考虑 Bernoulli 指标 \(x,y,z,w\)，其中 \(x,y\) 是共享的两个真素条件，\(z,w\) 是可选分支。设要求给出的边际为 \(m_i\) 和 \(m_{ij}\)，并满足

\[
 m_{ij}\ge0,\qquad m_i\ge\sum_{j\ne i}m_{ij},\qquad
 1-\sum_i m_i+\sum_{i<j}m_{ij}\ge0.
\]

赋概率 \(m_{ij}\) 给恰含 \(i,j\) 的原子，赋 \(m_i-\sum_{j\ne i}m_{ij}\) 给单点，赋 \(1-\sum_i m_i+\sum_{i<j}m_{ij}\) 给空集。所得分布精确保留全部一、二阶矩，因而也保留任意复系数线性组合的 Gauss 二次型 \(\mathbb E|c_0+\sum_i c_i X_i|^2\)。但 \(\mathbb E[xy(z\lor w)]=0\)。当相容的一点强度为 \(\asymp L^{-1}\)、两点强度为 \(O(L^{-2})\) 时，任意固定的局部正常数都允许该构造。结构零如 \(m_{zw}=0\) 同样保留。

如果 \(xy,xz,yz\) 三个二点质量各为 \(\gg L^{-2}\)，取 \(t=cL^{-3}\)，向原子 \(\{x,y,z\}\) 和这三个单点各加 \(t\)，从它们的三个二点原子和空原子各减 \(t\)。总量、一点及二点矩不变，目标联合质量成为 \(t\)。所以同样的精确边际可兼容零主项与符合三素自然尺度的正主项。若把 \(xy\) 本身写入新的非负母权，求该母权下的 \(z,w\) 一点边际就会直接包括原本缺的三次信息。这一概率构造专门审查同权二次推理；固定差六的全局加权素数支撑另有独立构造。[有限互斥分支证书](fast-sol/Chen39HardUnion.md#L74) · [真素支撑上的加权影子](Chen39GapSixShadow.md)

### 真素数支撑上的两倍上盖

令 \(a_0(m)\) 是大于 5 的素性指标。对预先规定的至多 \(X^C\) 个一次、二次仿射测试，原素权的两倍上盖已经足够构造没有任何差六对的影子。具体而言，有一份全局 \(b\in\{0,2\}\)、\(0\le b\le2a_0\)，使每个充分大整数尺度上，测试差至多 \(O(\sqrt X+X/L^3)\)。每个仿射式的斜率为非零整数，取值在 \([1,C_0X]\) 内，测试携带任意预先给定的 \(|f(x)|\le1\)。二次测试两式之差不得恒为 \(0,6,-6\)。若两式之差也不恒为 \(\pm12,\pm18\)，则费用仅为 \(O(\sqrt X)\)。这里用未乘 \(\log p\) 的素指标。

在大于 5 的素数上用差六连边。每个分量都是至多四点的路径，因为步长 6 的五个相邻整数必命中一个 5 的倍数。每个分量独立选择一个交替色班，该班上的素数置权 2。一次边际精确保留期望，分处不同分量的二次边际也如此。同一分量造成的偏差只发生在两式之差属于 \(\{0,\pm6,\pm12,\pm18\}\) 时。差不恒定时只涉及至多七个参数。差恒为 \(\pm12,\pm18\) 时，同一分量迫使首端开启一个步长 6 的连续真素三元组。二根以上的通常 Selberg 上筛在互异三根 \(m,m+6,m+12\) 上给 \(O(X/L^3)\) 个首端，固定素因子 2、3 只改常数。仿射式是注入的，故带确定掩码的均值亏项同样为 \(O(X/L^3)\)。

重采一个分量至多改动八个参数的项，每项的改变量有统一常数界。有关分量至多 \(O(X/L)\)。对复测试的实虚部分别用有界差分不等式，\(K\sqrt X\) 阈值的失败概率至多 \(4\exp(-cK^2 L)\)。取固定充分大的 \(K\)，对测试族与尺度应用 Borel–Cantelli。于是常见的反射和不同斜率二点测试可同时保留到平方根，而影子里的精确差六关联恒为零。即使两个差六条件外的掩码都是实际陈伴随，仍只是固定测试权。该构造允许振幅加倍，结论约束依赖这些测试的证明步骤。[较宽上盖下的全阶精确均值构造](Chen39GapSixShadow.md)
## 同一个真左偏移底数的逐目标误收界

写 \(L=\log X\)，取 \(L^2\le T\le X\) 和 \(r=\lceil\sqrt{\log T}\rceil\)。固定原目标 \(n\)，对每个候选 \(q\) 写 \(p=n-q\)。对坐标 \(y=q+h\)，\(h\in\{0,2,6,8\}\)，定义待测因子 \(m\mid y,\ m\ge2\) 通过，当 \(m\le T\) 时要求真素性。当 \(m>T\) 时要求 \(m\) 没有不超过 \(T\) 的素因子，并且
\[
 (p+i)^m\equiv p+i\bmod m\qquad(1\le i\le r).
\]
检测 \(q,q+6\) 本身，两条伴随各检测自身，或检测一对乘积等于它的通过因子，允许两因子相同。所有原真右端都通过，包括因子与底数有共同素因子的点。对所有但 \(X^{o(1)}\) 个 \(n\)，通过的假右点满足
\[
       \ll \frac{X}{T}\exp\!\big(O(\sqrt{\log T}+\log L)\big).                 \tag{8}
\]
可同时逐实际点保留任意真陈左端、有限轮、右伴随掩码和 \([0,1]\) 权。

因为 \(m\mid q+h\)，底数在模 \(m\) 上正好是 \(a_i=n+h+i\)，对每个 \(n,h\) 固定。若某个 \(a_i\) 的全部素因子至多 \(r\)，把 \(n\) 列入例外。对每个 \(h,i\) 由素因子指数向量计数至多 \((CL)^{\pi(r)}\) 个，故例外总数 \(X^{o(1)}\)。其他 \(n\) 的每个 \(a_i\) 至少有一枚 \(>r\) 的素因子，它不能再整除同一 \(h\) 的其他底数，因为两底数之差的绝对值小于 \(r\)。所以该 \(r\) 枚底数乘法独立。

每个假通过对应一枚合数 \(m\mid q+h\) 通过，且 \(m>T\)。若其某个真素因子 \(P\) 整除某 \(a_i\)，只按 \(P\mid q+h\) 计费。四个坐标的合计为 \(O(XrL/(T\log T))\)。余下情形任取 \(P\mid m\)，令 \(g_P\) 为全部 \(a_i\) 在 \(\mathbb F_P^\times\) 中生成的子群阶。于是 \(g_P\mid P-1\) 和 \(g_P\mid m-1\)，故 \(m/P=1+jg_P\)，\(j\ge1\)。

对 \(Y<P\le2Y\)、\(g_P\le U\)，取 \(\lceil U^{1/r}\rceil\) 边长的整数指数盒。盒内两个不同幂积必重合。它们的非零差向量至多有 \(5^rU\) 种，每个对应非零整数差的绝对值对数至多 \(C rL U^{1/r}\)。从而这批模素数的个数至多 \(C5^r rL U^{1+1/r}/\log Y\)。记 \(C_0=C5^r rL\)。与 \(O(Y/\log Y)\) 的素数上界在 \(U=(Y/C_0)^{r/(r+1)}\) 平衡，分部求和给
\[
 \sum_{Y<P\le2Y}\frac1{g_P}
 \ll \frac{(r+1)C_0^{r/(r+1)}Y^{1/(r+1)}}{\log Y}.
\]
对本范围的 \(T\)，充分大时 \(T>C_0\)。对 \(m=P(1+jg_P)\le2X+8\) 的倒数先合计 \(j\)，给 \(O(L/(Pg_P))\)。再对 \(P>T\) 作二倍区间和，最后乘 \(O(X)\) 支付真实坐标中含该因子的倍数。误收因此至多 \(X T^{-r/(r+1)}\exp(O(r+\log L))\)，即 (8)。固定 \(r\) 时保留较精确的 \(\log T\) 因子也可得 \(O_r(XL^{1+r/(r+1)}/(T^{r/(r+1)}\log T))\)。

对于 \(D=c\sqrt{L\log L}\)，可取 \(\log T=D+C_1\sqrt D\)，其中 \(C_1\) 是足够大的固定常数。式 (8) 即为 \(o(Xe^{-D})\)。右候选依赖目标，但删去假右点后得到的下界适用于同一预置原真右库，故使用真左转移时应先扣误收。另一条可验证的现成界是 Li–Pomerance 定理 1。对任意 \(x\) 充分大和 \(2\le a\le x\)，满足 \(a^m\equiv a\bmod m\) 的合数 \(m\le x\) 至多 \(x\exp(-\tfrac12\log x\log_3x/\log_2x)\)，允许 \((m,a)>1\)。它直接适用于固定 \(n\) 的任一完整中心，式 (8) 则同时支付两伴随内的假因子及倍数。两者仍需同一目标上检验通过的正量。[Li–Pomerance 定理 1](https://math.dartmouth.edu/~carlp/evenpspsfinal.pdf#page=2) · [已有固定底数界](Chen39SubexponentialTrueLeft.md#右端可只用一个底数和同一预筛)

## 固定差六的近期公开端点

官仓抽查补到 6ad06656270dc2c9752ade9dfa3a2c980b6ab15c。新增 BlueLinnikShortLargeValueEnergy 的 Lean 陈述有显式 Dirichlet GRH 前提。输出是单素指数和在指定二幂大值小弧子集的 \(o(N)\) 平方积分。公开 PR #8016 登记三条有限和及权的等价或反例，文本把所需的 Lambda 分布与 Möbius 扭转估计列作未决。两处没有同向差六的两条右伴随下界。[Lean 陈述](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/6ad06656270dc2c9752ade9dfa3a2c980b6ab15c/lean/Conjectures/Goldbach/BlueLinnikShortLargeValueEnergy.lean#L6247) · [PR #8016](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/8016)

Yu 的近稿在 Dirichlet GRH 下给同一小比例窗的一素一 \(P_2\) 下界，可取 \(h=6\)。其第二中心允许合数，且结论没有同步 \(q+2,q+8\) 的实际条件。Pouly 的 §1 结果在发散调和质量的窗及固定进程控制无权四阶 Liouville 矩，适用四等距式及指定的另一个仿射构型。Aquila 的反射定理 A 另有零点及预印本前提，输出是 \(\sum_{p<N}\tau_k(N-p)\) 的渐近。它们都没有给实际右库上的联合带符号下界。[Yu 原稿记录](https://zenodo.org/records/24658304) · [Pouly 定理 1.1](https://hexagonmath.org/pdf/2611.00891v1#page=3) · [Aquila 定理 A](https://hexagonmath.org/pdf/2611.00959v1#page=13)
## 固定幂粗库的单底起点平均

只保留 \(p+1\) 一个实际底数，按相同规则检验四个坐标。令 \(B_n\) 为本轮全部假通过数，则
\[
 \sum_{n\text{ 在原目标窗}} B_n\ll X^2L^2/T.                              \tag{9}
\]
对坐标 \(h\) 和真素因子 \(P>T\)，通过的合因子 \(m\) 满足 \(m/P=1+jg\)，其中 \(g=\operatorname{ord}_{P}(n+h+1)\)，除非 \(P\mid n+h+1\)。每个 \(m\) 对该坐标可贡献的 \(q\) 数至多 \(O(X/m)\)。对每个 \(n\) 先用 \(\sum_{j\ge1,\ P(1+jg)\le2X+8}(1+jg)^{-1}\ll L/g\)。每个目标余类的重数为 \(O(X/P)\)，因为 \(P\le2X+8\)。全部非零余类的 \(\sum 1/g\) 恰为 \(\sum_{d\mid P-1}\varphi(d)/d\le\tau(P-1)\)。唯一的零余类按 \(P\mid q+h\) 付 \(O(X^2/P^2)\)。最后把素数和上盖为整数和，由 \(\sum_{j\le Y}\tau(j)\ll Y\log(2Y)\) 得 (9)。

当 \(T=X^\xi\)，任取固定 \(0<\epsilon<\xi\)，除 \(O(X^{1-\epsilon}L^2)\) 个目标，假通过至多 \(X^{1-\xi+\epsilon}\)。若两伴随已是真 \(P_2\)，且两个中心都只允许至多 \(k\) 个素因子，则只测两个中心并选假中心的最大因子，阈值可用 \(T\asymp X^{1/k}\)。在素或半素中心支撑上，可把典型单底误收降至 \(X^{1/2+\epsilon}\)。计数仍保留所有实际左端条件。

## 多对数实际样本

现有两真右伴随 .172 结论在任何固定可行行都有至多 \(O(X^{1-\rho})\) 个坏目标。预置实际右库的总量至多 \(C X/L^4\)。在同一固定轮上对四个不同根 \(0,-2,-6,-8\) 作小固定幂上筛即可，伴随中的已知因子 \(5\) 在轮内预先处理。好目标真左邻居数至少 \(cX/L^6\)，所以在该实际右库均匀不放回抽取 \(C' L^3\) 个右点时，各好目标的选入邻居均值至少 \(c' L\)。超几何下尾与全体目标并界给一份确定样本，使每个原好目标都保留 \(\gg L\) 个不同的真左见证。若保留原真粗陈左条件，固定 \(q\) 最多命中 \(O(X/L^2)\) 个目标，由两根上筛可得，因此覆盖正比例至少要 \(\gg L^2\) 个右点。此应用保留两条真伴随，样本中的中心仍可合成。[现有两真伴随供给](Chen39SwitchedCompanionCut.md) · [短右窗的 Fourier 缩样](Chen39ShortRightFourierCriterion.md)
