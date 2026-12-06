# 固定相容进程的双陈下界与异常支六式上盖

## 固定进程与异常主量

取 GT v2 的尺度 \(N\)，\(I_N=(N/2,N]\)，\(5N/4\le n\le7N/4\)，且 \(n\equiv4\pmod6\)。固定 \(M,a,b\)，令 \(n\equiv a,q\equiv b,p=n-q\equiv a-b\pmod M\)。假设 \(b,b+2,a-b,a-b+2\) 均为模 \(M\) 单位。把模数扩至 \(M_0=[6,M]\)，并加入 \(p,q\equiv5\pmod6\)。相容性保证 CRT 给定一条行。令 \(C_N(t)\) 为原文的 \(\Lambda(t)\Lambda_2(t+2)\)，其中伴随保留原文规定的固定正幂粗度。令 \(L=\log N\)，\(Y(n)=|I_N\cap(n-I_N)|\asymp N\)。定义
\[
\mathfrak S_M(n)=\frac1{M_0}\prod_{\ell\mid M_0}(1-1/\ell)^{-4}
\prod_{\ell\nmid M_0}(1-\nu_4(\ell;n)/\ell)(1-1/\ell)^{-4},
\quad \nu_4(\ell;n)=\#\{0,-2,n,n+2\}\pmod \ell .
\]
它与原四式奇异积 \(\mathfrak S(n)\) 之比在 \(M\) 固定时上下有界，且下界至少 \(6/M_0\)。物理交窗最短为 \(N/4+O(1)\)。

对每个尺度，只需 GT Definition 2.4 的有限份固定伴随。先换 \(p\) 时把模 \(M_0\) 掩码乘到 \(q\) 的实际权上。再换 \(q\) 时把掩码乘到 \(p\) 的非负模型上。对选定的目标行，两掩码逐点相同。两次所换函数维持 Lemmas 8.3–8.4 原样；各份伴随经 \(\ll\delta_1^{-8}\) 的固定倍数归一后满足 \(|g(t)|\le\Omega(t)\Omega(t+2)\)。例外并为 \(O_M(N^{1-\delta_M})\)。在异常弱支，先换左弱权，支付 \(O(\kappa\epsilon\delta_1^{-8}N\mathfrak S(n))\)，再换右强权时左模型已提出 \(\kappa\)，第二个误差也保留 \(\kappa\)。这里 \(\kappa=(1-\beta)L\)，\(\epsilon=e^{-c\delta_1^{-1/2}}\)。两档固定参数取足够小以支付 \(\mathfrak S_M/\mathfrak S\) 的固定损失。[原文定义 2.4](https://arxiv.org/html/2508.16400v2#S2.SS4) · [原文第 8 节](https://arxiv.org/html/2508.16400v2#S8)

异常支令 \(r\) 为本原实特征 \(\chi\) 的导子，\(r\le N^{2\delta_1^5}\)。冻结模 \(Q=[M_0,r]\)。允许的模 \(Q\) 类须处在指定行，且四式都是模 \(r\) 的单位。每个冻结类的粗模型量相同。可直接对该类内的变元套维数四筛基本引理，筛素为 \(\ell<P_1=N^{\delta_1^4}\)、\(\ell\nmid Q\)，级 \(N^{\delta_1^3}\)。逐模端点误差 \(O(4^{\omega(d)})\)，全部冻结类加上四份模型正规化后的误差 \(\ll_M rN^{\delta_1^3}L^7\)。在筛素上独立按四根密度计算，\(\ell\mid Q\) 则已由允许类冻结。删 \(\ell\ge P_1\) 的奇异积尾只产生 \(O(\log N/P_1)\) 相对误差。因 \(\rho_4(\ell)\le4<\ell\) 对 \(\ell>3\)，筛维上界独立于 \(n,Q\)。用相同计算也可从原 Proposition 6.5 的端点项直接得到此结论。强支及弱支的总模型分别为 \(Y(n)\mathfrak S_M(n)\) 乘相应符号的条件比例，基本引理给 \(1+O(e^{-c/\delta_1})\) 的相对精度。无异常支取 \(r=1\)。[原文 §§6.2、7.1](https://arxiv.org/html/2508.16400v2#S6.SS2)

在冻结后允许的类上取均匀分布，令 \(A=\chi(p)\)、\(B=\chi(p+2)\)、\(C=\chi(n-p)\)。当 \(\ell>7\)、\(\ell\mid r\)、\(\ell\nmid M_0\) 时，局部最多删四个根。\(A,B,C,AB,ABC\) 的局部平均都是 \(O(\ell^{-1/2})\)。其中 \(AB\) 有两个不同根，\(ABC\) 为奇次，重根也不能使其成为平方多项式。奇导子部分平方自由，二进部分至多为 8，故五个全局平均均为 \(O_M(r^{-1/2+o(1)})\)。GT (7.3) 保证此项一致趋零。允许 \(\sigma_1=\mathbf E AC\)、\(\sigma_2=\mathbf E BC\) 取任意 \([-1,1]\) 值。于是
\[
\Pr(A=C=-1)=\frac{1+\sigma_1}{4}+o_M(1),\qquad
\Pr(A=B=1,C=-1)=\frac{1-\sigma_1-\sigma_2}{8}+o_M(1).
\]
若 \(\sigma_1\ge-1/2\) 用第一支，否则第二支的条件比例至少 \(1/16-o_M(1)\)。弱支选 \(p\) 为双正特征端，\(q\) 为负特征端。\(1-p^{\beta-1}\asymp\min(\kappa,1)\)，且 \(\kappa\ll\delta_1^{-1}\)，故弱支可下界为 \(\gg_{M,\delta_1}\kappa N\mathfrak S_M(n)\)。稀少的素数幂仅花 \(N^{1/2+o(1)}\)，由 (7.2) 的 \(\kappa\gg N^{-\delta_1^5+o(1)}\) 支付。解掉 \(C_N\) 的权得到至少 \(\gg_{M,\delta_1} c_nN\mathfrak S_M(n)/L^4\) 个双真陈见证，强支和无异常支 \(c_n=1\)，弱支 \(c_n=\kappa\)。[原文 Proposition 6.5 与 Lemma 8.4](https://arxiv.org/html/2508.16400v2#S8.SS2)

## 逐间距异常上盖

取 \(6\mid h\)，\(6\le h\le N/10\)，固定 \(n,h\)。以 \(v=p\) 为变量，五个伴随式为
\[
 L_1(v)=v+2,\quad L_2(v)=n-v,\quad L_3(v)=n-v+2,\quad
 L_4(v)=n-v+h,\quad L_5(v)=n-v+h+2 .
\]
六式包括 \(L_0(v)=v\)，在 \(I_N\) 中均为正且为 \(\asymp N\)。它们的整数根互异。定义 \(S_6^*(n,h)=\prod_{\ell>6}(1-\nu_6(\ell)/\ell)(1-1/\ell)^{-6}\)，\(\nu_6\) 是六根在模 \(\ell\) 上的并集大小。所有小素数局部条件仍用于原见证，分析上盖时可忽略 \(\ell\le6\)。

令 \(R_0=N^{\delta_1^3},P_0=N^{\delta_1},P_1=N^{\delta_1^4},D_1=N^{\delta_1^3/100}\) 为原参数。取 \(\delta_1\) 固定且小到 \(D_1>P_1^{500}\)。记 \(C(P)=\prod_{\ell<P}(1-1/\ell)^{-1}\) 及 \(\bar\Omega=\Omega/C(P_1)\)。对于有 \(p\) 为素数、\(\chi(p)=1\) 且其余五式均为 \(P_1\)-粗数的任意见证集合 \(R_{n,h}\)，有
\[
 |R_{n,h}|\ll L^{-1}\sum_{v\in I_N}\Lambda(v)\mathbf1_{\chi(v)=1}\prod_{i=1}^5\bar\Omega(L_i(v)). \tag{1}
\]
分支原有的真实陈条件、固定行及物理窗可以在这个非负上盖中去掉。Definition 2.2 的每个 \(\bar\Omega(L_i(v))\) 展开后是至多 \(D_1\) 项各绝对系数不超过 1 的周期函数。每项为若干模 6 行乘一条模 \(d\) 的余类，Fourier 绝对系数和 \(O(1)\)。加入特征指标后，整个乘子的 Fourier 绝对系数和至多 \(O(r^2D_1^5)\)。GT Theorem 7.9 取 \(\Lambda^*=\Lambda\)，在 (7.23) 只换 \(\Lambda(v)\)。乘子成本后余项为
\[
 \ll N r^2 D_1^5(R_0^{-1/3}r^{1/2}+R_0^{-1+o(1)}r^{3/2})
 \ll N^{1-\delta_1^3/4}=o(\kappa N/L^5).
\]
最后一式用 \(r\le N^{2\delta_1^5}\) 与 (7.2)。这个估计对每对 \(n,h\) 逐点，且不新取例外集。原模型在 \(\chi(v)=1\) 有 \(1-v^{\beta-1}\le\kappa\)，(7.24) 的绝对余项有 \(\ll_{\delta_1}\kappa H_{R_0}(v)\)。剩下只需两个无特征上界
\[
 \sum_{v\in I_N}G(v)\prod_{i=1}^5\bar\Omega(L_i(v))\ll_{\delta_1} NS_6^*(n,h)/L^5,
 \qquad G=r_{P_0},\ H_{R_0}.\tag{2}
\]
[GT Definition 2.2](https://arxiv.org/html/2508.16400v2#S2.SS3) · [GT Theorem 7.9](https://arxiv.org/html/2508.16400v2#S7.SS4)

**五层相关的证明。** 设 \(a(j)=(199/201)^j\)，\(P'(j)=\max\{2,P_1^{a(j)}\}\)，\(\mathcal P(z)=\prod_{5\le\ell<z}\ell\)。GT Lemma 6.2 给出
\[
 \bar\Omega(t)\ll \tau(t)^2\sum_{j\ge0}4^{-j}\mathbf1_{(t,\mathcal P(P'(j)))=1} .
\]
取五个层 \(j_i\)，令 \(D\) 为六线式乘积的判别式。\(1\le |D|\ll N^{30}\)，首系数为 \(\pm1\)。原多项式范数 \(O(N^6)\)，因此 Henriot Corollary 1 的 \(x\ge C_0\|Q\|^\delta\) 可用任一固定 \(\delta<1/6\) 满足，此处 \(x=y=N/2\)。使用 2014 勘误的记号，精确整除密度仍可由每个线式的单位斜率上界。所用乘性函数均为固定次数的 \(\tau\) 幂乘素因子支持掩码，具有一致的幂界及 \(n^{o(1)}\) 界。对中心函数 \(g_0(v)=\tau(v)h_\xi(v)\) 或 \(g_0(v)=\mathbf1_{(v,\prod_{\ell<P_0}\ell)=1}\)，Corollary 1 的长度及六式局部乘积给 \(NS_6^*/L^6\)。五个 Euler 和各自至多 \(\ll (L/\log P'(j_i))^4\)。坏素 \(\ell\mid D\) 的单独局部因子在其余五层都禁掉 \(\ell\) 时至多 \(1+g_0(\ell)/\ell\)，可并入主轴 Euler 积。其余有限素 \(2,3\) 的常数可吸收，额外坏素代价至多
\[
 \prod_{\substack{\ell\mid D\\\ell\ge\min_i P'(j_i)}}(1+C/\ell).
\]
每个素的额外因子可分给任意一个已开启的层，整个乘积可用五个逐层乘积的乘积上盖。若 \(P'(j)>L\)，其逐层积为 \(O(1)\)，由 \(\log |D|\ll L\)；总是 \(O((\log L)^C)\)，由将素数在 \(L\) 处分开并用 Mertens。又 \((L/\log P'(j))^4\le\delta_1^{-16}a(j)^{-4}\)，而 \(4^{-1}a(1)^{-4}<1/3\)。在 \(P'(j)\le L\) 时 \(j\gg\log L\)，所以这一尾用几何衰减支付 \((\log L)^C\)。于是五层和一致有界，允许常数依赖 \(\delta_1\)。[Henriot Corollary 1](https://arxiv.org/pdf/1102.1643#page=7) · [2014 勘误](https://doi.org/10.1017/S0305004114000280) · [GT Lemma 6.2、Proposition 6.8](https://arxiv.org/html/2508.16400v2#S6)

主轴 Euler 积为 \(\prod_{\ell\le N}(1+g_0(\ell)/\ell)\)。对 \(r_{P_0}\) 取值型 \(g_0\)，此积 \(\ll L/\log P_0\)。恢复 \(C(P_0)\) 恰花 \(\asymp\log P_0\)，总因子 \(O(L)\)。对 \(H_{R_0}\)，Euler 积 \(\ll (L/\log R_0)^2(1+|\xi|)^2\)，正如 GT (6.15) 后的计算。积分权 \((1+|\xi|)^{-10}\) 可积，再乘 \(\log R_0\) 也只花 \(O_{\delta_1}(L)\)。这就证明 (2)，从 (1) 得到所需弱支上界
\[
 |R_{n,h}|\ll_{\delta_1}\kappa NS_6^*(n,h)/L^6.\tag{3}
\]
在强支和无异常情形中，普通六维上筛给同式去掉 \(\kappa\) 的版本。

## 跨余类间距的提取

若还要 \(q+h\equiv b+6\pmod M\)，先要求 \(b+6,b+8\) 均为模 \(M\) 的单位。取一个事先选定的物理半径 \(C_M N^{.95650}\le H\le N/10\)。用 Wu 短窗陈筛结合短窗平均分布的调整版，在对应的邻居行取得 \(\gg_M H/L^2\) 枚右邻居，邻居伴随亦具有固定正幂粗度并使阈值至少 \(P_1\)。对应的失败右端集合 \(\mathcal B\) 依赖尺度、固定行和半径，独立于 \(n\)，且任意固定 \(A\) 有 \(|\mathcal B|\ll_{A,M}N/L^A\)。取窗口右移量在 \([H/8,H/2]\) 内，并在物理边缘允许向右延伸，(3) 的所有式仍为 \(\asymp N\)。[调整后的本地推导](Chen39FixedRightWuRetuningAudit.md#在展开前截短第二块双标记) · [Wu 定理 5](https://www.impan.pl/shop/en/publication/transaction/download/product/82961#page=5) · [Koukoulopoulos 平均定理](https://arxiv.org/pdf/1405.6592#page=3)

强支直接用 \(L^4|\mathcal B|\) 扣坏见证。弱支以 \(\mathbf1_{\mathcal B}(q)C_N(q)\) 乘固定行和强特征掩码为 Proposition 7.11 的预置伴随。左边 \(\Lambda_2(p+2)\ll_{\delta_1}\Omega(p+2)\)，用 Proposition 7.11 换 \(\Lambda(p)\)，再用 Corollary 6.4 把 \(\Omega(p+2)\) 换为 \(r_{P_1}(p+2)\)。这一替换先提出 \(\kappa\)，用 \(r_{P_0}(p)\ll_{\delta_1}\Omega(p)\) 和 \(0\le\Omega-r_{P_1}\le\Omega-\omega\) 支付。所得坏模型至多 \(O_{\delta_1}(\kappa L^4|\mathcal B|)\)，替换分别只产生一次固定伴随的幂次例外集。

记剩下的带间距实际见证数为 \(R_h(n)\)。其总和 \(\sum_{h\le CH}R_h(n)\gg_M c_n NH\mathfrak S_M(n)/L^6\)。固定 \(n\) 后令
\[
 G_n(h)=h(h-2)(h+2)(n+h)(n+h+2)(n+h+4).
\]
若 \(\ell\nmid G_n(h)\)，两枚新增根与旧根及彼此均不同，六式奇异积和四式奇异积之比的该局部为 \(1+O(1/\ell^2)\)。其余局部贡献至多 \(1+C/\ell\)。于是 \(S_6^*(n,h)\ll_M\mathfrak S_M(n)\prod_{\ell\mid G_n(h)}(1+C/\ell)\)。后一乘积的任一固定次矩在 \(6\le h\le H\) 的均值都是 \(O(1)\)，一致于 \(n\)。用 Hölder 分离六个线性因子，各因子把平方自由标签展开，用倍数个数 \(O(H/d+1)\)，相应余项为 \(O(L^{O(1)})=o(H)\)。所以 (3) 给 \(\sum_h R_h(n)^2\ll_M H(c_n N\mathfrak S_M(n)/L^6)^2\)。Cauchy–Schwarz 从总和中提取 \(\gg_M H\) 个 \(h\equiv6\pmod M\)，各自有 \(\gg_M c_n N\mathfrak S_M(n)/L^6\) 组真实见证。特征弱支的正比例间距计数没有额外的 \(\kappa\) 比例损失。若希望同时覆盖所有合格半径，将依赖 \(H\) 的坏右集换成 \(O(L)\) 个二倍半径的并，在提取时对给定 \(H\) 使用同阶二倍长度。用较大的固定 \(A\) 支付此并，仍只需要一次弱支坏库替换。

若 \(5\mid M\)，六个单位条件强制 \(b\equiv1\pmod5\)，再由左端两个条件得到 \(n\bmod5\in\{0,2,3\}\)。困难行 \(n\equiv16\pmod{1050}\) 的跨模五见证必含一条带因子 5 的真伴随，本节六个单位的量词不及该行。原题单个预定 \(h=6\) 亦仍开放。

## 真右库上的负特征筛模

这一节核对另一条只取异常负特征左中心的方法。设 \(\chi\) 是本原实特征，\(r\) 为奇部平方自由且二部至多为 8 的导子。任取区间 \(I\subseteq I_N\)、进程 \(v\equiv c\pmod m\) 和实频率 \(\alpha\)。令 \(v=c+mk\)，再分 \(k\bmod8\)，因此可以吸收 \(\chi\) 的二进部分。取 \(g=(m,r_{\rm odd})\)。若 \((c,g)>1\)，特征逐点为零。其余情形，\(g\) 上每个角色固定，余下导子 \(R=r_{\rm odd}/g\) 上的因子等于一个原始二次角色的平移乘固定相位，因为自由索引的系数是 \(8m\) 且与 \(R\) 互素。有限 Fourier 展开的每个系数模至多 \(R^{-1/2}\)（\(R=1\) 同样成立）。在间距 \(1/R\) 的频率网格上对任意 \(\alpha\) 完成，至多两个最近项各花索引长度，其他项的几何和总计 \(O(R\log(2R))\)。由此
\[
\left|\sum_{v\in I,\ v\equiv c(m)}\chi(v)e(\alpha v)\right|
\ll \frac{N}{m}\sqrt{\frac{(m,r)}{r}}+\sqrt r\log(2r).
\tag{4}
\]
这里索引长度的 \(O(1)\) 端点可并入第二项，区间起点可任取。[原始角色的有限 Fourier 展开](https://dlmf.nist.gov/27.10)

对 \(\Omega(v)\Omega(v+2)\chi(v)\) 展开 \(d\mid v,e\mid v+2\)。标签只含 \(\ell\ge5\)，相容时 \((d,e)=1\)，故进程模是 \(6de\)。叠加固定余类模 \(M\) 时用 \([6,M,de]\)，(4) 只多固定常数。第一误差权的和由
\[
\sum_{d,e}\frac{\sqrt{(de,r)}}{de}
\le\prod_{5\le\ell\le D_1}\left(1+\frac{2\sqrt{(\ell,r)}}\ell\right)
\ll L^2r^{o(1)}
\]
控制。特征素的额外因子使用 \(\sum_{\ell\mid r}\ell^{-1/2}\ll\sqrt{\log(2r)}\)。第二误差有 \(O(D_1^2)\) 项。恢复两份筛的正规化后得到一致 Fourier 界
\[
\sup_\alpha\left|\sum_{v\in I}\chi(v)\Omega(v)\Omega(v+2)e(\alpha v)\right|
\ll N L^{O(1)}r^{-1/2+o(1)}+D_1^2\sqrt r L^{O(1)}.
\tag{5}
\]
Siegel 无效下界和 \((1-\beta)L\ll_{\delta_1}1\) 蕴含 \(r\gg_{A,\delta_1}L^A\) 对每个固定 \(A\) 都成立，所以 (5) 可给任意对数省。对任一预置有界实际右集合 \(F\)，Parseval 及 Chebyshev 得到任意 \(B,E>0\) 的结论，除 \(O_{B,E}(N/L^E)\) 个目标外，扭卷积绝对值至多 \(N/L^B\)。有固定多对数上界的权也可用，只需增大 (5) 的对数节省。若另有 \(r\ge N^\varepsilon\)，则 (5) 直接给固定幂例外。

左边切换为准确 \(r_{P_1}(v)r_{P_1}(v+2)\) 后，\(r<P_1\) 且粗中心一定为模 \(r\) 的单位，故负特征指标可写为 \((1-\chi(v))/2\)。在 \(\Omega\Omega^+\) 模型内要先支付非单位项，或者先支付更一般的绝对差
\[
 |\Omega\Omega^+-r_{P_1}r_{P_1}^+|
 \le(\Omega-\omega)\Omega^++\Omega(\Omega-\omega)^+.
\]
若 \(0\le F\le1\) 且其四个右端式都过 \(P_1\) 粗筛，乘上四个 \(\bar\Omega\) 主盖即可。六式的 Henriot 推导如前，只是六层都用 \(\tau^2\) 且至少一层从 \(j>(\log D_1/\log P_1-201)/2\) 开始。五层几何和照旧，第六层严格多省 \(e^{-c/\delta_1}\)。乘回左侧两枚 \(C(P_1)\) 后，同权差的逐目标上界为
\[
 O\bigl(\delta_1^{-C} e^{-c/\delta_1} N S_6^*(n,h)/L^4\bigr).
\]
若有一枚指定因子 5，固定合法的模 5 行后对相应商施上盖。将自由变量改为该行的商变量，各线式首系数为 \(\pm1,\pm5\)。在单位相容的子行，需筛的各整数线式均为本原，判别式的坏素补上 5 即可使用同一个 Henriot 上界。要求粗的是实际商，不能要求已强制含 5 的原伴随过 \(P_1\) 粗筛。

在全任意 \(F\) 的量词下，对数例外的强行提升有一个确切模型障碍。给定 \(n_0\)，取 \(F(q)=\mathbf1_{I_N}(q)\mathbf1_{\chi(n_0-q)=+1}\)，则对每个 \(n\equiv n_0\pmod r\) 都没有左负特征见证。可把同一掩码乘在任意预置的右集合上，仍有恒零结论，但该真右子集的质量需要另证。若 \(r=N^{o(1)}\)，一条模 \(r\) 目标行含有 \(N^{1-o(1)}\) 个目标。要在这类导子上得幂次例外，需要实际右库的特征信息，或另一条带弱特征的实际左下界。
