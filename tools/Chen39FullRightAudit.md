# 39ed 全端点的共同左端及高分母误差

## 全部左端的精确交集

令 \(A(x)\) 表示 \(x\) 为真陈素数，因子列表计重。对任意 \(n\) 定义
\[
 U_n=\{0\le p\le n:A(p),A(n-p)\},\qquad
 V_n=\{0\le p\le n:A(p),A(n+6-p)\}.
\]
冻结命题的真实表示数为 \(R(n)=|U_n\cap V_n|\)。它也是 \(A*C_6\) 在 \(n\) 上的普通线性卷积，其中 \(C_6(q)=A(q)A(q+6)\)，和式只跑 \(p+q=n\)。该式允许所有右端，不使用固定物理窗、指定轮、或平方自由条件。若从原来的第二个完整边际 \(U_{n+6}\) 计算，需先去掉 \(p>n\) 的边界。对 \(n\ge4,\ n\equiv4\bmod6\)，只有 \(p=n+1,n+3\) 两点可能被去掉。其 \(n+6-p\) 分别为 \(5,3\)。若 \(n+6-p=2\)，则 \(p=n+4>2\) 为偶数，不能为素数。[同左交集及两点边界的 Lean 定理](Chen39FullSharedLeft.lean)

平方自由收紧会实质改变这个集合。例如 \(n=226\) 的唯一真实右端是 \(q=47\)，同一 \(p=179\) 为真陈，且 \(q+2=7^2\)。因此无法从有平方自由附加条件的计数倒推逐目标精确等价。删最大平方因子的一侧上界即使为 \(o(X)\)，仍须核对小素平方是否被原轮故意保留。

真右端必有 \(q\ge5\)。在 \(n\equiv4\pmod6\) 下，\(q\equiv1\pmod6\) 只能配 \(p=3\)。令 \(r=(q+2)/3\)，原两个右陈条件迫使 \(r,r+2,3r-2,3r+4\) 都是真素。四线性式在每个素模 \(\ell\ge5\) 上有四个不同禁根。二、三处仅有有限局部修正。取四根 Brun 上筛给这个特例 \(O(X/\log^4X)\) 个目标。此量不能在没有额外输入时当作幂次节省。[四根区间上筛](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L32403)

## 模数交集的精确对角与收费

记 \(R_d(n)=\#\{(p,p')\in U_n\times V_n:p\equiv p'\pmod d\}\)。对所有 \(D\)，有
\[
 \sum_{d\le D}\Lambda(d)R_d(n)
 \le \psi(D)R(n)+\sum_{\substack{(p,p')\in U_n\times V_n\\p\ne p'}}\log|p-p'|
 \le \psi(D)R(n)+(|U_n||V_n|-R(n))\log n.
\]
第一处在 \(D\ge n\) 时取等。对真对角所有 \(d\) 均命中。对非对角已命中的全部除数权恰为 \(\log|p-p'|\)。等差集合的有限交错求和、权和、零表示的充分门槛均已写成 Lean。[模对角的精确公式与充分条件](Chen39FullSharedLeft.lean)

若独立边际的模型给 \(R_d(n)\) 约 \(|U_n||V_n|/d\)，其 \(\Lambda\) 聚合只在 \(D=X^\theta\) 上给 \(\theta |U_n||V_n|\log X\) 级。仅以全差长支付的非对角上界仍有 \(|U_n||V_n|\log X\) 级。当 \(\theta<1\) 时没有剩余可付款给真对角。逐目标直接将 \(|U_n||V_n|\) 展开同样有此问题。若以常用密度 \(|U_n|,|V_n|\asymp X/\log^4X\) 估规模，独立边际乘积约 \(X^2/\log^8X\)，预期真对角约 \(X/\log^6X\)，要相减需相对精度约 \(\log^2X/X\)。这一比较只是量纲，实际相关不能由单边际误差相减取得。

## 完整右支持的高分母估计

在 \(0\le q\le2X\) 上取实际 \(B(q)=C_6(q)\)，\(M=|\operatorname{supp}B|\)，\(L=1+\log X\)。平方自由条件只施于左除数权 \(w_d\) 的模数 \(d\)，并要求 \(|w_d|\le1\)。以左根 \(R_k=\{u\bmod k:k\mid u(u+2)\}\) 作 Farey 展开。处理目标 \(n\) 时必须只留下 \(B_n(q)=B(q)1_{q\le n}\)。固定输入的模同余展式在 \(q>n\) 仍有项，那些项不等于以自然数差定义的真实卷积。

对一个固定输入 \(B\)，令 \(\mathscr T\) 为分母 \(k>Y\) 的算子。固定 \(k\) 的系数为 \(A_k\widehat R_k(a/k)\)，其中 \(A_k\) 与分子 \(a\) 无关，\(|A_k|\le H_D^2/k\)，且非零 \(A_k\) 只可能在平方自由 \(k\)。在完整 \(a\bmod k\) 上的精确正交把右能量化成
\[
 k\sum_{q,q'} B(q)\overline{B(q')}\,
 N_k(q,q'),\qquad
 N_k(q,q')=\#\{u,v\in R_k:q+u\equiv q'+v\pmod k\}.
\]
为上界，先把本原分子扩大到完整网格，随后可取真实右权绝对值。给定 \(u\)，对应 \(v\) 至多一个，因此 \(N_k\le|R_k|\)。记 \(\Delta=q-q'\)。即使在非平方自由的 \(\mathbb Z/k\mathbb Z\)，两根也给出 \(k\mid\Delta(\Delta+2)(\Delta-2)\)。事实上 \(d=v-u\) 满足
\[
 d(d+2)(d-2)=(v-2-3u)v(v+2)+(3v-u+2)u(u+2)=0 .
\]
因此，\(\Delta=0,\pm2\) 三项取全部分母，每项交叉质量由 Cauchy–Schwarz 至多付一份 \(\|B\|_2^2\)。这些分母的总权至多 \(\sum_{k\le D}\tau(k)/k\le H_D^2\)。其余每个实际差 \(\Delta\) 只付
\[
 \sum_{\substack{k>Y\\k\mid |\Delta(\Delta+2)(\Delta-2)|}}\frac{\tau(k)}k
 \le \frac{\tau(|\Delta(\Delta+2)(\Delta-2)|)^2}{Y}
 \ll_\varepsilon X^\varepsilon/Y .
\]
目标侧用一次大筛即可。这里右侧没有使用大筛最大分母界，也不需要真右等差分布。[根碰差与完整格正交](Chen39FareyRootPairs.lean) · [实际除数价格](Chen39FareyAliasBound.lean)

行依赖的精确前缀只再付 \((1+\lceil\log_2(2X+1)\rceil)^2\)。可在固定的真右支持上先投影，故 \(\|B\|_1^2\le M\|B\|_2^2\) 给出真正统一的算子界。二分归纳时每行分别走它的活动子区间，另有至多一个完整左区间。后者直接支付一次算子范数，归纳费用在范数层线性增加。[二分截断的通用有限证明](Chen39PrefixEnergy.lean) · [真实整数差上的未删右式](Chen39FullRightTail.lean)

若 \(D^2\le X\)、取相对真库存阈值 \(H=aM/L^k\)，\(a>0\) 固定，则超阈目标数
\[
 \ll_{\varepsilon,a} X L^{2k+9}\left(\frac1M+\frac{X^\varepsilon}{Y}\right).
\]
因此任何真实 \(M\gg X^\gamma\) 和任何 \(Y\gg X^\theta\)，\(\gamma,\theta>0\)，都足以支付高频误差，取 \(\varepsilon<\theta/2\) 后有明确正幂节省。这没有证明真正差六库存的多项式下界。低分母的主项还须对 \(B_n\) 的真实行给出与同一 \(M\) 归一的正下界。现有实核形式逐目标只需控制 \(H_D^4\sum_{h\le Y}|A_h(n)-\mathrm{model}_n(h)|\)，其中 \(A_h(n)=\#\{q\le n:C_6(q),\ h\mid(n-q)(n-q+2)\}\)。[低分母的真实前缀恒等式与误差界](Chen39FullRightLowRows.lean)使用普通二根下筛时，该主项先供应粗左端；将它变成真陈左端需要已核对的左陈转移或另一个直接支配真陈的左权。旧的同一 dyadic 块传递不能把任意 \(p,q\) 自动纳入。直接要求一个仅依赖除数标签的真正左下权也有明确限制。若 \(1\le D\le X^\delta\)，固定 \(\delta<1/5\)，取真素 \(s\asymp X^{\delta+\eta}>D\)，再在 \(r\in(X/s,2X/s]\) 的真素母列上对 \(rs+2\) 做一根下筛。取小 \(\eta>0\) 保证可筛级指数略低于 \((1-\delta-\eta)/2\) 且严格大于 \(2\delta\)，故下筛正。得到 \(p=rs\le2X\) 为合数，同时 \(p,p+2\) 都是 \(D\)-粗。该点强制 \(w_1\le0\)，所以真正左下权不能在这整个粗层取正。纸面调用单素 BV 与标准正线性下筛，点态推论已形式化。[线性筛与素数级数误差](https://arxiv.org/pdf/1504.00533) · [粗合数限制常数项](Chen39FullRightLowRows.lean)[全右高频的本地 Lean 接口](Chen39FullRightAlias.lean)

未投影的线性卷积则自然没有 \(q>n\) 的项，因为左输入在负整数上零延拓。给左、右分别长度 \(P,Q\)，模 \(P+Q\) 有限网格已经足以精确 Parseval，因物理 \(p+q<P+Q\) 没有回绕。若有左误差 \(u\) 在该网格的上确界 \(O(X^{1-\kappa})\)，普通 Parseval 给 \(\|u*B\|_2^2\ll X^{2-2\kappa}M\)。以同一相对阈值计，例外数为 \(O(X^{2-2\kappa}L^{2k}/M)\)。亦可把左端分成有限 dyadic 块，先得各块 \(\ell^2\) 范数，再取三角不等式，几何和把同一总尺度送回。此处允许全 \(q\)，但右 \(B\) 必须在 \(n\) 之前固定，且左模型的正下界仍须另证。[完全线性且两端长度独立的 Parseval](Chen39FullLinearConv.lean#L70) · [原左块的已知 Fourier 输入](../goldbach-chen-39ed/ChenZeroTransfer.lean#L147)

## 全频普通边际仍可能丢掉固定差六

已有的无相邻模型可加强到真正的全频功率精度。令独立 \(\xi_j\) 以概率 \([4(1+\log(j+2))^2]^{-1}\) 取 1，设 \(a_j=\xi_j(1-\xi_{j+1})\)，\(\mu_j=E a_j\)。取整数集 \(6j+5\) 上的 \(a_j=1\)。相邻 \(a_j,a_{j+1}\) 从不同为 1，故差六对为空。对每个固定频率，奇、偶指标内各自独立，Hoeffding 分别控制实部和虚部。在 \(N^{-3}\) 网格取并，再用指数和的 \(O(N^2)\) 导数统一到连续频率。取足够大常数后失败概率对 \(N\) 可和，所以一个固定样本对所有充分大的 \(N\) 均有
\[
 \sup_\alpha\left|\sum_{0\le j\le N}(a_j-\mu_j)e(j\alpha)\right|
 =O(\sqrt{N\log N}).
\]
用有限特征展开进程指标，任意模数和余类的**绝对**误差同阶。模数至 \(N^{1/2-\eta}\) 时，各类的期望约 \(N/(4d\log^2N)\)，其相对误差趋零。

对普通二元目标，\(G(k)=\sum_{j=0}^k a_j a_{k-j}\) 的期望只在 \(|2j-k|\le1\) 时修正独立乘积，每个变量 \(\xi_i\) 变化最多影响四个求和项。有限有界差分不等式给均匀 \(G(k)=\sum_j\mu_j\mu_{k-j}+O(\sqrt{k\log k})\)，几乎处处对所有充分大 \(k\) 成立。主项 \(\sim k/(16\log^4k)\)。故 \(n\) 与 \(n+6\) 的真实模型边际同时有正下界，同左交集仍为空。也可修改有限个成员以植入任意已知有限差六对，这只改变 \(O(1)\) 的 Fourier 与二元计数误差。有限真右端随后只能覆盖 \(O(X/\log^2X)\) 个目标。该模型说明独立二元主项和所有频率边际均不能代替固定差六的同点乘积。[之前的同余与变差反例](../goldbach-chen-39ed/normal-sol/Chen39ShiftSlices.md) · [McDiarmid 的原始有界差分论述](https://www.cambridge.org/core/books/abs/surveys-in-combinatorics-1989/on-the-method-of-bounded-differences/AABA597B562BDA7D89C6077E302694FB)

近年的有界间距近孪生素结果也没有给本处固定差供应。Bin Chen 的定理允许相邻所选端点的距离变化，并给伴随远大于 2 的因子数界。[Small gaps between almost-twin primes](https://arxiv.org/abs/2402.00748)
