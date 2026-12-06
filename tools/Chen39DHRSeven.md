# 39ed 原窗的二维 DHR 七因子计数

## 可迁移的真实计数

设 \(u\in I_X=(\lfloor X/6\rfloor,\lfloor7X/40\rfloor]\)，\(q=5u-8\)，\(v=q+2=5u-6\)，\(t=q+6=5u-2\)，\(p=T-q\)。固定足够小的 \(\kappa>0\)，令 \(y=\lfloor X^\kappa\rfloor\)，\(a=49/800\)，\(z=\lfloor X^a\rfloor+1\)。下文给出对每个充分大的 \(X\) 及每个 \(T\in\mathtt{hardTargets}(X)\) 一致的
\[
 \#\{q \text{ 满足下列条件}\}\gg_\kappa X V_6(T,y).
\]
题中右半窗 \(X+\lfloor X/2\rfloor<T\le2X\)，\(T\equiv4\bmod6\) 且 \(T\bmod5\in\{1,4\}\)。所计同一个 \(q\) 具有以下性质。

- \(p,q\) 都在 \((\lfloor3X/5\rfloor,2\lfloor3X/5\rfloor]\)，\(u\equiv11\bmod30\) 是真素数并且 \(q+8=5u\)。
- \(q,p,p+2\) 都无不超过 \(y\) 的素因子。\(v,t\) 都无小于 \(z\) 的素因子。
- 右四式 \(q,v,t,q+8\) 的乘积平方自由。 \(\Omega(v)+\Omega(t)\le7\)，且 \(\max(\Omega(v),\Omega(t))\le5\)。

右集合及其筛截止独立于 \(T\)。\(p,p+2\) 的低粗糙条件是这个集合与左边的交。Lean 模块的 `SevenSupply κ` 正是此处的相对下界。`squarefree_seven_transfer` 由这一输入和已验的单侧陈素数转移，给出至多 \(X^{1-\rho}\) 个例外目标之外，每个目标至少 \(c_1 X/\log^6X\) 个同一 \(q\)。每个 \(q\) 的左端 \(p\) 为真陈素数，六式全积平方自由，右述全部预算保持。Lean 4.36 已编译此转移及整数性质，所依赖的公理仅 `propext`、`Classical.choice`、`Quot.sound`。解析端的 `SevenSupply κ` 在下文调用经典 DHR 和 BV 证明。 [Lean 转移](Chen39DHRSevenTransfer.lean)

本文用 DHR 上下筛作为经典解析定理，以有理区间积分核其明确正余量。Franze–Kao 的表 2 已记载未加本题低根和左端条件的经典 \(g=2,k=1\) 七因子上限。这里实算原窗、斜率 5、左右六根相对密度与幂次例外转移，不以原表的无穷个点代替这些量词。Li–Liu 的 \((P_3,P_6)\) 指定哪一项为 \(P_3\)，本定理的总数及双侧上限不固定哪个平移至多三个因子。[Franze–Kao，表 2](https://arxiv.org/pdf/1812.11280#page=2) · [Li–Liu 原文](https://files.sciengine.com/pdfs/1674-7283/03A30B8ADFEE4523AEABAB417865EBA1.pdf)

## 精确局部量与误差

沿用固定轮 \(210\) 和一条合规约化类 \(a_T\)。令 \(W=210\)，\(u\equiv a_T\bmod W\)，它固定 \(u\equiv11\bmod30\)，使 \(q,v,t,p,p+2,u\) 都与小质数 \(2,3,5,7\) 互素。实际 \(q+8=5u\) 的固定因子 5 由轮内显式剥离。正的线性式 \(v,t\) 均小于 \(X\)，且 \(q\mapsto u\) 单射。原 \(\mathtt{cofactor\_physical}\) 给物理窗，轮类 \(\mathtt{companion\_crt\_class}\) 可逐目标选择。[现有物理窗](../goldbach-chen-39ed/fast-sol/Chen39CofactorPrimeSieve.lean#L17) · [固定轮](../goldbach-chen-39ed/fast-sol/Chen39CofactorP3Witness.lean#L27)

用真素权 \(\log u\)，计数的首模质量 \(H=|I_X|/\varphi(210)\)。对 \(7<\ell\le y\) 在 \(5u\bmod\ell\) 的非零类排除 \(q,v,t,p,p+2\) 的五个候选根 \(8,6,2,T+8,T+10\)。若碰撞、或某根本身为零，只在非零类中按真实并集大小计数。设原六根模型的坏类数为 \(\nu_\ell(T)\)，含 \(u\equiv0\) 的一根，非零坏根数为 \(\nu_\ell(T)-1\)。所以低层准确质量
\[
 V_0(T,y)=\prod_{7<\ell\le y}\left(1-\frac{\nu_\ell(T)-1}{\ell-1}\right)
 =V_6(T,y)\prod_{7<\ell\le y}(1-1/\ell)^{-1}.
\]
旧轮已使两乘积在 \(\ell\le7\) 的因子取 1。由根数 \(\le6\) 和 \(1-5/(\ell-1)=(1-1/\ell)^5(1+O(\ell^{-2}))\)，低层五维筛条件一致于 \(T\)。先选足够小的 \(\kappa\) 后，可在模数 \(X^{1/1000}\) 内用基本引理得到上下除数权 \(A^-\le\mathbf1_A\le A^+\)，模型 \(M^\pm\) 满足 \(M^+\ge V_0\)，\(0\le M^+-M^-\le 2\epsilon V_0\) 和 \(M^+\le(1+\epsilon)V_0\)，取固定 \(\epsilon=10^{-4}\)。模型不等式也可对独立坏根事件取期望证明。用均为非负的 \(A^+\) 和 \(A^+-A^-\) 分别上、下支付真实低筛。 [筛基本引理，Koukoulopoulos 第 19.1 定理](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf#page=206) · [同一低筛的现有有限形式](../goldbach-chen-39ed/fast-sol/Chen39CofactorBrunGap.lean)

在 \(y<\ell<z\) 同时筛 \(v,t\)，禁根是 \(6,2\)，在非零类中不同。中层准确密度 \(g_2(\ell)=2/(\ell-1)\)，令 \(V_2=\prod_{y<\ell<z}(1-2/(\ell-1))\)。高层之外密度置零。因为 \((1-2/(\ell-1))/(1-1/\ell)^2=1+O(\ell^{-2})\)，删去低层只改善区间乘积上界，DHR 的二维局部条件有一致常数，并且 \(V_2\to(\kappa/a)^2>0\)。用 Mertens 同时有 \(HV_0V_2\gg_\kappa X V_6(T,y)\log X\)，而 \(V_6(T,y)\gg_\kappa\log^{-6}X\)。 [DHR 的区间局部条件](https://www.degruyterbrill.com/de/document/doi/10.1515/forum-2025-0172/html#sec2.3)

取中层分布 \(D=X^{49/100}\)，标记上沿 \(X^b\)，\(b=41/100\)。基项总模数 \(Wd_0e\)，标记 \(r\mid vt\) 的项总模数 \(Wd_0er\)，其中 \(d_0\le X^{1/1000}\)，\(e\) 为中层平方自由模数，基项 \(e<D\)，标记项 \(e<D/r\)。两类总模数都小于 \(X^{0.495}\)（大尺度），且 \(r\ge z\) 时不重复出现在 \(e\) 里。 \(r< X^b\) 保证 \(D/r > z\) 并留固定指数裕量，因为 \(0.49-0.41=0.08>0.06125\)。各素数块互斥，总模数唯一决定 \(d_0,e,r\) 的分块。各低素数提供至多五个约化类，中层、标记各提供两个。DHR 的 \(4^{\omega(e)}\) 系数使总权至多 \(8^{\omega(d_0er)}\)，因此无需逐标记乘一次 BV 预算。 [DHR 余项形式，Franze–Kao 式 (19)–(20)](https://arxiv.org/pdf/1812.11280#page=5)

具体地，以 \(E(m)\) 表示 \(I_X\) 两端的真素对数最大约化类误差。普通 BV 在两个端点分别取差，因端点都与 \(X\) 同阶，\(m\le X^{0.495}\) 留够裕量。\(\psi-\theta\) 的素数幂误差逐模 \(O(\sqrt X\log^2X)\)，加 \(8^{\omega(d)}\) 后仍为 \(X^{0.995}\log^{O(1)}X\)。对 \(8^{\omega(d)}E(Wd)\) 用 Cauchy–Schwarz，平凡逐模界 \(E(Wd)\ll X\log X\,2^{\omega(d)}/d\) 给 \(\sum64^{\omega(d)}E(Wd)\ll X\log^{O(1)}X\)，再让 BV 的对数阶足够大。于是所需总绝对余项为任意对数幂节省，均 \(o(HV_0V_2)\)，一致于 \(T\)。主项和误差确实针对真素数 \(u\)；正的上、下权结论在线性化时可以使用非负有限权，直接乘上点态筛权并相加即可。 [原项目的亚半次 BV](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/RoughFifthMass.lean#L43576)

## 真实七因子余量

写 \(C=8e^{2\gamma_{\rm Euler}}\)、\(\lambda=8-2/b\)。对同一 \(u\)，以
\[
  \lambda-\sum_{\substack{z\le r<X^b\\r\mid vt}}\left(1-\frac{\log r}{b\log X}\right)
\]
给已经过低、中两层筛的点加权。令 \(I=\int_a^b (1-x/b) F_2((0.49-x)/a)\,dx/x\)。DHR 的正基项系数 \(f_2(8)\)。低筛差损失以 \(2\epsilon F_2(8)\) 支付。负标记项系数 \((1+\epsilon)2I\)，因每个标记仍是两个约化坏根，素数倒数换成 \(dx/x\)，\(\sum(1/(r-1)-1/r)=o(1)\)。端点整数误差不改变固定参数极限。DHR 趋零项对标记一致，因为 \(D/r\ge X^{0.08}\)，并且固定指数区间的素数倒数和 \(O(1)\)。

有理固定点积分证书以 \(\alpha_2\in[5.357,5.358]\)、\(\beta_2\in[4.266,4.267]\) 为输入，得到
\[
 f_2(8)/C \ge 0.03927434031912,\qquad I/C\le0.05702879826184,
 \qquad (\lambda f_2(8)-2I)/C>0.00855.
\]
证书取 \(H_\sigma(s)=C\sigma_2(s)/s^2\)，在 \(s\le2\) 等于 1。对 \(2\le s\le5.358\)，其导数为 \(-2(s-2)^2H_\sigma(s-2)/s^3\)，核递增、\(H_\sigma\) 递减。以每个网格段的端点界得到严格上下积分。之后用 \(s^2F_2/C\)、\(s^2 f_2/C\) 各自的非负延迟积分递归，分别从 \(\alpha_2,\beta_2\) 的上、下端估计。最后用 \(s=8-x/a\) 后单调因子的端点乘积给 \(I\) 上界。所有内部舍入为有理数固定点向外舍入。由于 \(F_2(8)/C\le F_2(1)/C=1\)，选定的低筛 \(\epsilon=10^{-4}\) 共只损失 \(<0.001\) 的归一量。进一步吸收一致的 \(o(1)\) 仍为严格正。 [延迟函数定义](https://arxiv.org/pdf/1511.00601#page=5) · [Booker–Browning 区间常数](https://arxiv.org/src/1511.00601v2/anc/dhr.html) · [有理积分证书](Chen39DHRSevenCertificate.py)

右 \(q,v,t\) 的大平方污染至多 \(O(X/y+\sqrt X)\)，因为三次 affine 映射均单射，并且无 \(\le y\) 的素因子。\(u\) 真素且 \(u\equiv11\bmod30\) 保证 \(5u\) 自身平方自由。右四式的两两差只含素因子 2、3，固定轮已经排除它们，故逐式平方自由可推出右全积平方自由。权在每个点至多 \(\lambda\)，所以平方尾只用 \(\lambda\log X\) 乘其点数，即为 \(o(HV_0V_2)\)。

在剩下的平方自由 \(vt\) 上，若 \(\Omega(v)+\Omega(t)\ge8\)，把所有素因子的 \(1-\log r/(b\log X)\) 相加，再丢掉超截止产生的非正项，标记之和至少为 \(8-2/b=\lambda\)，因为 \(vt<X^2\)。故这样的真实点权不正。若单独 \(\Omega(v)\ge6\)，仅 \(v\) 的标记已至少 \(6-1/b\ge\lambda\)（\(b\le1/2\)），同理 \(\Omega(t)\ge6\) 也不正。于是严格正质量落在总因子数 \(\le7\)、每边 \(\le5\) 的同一族。单个真素对数权 \(\le\log X\)，除以它得到 \(\gg XV_6(T,y)\) 的实点数量。这保证 \((P_2,P_5)\) 或 \((P_3,P_4)\)，允许两种方向交换。原冻结题的同点真素性要求仍需另外证明。

## 同一对称权达不到六因子

只针对上述一种权形与普通二维 DHR 级别。设任意分布指数 \(\tau\le1/2\)、初筛指数 \(a>0\)、权截点 \(b>a\)、且每个标记仍能在 \(D/r\ge z\) 用同一维 DHR 上筛。令 \(s=\tau/a>\beta_2,\ m=b/a\in(1,s-1]\)。所需正余量的阈值是
\[
 N=\frac{2s}{\tau m}-1+\frac{2}{f_2(s)}\int_1^m (1-x/m)F_2(s-x)\frac{dx}{x}.
\]
令 \(\tau=1/2\) 只会降低此阈值。\(s\in[\beta_2,12]\) 用步长 \(1/50\) 的整个可行区域和有理下矩形。积分随 \(s\) 减、随 \(m\) 增，\(f_2(s)\) 随 \(s\) 增。故每格以 \(s\) 上端、\(m\) 下端给积分下界，以 \(s\) 上端给分母上界，以 \(s\) 下端、\(m\) 上端给首项下界。脚本给全域最低下界 \(>6.5098\)。当 \(s\ge12\)，只用 \(F_2\ge1,f_2\le1\)，并把 \(b\) 放宽到 \(1/2\)，得到 \(N\ge1+2\log s+2/s>6\)；最后一个比较由证书中的 \(\log 12>49/20\) 验证。因此这个具体权和上筛费用无法给总因子数 \(\le6\)。这个结论没有包含切换权、非对称筛条件或更强分布级。[有理全域扫描](Chen39DHRSevenCertificate.py)
