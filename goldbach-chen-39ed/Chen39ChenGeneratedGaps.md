# 每个好目标上由另一枚真陈素数给出的间距

记 \(E_n=\{q:q,n-q\text{ 均为真陈并通过原四根固定幂粗筛}\}\)，只取已有物理块中的点。写 \(d_n=\mathcal S_4(n)/(\log X)^4\)。原双陈输入在冻结窗中除 \(O(X^{.9999})\) 个 \(n\) 外给 \(|E_n|\gg Xd_n\)。下述逐目标结论沿用该项目输入，具体涉及的 Dirichlet 零点语义见原审查。[四根库存与物理范围](Chen39SameTargetNarrowChains.md) · [零点前提](Chen39DirichletLMeaningAudit.md)

固定 \(0<\eta<1\)。同一批好目标的**每一个** \(n\)，对所有 \(X^\eta\le H\le X/100\)，至少有 \(c_\eta H/(\log H)^2\) 种不同的间距 \(c_\eta H\le h\le H\)。每个这样的 \(h\) 满足下列两项。

- \(h-1\) 为真陈素数，\(h+1\) 是素数或两素因子之积，各素因子大于 \(H^{.099}\)。且 \(6\mid h\)。
- 至少有 \(c_\eta Xd_n^2\) 个不同的 \(q\) 使 \(q,q+h\in E_n\)。于是 \(p=n-q,\ q,\ q+h,\ p-h,\ h-1\) 同时为真陈。特别地，\(n=p+q\) 和 \(n+h=p+(q+h)\) 共用同一个真陈 \(p\)，而 \((p-h)+(q+h)=n\) 是原目标上的另一组真双陈表示。

间距 \(6\) 对应该形式的 \(h-1=5\)。本证明选得的间距处在随 \(X\) 增长的区间内。它还保留了 \(h-1\) 本人的陈伴随。文献的移位陈素数交差定理针对素数的正相对密度子集；这里 \(E_n\) 的密度以真实四根为单位。因此以下直接在 \(E_n\) 上证明。[Bienvenu–Griesmer–Le–Lê，命题 2.1–2.3](https://arxiv.org/pdf/2401.07758#page=9)

## 四根库存的有限循环群限制界

先取小的固定 \(\gamma<\min(.01,\xi_0/2)\)，其中 \(X^{\xi_0}\) 是原四式的粗筛截止。令 \(W=\prod_{\ell\le w}\ell\)，\(w\) 是充分大的常数，下面在全部容差确定后选。置 \(V=\prod_{\ell\le w}(1-\nu_\ell(n)/\ell)\)，\(WV\) 是保留所有四根的相容轮类数。取 \(M=\lfloor H/W\rfloor,\ R=\lfloor M^\gamma\rfloor\)。在每个相容轮类中，将整数坐标切成长度 \(\lfloor M/8\rfloor\) 的不交段，并把每段坐标平移到 \(\mathbb Z/M\mathbb Z\) 的 \([M/4,M/2]\) 内。只保留可能遇到原物理库存的段。每段上设
\[
       f(x)=a_n\,{\bf1}_{E_n}(q),\qquad
       a_n=\frac{V(\log R)^4}{\mathcal S_4(n)} .
\]
在段外 \(f=0\)。总段数为 \(O(XV/M)\)，可在稍扩大的物理区间补空段使段数也有同阶下界。在这些段上，\(\mathbb E_x f\) 的平均 \(\gg_\eta1\)，因为所有 \(E_n\) 都在被计的四根相容轮类，且 \(\log R\gg_\eta\log X\)。

对有限循环群取归一 Fourier 系数，频率的 \(\ell^p\) 范数采用求和。Green–Tao 的 Selberg 包络给每段一致的
\[
       \|\widehat f\|_{5/2}\ll_{\eta,\gamma}1 . \tag{1}
\]
为检查系数与规范，把 \(q\) 写成 \(W x+B\)。四线式为 \(q,q+2,n-q,n-q+2\)，它们的奇异积恰为 \(\mathcal S_4(n)/V\)。局部线式的常数项 \(O(X)\)。先在高度参数 \(C X\) 上构造命题 3.1 的 \(\beta_R\)，其物理变量仍在长度 \(M\) 的段内。所需的高界 \(\ll_\varepsilon M^\varepsilon\) 由同一命题取指数 \(\varepsilon\eta/3\) 得到，或直接由 \(\tau(|F(x)|)^{O(1)}=X^{o(1)}\) 得到。段平移后四个零点都不在涉及的 \(x\in[1,M]\) 内，因库存两端与原物理边界隔开 \(X/10\)，而 \(H\le X/100\)。命题 3.1 的有理 Fourier 系数、零系数与分母支撑只依 \(R\) 和根集，不依高度。其命题 4.2 证明用这些性质和 \(R\le M^{1/10}\)，所以适用于长度 \(M\)。由 \(f\ll\beta_R\) 与 \(\mathbb E\beta_R\ll1\) 即得 (1)。同理给定 \(0\le J\le1\)，若
\[
 \theta(d)=\left(\frac{\varphi(W)}W\right)^2(\log M)^2
 {\bf1}_{\,Wd-1\ {\rm prime},\ Wd+1\in P_2,\ P^-(Wd+1)\ge (M-1)^{1/10},\
 Wd-1>R},
\]
则 \(\|\widehat{J\theta}\|_{5/2}\ll1\)。这里 \(1\le d\le M\) 采用普通整数代表，实际二根包络的奇异积 \(\asymp(W/\varphi(W))^2\)。所有常数独立于 \(w\)。[Green–Tao，命题 3.1、4.2](https://arxiv.org/pdf/math/0405581#page=7)

## 只向实际陈间距计数

由 (1) 及段平均，至少固定正比例的段有 \(\mathbb E f\ge\delta_\eta>0\)。在一段中置 \(A_f(d)=\mathbb E_x f(x)f(x+d)\)。它非负、对称，\(\widehat{A_f}=|\widehat f|^2\)。Hausdorff–Young 及 (1) 给 \(\|A_f\|_{L^5}\ll_\eta1\)。总平均至少 \(\delta_\eta^2\)，且支撑仅在零的两侧各长 \(M/4\) 内。故能固定一个光滑非负窗 \(J(d)=J_0(d/M)\le1\)，支撑在 \([c M,M/3]\)、在 \([2cM,M/4]\) 等于 1，使 \(\mathbb E J A_f\gg_\eta1\)。确实，\(|d|\le2cM\) 的总质量 \(\ll_\eta c^{4/5}\)，再用对称性即可。\(J\) 的 Fourier 系数绝对和有固定上界。

对小常数 \(\epsilon,\delta>0\)，取 \(\Gamma=\{\xi:|\widehat f(\xi)|\ge\epsilon\}\)，基数由 (1) 一致控制。在 \(\|\xi x/M\|\le\delta\) 的共同 Bohr 盒上取归一的非负光滑函数 \(\beta(x)\)，可用各坐标的光滑帽乘积。内半盒的质量 \(\gg_\Gamma\delta^{|\Gamma|}\)，可把两枚独立均匀群点的相位放入边长 \(\asymp\delta\) 的小盒，再对同盒事件用 Cauchy。故 \(\mathbb E\beta=1\)，上界及环面 Lipschitz 常数均只依容差和 (1) 常数。设 \(g=f*\beta\)，则 \(g\) 及 \(A_g(d)=\mathbb E_xg(x)g(x+d)\) 是非负有界的一步幂零序列，环面维数、Lipschitz 范数一致。直接写出 \(g(x)\) 在这些相位上的函数即可，因 \(\mathbb Ef\ll_\eta1\)。在 \(\Gamma\) 上 \(|1-\widehat\beta|\ll\delta\)，处处 \(|\widehat\beta|\le1\)。因而
\[
 \big\||\widehat f|^2(1-|\widehat\beta|^2)\big\|_{5/3}
      \ll_\eta \delta+\epsilon^{1/2}.
\]
在小系数处用 \(\sum|\widehat f|^{10/3}\le\epsilon^{5/6}\sum|\widehat f|^{5/2}\)。大系数处直接用 (1)。Hölder 与前述 \(\|\widehat{J\theta}\|_{5/2}\) 把 \(|\mathbb E J\theta(A_f-A_g)|\) 控制在同一误差内。不带 \(\theta\) 时亦成立。

向 \(J A_g\) 使用 Bienvenu–Shao–Teräväinen 命题 5.2。除以其固定上界后，这是该命题所许的 \([0,1]\) 值且复杂度固定的一步环面序列。模 \(W\) 取 \(W-1\) 类，并将指标平移一位得到 \(Wd-1\)；支撑在内区间使两个端点不参与。先选上段的小误差，再照命题选 \(w\) 充分大，然后令 \(X\) 充分大。零点输入仅出现在所用的原 \(E_n\) 下界中，这个陈间距文献下界本身无条件。该命题给
\[
 \mathbb E_d J(d)\theta(d) A_g(d)
 \ \ge c_0\mathbb E_d J(d)A_g(d)-o_{\rm tolerance}(1).
\]
其中误差可依次取为任一预定小数。回到 \(A_f\) 得 \(\mathbb E J\theta A_f\gg_\eta1\)。这一步实际同时保留了 \(h-1=Wd-1\) 的素性和 \(h+1\in P_2\)。[Bienvenu–Shao–Teräväinen，命题 5.2](https://arxiv.org/pdf/2106.09001#page=17)

若 \(N_n(h)=\#\{q:q,q+h\in E_n\}\)，则每段提供 \(\gg_\eta M^2/(a_n^2(\log M)^2)(W/\varphi(W))^2\) 个实际有序对。段间不重叠，\(d\) 在正内窗不能绕回，实际 \(h=Wd\in[c_\eta H,H]\)。由平均及各段 \(\mathbb Ef\) 的统一上界，有 \(\gg_\eta XV/M\) 个好段。合并后得到
\[
 \sum_{\substack{c_\eta H\le h\le H\\
     h-1\ {\rm 为上述真陈}}} N_n(h)
      \gg_\eta X H\,d_n^2/(\log H)^2 . \tag{2}
\]
所用 \(W\) 仅依固定容差和 \(\eta\)，不随 \(H,X,n\) 增长。

## 提取不同的真陈间距

固定 \(6\mid h\) 于这段范围，八根整数上筛给 \(N_n(h)\ll X d_n^2\,\Xi_n(h)\)。其中 \(\Xi_n(h)\) 为 \(\prod_{\ell>C,\ \ell\mid P_n(h)}(1+C/\ell)\)，\(P_n(h)=\prod_{a,a'\in\{0,-2,n,n+2\}}(h+a-a')\)。所有跨组差非零，因为 \(h>2,\ h\le X/100\)，而 \(n>3X/2-O(1)\)。同样两根上筛给可用的 \(h\) 总数 \(O(H/(\log H)^2)\)。在同一批 \(h\) 上还有
\[
 \sum_h\Xi_n(h)^2\ll_\eta H/(\log H)^2 . \tag{3}
\]
大于 \(T=(\log H)^2\) 的碰根素的倒数和一致为 \(o(1)\)，因为 \(|P_n(h)|\ll X^{C'}\) 且 \(H\ge X^\eta\)。展开其余碰根因子，平方自由 \(v\) 的系数 \(\le C_1^{\omega(v)}/v\)，对应至多 \(16^{\omega(v)}\) 个 \(h\bmod v\)。当 \(v\le H^{1/10}\)，在每一行用两根整数上筛，\(h-1,h+1\) 均避开 \(H^{.01}\) 以下素数；其上价 \(\ll H(v/\varphi(v))^{O(1)}/(v\log^2 H)\)。求和收敛。当 \(v>H^{1/10}\)，用每行 \(O(H/v+1)\)；长度项有幂次节省，端点项的总和 \(\ll(\log T)^{C_2}\)，因所有入选素数至多 \(T\)。得 (3)。在 (2) 先扣除 \(N_n(h)<c'_\eta Xd_n^2\) 的 \(h\)，对其余部分用 Cauchy 与 (3)，得到开头的下界。[八根估计及固定间距的区别](Chen39SameTargetNarrowChains.md#同一目标有多少个公差)
## 固定为六时的原轮核查

对间距 \(h\) 置 \(B_\ell(h)=\{b:b,b+2,b+h,b+h+2\not\equiv0\bmod\ell\}\)。要让 \(q,q+h\in E_n\)，局部条件恰为 \(n-h\in B_\ell(h)+B_\ell(h)\)，因为另一组的起点为 \(p-h\)。在 \(h=6\) 处，模 5 有 \(B_5(6)=\{1\}\)，故 \(n\equiv3\bmod5\)。模 7 有 \(B_7(6)=\{2,3,4\}\)，故 \(n\bmod7\in\{0,3,4,5,6\}\)。模 2、3 已由冻结目标和 \(6\mid h\) 处理。所有 \(\ell\ge11\) 处 \(|B_\ell|\ge\ell-4>\ell/2\)，故任一剩余类均为该集合的两数之和。由 CRT，在原 175 个模 1050 的目标轮中，仅 25 个容许这一加强版的全部八式都是单位。即使在这 25 轮，局部可行也没有给出素数正量。

另有一个无需筛估计的限制。对于任一素数 \(u=h-1\)，若 \(h\equiv6\bmod5\)，则 \(5\mid u\)，从而 \(u=5,\ h=6\)。若只要求 \(h\equiv6\bmod7\)，则 \(7\mid h+1\)，且 \(h+1\in P_2\) 时大 \(h\) 必有 \(h+1=7s,\ h-1=7s-2\) 两个指定素数 \(s,7s-2\)。上述 \(H^{.099}\) 粗度把这后一支排除了。这解释了保住真实陈间距时向固定 6 逼近所遇到的具体余类。它不影响冻结题允许伴随含小素数的其他表示。四条局部结论的 Lean 文件在严格模式下通过，峰值驻留 3.09 GiB。短尺度的混合筛把前文的 \(H\ge X^\eta\) 扩展至多对数长度，沿用相同的真实四根下界。[局部核验](Chen39ChenGapLocal.lean) · [多对数长度证明](Chen39PolylogChenGapsAudit.md)
