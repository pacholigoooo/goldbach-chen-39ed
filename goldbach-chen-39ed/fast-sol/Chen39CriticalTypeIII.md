# 原筛限附近的临界三因子小弧

仍用原相容 B 行 \(w=b_{\rm row}+Wi,\ p=5w-2=b_0+m_0i\)，\(m_0=5W\) 固定，保留实际 \(I_p\) 和 \(C=B_+-B_-\)。固定 \(0<c_1<c_2<1\)，取原光滑除数族

$$
c_1y<P<c_2y,\ P\ {\rm prime},\ \mu(d)^2=1,\ (d,m_0)=1\},
\qquad y\asymp X^{1/3}.
$$

取 \(a=.360,\ b=.370\)。因 \(h<P\)，\(P\) 唯一，原 \(\mu(d)=-\mu(h)\)。记 \(F(i)=\mathbf1_{p\in I_p,\ p\ {\rm prime}}\sum_{d\mid w,\,d\in\mathcal D}\mu(d)\)。以下所有频域投影都配同一个真右 \(C\) 及原目标下标 \(k(n)\)。[原物理卷积及右权范数](../normal-sol/39ed-真左长除数的双线性切片.md#原-möbius-权的双线性窗及净预算)

有一个可无条件支付的原小弧子集。令 \(\omega=\alpha/m_0\)，定义 \(\mathcal A\) 为存在下列逼近的频率集合。

$$
\omega=A/q+\beta,\qquad (A,q)=1,\quad
X^{.140}\le q\le X^{.165},\quad q\ {\rm squarefree},\quad
|\beta|\le X^{-1+.006}.
\tag{1}
$$

\(\mathcal A\) 属于原 \(Q=X^{.02}\) 小弧。约化中心 \(m_0A/q\) 的分母至少 \(q/m_0\)，与任一原主弧中心相距 \(\gg_W X^{-(.165+.02)}\)，大于两半宽之和。对 \(\alpha\in\mathcal A\)，整个实际近筛限 \(F\) 满足 \(|\widehat F(\alpha)|\ll X^{1-\sigma}\)，其中某个固定 \(\sigma>0\) 见下。这个结论含仍具有 \(P\asymp X^{1/3}\) 的全部临界三因子箱。

## 改用四阶 Heath–Brown 恒等式

固定 \(\epsilon_H=10^{-4}\)。取 \(Y\asymp X^{1/4}\) 使 \(I_p\) 上所有 \(p\le Y^4\)。令 \(\mu_{\le Y}\) 为截断 Möbius 系数。对 \(n\le Y^4\)，

$$
\Lambda(n)=\sum_{j=1}^4(-1)^{j-1}\binom4j
\bigl(\mu_{\le Y}^{*j}*1^{*(j-1)}*\log\bigr)(n).
\tag{2}
$$

因为 \(\boldsymbol\delta_1-\mu_{\le Y}*1\) 支撑在 \(n>Y\)，它的四次卷积乘 \(\Lambda\) 在这里为零。展开并用 \(\Lambda*1=\log\) 即得 (2)。对每个卷积优先按所有因子长度分倍增箱。若箱的物理乘积落在 \(I_p\)，指数和为 \(1+O(1/\log X)\)。[Heath–Brown 原文](https://doi.org/10.4153/CJM-1982-095-9)

- 有单因子指数 \(\ge2/3-\epsilon_H\) 时，该因子不可能是截断 Möbius 因子，系数只有 \(1\) 或 \(\log\)。余下因子合为 \(m\le X^{1/3+\epsilon_H+o(1)}\)。固定 \(d,m\) 后，长变量在 \(I_n\cap(I_p/m)\) 内走步长 \(m_0d\) 的一行，几何步相位为 \(\alpha dm\)。按 \(z=dm\) 分倍增箱，每个 \(z\) 的重数为 \(X^{o(1)}\)。小弧上取 \(\alpha\) 的 Dirichlet 分母 \(Q<r\ll X/Q\)，几何和的分离界付 \(X^{o(1)}(X/Q+X^{b+1/3+\epsilon_H})\)。内系数 \(\log\) 用部分求和。同时允许因子及物理窗的多个硬端点。
- 有一组因子的指数和在 \([1/3+\epsilon_H,2/3-\epsilon_H]\) 时，将其和补组作 II 型。较长组的尺度 \(M\) 至多 \(X^{2/3-\epsilon_H+o(1)}\)。令 \(m=\log_X M\)。在 \(m\le1-b-\nu\) 取 \(u_0=d,v=1\)，否则取 \(u_0=P,v=h\)，其中固定 \(\nu>0\) 取足够小。前者用 \(b<1-m\)，后者用 \(P\ll X^{1/3}\) 和 \(d^2/P\ll X^{2b-1/3}\)。由于 \(2b-1/3<1-b\)，三条分裂条件均有固定裕量，包括 \(u_0=P\) 的长边上限。模 \(m_0u_0\) 的物理约化类确由 \(u_0\) 决定，模 \(v\) 的类恒为 \(-2\)。

因此这两类箱无条件在整个原小弧可付。固定等分布常数记 \(A_*\ge1\)，用与前一稿相同的实际前缀和乘积截窗证明，可取其指数任意严格小于 \(.02/(8A_*)\)。[算术几何和的分离界](../normal-sol/39ed-三分之一前后的真除数谱.md#小弧中的真进程和平方相位) · [Shao–Teräväinen，命题 6.6](https://arxiv.org/pdf/2006.05954#page=29) · [实际余类及物理截窗](Chen39SplitSmoothDivisorBand.md#分裂模数的小弧界与真实主项)

余箱恰只能属于三因子形状。设箱内各因子的尺度指数为 \(s_j\)。没有上述两种情况时，每个 \(s_j<1/3+\epsilon_H\)。若所有 \(s_j\le1/3-2\epsilon_H\)，选首个跨过 \(1/3+\epsilon_H\) 的部分和将留在 \([1/3+\epsilon_H,2/3-\epsilon_H]\)，矛盾。去掉一个超过 \(1/3-2\epsilon_H\) 的指数后，同理可以找到第二个。若余下无第三个，从第一个大指数开始加除第二个外的余项，也可跨过下沿而不会越过上沿。总和约为 1 排除第四个。故三枚大指数均在 \((1/3-2\epsilon_H,1/3+\epsilon_H)\)，其余乘积 \(s\le X^{8\epsilon_H}\)。三枚大变量不可能来自截短 Möbius 因子，权为 \(1\) 或 \(\log\)，适合真正的三变量 Poisson。合并其余变量只产生除数有界的 \(a_s\)。

每个余箱的精确形状为

$$
\sum_{P h\in\mathcal D}\mu(P h)
\sum_{s\le X^{8\epsilon_H}} a_s
\sum_{\substack{x_j\in I_j,\ s x_1x_2x_3\in I_p\\
s x_1x_2x_3\equiv b_0\ ({\rm mod}\ m_0)\\
s x_1x_2x_3\equiv-2\ ({\rm mod}\ P h)}}
W_1(x_1)W_2(x_2)W_3(x_3)e(\omega s x_1x_2x_3).
\tag{3}
$$

这里 \(I_j\) 为实际的倍增因子箱，\(W_j\) 是 \(1\) 或 \(\log\)。由 \(\Lambda(p)\) 换回实际真素时在同一个 \(I_p\) 按 \(1/\log p\) 部分求和，去高次素数幂只付 \(O(X^{1/2+o(1)})\)，因每点的除数标签至多 \(\tau((p+2)/5)\)。所有结论对任一实际物理前缀一致。

## 临界三因子在 (1) 的完备和

以相对宽度 \(X^{-.0004}\) 平滑三个 \(I_j\) 和实际乘积窗的两端。总计 \(O(X^{1-.0004+o(1)})\)。对任一乘积边条，可按物理整数计数并用固定阶除数界控制三因子、合并因子和 \(d\) 标签的重数。对因子边条，先数短因子区间与其余整箱的组合，再用每个物理积的同一除数标签上界。所有 \(x_j\) 长度在 \(X^{1/3+O(\epsilon_H)}\)，故取整边费更小。此步骤只改 (3) 的端片。

固定 \(d=P h,s\)，写 \(D=m_0d\)，\(c_d\) 是这条实际约化类。若 \((D,s)>1\) 无项。对 \(q\) 的每个素因子，若它整除 \(D\)，相位 \(e(Ap/q)\) 的该局部因子在 \(p\equiv c_d\bmod D\) 上为常数。若它整除 \(s\)，则该局部因子为 1。因此可以精确去掉它们，余下约化分母

$$
q'=q/(q,Ds),\qquad (q',Ds)=1 .
$$

因 \(q<P,\ h\ll X^{b-1/3}\) 和 \(s\le X^{.0008}\)，充分大 \(X\) 有 \(X^{.102}\le q'\le X^{.165}\)。这样允许 \(q\) 为任意平方自由模数，不用预假设与 \(h\) 互素。保留 \(\beta\) 的真实物理相位。

在模 \(\mathcal L=Dq'\) 对三个变量作 Poisson。局部在 \(\ell\mid d\) 是 \(x_1x_2x_3=c_d/s\ne0\bmod\ell\) 上的三变量加法和。三个频率全非零时是 Deligne 的三重 Kloosterman 和，模至多 \(3\ell\)。恰一或二个频率非零时，消去未带相位的变量，值分别为 \(-(\ell-1)\) 或 \(1\)。三个频率全零时为 \((\ell-1)^2\)。所以该局部上界为 \(3\ell\)，或全零时 \(\ell^2\)。\(m_0\) 部分只多固定常数。[三重 Kloosterman 和的规范及界](https://people.math.ethz.ch/~kowalski/moment-theory.pdf#page=54)

在 \(\ell\mid q'\) 的局部，完备和为

$$
\sum_{x_1,x_2,x_3\bmod\ell}
 e_\ell(u_\ell x_1x_2x_3+k_1x_1+k_2x_2+k_3x_3),
\qquad u_\ell\not\equiv0\bmod\ell .
$$

有至少两个非零频率时可选 \(k_3\ne0\)，先对 \(x_3\) 求和。另两个变量满足 \(x_1x_2=-k_3/u_\ell\ne0\)，其加法和至多 \(2\sqrt\ell\)（一个余下频率为零时实际模为 1），故总模至多 \(2\ell^{3/2}\)。至多一个非零时用 \(2\ell^2\)。损失 \(\sqrt\ell\) 只发生在 \(\ell\) 同时整除至少两个 \(k_i\)。CRT 的单位缩放不改变这些判定。

设 \(N_i=|I_i|\asymp X^{1/3+O(\epsilon_H)}\)，只需保留

$$
|k_i|\le K_i=\left\lceil\frac{\mathcal L X^{.007}}{N_i}\right\rceil .
$$

加上 \(e(\beta s x_1x_2x_3)\) 后，缩放到单位箱的各阶导数仍由 \(X^{.0064}\) 每阶支付。反复分部积分给任意固定幂的频率尾节约。这里 \(\max K_i<P\)，且 \(\min K_i\gg h q'\)。上界分别由 \(b+.165-1/3+2\epsilon_H+.007<1/3\) 及 \(.007>\epsilon_H\) 保证。故对非零向量，大素 \(P\) 不会进入三坐标的共同因子。

记 \(K(\mathbf k)\) 为三个层的完整 CRT 和。在非零频率箱内有

$$
\sum_{\mathbf k\ne0,\ |k_i|\le K_i}|K(\mathbf k)|^2
\ll_W X^{o(1)}d^2(q')^3\prod_i K_i .
\tag{4}
$$

具体地，模 \(h\) 的额外平方损失至多 \(\sum_{\delta\mid h,\ \delta\mid k_i\ (\forall i)}\delta^2\)，三坐标同除给体积因子 \(\delta^{-3}\)，所以和只付 \(\sum_{\delta\mid h}\delta^{-1}\)。对模 \(q'\) 的退化素数，把每个额外因子 \(\ell\) 指给一对同时零的坐标，两坐标同除给 \(\ell^{-2}\)，故素数局部额外和至多 \(1+3/\ell\)。这些计数可以含零频率向量，因使用 \(\min K_i\gg hq'\)，每个被计进程的模数均不超过 \(K_i\)。只有初始的 \(P\) 界需排除全零向量。\(3^{\omega(d)}\) 等和所有积都为 \(X^{o(1)}\)。

权 \(\Phi\) 的支撑在各坐标均短于 \(\mathcal L\)。按模 \(\mathcal L\) 周期化后的 Parseval 给

$$
\sum_{\mathbf k}|\widehat\Phi(\mathbf k/\mathcal L)|^2
=\mathcal L^3\|\Phi\|_2^2
\ll \mathcal L^3(N_1N_2N_3)X^{o(1)} .
$$

Poisson 的 \(\mathcal L^{-3}\)、(4) 和这一式的 Cauchy 合给每对 \(d,s\) 的非零频率上界 \(d(q')^{3/2}X^{3(.007)/2+o(1)}\)。对 \(d,s\) 求和的指数至多

$$
2b+\tfrac32(.165)+\tfrac32(.007)+8\epsilon_H=.9988.
\tag{5}
$$

全零向量单独计。完备和都用全零上界，且 \(N_1N_2N_3\asymp X/s\)，其每行费用为 \(O(X^{1+o(1)}/(s d q'))\)。以实际 \(q'\ge X^{.10}\) 及 \(\sum_d d^{-1},\sum_s |a_s|/s\le X^{o(1)}\) 可付。式 (5) 与平滑端片合并，给 (1) 上三因子部分 \(O(X^{1-.0004+o(1)})\)。因子排序、真实 CRT 和原 \(\mu(h)\) 全程在 (3) 内。

## 原卷积上的已付投影和精确剩余

和前两类箱的估计合并，可在 (1) 上取 \(\sigma=\min(.0002,.001/A_*)>0\)。若 \(L=\log X,\ |E|\asymp X^{1-\eta_E}\)，则实际投影满足

$$
\sum_{n\in E}\left|\int_{\mathcal A}
\widehat F(\alpha)\widehat C(\alpha)e(-k(n)\alpha)\,d\alpha\right|
\ll |E|X^{1-\sigma+\eta_E/2}\sqrt{1+\log L}.
\tag{6}
$$

这一步只用原 \(k(n)\) 单射和实际 \(\|C\|_2^2\ll X(1+\log L)\)。因此 \(\eta_E<2\sigma\) 时相对 \(|E|X/L^4\) 有幂省。主弧若沿用 Dirichlet GRH，近筛限的本子族也有完整 \(h\) 截点差。\(r\le X^{.02}\) 不整除 \(P\)，较小截点 \(X^{.360}/(P(d,r))\gg X^{.360-1/3-.02}\)。所以以前的分层 \(\mu/\varphi\) 尾和仍给主项幂省。这里从未删去完整光滑壳的负主阶。[原真实主弧与尾和](Chen39SplitSmoothDivisorBand.md#完整光滑壳与-lambdaw-重排的主项)

尚需付的是 (3) 在 \(\mathfrak m_{X^{.02}}\setminus\mathcal A\) 上的真实谱。令 \(T^*\) 为所有余箱按 (2) 的系数精确合并并除以实际 \(\log p\) 所得的左序列。足够的额外估计是

$$
\left\|\mathbf1_{\mathfrak m_{X^{.02}}\setminus\mathcal A}
\widehat {T^*}\,\widehat C\right\|_2
=o\!\left(X^{3/2-\eta_E/2}/L^4\right).
\tag{7}
$$

例如剩余区域上有统一点态 \(|\widehat {T^*}|\ll X^{1-\eta_E/2-\delta}\)，任意固定 \(\delta>0\)，就足够。Fouvry–Kowalski–Michel 的三重除数 AP 渐近提供固定模的无实相位计数，本处需要的相位是 \(e(\alpha s x_1x_2x_3/m_0)\)，并在真实余类与 \(C\) 上配对。现成的无相位渐近没有给出 (7)。[三重除数在素模进程的原结果](https://arxiv.org/abs/1304.3199)

## Matomäki 两个取向的对角预算

原先在较长变量 \(m\asymp M\asymp X^{2/3}\) 和 \(P\asymp R\asymp X^{1/3}\) 处先 Cauchy，外因子为 \(\#\{P\}\sum|a_m|^2\)。\(n_1=n_2\) 项中的真符号实际上是

$$
D_P=\sum_{\substack{m\in I_M,\ n\in I_N\\mn\equiv c_P\ ({\rm mod}\ m_0P)}}
\left|\sum_{\substack{H\le h<2H,\ (h,m_0)=1\\mn\equiv-2\ ({\rm mod}\ h)}}\mu(h)\right|^2 .
\tag{8}
$$

先取单位短系数 \(b_n=1\)，并取包含于实际乘积窗的固定比例矩形。此时即使保留 \(h\) 的全符号，(8) 仍在临界指数。选择 \(H\) 的倍增段完整落在原 \(X^{.360}<P h\le X^{.370}\) 内。固定 \(h_1,h_2\) 后 \(l=[h_1,h_2]\) 平方自由，按 \(n\) 的单位类和 \(m\) 的唯一 CRT 行计数，主项等于 \(c_{m_0}|I_N||I_M|\varphi(l)/(P l^2)\)。每对的误差 \(O_W(N+(M/(P l))\tau(l))\) 来自两端取整和 \(n\) 的至多常数个 \(P\) 倍数。汇总误差 \(\ll X^{o(1)}(NH^2+M/P)\)，相对主阶有幂省。

对平方自由 \(l\)，令 \(g(l)=\prod_{\ell\mid l}g_\ell\)，\(g_\ell=(\ell-1)/\ell^2\)。这是两个均匀未知量的乘积等于固定非零类的局部概率。对独立参数 \(g_\ell\) 的 Bernoulli 变量展开 \(\prod_{\ell\mid h}(\xi_\ell-g_\ell+g_\ell)\)，由正交性，

$$
\sum_{h_1,h_2}\mu(h_1)\mu(h_2)g([h_1,h_2])
\ \ge\!
\sum_{H\le h<2H}\mu(h)^2\prod_{\ell\mid h}g_\ell(1-g_\ell).
\tag{9}
$$

右侧是在每个 \(r=h\in[H,2H)\) 的中心化乘积上的系数平方。区间内 \(h\) 的唯一倍数是自身。只取素数 \(h\) 就有 \(\gg1/\log H\)。所以 (8) 给 \(\gg X/(P\log H)\) 的真实对角量。按 PNT 合计，并乘原 Cauchy 外因子（均方长系数为常数阶时），平方预算至少 \(X^2/\log^{O(1)}X\)。仅在这个正对角上继续利用 \(\mu(h)\) 不能得到固定幂。这是对 (8) 的估计，实际带相位的交叉项可抵消它。

反向在 \(P,n\) 上先 Cauchy，同点对角的外因子由 \(MR\) 改成 \(NR\)，从而平方对角可至 \(X^{5/3+o(1)}\)。但取 \(h_1=h_2=h\) 的非对角已经出现临界项。写 \(m_1-m_2=m_0P h j\ne0\)，短变量 \(n\) 被限制在模 \(m_0P h\) 的一个类，长度 \(N/(P h)=O(1/H)\)，每行至多留一个点。真实相位是 \(e(\alpha P h j n)\)，同一 \(n\) 是 \(m_2\) 的逆元所定的物理代表。这里不能对短行作长几何和。只数 \(P,h,m_2,j\) 的费用是 \((\# P)H M\cdot O(M/(P H))\ll X^{4/3+o(1)}\)。配反向外因子仍为 \(X^{2+o(1)}\)。若沿这个取向解缺口，须在这条短行真的联合 \(a_{m_2+m_0P h j}\overline {a_{m_2}}\) 和逆元相位上取得幂省，或和 \(h_1\ne h_2\) 的项进行有号抵消。式 (7) 给出了无需逐行证明的真实替代目标。[Matomäki，命题 9 的平方展开](https://users.utu.fi/ksmato/wp-content/uploads/sites/1432/2025/04/B-Vexpsum.pdf#page=7)
