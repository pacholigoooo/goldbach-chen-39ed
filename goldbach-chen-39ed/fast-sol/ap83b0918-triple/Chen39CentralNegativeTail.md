# 39ed 单主弧硬截断的小轮消元和负尾

仍取共同物理窗 \(I=(L,U]\cap\mathbb Z\)，\(H=U-L=X/120+O(1)\)，\(\lambda=\log X\)，\(P\asymp\lambda^{12}\)。记两支的对手乘积权为
\[
b(u)=w(5u+c)w(5u+c+6),\qquad c=-8\text{ 或 }-2,
\quad w(v)=1_{v\text{ 素}}\log v.
\]
即普通素数谱 \(w(u)\) 作指定主相位时，沿整条频带横向投影的真素对权。两支都有 \(0\le\sum_I b\ll X\)。以下估计对每条物理支单独有效，常数可统一。记
\[
R_p(u)=\begin{cases}-1&p\mid u,\\1/(p-1)&p\nmid u,\end{cases}
\quad R_d(u)=\prod_{p\mid d}R_p(u)\quad(d\text{ 平方自由}),
\quad K_T^{(M)}(u)=\sum_{\substack{d\le T\text{ 平方自由}\\(d,M)=1}}R_d(u),\qquad K_T=K_T^{(1)}.
\]
这就是 \(\mu(d)c_d(u)/\varphi(d)\) 的普通素数投影核。以下证得，对每个固定 \(M\ge1\)，
\[
\sum_{u\in I} b(u)\left|K_P(u)-\frac M{\varphi(M)}1_{(u,M)=1}K_P^{(M)}(u)\right|
\ll_M \frac{X}{(\log P)^{1/80}}.                                      \tag{1}
\]
它保留原硬分母截断。取 \(M=30\)，系数为 \(15/4\)，两支共同剩余 \(u\equiv5\pmod6\)、\(5\nmid u\)。[物理窗差六上界](../../../tools/Chen39PhysicalZeroAudit.md) · [原单主弧投影](OneMajorProjection.md)

## 1. 近中心的时间窗口核

置 \(V(t)=\int_L^U e(tv)\,dv\)。共同半宽 \(\omega\) 对第 \(u\) 个系数留下的实因子为
\[
D_\omega(u)=\frac{\operatorname{Si}(2\pi\omega(u-L))+\operatorname{Si}(2\pi\omega(U-u))}{\pi},
\qquad \operatorname{Si}(x)=\int_0^x \frac{\sin t}{t}\,dt .
\]
在 \(x>0\) 时 \(\operatorname{Si}(x)>0\)，在 \(x\ge1\) 时有正的绝对下界。将半波面积按 \(\pi\) 分段，绝对面积严格递减，交错部分和最低可用第一正波减去第一负波；\([1,\pi]\) 上用单调性。部分半波的最小值也由相邻端点控制。上界同样由交错面积或积分分部得到。若 \(H\omega_+\to\infty\)、\(H\omega_-\to0\)，则中央频带的因子
\[
D_{\rm cent}(u)=D_{\omega_+}(u)-D_{\omega_-}(u)
\]
对全部 \(u\in I\) 最终都在两个正的绝对常数之间。因为至少一端距 \(u\) 不小于 \(H/2\)，而 \(|D_{\omega_-}|\le 2H\omega_-\)。这包括右端点 \(u=U\)。因此这一时间截断保持算术主核的符号。

对 \(\omega_+=\lambda^4/X,\ \omega_-=\lambda^{-4}/X\)，下文的加权估计给任意子区间 \(J\subset I\)
\(\sum_{u\in J}b(u)|K_P(u)|\ll |J|\sqrt{\log P}+X^{1-\eta}\)，某个固定 \(\eta>0\)。距两端 \(\le H/\lambda^2\) 的整数用此式；其它整数处 \(|D_{\rm cent}-1|\ll\lambda^{-2}\)，由 \(\operatorname{Si}\) 尾部 \(O(x^{-1})\) 和小内沿得到。故替换 \(D_{\rm cent}\) 为 1 的误差为 \(O(X\sqrt{\log P}/\lambda^2+X^{1-\eta})\)。用 Siegel–Walfisz 在分母 \(\le P\) 上代换投影模型，误差也是 \(o(X)\)。其投影误差可乘实际 \(\sum b\ll X\)，两支用的是同一个 \(u\) 上的真素乘积权。[原窗口核与级数展开](OneMajorProjection.md)

实际恰一主相位区是在普通素数相位取中央带、其它两相位仍取原硬主弧的补集。其余频率自由的中央带投影还含两主频、三主频项。恰两主频时对普通相位另加 \(\omega_-<|\beta|<\omega_+\)，这个限制与约分分子无关，原按分母汇总的 \(o(X)\) 仍逐块成立。三主频项在普通相位删去内外带，也只损失 \(o(X)\)：用 \(g(s)=(1+|s|)^{-1}\) 逐固定分母组，连续内带至多 \(O(H^2\omega_-)\)，外带至多 \(O(H\log(2+H\omega_+)/(1+H\omega_+))\)，由 \(g(g*g)\) 的积分界。这里 \(H\omega_-\to0\)、\(H\omega_+\to\infty\)，故三主频交集仍取原 \(\sigma H+o(X)\)。下文出现的 \(P/a\) 只在原硬弧的投影核中调整行系数。[原主频盒与恰两交集](MajorBoxNormalization.md)

## 2. 对任意低素数整除模式的加权上筛

设 \(S_P(u)=\{p\le P:p\mid u\}\)。在每个 \(p\le P\) 上，从允许两条对手式都不被 \(p\) 整除的类中均匀取 \(u\bmod p\)，对不同 \(p\) 独立取值。记此概率为 \(\mathbb P_*\)。写 \(\omega_p=\mathbb P_*(p\mid u)\)，准确的局部数为
\[
\omega_2=0,\quad\omega_3=1/2,\quad\omega_5=1/5,\quad
\omega_p=1/(p-2)\ (p\ge7).                                           \tag{2}
\]
因为两式在 2 只有根 0，在 3 只有根 1，在 5 都是单位；其余素数上是两个互异非零根。两支的 \(-8,-2,4\) 都余 1 模 3。令 \(V_2(P)\) 为这些允许类密度的乘积，则 \(V_2(P)\asymp (\log P)^{-2}\)。对任何固定 \(A\)、任何 \(0\le F(S)\le P^A\) 及任意子区间 \(J\subset I\)，有一致上界
\[
\sum_{u\in J} b(u)F(S_P(u))\ll_A |J|\,\mathbb E_*F+O_A(X^{1-\eta}),       \tag{3}
\]
可取 \(\eta=10^{-6}\)。这是一侧上界。\(\mathbb P_*\) 是筛所用的独立局部概率。

证明如下。取 \(k=\lfloor\lambda/(1000\log P)\rfloor\)、\(R=X^{1/100}\)。一个 \(|S|\le k\) 的模式用 \(d_S=\prod_{p\in S}p\le X^{1/1000}\) 标记，因积不同而至多有 \(X^{1/1000}\) 个这样的模式。对其中 0 是允许类的 \(p\in S\) 强制 \(u\equiv0\pmod p\)，其余模式的对手真素质量为零。对 \(p\notin S\) 同时排除两式和 \(u\) 的全部根，至多三根。把这些排除事件以偶数深度 \(2k\) 截断容斥，得非负上权 \(U_S\)，支撑除数 \(\le X^{1/500}\)。若实际有 \(j>0\) 个排除事件，余量为 0 或 \(\binom{j-1}{2k}\le\binom j{2k+1}\)。独立平均，得到相对固定行 \(d_S\mid u\) 的加性误差至多
\[
\epsilon_X=\frac{(\sum_{p\le P}3/p)^{2k+1}}{(2k+1)!}=O(X^{-1/52000}).
\]
这里 \(\log P\le13\log\lambda\) 最终成立，\(k\ge\lambda/(2000\log P)\)，且阶乘给的底数对数最终至少 \(\frac14\log\lambda\)。所以低素平均上界为 \(V_2(P)\mathbb P_*(S)+\epsilon_X/d_S\)。

对高素 \(P<p\le R\) 另用平方权。令 \(g(p)=2/p\)、\(h(p)=g(p)/(1-g(p))\)，在这一段的平方自由数上乘法延拓，令 \(G_R=\sum_{m\le R}h(m)\)。采用
\[
\lambda_d=\frac{\mu(d)}{\prod_{p\mid d}(1-g(p))}
 \frac{\sum_{m\le R/d,(m,d)=1}h(m)}{G_R}\quad(d\le R),
\qquad U_1(u)=\left(\sum_{d\mid (5u+c)(5u+c+6)}\lambda_d\right)^2.
\]
所有和都在高素平方自由支撑上。\(\lambda_1=1\)，\(|\lambda_d|\le1\)，因为将 \(\prod_{p\mid d}(1+h(p))\) 展开后各项都是 \(G_R\) 中不同的允许数。令 \(y_m=\sum_{m\mid d}\lambda_dg(d)\)，由 Möbius 消去有 \(y_m=\mu(m)h(m)/G_R\)。再用 \(g([d,e])=g(d)g(e)\sum_{m\mid(d,e)}1/h(m)\)，得 \(\mathbb E U_1=\sum_m y_m^2/h(m)=1/G_R\)。对 \(P<p\le R^\theta\) 的子集按 \(h\) 加权，入选概率是 \(2/p\)。其对数乘积均值 \(2\sum_{p\le R^\theta}\log p/p\ll\theta\log R\)。固定 \(\theta>0\) 足够小，由 Markov 至少一半权重的乘积 \(\le R\)。对总乘积用 Mertens，得
\(G_R\gg(\log R/\log P)^2\)。

真素对的两个物理值均 \(\asymp X>R\)，故在指定模式上真素对的指示函数由 \(1_{d_S\mid u}U_S(u)U_1(u)\) 逐点控制。其高低素平均独立。展开后每一项值的绝对值 \(\le1\)，周期至多 \(d_S X^{1/500}R^2\)。沿 \(J\) 求和的边差为 \(O\) 该周期，项数至多 \(X^{1/500}R^2\)。再对至多 \(X^{1/1000}\) 个模式、\(\lambda^2 P^A\) 的权重求和，得 \(O_A(X^{1/10})\)。平均主项乘上 \(\lambda^2 V_2(P)/G_R\ll1\)。低素容斥边差以 \(\sum_S d_S^{-1}\le\prod_{p\le P}(1+1/p)\ll\log P\) 求和，仍有幂节约。最后，若 \(|S|>k\)，至少有一个 \(k\) 标的乘积整除 \(u\)。对这些乘积用平凡整数行计数和 \(\lambda^2 P^A\) 即足够，因其倒数和至多 \((\sum_{p\le P}1/p)^k/k!=O(X^{-1/104000})\)，项数 \(\le X^{1/1000}\)。这证明 (3)。

## 3. 硬分母顶部的二次矩

在 (2) 的概率下，令 \(m_p=\mathbb E_*R_p\)、\(a_p=\mathbb E_*R_p^2\)。当 \(p\ge7\)，
\[
m_p=-\frac{2}{(p-1)(p-2)},\qquad a_p=\frac{p+1}{(p-1)^2}.
\]
在 \(2,3,5\) 上 \((m_p,a_p)\) 分别是 \((1,1),(-1/4,5/8),(0,1/4)\)。在平方自由支撑上用乘法函数 \(m(d),a(d)\)。有 \(\sum|m(d)|d^{1/2}<\infty\)，以及 \(\sum_{d\le P}a(d)\ll\log P\)。对 \(1\le x\le y\) 还有
\[
\sum_{x<d\le y}a(d)\ll \log(y/x)+(1+\log(y/x))x^{-1/4}.                 \tag{4}
\]
用 \(a(d)\le d^{-1}\prod_{p\mid d}(1+6/p)\)，展开积为除数和，然后求内层调和和。标记除数 \(\le\sqrt x\) 时该内和为 \(\log(y/x)+O(x^{-1/2})\)；更大标记的权和由收敛的 \(\sum_d\mu^2(d)6^{\omega(d)}/d^{3/2}\) 给 \(O(x^{-1/4})\)。

在 \(\mathbb E_*|\sum c_dR_d|^2\) 中把两个分母记为 \(g r,g s\)，其中 \(g\) 是最大公因子，公共标记贡献 \(a(g)\)，另外的标记贡献 \(m(r)m(s)\)。这给系数绝对值 \(\le1\) 的全范围界 \(O(\log P)\)。若系数集中于 \(P e^{-t}<d\le P\)，\(0\le t\le1\)，可丢掉 \(g s\) 的带限制。对 \(r\le(P e^{-t})^{1/2}\) 用 (4)；对更大 \(r\) 用 \(\sum |m(r)|r^{1/2}<\infty\) 和 \(\sum a(g)\ll\log P\)。得到 \(O(t+P^{-1/8})\)。这也给固定 \(t\) 的 \(O_t(1)\)。由 (3)、Cauchy–Schwarz 和真素对总权 \(O(X)\)，得
\[
\sum_I b\left|\sum_{P e^{-t}<d\le P}c_dR_d\right|
 \ll X\sqrt{t+P^{-1/8}}+X^{1-\eta/2}\quad (0\le t\le1).                \tag{5}
\]
这里可另加任意分母互素限制。全范围二次矩是 \(O(X\log P)\)，比旧的 \(O(X(\log P)^5)\) 强。

若改用 \(K_{P,g}=\sum_{d\le P}R_d\,g(\log d/\log P)\)，其中 \(g\) 在 \([0,\infty)\) Lipschitz 且从 1 起为零，则固定 \(p\mid u\) 后可按 \(d,pd\) 配对。新系数是 \(g(s)-g(s+\log p/\log P)\)，一致 \(O_g(\log p/\log P)\)。全范围二次矩给该污染的绝对质量 \(O_{g,p}(X/\sqrt{\log P}+X^{1-\eta/2})\)。若打算从硬截断改到这种平滑，平滑过渡带本身需支付。只用 (5) 要让其对数宽度趋零，会使 Lipschitz 常数上升。下面直接处理硬截断。

## 4. 固定比例的硬截断可在真素对上合并

对每个固定 \(M,a\ge1\)，有
\[
\sum_I b(u)|D_{M,a}(u)|\ll_{M,a} \frac{X}{(\log P)^{1/80}},\qquad
D_{M,a}=K_P^{(M)}-K_{P/a}^{(M)}.                                     \tag{6}
\]
固定 \(M\) 后，允许 \(a\) 随 \(P\) 变动时还有一致界
\[
1\le a\le\exp((\log P)^{1/80})\quad\Longrightarrow\quad
\sum_I b(u)|D_{M,a}(u)|\ll_M X(\log P)^{-1/160}.                       \tag{6a}
\]
关键是 \(D_{M,a}\) 的系数来自同一个硬截断的差。上节先给 \(\sum_I b|D_{M,a}|^2\ll_a X\)。现写 \(B=\exp((\log P)^{1/40})\)、\(C=B^2\)。若没有任何满足 \(r\le B,r\nmid M\) 的素因子 \(r\mid u\)，(2) 和 Mertens 给模型概率 \(O_M(1/\log B)\)。由 (3) 和 Cauchy–Schwarz，该部分的绝对质量 \(O_M(X/\sqrt{\log B}+X^{1-\eta/2})\)。

另一例外是存在平方自由除数 \(d\mid u\) 在 \((P/C,P]\)，只由 \(S_P(u)\) 决定。令 \(\mathbb P_0\) 为普通整数的独立低素模型，概率 \(1/p\)。对平方自由除数事件，用普通整数含任意除数事件作上界。固定 \(P\) 先取自然密度，Ford 的 \((y,2y]\) 定理适用于趋于无穷的计数上限；再用 \(O(\log C)\) 段覆盖 \((P/C,P]\)，各段 \(\log y\asymp\log P\)。因此该事件的 \(\mathbb P_0\) 概率 \(\ll(\log C)(\log P)^{-\delta_F}\)，\(\delta_F=0.086071\ldots>3/40\)。从 \(\mathbb P_0\) 到 \(\mathbb P_*\) 的密度比二阶矩为
\[
\prod_{p\le P}\left(\frac{\omega_p^2}{1/p}+\frac{(1-\omega_p)^2}{1-1/p}\right)\ll1.
\]
除固定小素数外，因子等于 \(1+O(p^{-3})\)。故 \(\mathbb P_*\) 概率 \(\ll(\log P)^{-(\delta_F-1/40)/2}\)，由 (3) 和 \(D_{M,a}\) 的二次矩，该例外的质量 \(\ll_a X(\log P)^{-(\delta_F-1/40)/4}+X^{1-\eta/2}\)。[Ford 的原始双倍区间定理](https://arxiv.org/pdf/math/0607473#page=1)

在其余点取一个 \(r\mid u,r\le B,r\nmid M\)。设 \(b_0=\prod_{p\in S_P(u),\ p\nmid M}p\)，并定义
\[
A_b(Y)=\sum_{\substack{j\le Y\\(j,b)=1}}\frac{\mu^2(j)}{\varphi(j)},\quad
K_T^{(M)}(u)=\sum_{d\mid b_0}\mu(d)A_{M b_0}(T/d)\quad(T\le P).
\]
最后一式把每个分母的质因子分为整除 \(u\) 与其余两组。将差 \(D_{M,a}\) 的除数按 \(d,rd\) 配对，得到
\[
\sum_{d\mid b_0/r}\mu(d)
 \left[A_{M b_0}(P/d)-A_{M b_0}(P/(ad))-A_{M b_0}(P/(rd))+A_{M b_0}(P/(ard))\right].
\tag{7}
\]
所有 \(d>P\) 项为零。由排除的近顶端除数事件，其余 \(d\le P/C\)，故四个自变量都 \(\ge1\)。

对任意整数 \(b\)、\(Y\ge1\)，有统一展开
\[
A_b(Y)=\frac{\varphi(b)}b\log Y+C_b+O\!\left(Y^{-1/4}\prod_{p\mid b}(1+p^{-3/4})\right).  \tag{8}
\]
将 \(1_{(n,b)=1}\mu^2(n)n/\varphi(n)=1*g_b\) 展开。若 \(p\nmid b\)，则 \(g_b(p)=1/(p-1), g_b(p^2)=-p/(p-1)\)；若 \(p\mid b\)，则 \(g_b(p)=-1\)；更高非列出的幂项为零。由 Euler 积，\(\sum_n |g_b(n)|/n^{3/4}\ll\prod_{p\mid b}(1+p^{-3/4})\)，及 \(\sum g_b(n)/n=\varphi(b)/b\)。对 \(\sum_{n\le Y}(1*g_b)(n)/n\) 的内层调和和用对数展开。截断误差用 \(t^{-1/4}(1+\log t)\ll1\) 对 \(t=n/Y\ge1\) 支付，得到 (8)。

在 (7) 的两重差中，\(\log Y\) 项和常数完全消去。绝对值至多
\[
\ll_M (a B)^{1/4}\prod_{p\mid b_0}(1+p^{-3/4})
 \sum_{\substack{d\le P/C\\d\mid b_0}}(d/P)^{1/4} .
\]
对这上界取 \(\mathbb E_*\)。固定 \(d\)，标记因子被 \(\prod_{p\mid d}\omega_p(1+p^{-3/4})\) 控制，未标记素数的因子积有绝对上界，因为 \(\sum_p\omega_p p^{-3/4}<\infty\)。标记积可用 \(d^{-1}\prod_{p\mid d}(1+O(p^{-3/4}))\) 估计。展开后一侧除数和并求 \(d^{-3/4}\) 的部分和，得到期望 \(O_M((aB/C)^{1/4})\)。将 (3) 应用于这一良好事件上的 \(|D_{M,a}|\le P\)。其实际总权 \(O_{M,a}(X B^{-1/4}+X^{1-\eta})\)。与前两项合并，因 \(1/\sqrt{\log B}=(\log P)^{-1/80}\) 且 \((\delta_F-1/40)/4>1/80\)，得到 (6)。

对 (6a) 取 \(C=B^3\)。令 \(h=\log a\)、\(S=P/a\ge P^{1-o(1)}\)。上节以 (4) 支付分母带的证明逐项给 \(O(h+(1+h)S^{-1/8}+\log(P)S^{-1/4})\) 的模型二次矩。借 (3)，实际二次矩 \(O(X(1+h))\)，一致于该范围的 \(a\)。无第二因子时多付 \((1+h)^{1/2}\)，净为 \(O_M(X(\log P)^{-1/160})\)。Ford 例外多付同一因子，得到 \(O(X(\log P)^{1/160-(\delta_F-1/40)/4})\)，指数小于 \(-1/160\)。良好处仍有 \((aB/C)^{1/4}\le B^{-1/4}\)。任意取自该 \(a\) 范围的概率平均都可替换硬核，误差为 \(O_M(X(\log P)^{-1/160})\)，因此只在这一分母薄带内作的单调平滑可支付。

如 \(\ell\mid u\)，按分母是否含 \(\ell\) 分解，\(K_P=D_{\ell,\ell}\)，故含任何固定小素因子的点合计可去掉。若 \((u,M)=1\)，则
\(K_P=\sum_{d\mid\operatorname{rad}M}\varphi(d)^{-1}K_{P/d}^{(M)}\)。每个固定 \(d\) 用 (6) 替换成 \(K_P^{(M)}\)，系数和为 \(M/\varphi(M)\)。这证明 (1)，同时解释了为什么固定小轮的正局部归一能与原硬分母边界共同使用。

## 5. 一个只付负尾的真实输入

以下固定 \(M=30\)，写 \(c_M=\varphi(M)/M\)。在 \((u,M)=1\) 上，以 \(j=|S_P(u)|\) 分类。利用 (8)，对 \(j\le2\) 逐点有
\[
c_M^{-1}K_P^{(M)}(u)=\begin{cases}
\log P+O_M(1),&j=0,\\
(1-1/p)\log p+O_M(1),&S_P(u)=\{p\},\\
(1-1/p)(1-1/q)(\log(pq/P))_++O_M(1),&S_P(u)=\{p,q\}.
\end{cases}                                                        \tag{9}
\]
因为 (8) 的常数在 \(b=M\prod_{p\in S_P(u)}p\)、\(j\le2\) 时一致有界，可统一使用 \(A_b(Y)=(\varphi(b)/b)(\log Y)_++O_M(1)\) 对全部 \(Y>0\)。一标时实际核就是 \(A_{Mp}(P)-A_{Mp}(P/p)\ge0\)。二标时包含 \(+A_{Mpq}(P/(pq))\)，所以主项正是 \((\log(pq/P))_+\)。对固定 \(j\le2\)，模型概率 \(O((1+\log\log P)^j/\log P)\)，由 \(\prod_{p\le P}(1-\omega_p)\asymp1/\log P\) 及 \(\sum_{p\le P}\omega_p/(1-\omega_p)\ll1+\log\log P\)。故 (9) 的全部实际加权误差 \(O_M(X(1+\log\log P)^2/\log P+X^{1-\eta})\)。

令 \(B_+(X)\) 为在 \((u,30)=1,,j\le2\) 上乘以 \(b(u)\) 求和的 (9) 三个非负主项。令
\[
N_{30,P}(X)=\sum_{\substack{u\in I,(u,30)=1\\|S_P(u)|\ge3}} b(u)\,(K_P^{(30)}(u))_-,
\qquad x_-=\max(0,-x).
\]
其余频率自由的普通素数主弧中央带投影，至少为
\[
B_+(X)-\frac{15}{4}N_{30,P}(X)-O\left(\frac{X}{(\log P)^{1/80}}\right)+o(X).\tag{10}
\]
在恰一主频的积分中再扣三主频主项 \(\sigma H\)，恰两主频和薄带误差为 \(o(X)\)。因此若 (10) 中前两项之差达到 \(\sigma H-o(X)\)，就得到这一中央带的单侧下界 \(-o(X)\)。旧的整条带 \(o(X)\) 需要控制正负两侧的带符号行误差。式 (10) 对新增正标签质量和负尾分别只要求下界和上界。此推导仍使用同一个 \(u\) 的真实差六素数乘积，并保留两支各自的原窗口。若仅能证明前两项之差 \(\ge\delta X\)，由上面的真素对二次矩仍可直接推出 \(\gg_\delta X/(\log^2 X\log P)\) 个原窗真差六对。它们还需要共同 \(u\) 和左陈条件才能成为冻结目标的见证。[其它混合区与主盒归一](MajorBoxNormalization.md)

至少三标的负尾在局部模型中确实有常数量级，不能只由 (3) 的模型上界判成 \(o(X)\)。例如要求 \((u,M)=1\)，恰有三个 \(p_1,p_2,p_3\le P\) 整除 \(u\)，且全部在 \([P^{13/25},P^{11/20}]\)。所有二标乘积都 \(>P\)。精确除数式和 (8) 给
\[
K_P^{(M)}(u)=\frac{\varphi(Mp_1p_2p_3)}{Mp_1p_2p_3}
 \left(-2+\sum_{i=1}^3 \frac{\log p_i}{\log P}\right)\log P+O_M(1)
 \le -c'_M\log P
\]
对某个 \(c'_M>0\) 最终成立。该事件在 (2) 中概率 \(\asymp_M1/\log P\)，因为未标记的积为 \(\asymp1/\log P\)，而三个区间内有序互异素数的倒数型权和由 Mertens 趋于正数 \((\log(55/52))^3\)。因此即使去掉 2、3、5，并且把一标、二标全部支付，真素对在三标负域上的实际质量仍是一个需要新相关性控制的量。此处的事件下界适用于局部概率模型。

本文为纸面估计。原 Lean 投影等式、有限符号反例和正质量到支持计数的形式化入口见 [Chen39OneMajorProjection](source/Chen39OneMajorProjection.lean)。
