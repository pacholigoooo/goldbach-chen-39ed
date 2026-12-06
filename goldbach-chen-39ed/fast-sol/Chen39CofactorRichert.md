# 强制五分支保留真素余因子的 \(P_3\) 下界

设 \(n\in\mathrm{ChenPowerRows.window}(X)\) 且 \(n\equiv 1,4\pmod5\)。对所有充分大的 \(X\)，每个这样的 \(n\) 都有 \(\gg X/\log^6X\) 个不同的
\[
 u\in J_X=(\lfloor X/6\rfloor,\lfloor7X/40\rfloor]\cap\mathbb N,\qquad
 u\equiv11\pmod{30},
\]
使 \(u\) 为素，且令 \(q=5u-8,\ p=n-q,\ t=q+6=5u-2\)，则 \(p,q\) 都在原物理盒，\(q+8=5u\)，\(\Omega(t)\le3\)，并且 \(p,p+2,q,q+2\) 的所有素因子都大于 \(X^{1/500000}\)。常数对 \(n\) 一致。还可要求六式乘积 \(p(p+2)q(q+2)t(q+8)\) 平方自由。下面的推导用到外部线性筛，Lean 文件核验其中的 Richert 点态扣项、参数余量、块尾常数及点态混合不等式。

## 真素权、共同小筛和余项

取 \(\eta=1/500000,\ a=23/200,\ b=17/50,\ \theta=23/50\)，设 \(z_0=X^\eta,\ z=X^a,\ y=X^b\)。五式为 \(q,q+2,t,p,p+2\)，其乘积记作 \(G_n(u)\)。轮模 \(30\) 自动处理 \(2,3,5\)；模 \(7\) 的六个单位类中至多有五个禁类，可固定一个好类。最终在模 \(210\) 的单个约化类上用真素权 \(\Lambda_{\mathbb P}(u)=1_{\{u\text{ 为素}\}}\log u\)。该类可随 \(n\) 变化，但所有误差常数一致。令 \(M_0=\#J_X/\varphi(210)\)。 [物理盒和模数遮罩](Chen39CofactorPrimeSieve.lean#L17) · [单类 CRT](Chen39CofactorPrimeSieve.lean#L132)

在 \(11\le\ell\le z_0\) 的素数处，同筛五式。真素 \(u\) 处在单位类，故局部密度 \(g_0(\ell)=\rho_n(\ell)/(\ell-1)\le5/(\ell-1)\le6/\ell\)，此处 \(\rho_n\) 只数单位类根。在 \(\ell>z_0\) 处只筛 \(t\)，局部密度 \(g_1(\ell)=1/(\ell-1)\)，因为 \(5u=2\bmod\ell\) 只有一个单位类解。

设 \(I_0(u)\) 是小筛存活指示。按项目六根 Brun 筛的 Farey 块分割，删去小于 \(11\) 的素数。设 \(U_j\) 为第 \(j\) 块的偶截断上界，\(V_j\) 为其下一个无符号次项。以
\[
 U_0=\prod_j U_j,\qquad
 \Delta=\sum_j V_j\prod_{i\ne j}U_i
\]
得到 \(U_0-\Delta\le I_0\le U_0\) 与 \(U_0,\Delta\ge0\)。这里使用乘积差的望远镜展开，以及每块的 \(0\le I_j\le U_j,\ U_j-I_j\le V_j\)。同一多项式的各项都是互异平方自由除数，系数绝对值为 \(1\)。每个修正项恰有一块达到奇数阶，其他块至多达到各自偶数阶，因此修正项间也没有除数重复。使用项目的级数 \(256\) 后，所用 \(d_0\) 至多 \(z_0^{8(256+2)}\le X^{1/200}\)。

以 \(g_0\) 逐素数独立取均值得 \(U_0^*,\Delta^*\)，并记 \(V_0=\prod_{11\le\ell\le z_0}(1-g_0(\ell))\)。项目六根尾项证明中，同块 \(\sum g_0\le24,\ g_0\le4/5\)；相对尾和界在证明过程为 \(\varepsilon_0=e^{168}/2^{512}<1/1000\)。于是
\[
 U_0^*\ge V_0,\qquad
 \Delta^*\le V_0\varepsilon_0e^{\varepsilon_0}<V_0/250.
\]
同时，由 Mertens 与 \((1-5/(\ell-1))/(1-1/\ell)^5=1+O(\ell^{-2})\) 得 \(V_0\gg(\log z_0)^{-5}\)。 [项目 Farey 分块及尾项](../ChenSixRoughWindow.lean#L29) · [Lean 尾项常数](Chen39CofactorRichert.lean)

所有小筛除数同大筛除数互质。对大筛除数 \(d_1\)（扣项内含指定的 \(r\)），CRT 给每个 \(m=d_0d_1\) 的至多 \(5^{\omega(m)}\) 个约化类，主项按 \(g_0\) 和 \(g_1\) 相乘。只需 \(d_1\le X^\theta\)，故 \(m\le X^{93/200}\)，且 \(210m\le\lfloor X/6\rfloor^{19/40}\) 最终成立。项目的双端点 BV 加真素权修正可给
\[
 \sum_m |R_n(m)|\ll_B X(\log X)^{-B}
\]
对任意固定 \(B>0\)。具体地，以 \(E\) 表示单端点误差，Cauchy--Schwarz 将 \(\sum_m 5^{\omega(m)} E(210m)\) 分成 \((\sum E)^{1/2}(\sum 25^{\omega(m)}E)^{1/2}\)。点态 \(E(210m)\ll X\log X\,2^{\omega(m)}/m\)，后者平方和内的和由 \(\sum_{m\le X}\tau_{50}(m)/m\le(1+\log X)^{50}\) 控制，前者可用任意对数节省的 BV。真素权与 \(\psi\) 的差按 \(O(\sqrt X\log X)\) 乘上 \(\sum_{m\le X^{93/200}} 5^{\omega(m)}\ll X^{93/200}(1+\log X)^4\)。扣项求和时一个 \(m\) 至多包含四个 \(r\ge X^{23/200}\)，同一个 \(m\) 的剩余项至多重计四次。 [官仓 BV 声明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/RoughFifthMass.lean#L43576) · [真实素权单类误差](Chen39CofactorPrimeSieve.lean#L193)

## 线性筛扣项

大筛排除 \(z_0<\ell<z\) 整除 \(t\) 的素数。令 \(V_1=\prod_{z_0<\ell<z}(1-g_1(\ell))\)，由 Mertens 有 \(V_1\asymp\log z_0/\log z\asymp1\)。用非负序列 \(\Lambda_{\mathbb P}U_0\) 和 \(\Lambda_{\mathbb P}\Delta\) 分别做下筛与上筛。可把序列按 \(t\) 除掉所有小素数的部分后重新索引，低素数处密度为零，从而满足引用结果对全部平方自由模数的条件。外部线性筛用的区间积条件对 \(g_1\) 来自 Mertens 与逐素数 \(1-1/(\ell-1)=(1-1/\ell)(1+O(\ell^{-2}))\)；删掉素数只降低所需的逆积。未扣项的模型质量分别为 \(M_0 U_0^*,M_0\Delta^*\)，筛深 \(s=\theta/a=4\)。若 \(\Delta\) 的模型质量小到不足以将余项写成相对 \(O(\log^{-100}X)\)，则直接用 \(d=1\) 的未筛总质量，其大小为 \(O_B(X/\log^B X)\)；模型质量小于 \(1\) 的情形也一样。 [线性筛的定义、公式与引理](https://arxiv.org/html/2405.19063#S2.SS3)

取
\[
 W(t)=1-\sum_{\substack{z\le r<y\\r\ \mathrm{素},\ r\mid t}}
           \left(1-\frac{\log r}{\log y}\right).
\]
由 \(I_0\ge U_0-\Delta\) 及 \(I_0\le U_0\)，有符号筛和可从下方控制为 \(U_0\) 的未扣项下界减 \(\Delta\) 的未扣项上界，再减各 \(r\mid t\) 下 \(U_0\) 的扣项上界。扣项时从索引中的大素数部分另去除 \(r\) 的所有次幂，模型质量为 \(M_r=M_0 U_0^*/(r-1)\)，余下大素数处仍用 \(g_1\)。设 \(E_r\) 为这一项所用余项绝对值的和。对 \(E_r>M_r/(\log X)^{100}\) 的 \(r\)，未筛总质量至多 \(M_r+E_r\)，由上面的至多四次重计，合在一起可并入 \(O_B(X/\log^B X)\)。每个 \(M_r\gg X^{1-b}/\log^5X\) 最终大于 \(1\)。

把 \([a,b]\) 均匀划为 \(2000\) 个区间 \([\beta_i,\beta_{i+1})\)。当 \(\log r/\log X\) 位于第 \(i\) 区间时，给扣项固定筛级 \(X^{\theta-\beta_{i+1}}\)，这样 \(d_0 r d_1\) 始终在上述余项范围内，且外部筛所用筛级指数只有有限个。此时 \(s_r=(\theta-\beta_{i+1})/a\in[24/23,3]\)，故 \(F(s_r)=2e^\gamma/s_r\)。以 \(e^\gamma/2\) 归一化，\(f(4)\) 的系数为 \(\log3\)。素数倒数带和经 PNT 部分求和转为 \(d\beta/\beta\)，故连续扣项系数为
\[
 B=\int_a^b(1-\beta/b)\frac{\theta}{\beta(\theta-\beta)}\,d\beta
   =\log(68/23)-(6/17)\log(23/8).
\]
每个区间以右端替代 \(\theta/(\theta-\beta)\)，额外系数小于 \(1/100\)，因为该因子的导数小于 \(32\)，区间长为 \((b-a)/2000\) 且 \(\int_a^b(1-\beta/b)d\beta/\beta<\log3<2\)。\(4F(4)=2e^\gamma+\int_3^4 f(s-1)\,ds\) 且 \(f\le e^\gamma\) 于 \([2,3]\)，所以 \(F(4)/(e^\gamma/2)\le3/2\)。因此 \(U_0\) 的主项扣去所有 \(r\) 仍至少有归一化系数 \(\log3-B-1/100>3/17-1/100\)，再扣 \(\Delta\) 的至多 \(3/(2\cdot250)\) 倍 \(V_0\)，获得固定净余量。这里 \(68/23<3,\ \log(23/8)\ge1/2\)。故有符号真素权质量 \(\gg M_0V_0V_1\gg X/(\log X)^5\)。 [线性筛函数](https://arxiv.org/html/2405.19063#S2.SS3) · [Lean 显式参数余量](Chen39CofactorRichert.lean)

剔除六式全积含平方因子的候选，最多损失 \(O((X/z_0+\sqrt X)\log X)\) 正质量。单式平方因子 \(\ell^2\) 只占模 \(\ell^2\) 的一类，\(\ell>z_0\)；两式共享大素因子时该素数整除消去 \(u\) 的某个非零常数，每个常数只有 \(O(1)\) 个大于 \(z_0\) 的素因子。\(u\) 自身若同时整除伴式，也只可能整除其非零常数项，因 \(u\asymp X\) 共删 \(O(1)\) 个。\(q+8=5u\) 多出的 \(5\) 在五式中皆已排除。用 \(W\le1\) 即得正质量损失估计。筛后平方自由的 \(t\) 所有素因子至少为 \(z\)，若有四个或更多，则扣项至少 \(4-\log t/\log y\ge4-50/17=18/17\)，因 \(0<t\le X\)。所以 \(W(t)>0\) 只发生在 \(\Omega(t)\le3\)。每个候选的正贡献至多 \(\log X\)，总结即 \(\gg X/\log^6X\) 个真素 \(u\)。

## 平移到同一个真陈左端库存

每个充分大的 \(X\) 先在任一硬目标 \(n_0\) 上选一个上述 \(u\)。固定这个 \(u\) 和 \(q=5u-8\)，令 \(p\) 遍历 \(\mathrm{rightClassChens}(\lfloor X/2\rfloor,30,a)\)，其中 \(a=17,29\)。\(n=p+q\) 逐一落在原窗，两行分别得到 \(n\equiv4,16\bmod30\)，且每行有 \(\gg X/\log^2X\) 个不同的 \(n\)。此处 \(q,q+2\) 的粗糙条件、\(\Omega(q+6)\le3\) 和 \(q+8=5u\) 全部在同一个固定 \(q\) 上保留。Lean 的成员及计数接口将选 \(u\) 和平移分开。 [Lean 平移及计数](Chen39CofactorLeft.lean)

\(\mathrm{rightClassChens}\) 的旧接口只保证 \(\mathrm{IsChen}(p)\)，其中没有 \(p+2\) 的固定幂次粗糙度。要同时保留后者，使用已有的 \(\mathrm{box\_few\_rough\_log\_witnesses}\) 及其中的固定 \(\beta\in(0,1/262144)\)。两行同取 \(d=30,\ a=b\in\{17,29\}\)，选 \(3N<T\le7N/2,\ T\equiv2a\bmod30\)。这些 \(T\) 自动在定理的盒内，且 \(T\equiv4\bmod6\)。候选 \(T\) 有 \(\gg N\) 个，异常 \(T\) 至多 \(O(N^{1-\delta})\)，其中 \(\delta>0\) 固定。每个余下的 \(T\) 有 \(\gg N/\log^4N\) 个有序真粗陈对，一端必在严格右半窗。按 \((T,p)\mapsto(p,T-p)\) 单射计数，总数至少 \(\gg N^2/\log^4N\)，至多为右半粗真陈库存乘全块粗真陈库存的两倍。用两根 Brun 上界 \(\mathrm{clean\_pair\_card\_le}\)、\(\mathrm{twin\_density\_le}\) 取 \(w=\lfloor N^\beta\rfloor\)，全块库存至多
\[
 O\left(\frac{N+1}{\log^2(w+1)}+w^{2080}\right)
 =O\left(\frac{N}{\log^2N}\right)
\]
，因为 \(2080\beta<1\)。所以两行各自的右半固定幂次粗真陈库存都有 \(\gg N/\log^2N\) 个。 [粗真陈对的模数盒定理](../../tools/ChenRoughQuantitativeBox39.lean#L286) · [两根密度以及粗对上界](../../tools/Chen39NextPositiveSieve.lean#L101)

取 \(N=\lfloor X/2\rfloor\) 并选固定 \(0<\kappa\le\min\{\eta,\beta/2\}\)，则 \(X^\kappa\le N^\beta\) 最终成立，左右伴式使用同一个 \(X^\kappa\) 截断。若还要求六式全积平方自由，先在上一节的结果中取右四式全积平方自由的同一个 \(q\)。由于 \(p\) 是真陈，若 \(p+2\) 有重复素因子就必等于一个素数平方，共 \(O(\sqrt X)\) 个 \(p\)。\(p,p+2\) 互素，且由模 \(30\) 的行避开 \(5\)。其余右四式的每个素因子均大于 \(X^\kappa\)，总数 \(O_\kappa(1)\)；每个素因子与 \(p\) 或 \(p+2\) 重合只占至多两个剩余类，合计删 \(O_\kappa(X^{1-\kappa})\) 个 \(p\)。两种扣减均为 \(o(X/\log^2X)\)。所以每个充分大的 \(X\) 上两行各有 \(\gg X/\log^2X\) 个原窗目标，同时保留固定真素 \(u\)、真陈左端、\(q+6\) 为 \(P_3\)、四式共同幂次粗糙及六式全积平方自由。


## 线性多个真陈左端目标

取消右侧 Richert 小筛中的两条随目标变化的式 \(p,p+2\)，其余论证原样适用。模 \(210\) 可固定只为 \(q,q+2,t\) 避根的同一个单位类。现在 \(g_0(\ell)\le3/(\ell-1)\)，从而 \(V_0\gg(\log X)^{-3}\)。同样的 \(W>0\) 和平方自由剔除给一个与 \(n\) 无关的右库存 \(Q\)，有
\[
 |Q|\gg X/\log^4X,\qquad
 q=5u-8\in Q\ \Longrightarrow\
 u\text{ 为素},\ u\in J_X,\ u\equiv11\pmod{30},\ \Omega(q+6)\le3.
\]
每个 \(q\in Q\) 的右四式全积平方自由，\(q,q+2,q+6\) 都在 \(X^\kappa\) 处粗糙。取上一节的清洁真陈左库存 \(P\)（固定行 \(a=17\) 或 \(29\)）。它有 \(\gg X/\log^2X\) 个 \(p\)；对每个 \(q\) 删除上一节的坏 \(p\)，得到同数量级的 \(P_q\subseteq P\)。令 \(r(n)=\#\{(p,q):q\in Q,\ p\in P_q,\ p+q=n\}\)，则 \(\sum_n r(n)\gg X^2/\log^6 X\)。每个这样的 \(n\) 在原物理盒内并属于指定的硬行；每个被计对都保留 \(u\) 真素、左端真陈、右 \(P_3,P_2\) 以及六式全积平方自由。

写 \(A(h)=\#\{p:p,p+h\in P\}\)，\(B(h)=\#\{q:q,q+h\in Q\}\)。有
\[
 \sum_n r(n)^2\le |P||Q|+2\sum_{1\le h\le X} A(h) B(h).
\]
右库存同差 \(h\) 是 \(150\) 的正倍数。定义 \(H(m)=\prod_{\ell\mid m}(1-1/\ell)^{-1}\)。左边的已有四根 Brun 上界给
\[
 A(h)\ll\frac{X}{\log^4X}\prod_{s\in\{-2,0,2\}}H(h+s)^2 .
\]
右边每个 \(q,q+h\in Q\) 在 \(11\le\ell\le w=\lfloor X^\kappa\rfloor\) 处避开八个形式 \(q+t,\ q+h+t\) 的根，其中 \(t\in\{0,2,6,8\}\)。这里 \(q+8=5u\) 与平移式也粗糙，因为对应的素数 \(u\asymp X\) 且 \(\ell>5\)。八个整数移位互异，除去整除 \(\prod_{s\in\{0,\pm2,\pm4,\pm6,\pm8\}}(h+s)\) 的素数，每个 \(\ell\ge11\) 有八个不同根。令 \(R\) 为这组逐素数禁根，小于 \(11\) 的素数用空根集。

对四根和八根都可以直接应用筛基本引理。在长度 \(O(X)\) 的整数区间中，令 \(\rho(\ell)\) 是禁根数，筛素数只取 \(11\le\ell\le w\)。对平方自由的 \(d\)，CRT 给 \(\rho(d)=\prod_{\ell\mid d}\rho(\ell)\) 个类，每类计数误差至多 \(1\)，故总误差至多 \(\rho(d)\le k^{\omega(d)}\)，其中 \(k=4\) 或 \(8\)。\(\rho(\ell)\le k\) 且 \(\rho(\ell)/\ell\le8/11\)。Mertens 与 \((1-k/\ell)^{-1}=(1-1/\ell)^{-k}(1+O_k(\ell^{-2}))\) 给出维数 \(k\) 的 Iwaniec 条件，常数对 \(h\) 一致。取 \(D=X^{1/4}\)，此时 \(\log D/\log w\ge1/(4\kappa)\)，超过两种维数的固定门槛。基本引理的上筛权系数绝对值至多 \(1\)，因此总误差
\[
 \sum_{\substack{d\le D\\d\text{ 平方自由}}} k^{\omega(d)}
 \le \sum_{d\le D}\tau_k(d)
 \ll D(1+\log D)^{k-1}
 =o(X/\log^kX).
\]
由此八根上界为
\[
 B(h)\ll X\!\prod_{11\le\ell\le w}\left(1-\frac{|R(\ell)|}{\ell}\right)+o(X/\log^8X)
\]
且余项对 \(h\) 一致。四根上界以同样方式得到，或使用已有 Lean 定理。 [筛基本引理和权支撑](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf#page=206) · [Iwaniec 条件](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf#page=198)

在八根互异的素数处 \(1-8/\ell\le(1-1/\ell)^8\)，其余位点的损失由每个相撞差的 \(H\) 因子支付。用 Euler 乘积下界 \(\prod_{\ell\le w}(1-1/\ell)^{-1}\ge\log(w+1)\) 得
\[
 B(h)\ll\frac{X}{\log^8X}\prod_{s\in\{0,\pm2,\pm4,\pm6,\pm8\}} H(h+s)^8.
\]
两个隐含常数都对 \(h\) 一致。 [官仓四根区间上筛](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L32403) · [Lean 四根均匀移位上界](ChenQuadBrunOverlap.lean#L374)

对每个固定正整数 \(k\)，有 \(\sum_{m\le Y}H(m)^k\ll_k Y\)。逐素数使用 \((1-1/\ell)^{-k}\le1+(2^{k+1}-2)/\ell\)，然后展开为平方自由除数和，交换顺序，对 \(d\mid m\) 用 \(\lfloor Y/d\rfloor\le Y/d\)。余下的 Euler 乘积绝对收敛。Hölder 将上述九个 \(H(h+s)\) 因子（指数至多 \(10\)）的积平均控制为常数，只需 \(k=90\)，且正倍数 \(h\) 上 \(h+s>0\)。于是 \(\sum_h A(h)B(h)\ll X^3/\log^{12}X\)，对角项 \(O(X^2)\) 也可吸收。Cauchy--Schwarz 给 \(\#\{n:r(n)>0\}\gg X\)。两行 \(n\equiv4,16\bmod30\) 各自得到这个线性下界。 [Lean 六次矩的平方自由展开](quad-local-loss/ChenQuadLocalMean.lean#L91)


对每个硬 \(n\) 保留真陈左端，仍需控制含 \(\Lambda_{\mathbb P}(u)1_{\{\mathrm{IsChen}(n+8-5u)\}}\) 的联合模分布。若要求真陈右端，同一 \(u\) 至少须让 \(u\) 与 \(5u-8\) 同时为素。现有裸真素 BV 与单陈切换均未提供这个双线性型素数下界；两式仿射相关，也超出 Green--Tao 定理的有限复杂度假设。 [两端联合估计及切换缺项](Chen39CofactorPrimeSieve.md) · [Green–Tao 的有限复杂度假设](https://arxiv.org/abs/math/0606088)
