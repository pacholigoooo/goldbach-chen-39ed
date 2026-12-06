# 固定差六中央半素数的约分分母与原窗例外

## 定理与量纲

固定 \(W=1050\) 的一个可行目标行及对应右行 \(b\)。令 \(I=(\lfloor5X/6\rfloor,\lfloor7X/8\rfloor]\)，\(W_X=(X+\lfloor X/2\rfloor,2X]\)，\(t=q+6,\ v=q+2\)。困难行 \(u=(q+8)/5\)，普通行 \(u=q+8\)。用总因子数 21 行的实际右库 \(R\) 指示如下条件。\(q\in I,\ q\equiv b\bmod W\) 为真素数，右四式全积平方自由，两伴随 \(v,u\) 各至多有 12 枚素因子且合计至多 21 枚，粗截止均为 \(X^{.0045}\)。\(t\) 为真素或 \(t=rs\)，后者的 \(r<s\) 为真素且 \(X^{.092}<r<X^{.49998}\)。保留原右低筛。每次都先冻结该右行，目标依赖的左筛放在下述卷积中。[原行及其有理下界](evening-1202/TotalCompanionOrder.md)

写 \(L=\log X,\ L_2=\log L,\ L_3=\log L_2\)。对充分大的 \(X\)，取
\[
 Y=\exp(20L_2^2/L_3),\quad D=\lfloor\sqrt X\rfloor,\quad Z=\lfloor X^\kappa\rfloor,
 \quad P=\prod_{7<\ell\le Z}\ell .
\]
\(\kappa>0\) 是固定的充分小常数。任取实或复右权 \(B\)，满足 \(|B(q)|\le R(q)\)。这包括真实中央权 \(C(q)=h(r)R(q)\mathbf1_{t=rs}\)，其中 \(0\le h\le1\) 可逐箱预先选定，也包括 \(R(q)\mu(t)\)、真素右库及其带原题实际伴随掩码的版本。下文使用计数单位。对数权可乘 \(\log q/\log X\)，仍满足同一假设。按 \(\log q\) 计的阈值整体乘以 \(\log X\)。

取平方自由支撑上的实数 \(|\lambda_d|\le1\)，其中 \(d\mid P,\ d\le D\)。定义
\[
 L_\lambda(m)=\sum_{d\mid m(m+2)}\lambda_d,\qquad
 S_B(n)=\sum_q B(q)L_\lambda(n-q).
\]
令 \(S_{B,\le Y}\) 为下节精确有限展开中约分分母 \(k\le Y\) 的部分。对任意固定 \(\tau>0\)，一致于 \(B\)，有无条件估计
\[
 \#\{n\in W_X:|S_B(n)-S_{B,\le Y}(n)|>\tau X/L^6\}
 \ll_{\tau,\kappa} L^{14}. \tag{1}
\]
相同的上下界 \(Y<k\le D\)、相同的计数阈值，使用第三节构造的左粗筛下权可得
\[
 \#\{n\in W_X:|S_B(n)-S_{B,\le Y}(n)|>\tau X/L^6\}
 \ll_{\tau,\kappa} L^6. \tag{2}
\]
两个结论同时允许给定的 \(B\) 随 \(X\) 改变。它们针对同一个 \(n-q,n-q+2\) 的左粗筛权。每个被计入的中央项已保留同一 \(q=rs-6\) 为真素及两条真实伴随。真陈左端要在获得相对粗供给后使用已有转移。把任意依赖 \(n\) 的真左陈指示塞入 \(B(q)\) 会改变定理的假设。

在 \(Y_C=\exp(C L_2^2/L_3)\) 处也可截断。式 (1) 对每个固定 \(C>12\) 成立，式 (2) 对每个固定 **\(C>4\)** 成立；例如专用下权可直接取 \(C=5\)。下文给出筛系数逐块估计及常数的来源。

## 两个左禁根的精确相关

设 \(H_k=\{x\bmod k:x(x+2)=0\bmod k\}\)，\(e(x)=\exp(2\pi i x)\)，\(s_k(j)=\sum_{x\in H_k}e(-jx/k)\)，\(\widehat B(\alpha)=\sum_q B(q)e(-q\alpha)\)。每个 \(H_k\) 的根在 \(H_{km}\) 中有 \(2^{\omega(m)}\) 个提升，故原物理卷积精确为
\[
 S_B(n)=\sum_{\substack{k\mid P\\k\le D}}\ \sum_{j\bmod k}^{*}
   a_ks_k(j)\widehat B(j/k)e(jn/k),\qquad
 a_k=\frac1k\sum_{\substack{m\le D/k\\km\mid P}}\frac{\lambda_{km}2^{\omega(m)}}m .
\]
\(k=1\) 只含 \(0/1\)。由 \(2^{\omega(m)}\le d(m)\) 得 \(|a_k|\ll L^2/k\)。记
\[
 G(h)=\sum_{Y<k\le D,\ k\mid P}|a_k|^2
       \sum_{j\bmod k}^{*}|s_k(j)|^2e(jh/k).
\]
用 \(c_\ell(h)=\ell\mathbf1_{\ell\mid h}-1\) 表示素模 Ramanujan 和。CRT 将内和分为素因子乘积，每个素数的因子精确为
\[
 T_\ell(h)=2c_\ell(h)+c_\ell(h+2)+c_\ell(h-2).
\]
在 \(h=0\) 时 \(T_\ell(0)=2\ell-4\)，所以 \(G(0)\ll L^4\sum_{k\le D}2^{\omega(k)}/k\ll L^6\)。另有 \(|G(\pm2)|\le G(0)\)。

对 \(h\ne0,\pm2,\ |h|\le2X\)，令 \(g=|h(h-2)(h+2)|\)。在 \(\ell\nmid g\) 时 \(T_\ell=-4\)；在 \(\ell\mid g\) 时 \(|T_\ell|\le2\ell\)。取 \(\sigma=0.9L_3/L_2\)，最终 \(0<\sigma<1/2\)。从 \(1_{k>Y}\le(k/Y)^\sigma\) 得
\[
 |G(h)|\ll L^4Y^{-\sigma}
 \prod_\ell(1+4/\ell^{2-\sigma})
 \prod_{\ell\mid g}(1+2/\ell^{1-\sigma})
 \le L^{-14+o(1)}. \tag{3}
\]
第一乘积一致有界。第二乘积的对数为 \(o(L_2)\)。对 \(\ell\le L^{1.05}\) 用 \(\ell^\sigma\le L_2^{.945}\) 和 \(\sum_{\ell\le L^{1.05}}\ell^{-1}=O(\log L_2)\)。更大的因子有 \(O(L/L_2)\) 枚，每枚对倒数和贡献 \(O(L^{-1.05}L_2^{.945})\)，因为 \(g\ll X^3\)。又 \(Y^{-\sigma}=L^{-18}\)。这些界对物理差 \(h\) 一致。这里保留的是根相位的带符号素模和；先对每个 \(j\) 取绝对值就失去式 (3)。

对任意 \(E\subset W_X\)，记 \(H=|E|\) 并取 \(|z_n|=1\)。精确展开平方得
\[
 \sum_{\substack{Y<k\le D\\k\mid P}}\sum_j^* |a_ks_k(j)|^2
      \left|\sum_{n\in E}z_ne(jn/k)\right|^2
 \le 3H G(0)+H^2L^{-14+o(1)}. \tag{4}
\]
在同一目标轮类内，差为 \(\pm2\) 的项甚至为空。四个实际右粗根给 \(\sum_q|B(q)|^2\ll X/L^4\)。为见此，在整数 \(q\) 上对 \(0,-2,-6,-8\) 四个根作通常上筛，各根在 \(\ell>7\) 互异；截止可取小于 \(.0045\) 的足够小固定正幂。也可用下节的块上权，素模根数改为 4，筛模总级取 \(X^{1/3}\)，逐同余类的端点误差合计为 \(O(\sum_{d\le X^{1/3}}4^{\omega(d)})=o(X/L^4)\)。

分母至多 \(D\) 的既约分数间距至少为 \(D^{-2}\)。加法大筛给 \(\sum_{k\le D,j}^*|\widehat B(j/k)|^2\ll(X+D^2)\sum_q|B(q)|^2\ll X^2/L^4\)。让 \(E\) 为阈值外的目标，以 \(z_n\) 对齐各误差的相位。一次 Cauchy–Schwarz 和 (4) 给
\[
 (\tau H X/L^6)^2\ll (X^2/L^4)
        \big(3H G(0)+H^2 L^{-14+o(1)}\big). \tag{5}
\]
吸收右侧二次项即得 \(H\ll_\tau L^8G(0)\)。这证明 (1)，也说明改进对角界在例外数中节约多少。[Montgomery–Vaughan 的加法大筛](https://www.cambridge.org/core/journals/mathematika/article/abs/large-sieve/2B0269C6D6662EED351C6C06AA8D62ED)

## 点态下权的平方均值

将素数 \(\ell>7\) 分入 \((z_{i+1},z_i]\)，其中 \(z_i=Z^{2^{-i}}\)。从最大块取 \(i=0\)，略去空块。写 \(N_i\) 为该块命中 \(m(m+2)\) 的素数个数，\(b_i=b_0+i\)，并令
\[
 U_i=\sum_{j=0}^{2b_i}(-1)^j\binom{N_i}j,\quad
 D_i=\binom{N_i}{2b_i+1},\qquad
 L_\lambda=\prod_i U_i-\sum_i D_i\prod_{j\ne i}U_j .
\]
当 \(N_i=0\) 时 \(U_i=1,D_i=0\)；当 \(N_i>0\) 时 \(0\le U_i=\binom{N_i-1}{2b_i}\le D_i\)。因此 \(L_\lambda\le\mathbf1_{(m(m+2),P)=1}\)。展开后一个模数的各块计数唯一，故 \(\lambda_d\in\{0,\mu(d)\}\)。每块至多 \(2b_i+1\) 个标签，\(\log d\le(4b_0+6)\log Z\)。先取足够大的固定 \(b_0\)，再取 \((4b_0+6)\kappa<1/2\)。

在 CRT 均匀整数上，各素数的命中是独立 Bernoulli 变量，均值为 \(2/\ell\)。以下论证同时适用于独立模型 \(g_\ell\le 2/(\ell-4)\)。每块 \(\sum_{\ell}g_\ell\le C\)，且 \(V_i=\prod_{\ell}(1-g_\ell)\) 有一致正下界。因 \(D_i^2\le 8^{N_i}2^{-(2b_i+1)}\) 且 \(\mathbb E8^{N_i}\le e^{7C}\)，可取 \(\epsilon_i\ll2^{-2b_i}\) 使
\[
 \mathbb E D_i^2\le V_i\epsilon_i,\qquad
 \mathbb E U_i^2\le V_i(1+\epsilon_i).
\]
用分块独立性和平方范数的三角不等式，得到 \(\mathbb E|L_\lambda|^2\ll\prod_iV_i\)。同样，\(\mathbb E D_i/V_i\ll \sqrt{\epsilon_i}\)，\(\mathbb E U_i/V_i\le1+O(\sqrt{\epsilon_i})\)；上调固定 \(b_0\)，则 \(\mathbb E L_\lambda\ge\tfrac12\prod_iV_i\)。取 CRT 均匀模型并在整周期用 Parseval，
\[
 G(0)\le\sum_{k\mid P,\ k\le D}\sum_j^*|a_ks_k(j)|^2
 =\mathbb E_{\mathrm{CRT}}|L_\lambda|^2
 \ll\prod_{7<\ell\le Z}(1-2/\ell)\ll_\kappa L^{-2}.
\]
代入 (5) 就是 (2)。构造与证明均不需要枚举全周期。

### 指定素因子后的筛系数

在各素数的命中指示 \(x_\ell\) 上，\(L_\lambda\) 是多重线性多项式。令 \(K\) 为 \(k\mid P\) 的素因子集。对所有 \(\ell\in K\) 先取一次差分 \(f|_{x_\ell=1}-f|_{x_\ell=0}\)，其余变量按 \(2/\ell\) 独立取平均。从单项式展开得到精确等式
\[
 k a_k=\mathbb E_{\ell\notin K}\Delta_K L_\lambda .
\]
若 \(K\) 命中第 \(i\) 块，该块 \(U_i\) 或 \(D_i\) 的差分期望的绝对值均至多 \(\prod_{\ell\text{ 在该块}}(1+2/\ell)\)。这是因为每个单项式系数的绝对值至多 1，指定的素数从单项式中删除，留下互异的单项式。每块的素数倒数和一致有界，且 \(V_i\) 一致有正下界。因此该界至多 \(A V_i\)，其中 \(A\) 与 \(k,i,X\) 无关。在 \(K\) 未命中的块，原估计仍给 \(\mathbb E U_i\le V_i(1+O(2^{-b_i}))\) 及 \(\mathbb E D_i\ll V_i2^{-b_i}\)。

设有 \(j\) 个块命中 \(K\)。在 \(\sum_iD_i\prod_{h\ne i}U_h\) 中，命中块的 \(j\) 项各至多为 \(O(A^j\prod V_i)\)；其余项对 \(2^{-b_i}\) 求和。再计入 \(\prod U_i\)，用 \(j\le\omega(k)\) 并放大常数 \(A_1\)，得到对整个支撑的一致界
\[
 |a_k|\ll_\kappa \frac{A_1^{\omega(k)}}{k L^2}. \tag{5a}
\]
这是对专用下权的系数做计算，不需要真实右库的分布假设。代入非对角 Gram 和，将式 (3) 的外因子 \(L^4\) 换为 \(L^{-4}\)，两个欧拉乘积中固定常数 4 和 2 乘以 \(A_1^2\)。任取固定 \(0<\alpha<1\)，令 \(\sigma=\alpha L_3/L_2\)。在 \(L^{1+\epsilon}\) 处分割，取 \(\epsilon>0\) 使 \(\alpha(1+\epsilon)<1\)，同样得到例外素数乘积为 \(L^{o(1)}\)。于是 \(Y_C\) 上方的非对角界为 \(L^{-4-\alpha C+o(1)}\)。对每个 \(C>4\) 可取 \(\alpha C>4\)，这在式 (5) 中是 \(o(L^{-8})\)，足以吸收二次项。一般 \(|\lambda_d|\le1\) 时，原系数界给 \(L^{4-\alpha C+o(1)}\)，相应地 \(C>12\) 足够。

## 零频、同点真素和切换账

令 \(R_{\mathbb P}(q)=R(q)\mathbf1_{t\ {\rm prime}}\)。平方自由且 \(t\in P_2\) 给出 \(R_{\mathbb P}=(R-R\mu(t))/2\) 的逐点等式。以下是明确的**未证充分不等式**。对每个充分大的 \(X\) 及每个固定原轮行，除一个目标集 \(E_0(X)\) 外，若有固定 \(\gamma>0\) 使
\[
 S_{R,\le Y}(n)-S_{R\mu(t),\le Y}(n)\ \ge\ 4\gamma X V_6(n,Z), \tag{6}
\]
则用同一组下权，除 \(E_0\) 和另外 \(O_{\gamma,\kappa}(L^6)\) 个目标外有 \(S_{R_{\mathbb P}}(n)\ge\gamma X V_6(n,Z)\)。这里 \(V_6(n,Z)\) 是原六根低密度，\(V_6(n,Z)\gg L^{-6}\) 使 (2) 可用于这个阈值。逐点下权和 \(R_{\mathbb P}\ge0\) 给实际左粗供给。按轮冻结真素右库后使用已有转移，另有 \(O(X^{1-\rho_{\rm left}})\) 个例外，转移后同一个 \(q\) 同时保留真陈左端和真素 \(q+6\)。要得到 39ed，可将 \(R\) 在公式 (6) 两边同时收紧为 \(\Omega(v)\le2\) 且困难行 \(u\) 素、普通行 \(\Omega(u)\le2\) 的实际右库。该更窄右库的 (6) 也未证。[原窗的粗供给转移](../../tools/Chen39DHRSevenTransfer.lean)

\(S_{R_{\mathbb P}}\) 的零频是 \(a_1\sum_q R_{\mathbb P}(q)\)，(6) 左边的零频等于它的两倍。中央分支保留 \(q=rs-6\) 的真实素性。在 \(t=rs\) 内 \(\mu(t)=+1\)，式 (3) 的节约来自目标方向的根相位。两次用同一线性算子，则每个分母上半素部分在 \(R-R\mu(t)\) 中系数为零。同一份旧正分数在真实半素点上仅有 \(h(r)=1/2\)（\(r\le X^{.302}\)）或 1，其正系数已被计入总因子数 21 行的净量 \(>.000299070213\,M_n\)。这笔低粗、对数加权的旧净量只给“真素加带半标记的半素”下界，不能充作 (6) 中已经删除半素的主项。式 (6) 只用一次相同的真实右权差，不另加旧筛净量。

也可用比 (6) 强、便于与算术分布定理比较的假设。令 \(F=R_{\mathbb P}\) 或再带上真实终伴随，\(N=\sum F\)，\(\nu_d\) 为在每个 \(\ell\mid d\) 避开 \(0,-2,-6,-8\) 的约化 CRT 均匀分布。以下两条到上述 \(Y\) 即足够：
\[
 N\gg X V_4(Z),\qquad
 \sum_{\substack{d\mid P\\d\le Y}} 2^{\omega(d)}
       \max_b\left|\sum_{q\equiv b(d)}F(q)-N\nu_d(b)\right|
       \ll N/L^{10}.
\]
原低分母比较的误差为 \(O(N/L^6)\)。其 CRT 模型尾中，碰撞素数只整除原目标的一个 \(O(X^8)\) 非零整数。以本页 (3) 的同一 \(\sigma\) 取 Rankin 上界，模型尾为 \(N L^2Y^{-\sigma}L^{o(1)}=o(N/L^2)\)。块下权在模型根率 \(g_\ell=(2-v_\ell(n))/(\ell-4)\) 上至少取得期望欧拉积的一半。因 \(N\gg XV_4\)，可选 \(\gamma>0\) 满足 (6)。关于真实 \(N\) 以及这种短分母分布的假设仍须独立证明。[原 CRT 模型与低分母比较](bilinear-part/RightLowAPCriterion.md)

固定同一轮行时，\(p=n-q\) 在 \(5X/8+O(1)\) 与 \(7X/6+O(1)\) 之间，\(p,q\) 均落在左转移使用的 \((\lfloor3X/5\rfloor,2\lfloor3X/5\rfloor]\)。\(2,3,5,7\) 处的左根已由轮处理。取 \(F(X,Z)\) 为附加相应 \(Z\) 右粗条件的实际右库，即满足转移对各 \(w\le Z\) 的清洁要求。在 (6) 的好目标子集上应用转移，有限轮行取例外集的并。关于总阶 21 真实零频、逐模下界及一种仅需实际小素数存量的替代条件，见[真实右库与高段条件协方差](Chen39ActualSmallPrimeSupply.md)。

## 有限复算

在本目录运行以下命令即可用 Python 标准库复算。

~~~powershell
python -S -B CheckChen39CentralTargetGram.py
~~~

逐个核对了 1,136 个核恒等式。在整个 46,189 点周期上，点态下权的精确二阶矩为 \(25261/46189\)，与 Fourier 平方和相同。在 \(X=10^7,\ q\equiv347\bmod1050\) 的原右窗，实际右库有 27 个真素端和 49 个半素端。十个原目标各在三个截断上核对 \(S_R-S_{R\mu}=2S_{R_{\mathbb P}}\)，共 30 次。[复算程序](CheckChen39CentralTargetGram.py)
