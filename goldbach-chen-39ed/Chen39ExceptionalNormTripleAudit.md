# 固定六的异常零三素与二次范数核对

考虑困难行的 A 支。记 \(q=5u-8\)、\(t=q+6=5u-2\)、\(v=5u-6\)。原右端要求 \(u,q,t\) 同时为真素数，且 \(\Omega(v)\le2\)。本页关于范数的计数先保留 \(u\) 的真实素性。原行的两个可行预轮为 \(u\equiv71,131\pmod{210}\)。

## 单个固定范数的无条件正量

对 \(a=71,131\) 各自成立以下两个独立估计，常数可依赖于该固定行。

\[
\begin{aligned}
\#\{u\le Z:u\text{ 素},\ u\equiv a\pmod {210},\ 5u-8=x^2+y^2\text{ 对某 }x,y\in\mathbb Z\}&\asymp Z/(\log Z)^{3/2},\\
\#\{u\le Z:u\text{ 素},\ u\equiv a\pmod {210},\ 5u-2=x^2+2y^2\text{ 对某 }x,y\in\mathbb Z\}&\asymp Z/(\log Z)^{3/2}.
\end{aligned}
\]

证明取 \((j,m)=(8,1),(2,2)\)，令
\[
P_{A,B}(x,y)=\frac{(1050x+A)^2+m(1050y+B)^2+j}{5}.
\]
选 \(A^2+mB^2+j\equiv 5a\pmod {1050}\)。相应 \((A,B)\) 可取 \((59,4),(46,41)\) 对应第一式两行，常数 701、761。第二式可取 \((15,8),(21,41)\)，常数 71、761。常数在模 210 上恒为 \(a\)，故所有值为奇数，且常数与二次项系数 \(1050^2/5\) 互素。两偏导线性独立，二次齐次部正定，因此不能分解为两个有理线性多项式。写 \(c_0=1050^2/5\)，小判别式为 \(\Delta=-4mc_0^2\)，大判别式为 \(D=\Delta j/5\ne0\)，从而 Iwaniec 定理 1(ii) 数的是互异素数值并给所需下界。把可能的 \((A,B)\bmod1050\) 完全枚举为有限族，同一条件适用于每个满足同余的多项式，所以也给上界。由上下界取足够小的固定 \(\epsilon>0\)，亦可在 \([\epsilon Z,Z]\) 保留同阶下界。[Iwaniec, 定理 1(ii)，Acta Arith. 24 (1974)](https://matwbn.icm.edu.pl/ksiazki/aa/aa24/aa2451.pdf#page=2)

对任一固定 \(Y\ge7\)，下界仍可额外要求 \(uqtv\) 避开所有 \(7<\ell\le Y\) 的素因子，并要求另一个范数通过这些素数的全部局部范数条件。对每枚 \(\ell>7\)，先取 \(u\) 的单位类，避开至多四个根。\(x^2+my^2\) 在 \(\mathbb F_\ell\) 上表示每个单位，因为分裂时是两个线性式的乘积，不分裂时是有限域范数。单位表示的梯度至少一坐标不为零，故可逐幂提升。用 CRT 选 \(A,B\)，将参数步长 1050 改成 \(1050\prod_{7<\ell\le Y}\ell\) 即可，并保留原轮。常数可依赖 \(Y\)。这个论证只给有限局部掩码，Iwaniec 定理的常数与起始尺度没有支持 \(Y=Z^c\) 的统一性。

两个范数的同点要求有真实误收。取素数 \(u=9161\equiv131\pmod {210}\)，则
\[
q=45797=214^2+1^2=41\cdot1117,\qquad t=45803=189^2+2\cdot71^2=163\cdot281.
\]
两表示均原始，两个中心仍同时合数。另对任何固定的约化素数进程 \(u\equiv a\pmod M\)，固定二次域的整范数在一般情形也无法从该有限轮推出。选一枚惰性素 \(\ell\nmid 30M\)，用 CRT 加 \(5u-j\equiv\ell\pmod{\ell^2}\)。这使 \(u\) 仍为模 \(M\ell^2\) 的单位，并由 Dirichlet 给无穷素数。惰性素在范数中的赋值必须为偶数。若另要求两个中心真实素性，便已经要求原来的固定三素相关。

## 双范数来源及缺失的真素中轴

- Iyer 定理 1.6 给 \((\psi*1)(n)(\chi_4*1)(n+h)\) 在整数中轴上的固定移位渐近。可取 \(\psi=\chi_{-8}\) 得到与两个上列范数对应的表示次数。该式没有 \(\Lambda(u)\)。定理 1.7 的高斯与 Eisenstein 组合在此行还有直接局部排斥，因为两中心均为 \(2\pmod3\)，而 \(x^2+xy+y^2\) 只取 0、1。Assing–Blomer–Li 定理 2.2 对一个移位的 \(\chi_1*\chi_2\) 给真素平均，缺第二个同时存在的范数。Bienvenu 定理 1.2 允许同式含 \(\Lambda\) 与两个范数表示次数，要求有限复杂度。本例的三个线性部分 \(1,5,5\) 同向，固定或增加一次同余亦不改变此事。[Iyer](https://arxiv.org/html/2505.23428#S1) · [Assing–Blomer–Li](https://arxiv.org/pdf/2005.13915) · [Bienvenu](https://arxiv.org/html/1511.07317#S1.SS2)
- Friedlander–Iwaniec 给出最接近的单真素双范数范例。对 \(r_2(n-2)r_2(n+2)\) 的 \(\Lambda(n)\) 权有无条件上界，正下界使用 \(A(\theta)\)，其中 \(\theta<1\) 需足够接近 1。Sedunova 2026 的定理 1–2 无条件给其平方自由中轴和平方自由 \(P_7\) 的主阶表示权，下权量级 \(\gg Z/\log Z\)。原 A 支的两端中轴 \(5u-5\) 恒有因子 5，也无法把两个高斯范数直接改取此差 6，因为两个奇数高斯范数均为 \(1\pmod4\)。[Friedlander–Iwaniec](https://projecteuclid.org/journals/acta-mathematica/volume-202/issue-1/Hyperbolic-prime-number-theorem/10.1007/s11511-009-0033-z.pdf#page=1) · [Sedunova, 定理 1–2 及引言](https://arxiv.org/html/2609.28200#S1)
- 对真素 \(u\) 同时筛去两个中心各自的惰性素，\(\ell\nmid30\) 的两个坏根相异且均为单位，局部损失
  \[
  \frac{\mathbf1_{\chi_{-4}(\ell)=-1}+\mathbf1_{\chi_{-8}(\ell)=-1}}{\ell-1}.
  \]
  这两组半维合成一维。只用通常 BV 时齐次筛除到 \(\sqrt Z\) 的层级比约为 1，低于线性下筛正端点 2。范数本身允许偶数赋值，而且可能用奇偶互补缩短筛区，这个简单线性下筛障碍只针对直接筛惰性素的做法。Nath–Xie 的无条件定理 1.1 同时保住一枚真素、一个高斯范数及第三式 \(\Omega\le9\)，没有两个范数。其 Remark 1.1 即使代入所述 EH 版本也只给第三式 \(\Omega\le3\)。[Nath–Xie](https://arxiv.org/html/2501.16723#S1.SS1)

## 原仿射线上两个真整范数与平方自由中轴 P₇

令 \(r_1(q)=\#\{(x,y):x^2+y^2=q\}\)、\(r_2(t)=\#\{(x,y):x^2+2y^2=t\}\)。在 \(Z/2<u\le Z\)、\(u\equiv a\pmod{210}\)、\(u\equiv1\pmod8\) 的每个 \(a\in\{71,131\}\) 上，有无条件估计
\[
\sum_{\substack{Z/2<u\le Z,\ u\equiv a\ (210),\ u\equiv1\ (8)\\ \mu^2(u)=1,\ \Omega(u)\le7\\ P^-(u)>Z^{\alpha/4}}}r_1(5u-8)r_2(5u-2)\gg Z/\log Z \qquad (\alpha<1/6\text{ 为足够接近 }1/6\text{ 的固定值}).
\tag{1}
\]
由 Cauchy、\(r_i(n)\ll\tau(n)\) 及 \(\sum_{n\le5Z}\tau(n)^4\ll Z(\log Z)^{15}\)，此处至少有 \(\gg Z/(\log Z)^{17}\) 个互异中轴，两个实际中心同时满足其整范数。这里根号级除数只展开一条，另一条保留表示函数进程估计。

**进程计数。** 写 \(B=4200\)、\(\chi=\chi_{-8}\)、\(\psi=\chi_{-4}\)。令 \(A(u)=r_1(5u-8)r_2(5u-2)\) 在上述窗口和固定行上成立，其余取 0。固定行对 \(u\) 的模是 840，对 \(q\) 的模是 \(B\)。由于 \(t\equiv3\pmod8\)，有 \(\chi(t)=1\)，且没有平方端点。故 \(r_2(t)=4\sum_{k\mid t,\ k<\sqrt{t}}\chi(k)\)。\(t\) 与 \(B\) 互素。对平方自由 \(d\) 满足 \((d,B)=1\)，若 \(d\mid u\) 及 \(k\mid t\)，便有 \((k,d)=1\)，于是 \(q\) 落在模 \(M=Bdk\) 的唯一单位类 \(b\)。三组同余分别是固定轮、\(q\equiv-8\pmod d\)、\(q\equiv-6\pmod k\)。物理端点为
\[
\max\{5Z/2-8,k^2-6\}<q\le5Z-8.
\]
对 \(q\) 用 Tolev 进程式（Iyer 式 (3.1) 原样写出）。主项是 \(\pi \eta_b(M)/M^2\) 乘物理长度，\(\eta_b(M)\) 数模 \(M\) 的高斯范数表示。误差 \(\ll Z^\epsilon((dk)^{1/2}+Z^{1/3})\)。对于 \(\ell^j\mid dk\)、\(b\) 单位，\(\eta_b(\ell^j)=\ell^j(1-\psi(\ell)/\ell)\)。固定轮的表示密度为正常数，高斯在 2 处的类是 \(5\pmod8\)，奇素部分由非退化单位表示逐幂提升。[Iyer, 式 (3.1)](https://arxiv.org/html/2505.23428#S3)

记 \(f_d(k)=1_{(k,Bd)=1}\chi(k)\prod_{\ell\mid k}(1-\psi(\ell)/\ell)\)。展开后一积为除数和，内层对带 \((k,Bd)=1\) 的固定非主字符用容斥与周期性，得 \(\sum_{k\le K}f_d(k)\ll_B \tau(d)\log(2K)\)。故 \(\sum_{k}f_d(k)/k\) 的 \(K\) 后尾为 \(O_B(\tau(d)\log(2K)/K)\)。物理长度在 \(k\le\sqrt{5Z/2-2}\) 为 \(5Z/2\)，此后单调减到 0。一次 Abel 求和可用常长 \(5Z/2\) 乘全 Euler 和，归一前误差 \(O_B(\tau(d)\sqrt Z\log Z)\)。定义
\[
\mathfrak L_d=\sum_{k\ge1}\frac{f_d(k)}k=\prod_{\ell\nmid Bd}\frac{1-\chi(\ell)\psi(\ell)/\ell^2}{1-\chi(\ell)/\ell}>0.
\]
可先分离出 \(L(1,\chi)\)，其余为绝对收敛积及有限 Euler 因子，此等式不需要对原积作绝对收敛解释。由此得到
\[
\quad g(\ell)=\frac{(1-\psi(\ell)/\ell)(1-\chi(\ell)/\ell)}{\ell(1-\chi(\ell)\psi(\ell)/\ell^2)},
\quad \sum_{d\le D}|R_d|\ll_\epsilon Z^\epsilon(Z^{3/4}D^{3/2}+Z^{5/6}D).
\tag{2}
\]
\(c_a>0\) 只依赖固定轮及 \(\mathfrak L_1\)，\(g\) 在筛模上乘法。余项来自 \(k\le\sqrt{5Z}\) 的 Tolev 误差以及上述带 \(1/d\) 的 Euler 尾，且对 \(d\le Z^\alpha\)、\(\alpha<1/6\) 有总幂省。

**同一权上的 Richert 下界。** 因 \(g(\ell)=1/\ell+O(1/\ell^2)\)，Sedunova §6 的计算仅用 (2) 的一维筛条件和幂省，适用于这条新序列。具体取 \(D=Z^\alpha\)、\(z=D^{1/4}\)、\(y=Z^{3/20}\)，对 \(u\) 的 \(z\)-粗份加权
\[
b_u=1-\tfrac34\sum_{z\le\ell<y,\ \ell\mid u}(1-\log\ell/\log y).
\]
线性下筛主项的系数为 \(e^\gamma\log3/2\)。对每个 \(\ell\) 的需扣上筛用层级 \(D/\ell\) 及标准 \(F(s)=2e^\gamma/s\)（若 \(s<1\) 先把小筛点降到 \(D/\ell\)），余项重数至多 \(O(\log D)\)。总扣减的极限系数为 \(3/4\) 乘
\[
J(1/6)=\tfrac{e^\gamma}{2}\left(\log(18/5)-\tfrac19\log(15/2)\right),
\]
且 \(\tfrac34\log(18/5)<\log3\)。连续性给 \(\alpha<1/6\) 的严格正量。若 \(\mu^2(u)=0\) 且 \(u\) 为 \(z\)-粗，便有 \(\ell^2\mid u\) 对 \(\ell\ge z\)，按 \(A(u)\ll_\epsilon Z^\epsilon\)、\(|b_u|=O(1)\) 可删 \(\ll_\epsilon Z^\epsilon(Z/z+\sqrt Z)\)。筛界均可取包含端点，若恰遇素数，主系数的改动为 \(1+O(1/z)\)，层级不变。余下正权点满足 \(\Omega(u)=\omega(u)<4/3+20/3=8\)。这给 (1)。[Sedunova §6](https://arxiv.org/html/2609.28200#S6)

**同时预筛自由伴随。** 选固定小 \(\kappa>0\) 及 \(\alpha\) 接近 \(1/6\)，满足 \(\alpha+\kappa<1/6\)。再取正 \(\sigma\ll\kappa\)，则 (1) 加上 \(P^-(v)>Z^\sigma\) 后有下界 \(\gg_{\sigma}Z/(\log Z)^2\)。证明用同一个 Tolev 估计生成混合模 \(d_1\mid u,d_2\mid v\)，其中两者平方自由且素因子都大于 7。共享素因子只能除 6，故取互素模块。增加 \(d_2\mid v\) 等价于 \(q\equiv-2\pmod{d_2}\)，此处 \(t\equiv4\pmod{d_2}\)，所以展开 \(t\) 的 \(k\) 仍与 \(d_2\) 互素，\(q\) 在每个新模上仍为单位。单位类的高斯表示密度与具体剩余类无关，得到 \(g(d_1 d_2)\) 与同一 \(R\) 上界，统一于根选择。每个合模只有至多 \(2^{\omega(d_1d_2)}\) 种分配，总幂省仍在 \(d_1d_2\le Z^{\alpha+\kappa}\) 成立。

分两组互不相交的素数集合。在 \(7<\ell\le Z^\sigma\) 同时筛 \(u,v\) 的两个根（密度 \(2g(\ell)\)），用层级 \(Z^\kappa\) 的二/多维基本引理，得归一上下主系数 \(1+O(\rho)\)，其中 \(\rho\) 可通过 \(\kappa/\sigma\) 足够大取任意小固定值。在 \(Z^\sigma<\ell<z\) 只筛 \(u\)，用前述一维估计，层级仍 \(Z^\alpha\)。若以 \(L^\pm,H^\pm\) 表示这两块的点态筛权，乘积下界用 \(L^+ H^-+L^-H^+-L^+H^+\)，上界用 \(L^+H^+\)。两块素数互斥，故主项乘开，并能以 \(O(\rho)\) 保留 Richert 正盈余。扣减中 \(\ell\in[z,y]\) 总属于高端，低块独立于是否标记该 \(\ell\)，所扣余项总模仍 \(\le Z^{\alpha+\kappa}\)，外部标素至多 \(O(\log Z)\) 重数。两块乘积是 \(\asymp_{\sigma}(\log Z)^{-2}\)，平方尾维持原幂省。固定轮上 \(u,v\) 均与 210 互素，故得到全素数意义的预筛。此处保住两个真整范数、平方自由 \(P_7(u)\) 与真粗 \(v\) 的同一点。\(u\) 真素、两个中心真素和 \(P_2(v)\) 都仍需要各自的真下权。

**同时预筛两个范数值。** 上述推导可额外要求 \(P^-(q t)>Z^\sigma\)，下界变为 \(\gg_{\sigma}Z/(\log Z)^4\)。对 \(\ell>7\) 四个仿射根互异。写 \(b=\psi(\ell),c=\chi(\ell)\)，原来 \(u,v\) 的根密度均为 \(g(\ell)\)。另两根密度为
\[
g_q(\ell)=\frac{(1+b-b/\ell)(1-c/\ell)}{\ell(1-bc/\ell^2)},
\qquad
g_t(\ell)=\frac{(1+c-c/\ell)(1-b/\ell)}{\ell(1-bc/\ell^2)}.
\tag{3}
\]
对四份互素平方自由标模记 \(d_1,d_2,d_q,d_t\)，总模 \(d=d_1d_2d_qd_t\)。\(t\) 的展开中 \(h=(k,d_t)\)，且 \(k\) 与 \(d_1d_2d_q\) 互素，实际模为 \(M=B(d/h)k\)。\(q\) 的模类与 \(M\) 的最大公因数为 \(d_q\)。对标在 \(q\) 的 \(\ell\) 使用 \(\eta_0(\ell)/\ell=1+b-b/\ell\)，其中分裂质数的零集是两直线并，不分裂时只有原点。对标在 \(t\) 的 \(\ell\)，\(q\) 仍为单位，\(\ell\mid d_t\) 强制局部高斯因子 \(1-b/\ell\)，和 \(h\) 的局部贡献给
\[
(1-b/\ell)\left(1+\sum_{j\ge1}\ell c^j/\ell^j\right)
=(1-b/\ell)\frac{1+c-c/\ell}{1-c/\ell}.
\]
各自与无约束 Euler 因子之比再乘 \(1/\ell\)，即为 (3)。

尾部仍用周期性。将 \((k,d_t)=\sum_{e\mid(k,d_t)}\varphi(e)\) 展开，截断字符和的上界可乘 \(\sum_{e\mid d_t}\varphi(e)=d_t\)。因此 Abel 尾在 \(1/d\) 的外因子之前为 \(O_B(Z^{1/2+\epsilon}d_t)\)。Tolev 误差多 \(d_q^{1/2}\)。若 \(d_q,d_t\) 都只从层级 \(Z^\kappa\) 的低块产生，总层级 \(D=Z^{\alpha+\kappa}\) 的最坏总误差至多
\[
\ll Z^{\epsilon+\kappa/2}(Z^{3/4}D^{3/2}+Z^{5/6}D)+ Z^{1/2+\epsilon+\kappa}D.
\]
此处已吸收每个 \(d\) 的 \(4^{\omega(d)}\) 根分配和外部素标记重数。取 \(\alpha+2\kappa<1/6\) 有幂省。低筛局部密度 \(2g+g_q+g_t=(4+b+c)/\ell+O(1/\ell^2)\)，由固定两个二次字符的素数进程分布，筛积 \(\asymp (\log Z)^{-4}\)。同样取 \(\kappa/\sigma\) 大，低块基本引理的相对误差足以保留高块 Richert 盈余。由上述二阶矩，至少有 \(\gg_{\sigma} Z/(\log Z)^{23}\) 个互异整数 \(u\)，同一点上 \(q,t\) 分别是指定的两个整范数、\(u\) 是带平方自由条件的 \(P_7\)，且 \(q,t,v\) 均过固定正幂预筛。

## 异常零分支的固定仿射量词

令 \(D\) 是异常原始二次字符的导子，\(\beta=1-1/(\eta\log D)\)。Tao–Teräväinen 定理 1.6 有至多两个 \(\Lambda\) 因子，均为相异固定平移，尺度范围 \(D^{10k+1/2+\epsilon}\le X\le D^{\sqrt\eta}\)。取 \(h=6\) 只得两中心的裸相关，不能同时塞进 \(u\) 的斜率 1 素性或伴随 \(P_2\)。其任意多个额外因子是 Liouville。该文明确指出 \(k\le2\) 只用在第 (iv) 步的 Type I 替换。第 (2.20) 式绝对求和中有 \((\sqrt X R^2)^{3(k-1)/2}\)，来自其他 \(k-1\) 个除数条件叠进同一进程。\(k=3\) 时仅这一因子即至少 \(X^{3/2}\)，即使异常导子损失消失仍无法由该估计取得所需幂省。预轮与取定足够少的固定小素数不能消掉两个变量除数轴。Matomäki–Merikoski 的两素相关亦没有第三份 \(\Lambda\)。[Tao–Teräväinen 定理 1.6、式 (2.20) 与 §7](https://arxiv.org/html/2109.06291#S7) · [Matomäki–Merikoski, Corollary 1.1](https://arxiv.org/pdf/2112.11412#page=2)

Wright 的旧结果给 \(H_2\le264\)，即从 53 个容许位置中保证某三个素数。\(H_3\le49192\) 则从 5229 个位置中保证某四个素数。所用假设是无穷多导子满足 \(\beta>1-(\log D)^{-(r^r+A)}\)，其中 \(r=554401\)、\(A>2\)。其挑字符为 \(-1\) 的局部步骤确能在原题仿射三式上独立复现。取最大奇素因子 \(g\mid D\)，大导子时 \(g\gg\log D\)，且 \(D=gD'\) 互素。先在 \([D',210]\) 上选每式为单位的原轮提升。大于 7 的素数只排三个根，2、3、5、7 则用已固定可行行。固定该提升后二次字符在 \(D'\) 上各给一个确定符号。在 \(\mathbb F_g\) 对三式的三个互异根运用 Weil 界，展开三个符号指示的乘积，得 \(g/8+O(\sqrt g)\) 个 \(u\bmod g\) 使 \(\chi_D(u)=\chi_D(5u-8)=\chi_D(5u-2)=-1\)。这一步同时保留有限轮，且无须假设整个 \(D\) 与原轮互素。

原 Wright–Maynard 的单纯形比值即使有满一级且素数进程主项翻倍，也不足以保住这三个指定位置。令 \(L_i=1-\sum_{j\ne i}t_j\)、\(w_i=L_i+(k-1)t_i\)，在第 \(i\) 轴使用加权 Cauchy，\(\int_0^{L_i} dt_i/w_i=\log k/(k-1)\)，并且 \(\sum_i w_i=k\)。故
\[
M_k\le\frac{k\log k}{k-1},\qquad M_3\le\tfrac32\log3<2.
\]
该方法要求 \((\theta-2\epsilon)M_3>2\)。Wright 2026 的新定理 3.1、3.2 改善异常零单素的进程模级到逐模 \(30/59-\nu\)、区间平均 \(16/31-\nu\)，使用 \(X=D^V\)、\(V\ge200/\nu\) 及足够大的 \(\eta\)。这两式有一份 \(\Lambda\)，新指数也没有改变上述单纯形障碍。此计算只限制该权及该比值机制。[Wright, Prime Tuples and Siegel Zeros, §§7,9,12](https://arxiv.org/html/2111.14054) · [Wright, Primes in arithmetic progressions and Siegel zeroes, §3](https://arxiv.org/html/2609.35950#S3)

异常实零分支与项目使用的 Dirichlet GRH 在 \(\beta>1/2\) 上直接冲突，因此也不能将异常零条件右端接进 GRH 下的原真左端转移。固定一个异常导子的来源只有有界尺度窗，假设无穷多个异常导子仍没有相邻窗口覆盖所有充分大尺度的陈述。上述固定三式审计只用旧来源的明文量词，与近期排实零结果的验收状态无关。

## 2026 年排实零的单独来源核验

Banks 的 2026-10-11 预印本定理 1.1 给全体原始实字符 \((1-\beta)\log D\ge0.003\)，\(D\ge10^{10}\) 由文中证明，小导子调用 Lu–Zaman–Zhao 计算。Kerr 的 10-15 预印本给定性证明，Guo 的 10-21 预印本定理 1.1 报告大于 0.01 的全导子常数。此处没有独立复跑三者的证明，也未据此作 39ed 推理。[Banks](https://arxiv.org/html/2610.15483#S1.SS2) · [Kerr](https://arxiv.org/abs/2610.21099) · [Guo](https://arxiv.org/html/2610.30476#S1)

Kimura 有另一个可定位的正式端点。定理 1 报告全导子下界 \(5811\cdot10^{-7}\)，在 \(\log D\ge35.0131\) 时为 \(1193/200000=0.005965\)。§7 定位 `B4.Chi8.zero_gap_all`、`zero_gap_large`，字符是 Mathlib 的原始实非主字符，L 函数是 Mathlib `LFunction`。作者报告标准三公理、123010 个依赖重放及独立 Rust 内核 nanoda 各通过。由其已报告的大导子常数，\(\eta\le1/0.005965<168\)，所以在该范围 TT 的 \(k=2\) 陈述尺度为空，因为 \(\sqrt{168}<20.5\)。较小导子仅有限多个，且其统一正下界使相应 TT 尺度有界。Banks 数值若采信，则所有导子的 TT 双素窗即为空。此推论只是说明近期实零结果和旧假设工具的关系，并未重新执行 Kimura 的代码。[Kimura 定理 1 及 §7](https://arxiv.org/html/2610.21511#S7) · [Lean 源库](https://github.com/iwaokimura/cln-imq-2k)
