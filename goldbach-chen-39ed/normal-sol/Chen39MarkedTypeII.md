# 39ed 带标记长项的互补除数与 Type-II 范围

设 $A(p)=\mathbf 1_{\mathrm{Chen}(p)}$，$g(q)=\mathbf 1_{\mathrm{Chen}(q)}\mathbf 1_{\Omega(q+8)\le2}$，$c(d)=-\mu(d)\log d$，$D=\lfloor X^{1/3}\rfloor$。`MarkedLongEstimate` 要在原窗模 6 余 4 的目标中，将 $S_D(n)+L_D(n)\le X^{3/4}$ 的个数压到 $O(X^{1-\delta})$。这里 $S_D,L_D$ 分别是以 $A(n-q)g(q)$ 为权的短、长项，其和为 $\sum_q A(n-q)g(q)\Lambda(q+6)$。[原声明](Chen39MarkedDivisorAudit.lean)

## 互补双线性恒等式

令 $r=q+6=dm$，长项精确成为

\[
L_D(n)=\sum_{1\le m\le(n+6)/(D+1)}
\sum_{\substack{d>D\\6\le dm\le n+6}}
c(d)\,A(n+6-dm)g(dm-6).
\]

这保留了符号和相同的 $q$。当 $d,m>D$，两因子都介于 $D+1$ 与 $(n+6)/(D+1)$，约为 $X^{1/3}$ 至 $X^{2/3}$。当 $q+6>D$ 为一次素数，唯一长项是 $m=1,d=q+6$，因此平衡区的任何改进仍要配合薄互补区单独控制。在给定尺度 $X$ 先将 $B_D(q)=g(q)\sum_{d\mid q+6,d>D}c(d)$ 截到 $0\le q\le2X$，同样截左权 $A$，则 $L_D(n)=(A*B_D)(n)$ 对窗口内所有 $n$ 成立。逐目标依赖在左卷积中，右端仍有随 $q$ 变化的真陈权。[Lean 有限转置和左、右权拆分](Chen39MarkedTypeII.lean)

## 接入 $q+8=ab$ 后的真实系数

把输入中的半素数项 $\log a\,\Lambda(b)$ 单独代入，固定素因子 $a$，$a\le b$。令 $\Gamma_n(q)=A(n-q)A(q)$。该项对长支路的贡献恰为

\[
c(d)\Lambda(b)\Gamma_n(dm-6),\qquad ab=dm+2.
\]

若 $n\equiv4\pmod6$ 且原两枚陈端点 $p,q>3$，则 $q\equiv5\pmod6$，因而 $ab\equiv1\pmod6$、$dm\equiv5\pmod6$。这使 $a,b,d,m$ 均与 6 互素。又有 $(a,d)=(a,m)=1$，因为任一公因子整除 2。固定 $d$ 时，$b\equiv2a^{-1}\pmod d$，若同时保留 $q\equiv5\pmod6$，则 $b\equiv a^{-1}\pmod6$，联合模数为 $6d$。固定 $m$ 时，取一个解 $(d_0,b_0)$，从该解起的其他解精确为

\[
d=d_0+a t,\qquad b=b_0+m t.
\]

内层系数因此包含 $-\mu(d_0+at)\log(d_0+at)\,\Lambda(b_0+mt)\,\Gamma_n((d_0+at)m-6)$。即使 $a$ 固定，取等差数列平均也只直接控制其中一次 Mangoldt 权，另一个 Möbius 自变量和两枚陈端点随 $t$ 改变。尤其 $m=1$ 留下的是 $\Lambda(b)$ 与 $-\mu(ab-2)\log(ab-2)$ 的仿射相关，再乘 $\Gamma_n(ab-8)$。真正的一次素数 $ab-2>D$ 的长质量完全在这一行。[互素性和双数列的 Lean 核验](Chen39MarkedTypeII.lean)

若在 $\Lambda(b)$ 再用 Vaughan 分解令 $b=uv$，则条件变为 $dm\equiv-2\pmod{au}$，且 $(au,d)=(au,m)=1$。$v$ 的可用长度降到 $O(X/(au))$，每个内层系数仍带 $\Gamma_n(auv-8)$。这一步使旧的单一模 $a$ 或 $d$ 的估计无法原样代入。

## 去掉陈掩码之后可计算的短支路

对固定 $a$ 取 $B\asymp X/a$ 为 $b$ 的截断。无掩码的普通素数权 BV 若到了固定指数 $\sigma<1/2$，则可在 $6d\le B^\sigma$ 内用主项 $|I_b|/(2\varphi(d))$，其中 $I_b$ 是长度至多 $B$ 的 $b$ 区间。对各 $d$ 的误差求绝对值，$|c(d)|\le\log X$，因此乘外权 $\log a$ 后仍可取 $O_k(B\log a/\log^k B)$，把任意固定的一个额外对数因子并入 BV 的指数即可。固定 $a$ 时可覆盖原截断 $D$。若 $a\asymp X^\alpha$，保留 $D$ 需要 $(1-\alpha)\sigma>1/3$。$\alpha\ge1/3$ 时这套次平方根模数无法覆盖全部原短支路。达到 $d\ge B$ 时，每条 $b$ 剩余类内至多一个点。

写 $U_{6a}(Y)=\sum_{d\le Y,(d,6a)=1}\mu(d)/\varphi(d)$，$A_{6a}(Y)=\sum_{d\le Y,(d,6a)=1}c(d)/\varphi(d)$。已算的 $U_6\to0$、$A_6\to4C_2$ 可再删去素因子 $a\ge5$。按 $d=ae$ 分割得到

\[
 U_6(Y)=U_{6a}(Y)-\frac{U_{6a}(Y/a)}{a-1},\qquad
 A_6(Y)=A_{6a}(Y)-\frac{A_{6a}(Y/a)}{a-1}+
 \frac{\log a}{a-1}U_{6a}(Y/a).
\]

固定 $a$ 时迭代给 $U_{6a}\to0$ 和 $A_{6a}\to4C_2(a-1)/(a-2)$。同时 $1/(a-1)\le1/4$，$(\log a)/(a-1)\le1$，故两族的有界性都对 $a$ 一致。由第二式直接得 $A_{6a}(Y)=A_6(Y)+O((1+\log a)/a)$，再将有限小 $a$ 和大 $a$ 分开，可把上述极限公式的 $o(1)$ 取成对所有素数 $a\ge5$ 一致。若 $a>Y$，删去 $a$ 本身没有影响。于是无掩码短支路有可复核的系数 $|I_b|\log a\,A_{6a}(D)/2$。两枚真陈端点的同一目标掩码尚未进入这个主项。[原模 6 递推与零点假设版本](Chen39SignedLongDivisors.md)

单个因子 $a\asymp X^\alpha$ 的真实一次素数相关至多有 $O(X^{1-\alpha})$ 个 $b$，各权至多是固定次对数。因此 $\alpha>1/4$ 的任何单个 $a$ 均不足以达到旧阈值 $X^{3/4}$，需要对许多 $a$ 联合作用。特别是 $1/4<\alpha<1/3$ 时短支路的无掩码 BV 仍可适用，单因子自身的容量已经不足。一般阈值 $X^\beta$ 的这条容量分界为 $\alpha>1-\beta$。

## 色散展开实际缺少的内和

在 $m$ 长度 $H$、$d$ 长度 $K$ 的区块写任意外系数 $u_m$。对 $m$ 用 Cauchy，内积的 $d,e$ 项会要求 $dm\equiv em\equiv-2\pmod a$，故仅当 $d\equiv e\pmod a$ 留下，且 $m=m_0+a t$。记 $b_{d,0}=(dm_0+2)/a$，$b_{e,0}=(em_0+2)/a$。除常相位外，真正缺少的是

\[
\sum_{t\in I_{d,e}} e\big(a(d-e)t\theta\big)
\Lambda(b_{d,0}+dt)\Lambda(b_{e,0}+et)
\Gamma_n(d(m_0+at)-6)\Gamma_n(e(m_0+at)-6),
\]

外面还乘带符号的 $c(d)c(e)$，经 Cauchy 后总式乘 $\sum_m|u_m|^2$。区间 $I_{d,e}$ 同时满足两支的乘积上限、下限 $6$ 及各自 $b\ge a$，长度不超过 $H/a+1$。对角的无取消估计为 $\ll \|u\|_2^2 K(H/a+1)\log^4 X$，对所有同余的非对角采用同样估计时总量至多 $\ll\|u\|_2^2 K(K/a+1)(H/a+1)\log^4 X$。在 $\|u\|_2^2\asymp H$ 且 $H,K$ 都大于 $a$ 时仍是自然计数 $HK/a$ 的平方乘对数，没有幂次节省。

官仓 `TypeIiSpacingBound` 对分离系数 $u(m)v(d)$ 可把内和换成几何级数上界。此处随 $t$ 变化的两枚 Mangoldt 权和四枚陈条件未进入该接口。即使先去除这些权，按两个剩余类展开时 $d-e=a(d'-e')$，有效相位也变成 $a^2\theta(d'-e')$。若 $\theta$ 在 $j/v$ 附近，其缩放中心的既约分母为 $v/(v,a^2)$。固定 $a$ 时可以重设弧的分母范围，增长 $a$ 时原次弧可被送到整数，例如 $\theta=1/a^2$。这与只从 $\theta$ 的原次弧信息套一次 spacing 有实质区别。尖锐的已验接口可用 `git show d32e2e18154abcd2ae2fa69e52d9fcfd05cf2fd6:lean/Conjectures/Goldbach/TypeIiSpacingBound.lean` 复验。

同一快照的 `FareySemiprimeFactorRectangle_minor_arc_bound_strong` 在第 5168 行。参数 $A\ge8$，较小素因子的指数窗须满足 $1/3\le a'<b'\le1/2$，乘积截在 $[M_1,M_2]$ 且 $N\le4M_1\le4M_2$、$M_2\le4N$。在等级 $\lfloor(\log N)^{4A}\rfloor$ 的次弧上，它给无平移掩码、以半素数为指标的 Fourier 和 $O(N/\log^A N)$。该结果适用于平衡半素数矩形，已有结论只有对数节省。把 $F_n(r)$ 写为 $ab=r$ 的因子权乘 $\Gamma_n(r-8)$，把 $G(r)$ 写为 $dm=r$ 的带符号长核，固定 $ab-dm=2$ 是

\[
 \sum_r F_n(r)\overline{G(r-2)}
 =\int_0^1 \widehat F_n(\theta)\overline{\widehat G(\theta)}e(-2\theta)\,d\theta.
\]

在行列式 $h$ 上使用 Parseval 控制的是 $\sum_h|\sum_r F_n(r)\overline{G(r-h)}|^2$，无法把坏 $h$ 排除在 $h=2$ 之外。冻结题允许的例外是另一变量 $n$，其平均可在左 Chen 卷积拆出以后使用。

`FactorLineFiberDeterminant` 允许带符号的线系数，能对 $ab-dm=2$ 取系数 $a,-d$ 和 $g=(a,d)=1$。此时两组解 $(b_i,m_i),(b_j,m_j)$ 的行列式绝对值恰为 $2|i-j|$。因此 `FactorBoxDeterminantEnergy` 在正和 $ab+dm=n$ 中使用的间距 $n/g$ 到此只剩常数 2，它的 $1/n$ 收益无法移植。现有的 `TwinPrimes.CofactorTwoLinearSieve` 倒是精确控制 $b,ab-2$，对每个固定或增长的奇素因子 $a$，$b\in(Y,2Y]$ 且两者均素数的个数至多 $CY/\log^2Y$。再乘 $a\le b$ 情形下的真素数对数权和外权 $\log a$，每个 $a$ 的区块贡献至多 $O(Y\log a)$。对 $a\asymp A$ 累加仍为 $O(X)$。这个可用输入是上界，保留陈掩码只会缩小它，所需符号下界仍空缺。钉住快照的三个源声明分别在 `FactorLineFiberDeterminant.lean:3`、`FactorBoxDeterminantEnergy.lean:89`、`CofactorTwoLinearSieve.lean:2969`。

## 三端同时展开时的模数与净主项

沿用已成的 `triple_mass_error`。把三个加二的半素数分支都展开，设 $s=ab=q+8$，再记

\[
 a_2b_2=s-6,\qquad a_1b_1=n+10-s,\qquad dm=s-2.
\]

左端 $p=n+8-s$，右端 $q=s-8$。系数含 $\Lambda(n+8-s)\Lambda(s-8)$ 和三个 $b,b_1,b_2$ 的 Mangoldt 权。哪个加二项走真素数分支，可以写 $a_i=1$，外权改用该项的 $\log$，同一算术方程保留。对大端点，$(a,a_2)\mid6$、$(a,d)\mid2$、$(a_2,d)\mid4$，右侧这些系数均与 6 互素，因此最后一个公因子实际为 1。固定外因子与 $d$ 后，$b$ 的 CRT 级数至少含模数 $6a_2d$，再合并左侧模数 $a_1/(a,a_1)$。因此当 $d\asymp X^{1/3}$、$a_2\ge X^{1/6}$ 时，甚至对单个 $b$ 的无掩码次平方根 BV 已不足。若模数容许，沿 $b=b_0+Lt$ 的所有 Mangoldt 自变量仍是同一 $t$ 的平行仿射式，而非 Type-II 的分离系数。对 $n$ 平均可以释放左端，固定的 $q,q+2,q+6,q+8$ 仍处在同一自变量。

`FareyMatchedSemiprimeCofactors.lean:7676` 的幂次例外确能先用于 $p+2+q+2=n+4$，保证有许多两枚独立半素数，且较小因子可比。这给两个加二项的底模，实际 $p,q,q+6$ 的素性以及 $q+8$ 的半素性仍是额外约束。把它们加入会回到上面的联合级数。

令 $L=\log(n+8)$。真实三端的带权和至多 $8L^8(S_D(n)+L_D(n))$，因为左陈权和 $q$ 的陈权各至多 $2L^3$，右移后加二的因子权至多 $2L^2$。所以若要用已证污染界直接推出旧 `MarkedLongEstimate`，一个明确的充分净主项是

\[
 \operatorname{tripleMass}(\Lambda,n)>
 \bigl(K(n+8)^{3/4}+8X^{3/4}\bigr)L^8
\]

在除 $O(X^{1-\delta})$ 个原窗目标外成立，其中 $K$ 为已成 `triple_mass_error` 的常数。这个条件需要保留联合素性，当前的 Type-II 和无掩码 BV 输入尚未达到。[三端权与已成污染界](../Chen39HyperbolaWeights.lean)

## 可直接使用的范数与例外阈值

`MinorTypeTwoDivisorIntersection` 与 `MinorTypeTwoLcmGcdBudget` 给 $\sum_{r\le Y}\tau(r)^2\le Y(1+\log Y)^3$，因为展开后是 $\sum_{d,e\le Y}\lfloor Y/\mathrm{lcm}(d,e)\rfloor$。因此带 $\log d$ 的长核或任一因子子区间均满足 $\|B_D\|_2^2\ll X\log^5 X$。这一步对截断和任意有界右掩码都保留，使用的是逐项 $|c(d)|\le\log Y$ 的上界。它没有将 $\log d$ 从带符号求和中提出。若另一侧误差权 $u$ 确实有 $\|\widehat u\|_\infty\ll X^{1-\kappa}$，则 Parseval 给 $\|u*B_D\|_2^2\ll X^{3-2\kappa}\log^5 X$。只有权重和符号允许时才可把某个已证 Fourier 误差放到这里，普通陈指示函数本身不具备这样的全局 Fourier 上界。

如果理想模型仅有 $2X^\beta$ 的逐目标下界，估计低于 $X^\beta$ 的集合需用 $X^{2\beta}$ 除上述平方范数，得到 $O(X^{3-2\kappa-2\beta}\log^5 X)$，须 $\kappa+\beta>1$ 才有幂次节省。旧阈值 $\beta=3/4$ 对应 $\kappa>1/4$。如果正主项达到 $X/\log^B X$，所需误差裕量也可取同量级，任意 $\kappa>0$ 足够。两种情形均仍缺保留真 $\Gamma_n$ 的主项，或可替代它的带符号逐目标下界。

## 本地 Weil 工具的逐项对照

以 `abdda3780ed7657711ed5c21c5bdd15fc70119ed` 的 `WeilDispersionKit.lean` 为准，Git blob 为 `f97e0988f7e8862b5a0a6ea36611edfcad2922ae`。第 816 行的素模界对素数 $p$、$b_0\ne0\pmod p$、步长 $s\ne0\pmod p$、任意实线性频率 $\gamma$ 和任意长度 $L$ 的整数区间，给出

\[
 \left|\sum_{j\in[M,M+L),\ r_0+s j\ne0\ (p)}
 e(\gamma j)e_p\bigl(b_0\overline{r_0+s j}\bigr)\right|
 \le 2^{1/4}\left(2L/p^{1/4}+p^{3/4}(1+\log p)\right).
\]

因此相对 $L$ 要有幂次节省，需要模数增长，且 $L$ 超过 $p^{3/4}$ 一个幂次。第 776 行允许合数模 $Q$，前提是另给该模全部完成和的界 $K$，右边相应为 $K(2L/Q+1+\log Q)$。这两条均允许线性实相位、整数区间及模的单位步长。若只加入平滑的 $\log a$，可用分部求和付出一个对数因子。素数指标和真陈条件的任意取值并非该引理的输入。本地工具源码

固定 $a,n$，可将 $\beta(b)=\log a\,\Lambda(b)\Gamma_n(ab-8)$ 留在第 867 行的跨模 Cauchy 外二范数中。取 $v_d(b)=\mathbf 1_{b\in I_d}\mathbf 1_{ab\equiv2\ (d)}$，其中 $I_d$ 是由 $b\ge a$、$6\le ab-2\le n+6$ 和所选 $m$ 区块切出的区间。若另有 $e((ab-2)\theta)$，它只依赖 $b$，可并入 $\beta$，在 Gram 内相消。对同时与 $a$ 互素的奇模 $d,e$，写 $g=(d,e)$、$\ell=[d,e]$、$I=I_d\cap I_e$，得到

\[
 \sum_b v_d(b)\overline{v_e(b)}
 =\#\{b\in I:b\equiv2\bar a\pmod\ell\}=|I|/\ell+O(1).
\]

这是未中心的正 CRT 计数。外面的 $c(d)c(e)$ 仍保留符号，Cauchy 本身未估计它们的总抵消。若要与素数 AP 的自然主项一致，可自己将第 $d$ 行改为 $\mathbf 1_{I_d}(\mathbf 1_{b\equiv2\bar a\ (d)}-\mathbf 1_{(b,d)=1}/\varphi(d))$。对该中心，完整周期非对角均值恰是

\[
 \frac{1-1/\varphi(g)}{\ell}.
\]

展开四项即可核对。双同余项为 $1/\ell$，两个混合项分别为 $1/(\ell\varphi(g))$，双单位项同样为 $1/(\ell\varphi(g))$。混合项用单位剩余类到模 $g$ 的等纤维投影，双单位项用 $\varphi(d)\varphi(e)=\varphi(g)\varphi(\ell)$。任意区间的误差也为 $O(1)$，因为展开单位条件后每个计数的取整误差至多 1，再用奇数 $u$ 上 $\tau(u)\le\varphi(u)$。因此确有一个保留实际 $\beta$ 外范数的净结论。中心化且互素的非对角项有 $O(1)$ 界。对角及共享奇因子的非对角项仍有主量，这个结论也还没有替真实 Chen 加权短项计算中心。未中心 Cauchy 原式

对两两互素的模数集 $T\subset(R,2R]$，$K=|T|$，若所有 $I_d$ 装在长度 $B$ 的区间内，中心化的对角为 $O(B/R+1)$，非对角为 $O(1)$。代回保留 $\beta$ 的 Cauchy 直接给

\[
 \left|\sum_{d\in T}c(d)\sum_b\beta(b)v_d^0(b)\right|
 \ll \|\beta\|_2\log(2R)\bigl(\sqrt{BK/R}+K\bigr),
\]

其中 $v_d^0$ 是上述单位中心。取本问题的尺度 $B\asymp X/a$，从而 $b\ll B$。将 $\log a$ 留在外面后，真实 $\beta$ 满足 $\|\beta\|_2\ll\sqrt{B\log(2B)}$。故 $K/R$ 和 $K/\sqrt B$ 都有幂次节省时，这个稀疏块的中心残差确有净节省。例如 $R\asymp X^{1/3}$、$a\le X^{1/3-\varepsilon}$，并只取长度 $O(RX^{-\varepsilon})$ 的素数模子块。选取该子块仍须扣除相同 $\beta$ 的中心主项，完整的素数模块只有对数级稀疏度，全部长模还有共享因子的非对角。

逆元核出现在另外一层。若将 $a$ 视为变量，展开模 $d,e$ 的两个同余指标，写 $J=h\ell/d-k\ell/e$，则频率对 $(h,k)$ 的相位恰为 $e_\ell(Jb-2J\bar a)$。在固定 $b$ 后，可用区间切出 $a$，保留常数 $\Lambda(b)$、允许的固定剩余类及任何线性实相位。实际 $a$ 内和仍乘 $\mathbf 1_{a\,\mathrm{prime}} A(ab-8)A(n+8-ab)$，更多因子分支还乘相应的 Mangoldt 权。第 816 行没有这些内权。$J=0$ 时更没有逆元振荡。即使按整数中心 $1/d$ 删去 $h=k=0$，若 $g>1$ 仍有 $g-1$ 对非零 $h,k$ 满足 $h/d=k/e$。对不同长模 $d,e>D\ge1$，$\ell$ 必为合数。低公因子的 $d,e\asymp X^{1/3}$ 已令 $\ell\asymp X^{2/3}$，而外因子 $a$ 的长度至多 $O(X^{1/2})$。即使另外给合数模同样的 $3/4$ 次界，这里也在 $L\asymp\ell^{3/4}$ 的边界上。

另一个可直接代入素模界的情形是固定素数 $a$ 和 $d$，只对 $a\mid dm+2$ 作非零 Fourier 投影，在 $m$ 内取 $e_a(2h\bar m)e(\theta dm)$。此时代价是去掉随 $m$ 的 $\Lambda((dm+2)/a)$ 和 Chen 权，$c(d)$ 可原样留在外层。将各频率直接取绝对值再加回，只给 $O(L/a^{1/4}+a^{3/4}(1+\log a))$，还弱于这一行的同余绝对计数 $O(L/a+1)$。这条投影本身没有净增益。真实 $m=1$ 行仍须控制 $-\log a\,\Gamma_n(ab-8)\Lambda(b)\mu(ab-2)\log(ab-2)$。当 $a^2>D+2$ 时，整组 $b\ge a$ 的真正素数 $ab-2$ 均在截断以上，长项中的这部分质量全部集中在 $m=1$。

可从本地仓库直接复核上述行号和 Git 对象。

```powershell
git -C 'tools/circle-toolkit-reference-39ed' show 'abdda3780ed7657711ed5c21c5bdd15fc70119ed:lean/GoldbachCircleToolkit/WeilDispersionKit.lean'
```

## 复验

```powershell
Set-Location 'goldbach-two-sol-1130/lean'
$source = 'goldbach-chen-39ed/normal-sol'
$env:LEAN_NUM_THREADS = '1'
$base = & "$bin/lake.exe" env (Get-Command pwsh).Source -NoProfile -Command '$env:LEAN_PATH'
if ($LASTEXITCODE -ne 0) { throw 'Lean project import path is unavailable' }
$env:LEAN_PATH = "$source/.d32e2e-audit-build;" + $base
& "$bin/lean.exe" '-DautoImplicit=false' '-DwarningAsError=true' "--root=$source" "$source/Chen39MarkedTypeII.lean"
```
