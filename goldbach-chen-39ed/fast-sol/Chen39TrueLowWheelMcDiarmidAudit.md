# 真右库的二维高带直方图与低轮归约

无条件结论是对预选真实低轮右库的[二维直方图定理](#无需库存下界的二维直方图)。固定比例库存只在把该定理接回冻结题时使用。

## 结论与量词

固定 $b>0$，先选真左转移对门槛 $X/(\log X)^5$ 所需的固定 $B>2$。令 $L=\log X$，$J=1+\log L$，$y=L^{1-e}$，$U=L^{1+e}$，$T=L^B$，其中 $0<e<1/4$ 固定。取 $W=\prod_{7<\ell\le y}\ell$，$Q=1050W$。在原中央右窗 $I=(\lfloor5X/6\rfloor,\lfloor7X/8\rfloor]$ 保留真 $C(q),C(q+6)$，只用 A/B 支中与目标小轮相容的右类。对 $r\bmod Q$，$F_r$ 为该预选真库中满足全部左低筛条件的右点集合，$M_r=|F_r|$。记

$$\nu_\ell(r)=|\{0,-2,-6,-8,r,r+2\}\pmod\ell|,\quad
 P_r=\prod_{7<\ell\le y}\frac{\ell-\nu_\ell(r)}{\ell-4},\quad H_r=\frac{XJ}{L^4}P_r.$$

若存在固定 $b>0$，在每个充分大 $X$、每条原目标低轮类上有 $M_r\ge bH_r$，则取足够小的固定 $e=e(b)>0$ 后，除 $O(X^{1-\rho})$ 个原目标外，有 $\gg_B M_r$ 个同一真实右端通过左 $T$ 筛，并能接到真陈左端。这里可把陈述写成“存在 $b>0$ 及足够小的固定 $e$ 使假设成立”；若先在某一较小 $y$ 上获得下界，缩小 $e$ 意味着增大低轮，须重新核对该假设。在证明里 $B$ 只影响容斥阶、例外指数及起算点；采用下文的中带收费时，$e$ 的小常数可以独立于 $B$。这是一条真实库存的充分条件，所需库存下界仍是原题未完成的算术输入。[已有更低轮的上筛归约](../Chen39CoarseRightWheel.md#达到固定比例时只需要一张更小的轮)

## 低轮和实际标签

在 A 支 $q\equiv17\pmod{30}$，固定剥 $q+8$ 的 5，剩余伴随为 $q+2$；在 B 支 $q\equiv23\pmod{30}$，固定剥 $q+2$ 的 5，剩余伴随为 $q+8$。真实陈条件与 $q\asymp X$ 使剥五后的商为真素数，含第二枚 5 的大点不可能。可以对每个目标类先选一条右类，也可以合并有限条相容右类。对目标 $n\bmod30=4,10,16,22,28$，依次可取右类 $17,23,17,23,17$，两左式均避开 2、3、5。模 25 排除一条固定剥五商为 5 的倍数的提升。模 7 至多排四个右根和两个左根，至少留一类。因而每个 $n\equiv4\pmod6$ 的模 1050 类都可用。若只在部分原目标类假设 $M_r\ge bH_r$，结论只覆盖那些目标类。[原适配轮及右端标签](../Chen39CoarseRightWheel.md#只对一批指定的小因子合计下界)

这里的 $P_r$ 来自常规四根。若自由伴随含低标签 $s\mid W$，该坐标允许在自由右根处取值，实际 $F_r$ 仍须保留这个分支。不能把 $F_r$ 定义为已经避开全部四个右根的集合。下面归一保持 $P_r$，单独付这类标签。

## 固定阶的逐类容量

固定整数 $j\ge0$。若 $d$ 是至多 $j$ 个 $y<\ell\le T$ 的素数之积，则对所有 $a\bmod d$ 有

$$ A_r(a;d)=\#\{q\in F_r:q\equiv a\ (d)\}\le C_j H_r/d. \tag{1} $$

只需处理一条右轮。对自由伴随 $q+\gamma$，选固定小 $\zeta>0$，令 $z=X^\zeta$。它要么无 $\le z$ 素因子，要么带唯一一枚 $s\le z$，且 $(q+\gamma)/s>z$ 为真素数。取 $\zeta<1/2$ 即排除两枚小素因子和小素数平方。固定标签后在实际 $q$ 进程筛四式，素数 $\ell\nmid Qds$ 上四根仍是 $0,-2,-6,-8$。步长为 $\operatorname{lcm}(Q,d,s)$，没有标签时取 $s=1$。固定秩四根上权的模级为 $z^{C_0}$，可选 $\zeta$ 使端点余项相对每条进程 $X/(QdsL^4)$ 一致可吸收。这里 $Q=X^{o(1)}$、$d\le L^{Bj}$，先取固定上筛秩、再取 $\zeta$、最后令 $X$ 充分大。[四根分块上筛的端点预算](Chen39CriticalPresieve.md#真实双陈右库的进程容量)

* 一般低素数 $\ell\mid W$ 上，选择 $\ell-\nu_\ell(r)$ 个类；步长给 $1/\ell$，上筛略去 $\ell$ 给 $(1-4/\ell)^{-1}$，相乘正是 $P_r$ 的局部因子。
* $s\mid W$ 时只容许 $q\equiv-\gamma\pmod s$，左根若堵住则没有实际点。相对常规低轮所付至多 $1/(s-\nu_s(r))\le1/(s-6)\ll1/s$。$s\mid1050$ 留作有限强制项。
* $s\mid d$ 时，若 $a\not\equiv-\gamma\pmod s$ 则该标签不出现。否则步长已包含 $s$，保留 $1/d$，不另乘 $1/s$。若两个不同素数 $s\mid d$ 同时强制整除自由伴随，真 $P_2$ 会迫使 $q+\gamma$ 恰等于这两枚的乘积 $\le T^2=o(X)$，所以整类为空。恰有一个此类强制标签时，该类可单独得到 $O_j(XP_r/(dL^4))$。
* $s\nmid Qd$ 时，步长新增 $s$，所付为 $O(1/s)$。其倒数和为 $O(J)$，$s\mid W$ 的倒数和也可吸收在 $O(J)$。对 $\ell\mid d$ 的四根局部因子 $(1-4/\ell)^{-1}$，固定 $j$ 枚而 $\ell>y\to\infty$，故总倍数有界。

合并即得 (1)，$C_1$ 可与 $e,B$ 无关，只让充分大 $X$ 的起点依赖它们。另有 $P_r\gg(1+\log y)^{-2}\gg J^{-2}$，因为 $\nu_\ell(r)\le6$，局部积从下方由 $\prod_{7<\ell\le y}(1-2/(\ell-4))$ 控制。[Mertens 原文](https://gdz.sub.uni-goettingen.de/id/PPN243919689_0078?tify=%7B%22view%22%3A%22info%22%2C%22pages%22%3A%22%5B50%5D%22%7D)

## 高带标记的集中和物理周期

取 $\mathcal B=\{\ell:U<\ell\le T\}$，高带存活率 $V=\prod_{\ell\in\mathcal B}(1-2/\ell)\sim((1+e)/B)^2$。先固定 $G=F_r$ 和尺度 $S=H_r$。也允许固定一枚 $y<\ell_0\le U$ 及目标类 $a_0\bmod\ell_0$，取

$$ G=\{q\in F_r:q\equiv a_0\text{ 或 }a_0+2\ (\ell_0)\},\qquad S=H_r/\ell_0. $$

第二种情形由 (1) 应用在 $\ell_0 d$ 得高带任意至多 $j$ 枚素数形成的类容量 $O_j(S/d)$。两种情形都在对应的目标进程 $n\equiv r\pmod Q$ 或 $n\equiv r\pmod Q,\ n\equiv a_0\pmod {\ell_0}$ 上工作。其长度 $N$ 满足 $\log N=(1-o(1))L$。高素数与这个步长互素，独立 CRT 模型上的 $n\bmod\ell$ 各自均匀。

令 $P_j(n)$ 数 $G$ 内所有固定 $j$ 枚不同高素数命中 $(n-q)(n-q+2)$ 的组合，$\mu_j=\sum_{|A|=j}\prod_{\ell\in A}2/\ell$。则模型均值恰为 $\mu_j|G|$。每个固定 $A$ 的积有 $2^j$ 个坏类，容量给 $O_j(S/\prod_{\ell\in A}\ell)$，故任意完整 CRT 配置下 $0\le P_j\ll_j S$。若只改变一枚 $\ell$，只有包含该枚的标记项变化。该坐标最多使用旧新共四类，并在其他标签照付两个根，故变化 $\ll_j S/\ell$。两处都用到 $\sum_{\ell\in\mathcal B}\ell^{-1}=O_B(1)$。McDiarmid 的有界差及尾矩积分给

$$ \|P_j-\mu_j|G|\|_{2k,\mathrm{CRT}}
 \ll_{B,j} S\sqrt{k/(U\log U)}. \tag{2} $$

这里 $\sum_{\ell>U}\ell^{-2}\ll1/(U\log U)$ 由素数计数上界和二倍分块即得。即使用全整数尾和 $O(1/U)$，固定正 $e$ 也足以给最后的幂次节省。[McDiarmid 原文](https://www.cambridge.org/core/books/abs/surveys-in-combinatorics-1989/on-the-method-of-bounded-differences/AABA597B562BDA7D89C6077E302694FB)

展开实偶次矩 $2k$，每个乘积最多含 $2kj$ 枚不同高素数，在压缩后的目标变量上周期至多 $T^{2kj}$。对于任一非负周期项，其物理平均和 CRT 均值的差至多“周期除以 $N$”乘该项 CRT 均值。取绝对系数后的 CRT 和为 $\mathbb E(P_j+\mu_j|G|)^{2k}\ll(C_j S)^{2k}$。所以归一物理偶矩的 $2k$ 次根至多

$$ C_{B,j}S\left[\sqrt{k/(U\log U)}+T^jN^{-1/(2k)}\right]. \tag{3} $$

这一费用由非负展开的模型总量控制。给定固定 Bonferroni 最大阶 $j_*$，取 $k=\lfloor\lambda L/\log L\rfloor$ 和 $0<\lambda<1/(4(Bj_*+1))$。式 (3) 的括号为 $O(L^{-\eta_e})$，例如可取 $\eta_e=e/3$。因此任意固定精度 $\delta>0$ 下，$\big|P_j-\mu_j\#G\big|>\delta S$ 的比例为 $O(X^{-\rho_0})$，其中 $\rho_0>0$ 可依赖 $e,B,j_*$。有限阶容斥与 $\mu_j\le C_B^j/j!$ 给

$$ \big|K_{\rm high}^{G}(n)-V\,\#G\big|\le\delta S \tag{4} $$

在同样的幂次例外外成立。实际选择时先选最终 $\delta$，再选 $j_*$，最后选 $\lambda$。分低轮类和标记目标类时例外按各自行长度 $N$ 计，求和给 $O(X^{1-\rho_0})$。全部标记素数至多 $U=L^{1+e}$ 枚，取并后仍有幂次节省。高带所用的右库对每一目标余数类均先固定，未假设任一实际右类的分布下界。[先前偶矩周期比较](Chen39MiddlePrimeConcentration.md#高素数层的高矩)

## 无需库存下界的二维直方图

固定 $0<e<1/4$、$B>2$ 及任意 $\tau>0$。对实际 $q\in F_r$，记 $N_0(n,q),N_2(n,q)$ 为高带 $\mathcal B$ 内分别整除 $n-q,n-q+2$ 的**不同**素数个数。令 $A_{a,b}(n)$ 为这两个个数等于 $(a,b)$ 的实际右点数。存在 $\rho=\rho(e,B,\tau)>0$，使除 $O(X^{1-\rho})$ 个原目标外，令 $r=n\bmod Q$，有

$$ \sum_{a,b\ge0}\left|A_{a,b}(n)-M_r e^{-2\lambda}\frac{\lambda^{a+b}}{a!b!}\right|\le \tau H_r,
 \qquad\lambda=\log\frac{B}{1+e}. \tag{D1} $$

各个实际 $F_r$ 可任意稀疏，任意子库同样成立。这里估计的是整张表的绝对误差。若相对 $M_r$ 归一，则需要另有 $M_r/H_r$ 的下界。结论也适用于上节每一枚中带素数的标记子库，改用 $S=H_r/\ell_0$ 和该子库的实际大小。所有这些子库可与原表同时取幂次例外。

**混合阶乘矩。** 对固定 $i,j\ge0$，写

$$ C_{i,j}(n)=\sum_{q\in F_r}\binom{N_0(n,q)}i\binom{N_2(n,q)}j. $$

因为高带只含奇素数，同一枚素数不能同时占两色。对各 $q$ 只需对互不相交的标记集合 $I_0,I_2$ 求和，阶分别为 $i,j$。每个带颜色的标记组只指明一个右端类模 $d=\prod_{\ell\in I_0\cup I_2}\ell$，所以 (1) 给 $O_{i+j}(H_r/d)$。其 CRT 均值恰为 $M_r\mu_{i,j}$，其中

$$ \mu_{i,j}=\binom{i+j}{i}\!\sum_{\substack{A\subset\mathcal B\\|A|=i+j}}\prod_{\ell\in A}\frac1\ell
 \le\frac{\lambda_X^{i+j}}{i!j!},\qquad \lambda_X=\sum_{\ell\in\mathcal B}\frac1\ell. \tag{D2} $$

对任意完整 CRT 配置，逐类容量给 $C_{i,j}=O_{i+j,B}(H_r)$。改变一枚 $\ell$ 时，枚举该枚的两种颜色，旧新各至多一个余类，其余标签每色一个根。由 (1)，影响至多 $O_{i+j,B}(H_r/\ell)$。在 (2)、(3) 中把度数 $j$ 换成 $i+j$，原样得到 $C_{i,j}(n)=M_r\mu_{i,j}+O(\delta H_r)$，任意固定最高度数与任意固定精度下都有幂次例外。对标记子库同样用它的 $S$。不同 $q$ 间可以任意相关，CRT 独立性只用在各个素模的目标坐标上。

**二维容斥与整表尾部。** 对非负整数 $x,y$，采用一个总阶的奇偶截断。令

$$ B_m^{a,b}(x,y)=\sum_{u+v\le m}(-1)^{u+v}\binom{a+u}{a}\binom{b+v}{b}\binom{x}{a+u}\binom{y}{b+v}. \tag{D3} $$

若 $x<a$ 或 $y<b$，所有项为零。否则由二项式乘法和 Vandermonde 恒等式，(D3) 等于 $\binom{x}{a}\binom{y}{b}\sum_{h\le m}(-1)^h\binom{x+y-a-b}{h}$。偶阶是 $1_{(x,y)=(a,b)}$ 的上界，奇阶是下界。相邻两阶间只有 $u+v=m+1$ 的非负项。整个步骤在真右端的每一点成立，无须相乘两个可能为负的下权。

理想 CRT 下，每个 $q$ 有同一个分布 $\pi_X$。若 $\lambda_X\le A$，由 (D2)，每个实际点质量的模型上夹差至多

$$ M_r\frac{\lambda_X^{a+b}}{a!b!}\frac{(2\lambda_X)^{m+1}}{(m+1)!}
 \le C_0 H_r e^{2A}\frac{(2A)^{m+1}}{(m+1)!}. $$

尾部用一阶矩。由 (1) 对 $d=\ell$，每个目标上 $\sum_q(N_0+N_2)\le2C_1 A H_r$，故 $a+b>K$ 的实际尾质量至多 $2C_1 A H_r/(K+1)$，模型尾质量至多 $2C_0 A H_r/(K+1)$。取 $A=2+\log B$，先固定 $K+1\ge16 A(C_0+C_1+1)/\tau$，再选偶数 $m$ 使上式阶乘尾相对 $H_r$ 小于 $\tau/[8(K+1)^2]$。最后对所有 $i+j\le R_*=K+m+1$ 选混合矩精度 $\delta$，使 (D3) 中绝对系数和乘 $\delta$ 至多 $\tau/[8(K+1)^2]$。由相邻奇偶夹，再把每格误差与尾部相加，得到 $\sum_{a,b}|A_{a,b}(n)-M_r\pi_X(a,b)|\le\tau H_r/2$。例如取 $\kappa=1/[8(BR_*+1)]$、$k=\lfloor\kappa L/\log L\rfloor$，对充分大 $X$ 可用 $\rho=e\kappa/8$，已经允许合并中带标记库；常数和起算点可以依赖 $e,B,\tau$。

**由三值 CRT 到独立 Poisson。** 对一个固定 $q$、一枚 $\ell$，两色状态的分布是 $(0,0),(1,0),(0,1)$，概率分别为 $1-2/\ell,1/\ell,1/\ell$。它与两枚独立 $\operatorname{Pois}(1/\ell)$ 的距离从这三项和剩余尾部逐项比较，概率质量的绝对差和为 $O(1/\ell^2)$。沿独立卷积逐一替换，$\pi_X$ 与 $\operatorname{Pois}(\lambda_X)\otimes\operatorname{Pois}(\lambda_X)$ 的绝对差和为 $O(\sum_{\ell>U}1/\ell^2)$。由 Mertens，$\lambda_X=\log(B/(1+e))+O_{B,e}(1/\log L)$。每轴另加一个参数为 $|\lambda_X-\lambda|$ 的独立 Poisson 即得换参数的差 $O(|\lambda_X-\lambda|)$。因此模型替换为 (D1) 的固定参数只费 $O(M_r/(\log L))$，可吸收到另一半 $\tau H_r$。取 $(a,b)=(0,0)$，或采用有限 $X$ 的 $\pi_X(0,0)=V$，即复核上一节的高带通过数。标记版同样给下节所需的每枚中带素数的同库扣费。

## 只扣通过高带的中带点

直接从 $K_{\rm high}^{F_r}$ 扣全部中带坏点，会要求 $e\ll b/B^2$。用 (4) 对每个预先固定的 $G$ 同时作上界，便只扣仍通过高带筛的中带坏点。对同一个好目标，记 $G_\ell(n)=\{q\in F_r:q\equiv n\text{ 或 }n+2\ (\ell)\}$，于是

$$
 K_n(T)\ge V\left(M_r-\sum_{y<\ell\le U}|G_\ell(n)|\right)
  -\delta H_r\left(1+\sum_{y<\ell\le U}\frac1\ell\right). \tag{5}
$$

中带倒数和为 $\log((1+e)/(1-e))+o(1)=O(e)+o(1)$。由 (1)，$|G_\ell(n)|\le2C_1H_r/\ell$。故选 $e\ll b$，可使括号中的实际中带扣费至多 $M_r/4$；再固定 $\delta\ll b/B^2$ 吸收绝对误差，得到 $K_n(T)\ge(V/2)M_r$。此处 $\delta$ 仍依赖 $B$，$e$ 的先验小常数无需依赖 $B$。式 (5) 也可直接用中带实际边际和代替统一上界。

## 接原题和仍缺的条件

固定相容右轮时，过去转移直接用同一整份预选 $F$。若使用有限个相容右轮的并集，在 $K_n(T)$ 的真实通过点中选一条至少有固定比例的右轮即可。由 $P_r\gg J^{-2}$，固定 $b,B$ 下 $K_n(T)\gg X/(L^4J)>X/L^5$，有限分轮后仍超过门槛。预先对所有固定轮对并入转移例外，合并后为幂次例外。真陈左端和真 $q,q+6$ 在同一个分解中。所有原目标轮都具备假设时，量词给冻结题的结论。若只给 $b=b(X)\to0$ 并相应让 $e$ 也趋零，式 (3) 目前不能给固定的例外指数。整体的 $M_r\ge bH_r$ 仍需对所有充分大 $X$ 证明。[真左转移](../Chen39LogSparseTrueLeft.md#支付原项目的陈素数转移误差) · [冻结声明](../../public/statement.txt)

有限复核通过 150,579 组二维奇偶截断、175 条模 1050 原目标行，以及用实际 21 个真右端在完整 CRT 周期逐格核对的 12 张直方图和 120 个混合矩。这些复核检查了轮类、等式和符号，渐近结论由以上解析推导给出。
