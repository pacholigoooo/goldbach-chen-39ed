# 困难 A 支的定向三素输入与短标签

固定 $n\equiv16\bmod1050$、$q\equiv647\bmod1050$ 和原右窗 $I$。写 $x=(q+8)/5\equiv131\bmod210$、$v=5x-6=q+2$。裸库 $\mathcal P$ 要求 $x,5x-2,5x-8$ 全为真素，记 $N=|\mathcal P|$。轮上 $n-q,n-q+2$ 的余数为 $419,421$，$v$ 余 $649$，全为轮素数的单位。记 $L=\log X$、$J=1+\log L$、$y=cL$、$M=\prod_{7<\ell\le y}\ell\le X^{1/10}$，以及 $U_b(q)=\prod_{\ell\mid M}{\bf1}_{q\not\equiv b,b+2\pmod\ell}$。实际门槛是
$$
 m_b=\sum_{q\in\mathcal P}U_b(q){\bf1}_{\Omega(v)\le2}\gg XG_b/L^4,
$$
其中 $G_b$ 是 [低轮幂省](真实和集-Sol-低轮幂省.md) 的四右根模型通过率。计数项可同乘 $L^{-3}\prod_{t=x,5x-2,5x-8}\log t=1+O(1/L)$。达到此下界即可用单小因子支的 $a/J$ 门槛。所有组成数都是原窗的真整数。

## 定向分布削减

对平方自由素模，把低件 $d$ 限于 $\ell\mid d\Rightarrow 7<\ell\le y$，高件 $e$ 限于 $\ell\mid e\Rightarrow\ell>y$。设 $D_{\rm lo}=y^{2\lceil J^2\rceil+1}=X^{o(1)}$、$Q_3(k)=\prod_{\ell\mid k}(\ell-3)$。若 $a\bmod d$ 避开裸库的三根 $0,-6,-8$，记 $\nu_d(a)=1/Q_3(d)$，其余为零。记 $E_{d,e}$ 为 $a\bmod d$ 上的最大绝对余项
$$
 \#\{q\in\mathcal P:q\equiv a\bmod d,\ q\equiv-2\bmod e\}
      -N\nu_d(a)/Q_3(e).
$$
可用以下标准型条件替代 [原裸三素进程归约](../Chen39BareTripleSieve.md) 的全模最大类条件：
$$
 N\ge c_0 X/L^3,\qquad
 \sum_{\substack{de\le X^\theta\\ d\le D_{\rm lo}}}^*3^{\omega(de)}E_{d,e}
       =o\bigl(N/(LJ^2)\bigr).
 \tag{D}
$$
无权版本 $\sum^*E_{d,e}\ll N/L^{20}$ 亦足够。唯一的高低因子分解、$E_{d,e}\ll XL^3/(de)$ 和 $\sum_{m\le X^\theta}9^{\omega(m)}/m\ll L^9$ 给出加权误差 $O(N/L^{5/2})$。高件上始终只查询 $v=0$ 的一个类。

在 $7<\ell\le y$ 同时预筛 $v$ 及左两根。每个低除数有至多 $3^{\omega(d)}$ 个类；低块容斥截深 $2\lceil J^2\rceil$，模型余尾任意负对数幂小。局部主项恰为 $G_b\prod_{7<\ell\le y}(1-1/(\ell-3))$。若再预筛 $v$ 至 $T=L^B$，中段只用 $v$ 的唯一禁根，其除数乘进 $e$。预筛 $T$ 与主筛指数之间留固定正幂空隙，所有新增模数为 $X^{o(1)}$。中段与主筛的高模由素因子范围唯一分拆，所以 (D) 支付各有向余项，且不增加所需高件余类。用项目原 Greaves $R=2$ 的阈值 $\theta>12500/24443$，主量 $\gg NG_b/L$。取 $B>6$，平方污染 $O(X/T)=o(NG_b/L)$。此支足够使用任意相容低目标类，假设覆盖的是三素库及一条定向整除轴。固定模 Hardy–Littlewood 的通常量词本身不给这里的增长模余项。 [原 Greaves 剩余项及阈值](../Chen39BareTripleSieve.md#greaves-阈值与因子重数)

## 低于半级的有号补充与真短标

取固定 $0<\epsilon<1/40$、$\alpha=1/4-\epsilon$，而 (D) 只取 $\theta=1/2-\epsilon/2$。令 $B_\alpha(q)={\bf1}_{q\in\mathcal P,\ P^-(v)>X^\alpha}$、$R_\alpha(q)=B_\alpha(q)\lambda(v)$，$A_b=\sum_qU_b(q)B_\alpha(q)$。以 $D=X^{1/2-\epsilon}$ 筛中高部，此时 $s=(1/2-\epsilon)/\alpha=2+\epsilon/\alpha$，$f(s)=2e^\gamma\log(s-1)/s\ge (8e^\gamma/3)\epsilon$。低块按上节展开，主项由完整线性局部积给出
$$
 A_b\ge c_1\epsilon\,NG_b/L\ge c_1c_0\epsilon XG_b/L^4 ,
 \tag{1}
$$
其中 $c_1>0$ 可在该 $\epsilon$ 区间一致取定，$\epsilon$ 先固定再取 $X$ 大。线性下权的高件系数绝对值至多 1，此部的 (D) 权甚至只须 $3^{\omega(d)}$。 [线性筛函数，Matomäki–Shao 附录 A](https://arxiv.org/pdf/1512.03213#page=30)

粗库中 $\Omega(v)\le4$。若有四因子，按重数取最小三素 $s_1,s_2,s_3$，三枚都在 $(X^{1/4-\epsilon},X^{1/4+3\epsilon}]$，且其积 $h\le X^{3/4}$。在每条低允许细类固定 $v=0\bmod h$，用截止固定小幂的四根上筛。每个 $h$ 的上界为 $O(XG_b/(hL^4)+MX^{1/10+o(1)})$。四根主量因子含原低轮各允许类的和。排序后的素因子由 $h$ 唯一确定，累计端点至多 $X^{.95+o(1)}$。Mertens 给三枚标签的倒数和 $O(\epsilon^3)$，所以四因子坏点数
$$
 Q_{4,b}\le (C\epsilon^3+o(1))XG_b/L^4 ,
 \tag{2}
$$
其中 $C$ 与 $\epsilon$ 无关。本步允许重复素数，也允许真素平方作为好点。

另外固定 $\kappa<\alpha$，可取短标集合 $\mathcal S=\{s\ {\rm prime}:7<s\le X^\kappa\}$ 或其中任何子集，定义真实正权
$$
 T(q)=\frac{{\bf1}_{q\in\mathcal P}}{L}
       \sum_{\substack{s\in\mathcal S\\s\mid v}}\Lambda_{\mathbb P}(v/s),
       \qquad \Lambda_{\mathbb P}(r)={\bf1}_{r\in\mathbb P}\log r .
$$
每个正点只有一枚此种标签，$0\le T\le1$；它给真正 $P_2(v)$，且与粗库不交。用普通 von Mangoldt 时，非真素的共因子总误差可先删，裸点数 $O(X^{(1+\kappa)/2}\log X)$，由固定 $s$ 数素幂再求和。逐点从属给出
$$
 m_b\ \ge\ \tfrac12\bigl(A_b+\sum_q U_b(q)R_\alpha(q)\bigr)
             -Q_{4,b}+\sum_qU_b(q)T(q).
 \tag{3}
$$
因 Liouville 按重数，偶号粗点恰含两因子或四因子。裸库里的真素 $v$ 可另行保留，在 (3) 未用它。若对除幂次小比例的 $b$ 有
$$
 \sum_q U_b(q)\bigl(R_\alpha(q)+2T(q)\bigr)\ge-(1-\sigma)A_b ,
 \qquad \sigma>0\text{ 固定},
 \tag{S}
$$
取 $\epsilon^2<c_1c_0\sigma/(4C)$，(1)–(3) 即给真实 $m_b\gg XG_b/L^4$。亦可在固定 $\epsilon$ 直接比较严格余量。该有号条件不需要逐标签的分布，可由正短标补偿负奇偶。

一种标准的充分分布形式。设 $\kappa_X=\sum_q(R_\alpha(q)+2T(q))/\sum_q B_\alpha(q)\ge-1+\sigma$，要求对低件实际序列
$$
 \sum_{\substack{d\mid M\\d\le D_{\rm lo}}}2^{\omega(d)}
 \max_{a\bmod d}\left|
 \sum_{q\equiv a\bmod d}
 [R_\alpha(q)+2T(q)-\kappa_XB_\alpha(q)]\right|
 =o\bigl(X/(L^4J^2)\bigr).
 \tag{S'}
$$
这里只查 $e^{O(J^3)}$ 以内的光滑模数。由 (1) 与 $0\le T\le{\bf1}_{\mathcal P}$ 有 $|\kappa_X|\ll_\epsilon LJ^2$。将 $U_b$ 用上述深度容斥展开；实际误差以此对数幂上界乘整数低块的相邻阶差，仍为任意负对数幂小。由 (1) 及 $G_b\gg J^{-2}$，得到 (S)，略缩小 $\sigma$。本条件只需一个非极端负的全窗平均和一个定向低余项，允许真短标与负符号同账。公开裸素数上的 $\mu(p+2)$ 消去定理尚不给三枚指定真素及粗掩码下的该相对误差；裸三素的总量输入本身也仍开放。 [Lü–Wang–Wu](https://arxiv.org/abs/2610.20242) · [Lichtman](https://arxiv.org/abs/2611.28392) · [既有掩码复核](../fast-sol/Chen39LiouvilleShiftAudit.md)

## 固定 128 右池的单标有号量

在 [已证明的 $P_{29}$ 双真素左端](真实和集-Sol-固定池复核.md#128-枚右端的-p_29) 的原固定轮和子窗里，记 $B_{ij}(n)$ 为两个相应左中心同时真素、两伴随通过原平方自由 $P_{29}$ 条件的指示，$D=\sum_{n,i<j}B_{ij}(n)\gg H/L^{256}$。置 $d_i(n)=\sum_{\ell\le(2X)^{1/3},\ \ell\mid p_i+2}1$，和只遍历素数。若某左伴随违反 $P_2$，它至少有一枚计入的素因子。因此只要同一实际双素对权上证得 $\sum B_{ij}(d_i+d_j)\le(1-\eta)D$，至少有 $\eta D$ 个双真陈左标记对；门槛改为 $(2-\eta)D$ 则至少有 $\eta D/2$ 个含一个真陈左和另一真素左的标记对。除以固定的 $\binom{128}{2}$ 即给不同目标数。该量只查询 $X^{1/3}$ 以内的单标，但保有两个左中心真素及实际 $P_{29}$ 掩码。现有无条件除数矩、单真素 BV 与 $P_{29}$ 计数均未给此有号余量。
