# 用两组三素数的等差数列分布筛出完整 39ed 右端

本稿给出 39ed 的一个条件充分准则。假设只涉及三条普通素数线性式在进程中的计数。固定差六的三素数计数本身仍未证。写 $L=\log X$、$H=\log L$，右端取在 $I=(\lfloor5X/6\rfloor,\lfloor7X/8\rfloor]$。

| 支 | $q$ | 要求为素数的三项 | 仍须筛至 $P_2$ 的 $m$ |
|---|---|---|---|
| A | $30j+17$ | $q,\ q+6,\ (q+8)/5=6j+5$ | $q+2=30j+19$ |
| B | $30j+23$ | $q,\ q+6,\ (q+2)/5=6j+5$ | $q+8=30j+31$ |

如果三项为素数且 $\Omega(m)\le2$，两个右端 $q,q+6$ 都是原题的陈素数。取 $n\equiv4\bmod6$。当 $n\bmod5\in\{1,3,4\}$ 时选 A，其余取 B，使 $n-q,n-q+2$ 在 5 处均非零。两条左式以及 $m$ 均避开 2、3、5。7 可直接纳入下面的小素数筛。若使用旧的模 1050 轮行，也可令 $j\equiv1\bmod5$ 并选择 $j\bmod7$，因为三条素数式、$m$ 和两条左式在 7 处总共至多排掉六个类。这是固定细轮的可行性检查。

### 尚需证明的算术输入

对 A、B 分别取整条 $q\bmod30$ 上的三素数集合 $\mathcal P\subset I$，$N=|\mathcal P|$。给定固定的 $a>0$ 和 $0<\theta<1$。要求所有充分大的 $X$ 两组均有 $N\gg X/L^a$。对素数 $\ell\ge7$，A、B 的三个禁根 $A_\ell$ 分别为 $\{0,-6,-8\}$、$\{0,-6,-2\}$。给定平方自由 $d$ 且其素因子均至少为 7，令 $\nu_d$ 为各素模上避开这三个根的均匀概率之积。定义

$$
 E_d=\max_{b\bmod d}\left|\#\{q\in\mathcal P:q\equiv b\bmod d\}-N\nu_d(b)\right|.
$$

第二个输入是

$$ \sum_{d\le X^\theta}^{*}3^{\omega(d)}E_d=o\!\left(\frac{N}{L H^2}\right). \tag{1} $$

星号表示上述平方自由、与 30 互素的模数。常见的无权写法 $\sum^* E_d\ll N/L^{a+21}$ 已经足够。事实上 $E_d\ll X2^{\omega(d)}/d$，因为 $d<X$ 且 $\ell/(\ell-3)<2$。Cauchy 和 $\sum^*18^{\omega(d)}/d\ll L^{18}$ 使 (1) 的左边至多 $O(N/L^{3/2})$。这两组假设都关于预先固定的三素数集合；完整右库的伴随因子数将在下文筛出。

### 把进程误差送入一个一维筛

令 $T=L^B$，固定的 $B$ 足够大，既满足全右端转移又满足 $B>a+3$。对每个目标 $n$，在 $\mathcal P$ 中先要求 $m,n-q,n-q+2$ 与所有 $\ell\le T$ 互素。限定后的 $m$ 构成一个无重数整数集 $\mathcal A_n$。对 $7\le\ell\le T$，令 $c$ 为 $m$ 的唯一根（A 的 $-2$ 或 B 的 $-8$），有 $c\notin A_\ell$。额外禁根数是 $u_\ell=|\{c,n,n+2\}\setminus A_\ell|$；在 7 处四个原可行类中至少保留一个。令

$$ G_n=\prod_{7\le\ell\le T}\left(1-\frac{u_\ell}{\ell-3}\right),\qquad
 M_n=N G_n,\qquad
 g(\ell)=\begin{cases}0&\ell\le T,\\(\ell-3)^{-1}&\ell>T.\end{cases} $$

最坏每素模失去三类，故 $G_n\gg(\log T)^{-3}$，一致于 $n$。对任意固定 $d_0<\theta$，将 $g$ 乘法延拓到平方自由数。可写

$$
 \#\{m\in\mathcal A_n:e\mid m\}=M_n g(e)+r_e,\qquad
 \sum_{e\le X^{d_0}}\mu^2(e)3^{\omega(e)}|r_e|
       =o\!\left(\frac{N}{LH^2}\right). \tag{2}
$$

若 $e$ 含不大于 $T$ 的素因子，两项同时为零。否则先指定 $e\mid m$ 的一个剩余类，再将低素数的坏事件用相邻奇偶截断作容斥，深度取 $J=2\lceil H^2\rceil$ 及 $J+1$。低部平方自由模数 $s\le T^{J+1}=X^{o(1)}$，每个 $s$ 最多给 $3^{\omega(s)}$ 个剩余类。高低素数范围不交，$es$ 唯一确定 $e,s$，且 $es\le X^\theta$。因此进程误差计入 (1) 至多固定次数。模型中被截掉的总概率至多 $(\sum_{7\le\ell\le T}3/(\ell-3))^{J}/J!$ 的固定倍数，对任意固定 $D>0$ 均为 $O_D(L^{-D})$。逐 $e$ 还带 $Ng(e)$；求和时 $\sum^*3^{\omega(e)}g(e)\ll L^3$，所以得到 (2)。

### Greaves 阈值与因子重数

若
$$ \theta>\frac{1}{2-0.044560}=\frac{12500}{24443}, \tag{3} $$
选 $d_0<\theta$、$g_0<2-0.044560$ 使 $d_0g_0>1$。一维筛的 level 取 $y=X^{d_0}$，则 $m\le X<y^{g_0}$，其中 $m\le X$ 对原窗和两个伴随在充分大 $X$ 时都成立。对所有 $2\le w\le z$，Mertens 估计给
$$ -O(1+\log T)\le\sum_{w\le\ell<z}g(\ell)\log\ell-\log(z/w)\le O(1). $$
上界绝对常数来自 $g(\ell)-1/\ell=O(1/\ell^2)$，下界付一次缺掉的 $\ell\le T$。Greaves 定理 1 对下界参数 $L_G$ 明确保留 $(L_G/\log y)^{1/5}$ 的相对误差。这里 $L_G=O(1+\log T)$，故其贡献一致趋零。$g(\ell)$ 也一致与 1 隔开。原论文给出的 $R=2$ 筛权在上述严格次数范围内有正主项，权有固定上界，余项系数不超过 $3^{\omega(e)}$。由 (2) 得到的加权正量为常数倍的

$$ M_n\prod_{\ell<y}(1-g(\ell))\asymp M_n\frac{\log T}{L}
          \gg \frac{N}{L H^2}. \tag{4} $$


### 可独立复算的 $6/11$ 版本

同样的两个输入在 $\theta=6/11$ 时还可直接用 Richert 权证明。先把有效模级指数记为 $d_0$。取 $\alpha=d_0/4,\ \beta=9d_0/10,\ z=X^\alpha,\ v=X^\beta$，初算 $d_0=6/11$。对在 $z$ 以下粗的平方自由 $m$，使用
$$
 1-\frac1\lambda\sum_{\substack{\ell\mid m\\z\le\ell<v}}
        \left(1-\frac{\log\ell}{\log v}\right),\qquad \lambda=3-1/\beta.
$$
若 $\Omega(m)\ge3$，括号之和至少 $\Omega(m)-\log m/\log v\ge\lambda$。该权处处至多 1。正点中的平方费用也由上一节的计数控制。

低筛 $s=4$ 有 $f(4)=2e^\gamma\log3/4$。标出 $\ell=X^t$ 后，剩余模级为 $X^{d_0-t}$，上筛 $s_t=(d_0-t)/\alpha\in[2/5,3]$ 给 $F(s_t)=2e^\gamma/s_t$。当 $s_t<2$ 时把该项的筛截止降到 $X^{(d_0-t)/2}$，用 $F(2)$ 和两处 Euler 积之比，得到同一上界。所有截止均为固定正幂。按 $g(\ell)=1/(\ell-3)$ 作部分求和，扣除积分为
$$
 \int_\alpha^\beta\frac{1-t/\beta}{t(d_0-t)}\,dt
 =\frac1{d_0}\log\frac{\beta}{\alpha}
  +\left(\frac1{d_0}-\frac1\beta\right)\log\frac{d_0-\alpha}{d_0-\beta}.
$$
在该上筛中应排除已经标出的 $\ell$；其在 $z$ 以上，降截止后仍在筛范围外。各余项的同一平方自由模数至多有 $\omega(e)$ 种标记，加上下筛一次后仍由 (2) 支付。去掉正的公因子，主项余量在 $d_0=6/11$ 为
$$
 \frac{26}{27}\log3-\log(18/5)+\frac19\log(15/2)>0 .
$$
乘 27 再取指数，恰为整数不等式 $3^{26}15^3 5^{27}>2^3 18^{27}$。由严格性，可在 $6/11$ 左侧固定一个足够近的 $d_0$，给低部容斥留出模级。这个版本只用线性筛的初始显式函数。[Heath-Brown 讲义，线性筛与 Richert 权](https://arxiv.org/pdf/math/0209360)

若仅有 $\theta=1/2$，Sol 另给出一个切换方案。它还要求给两条真素条件加权后的三素积在 $X^{0.45}$ 以内有分布估计，且该库存的总量至多为原三素库的 $(1/2+o(1))$。在这些新增假设下，归一化筛余量严格大于 $1/1000$。两支的乘积变量相差 12，直接的裸三素半级估计尚不足以支付切换费用。[半级切换的精确输入和整数核验](fast-sol/Chen39BareTripleHalfSwitch.md)

### 保留原三素积的较浅逆筛

两支按上述半级方案保留完全相同的三个因子范围、实际素数条件及物理窗口。正向进程仍到 $X^{0.4995}$。若两支各有 $\limsup K_i/N_i\le1/2$，逆向只需对 $d\le X^{19/50}$、每个素因子 $\ell\le X^{1/8}$ 的平方自由模数，满足半级稿式 (S) 的误差估计。取有效指数 $d_f=0.4994,\ d_s=0.3799$，小素数容斥的 $X^{o(1)}$ 模数积由两侧预留的指数吸收。另一个选择是保留原逆向 $X^{0.45}$ 的分布假设，将容许的 $\limsup K_i/N_i$ 放宽至 $0.59$。这两种条件各自足够，实际裸三素库存和带两素数条件的逆向分布仍待证明。[各支输入及转移](fast-sol/Chen39BareTripleHalfSwitch.md)

$$
W=f_0(s)-\tfrac12\int_1^b F_0(s-t)\,\frac{dt}{t}
=\frac1{2s}\left(\log\frac{(s-1)(s-b)}{b}-J_s\right),\qquad
J_s=\int_3^{s-1}\frac{\log(u-2)}{u-1}\log\frac{u(s-u)}{s-1}\,du.
$$
确实，$s f_0(s)=\log(s-1)+\int_3^{s-1} f_0(u-1)\log((s-1)/u)\,du$。在标记积分中，$s-b<3$，对 $u$ 换序后的内积分为 $\int_1^{s-u}dt/[t(s-t)]=s^{-1}\log((s-u)(s-1)/u)$。两式合并即得上式。在 $s-t<2$ 的末段，按原稿降低该项上筛截止，所得归一化上界仍为 $1/(s-t)$。[线性筛的递推](https://arxiv.org/pdf/1512.03213#page=30)

固定 $u\ge3$ 时，$u(s-u)/(s-1)$ 随 $s$ 增加，且在 $3\le u\le s-1$ 至少为 1，故 $J_s\le J_5$。代 $u=3+x$、$v=(1-x)(2+x)/4$。以 $\log(1+v)\le v(1-v/2+v^2/3)$ 和 $\log(1+x)$ 的十一阶交错上界积分，得 $J_5\le2124024769/70572902400$。第一种条件取逆筛截止 $X^{1/8}$，深度 $s'=8d_s\in[3,4]$。用 $s'F_0(s')\le1+(s'-3)^2/4$，逆扣的一半至多为 $(1+(8d_s-3)^2/4)/(40d_s)$，净余量大于 $1/30000$。高部 Rosser 权的素因子均在该截止内，低部素因子也满足它。第二种条件取 $d_s=0.449$、深度 3，逆扣的一半至多为 $0.59/(20d_s)$，净余量大于 $1/10000$。两个余量都在取渐近误差之前。[积分与严格常数](Chen39HalfSwitchMargin.lean) · [深度 3 至 4 的上筛函数](Chen39RosserFourBound.lean#L136)

有限核对说明了上限里 $\limsup$ 的作用。在 $X=10^8$，两支实际 $K_i/N_i$ 分别为 $841/1690$ 和 $833/1740$。在 $X=2\cdot10^8$，B 支有 $N_B=1504$、$K_B=770$，因而 $K_B/N_B=385/752>1/2$。按 $q$ 逐个分解 $m$ 和按三个素因子枚举，得到相同的半整数库存。单个窗口可以越过 $1/2$，是否有上述渐近上界仍是开放输入。[可复算两种尺度的程序](../tools/CheckChen39BareTripleSieve.py)

### 本轮核对的项目模块

在 $X=10^8$ 的上述右窗实算，两条完整模 30 行分别有 845、870 个三素数点，仍待筛的 $m$ 真有至多两个素因子者分别为 429、454 个。只再检查 7、11、13 的两条左根和 $m$ 根，遍历这些素模的目标余类后，合格真右端最少分别为 62、58 个。Lean 单独验证了分支因式分解、轮类覆盖和 $6/11$ 的严格对数不等式。有限计数对 (1) 的渐近假设不给出证明。[有限核对程序](../tools/CheckChen39BareTripleSieve.py) · [四条 Lean 声明](Chen39BareTripleSieve.lean)

在官方提交 7038cd12 上，受信的 ChenTailGrh 给出 GRH 前提下单个陈素数的计数下界；ShiftedChenSwitching 允许任意非负同点权，输出一个平移数平方自由且至多有两个素因子的下界表达式。RatiosUniformPrimePairs 的作者证明其任务中给定的 ζ 比值前提自相矛盾。以上结论均没有给出 (1) 所要求的实际三素数进程分布。[ChenTailGrh](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7038cd12c4beaf0ad91f0f75447450257d9ccd3f/lean/Conjectures/TwinPrimes/ChenTailGrh.lean) · [ShiftedChenSwitching](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7038cd12c4beaf0ad91f0f75447450257d9ccd3f/lean/Conjectures/TwinPrimes/ShiftedChenSwitching.lean) · [RatiosUniformPrimePairs 源码说明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7038cd12c4beaf0ad91f0f75447450257d9ccd3f/lean/Conjectures/Goldbach/RatiosUniformPrimePairs.lean)

截至 12 月 3 日 01:30，主分支又增加八次提交。新完成的模 12 估计控制 $x\ge8\cdot10^9$ 时单个算术级数中的 von Mangoldt 和。同期红队列出的“有符号缺失”仍是待证任务。这批改动中没有提供两组固定差六三素数的计数下界。[模 12 最终声明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7587e22da46e6ebb3ce9eb983c1315633a9f61b4/lean/Conjectures/Cuts/Task19932e1fa639300213880aee.lean#L10049) · [官仓新增文件](https://github.com/CGandGameEngineLearner/goldbach-proofs/compare/7038cd12c4beaf0ad91f0f75447450257d9ccd3f...7587e22da46e6ebb3ce9eb983c1315633a9f61b4)
