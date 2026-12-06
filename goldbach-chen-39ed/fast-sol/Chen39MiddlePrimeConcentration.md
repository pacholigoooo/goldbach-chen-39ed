# 次指数两级筛的逐目标集中

## 定理与原窗

令 $L=\log X$，$D=c\sqrt{L\log L}$。固定 $0<b_0<b_1$ 和 $\nu>0$，记 $T_i=e^{b_iD}$、$M=Xe^{-\nu D}$。目标在一个长度 $\asymp X$ 的整数区间内，$F$ 是预先固定、支撑在长度 $O(X)$ 的右窗内的任意 $[0,1]$ 权，两窗的端点均为 $O(X)$。固定物理左窗指示 $I(p)$，允许取 $I=1$，也允许用 $I(p)=1_{1\le p\le 2X}$ 处理随 $n$ 移动的 $q<n$ 边界。令

$$
g_\ell(p)=1_{\ell\mid p(p+2)},\qquad a_z(p)=\prod_{\ell\le z}(1-g_\ell(p)),\qquad
K_i(n)=\sum_qF(q)I(n-q)a_{T_i}(n-q),\qquad V=\prod_{T_0<\ell\le T_1}(1-2/\ell).
$$

若

$$ b_0>\nu,\qquad 2b_0\nu c^2<1, \tag{1} $$

则对任意固定 $\delta>0$，存在 $\rho>0$，使得除 $O(X^{1-\rho})$ 个目标外，

$$ |K_1(n)-VK_0(n)|\le\delta K_0(n)+\delta M. \tag{2} $$

常数和起算点对 $F$ 一致。固定原轮只须限制目标和右端到相应的类。尤其 $b_0=1+\epsilon,\ b_1=2+\epsilon,\ \nu=1$ 且 $0<c<1/\sqrt{2(1+\epsilon)}$ 时，$V\to v_*=[(1+\epsilon)/(2+\epsilon)]^2$；在这些目标上，$K_0(n)\ge Xe^{-D}$ 蕴含 $K_1(n)\ge (v_*/2)K_0(n)$。右端可以原样限制为真实差六双陈库，条件中的库存下界仍需独立证明。极限用 [Mertens 的素数倒数估计](https://gdz.sub.uni-goettingen.de/id/PPN243919689_0078?tify=%7B%22view%22%3A%22info%22%2C%22pages%22%3A%22%5B50%5D%22%7D)。

## 高素数层的高矩

记 $\mathcal P=\{\ell:T_0<\ell\le T_1,\ \ell\text{ 为素数}\}$，并记

$$ P_j(p)=\sum_{\substack{S\subset\mathcal P\\|S|=j}}\prod_{\ell\in S}g_\ell(p),\qquad
\mu_j=\sum_{\substack{S\subset\mathcal P\\|S|=j}}\prod_{\ell\in S}\frac2\ell. \tag{3} $$

下述高矩允许 $g_\ell$ 是模 $\ell$ 任意两个不同剩余类的指示。取任意长度为 $H$ 的连续目标窗，$w(q)$ 固定、$|w|\le1$，支撑长度 $O(H)$，并假设 $T_1^2\ll H$。令 $\|\cdot\|_{2k,H}$ 为物理目标均值下的归一范数。每个固定整数 $j\ge1$ 都满足

$$
\frac{\left\|\sum_q w(q)(P_j(n-q)-\mu_j)\right\|_{2k,H}}{H}
\ll_j \frac{k(1+\log(2H)+kj)^{j-1}}{T_0}
+(1+\log(2H)+kj)^j\left(\frac{T_1^{2kj}}{H}\right)^{1/(2k)}. \tag{4}
$$

先在各 $\ell\in\mathcal P$ 的目标坐标取独立均匀的 CRT 模型。对一组素数 $B\subset\mathcal P$，令

$$ Z_\ell(r)=\sum_q w(q)(g_\ell(r-q)-2/\ell). $$

实权下 $Z_\ell$ 均值零，且 $|Z_\ell|\ll H/\ell$。在模 $\ell$ 上，非零频率的 $g_\ell$ Fourier 系数绝对值至多 $2/\ell$。各既约频率 $h/\ell$ 的距离至少 $T_1^{-2}$，用加法大筛得

$$
\sum_{\ell\in B}\mathbb E|Z_\ell|^2
\le \frac4{T_0^2}\sum_{\ell\in B}\sum_{h=1}^{\ell-1}|\widehat w(h/\ell)|^2
\ll \frac{(H+T_1^2)\sum_q|w(q)|^2}{T_0^2}\ll\frac{H^2}{T_0^2}. \tag{5}
$$

取 $B_*=H/T_0$。在 $|t|\le c_1/B_*$ 时，由 $e^x=1+x+O(x^2)$ 和独立性，$\mathbb E\exp(t\sum Z_\ell)\le\exp(O(t^2B_*^2))$。在 $t=\pm c_1/B_*$ 用 Markov 并积分，得到 $\|\sum Z_\ell\|_{2k}\ll k B_*$。复权分别取实部和虚部。式 (5) 中的 $T_0^{-2}$ 来自一起处理所有素分母。 [Montgomery–Vaughan 的加法大筛](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

对 $j>1$，将 $\mathcal P$ 中的素数独立均匀染为 $j$ 色。任意 $j$ 个不同素数恰覆盖全部颜色的概率为 $j!/j^j$，故 $P_j(p)$ 等于 $j^j/j!$ 乘各色素数和乘积的染色均值，$\mu_j$ 也有同一表示。固定染色，将各色和写成 $\mu_B+Y_B(p)$，其中 $Y_B=\sum_{\ell\in B}(g_\ell-2/\ell)$，$\mu_B=\sum_{\ell\in B}2/\ell\ll1$。展开后每个非常数项有一个可选的中心化颜色。条件于其余颜色的所有 CRT 坐标，新的右权仍固定，且绝对值由其余颜色的 $\max_{q\in\operatorname{supp} w}|Y_B(n-q)|$ 的乘积控制。对选中颜色用 (5) 及其高矩。给定任一 $q$，$\mathbb E\exp(\sum_{\ell\in B} g_\ell(n-q))\ll1$；对 $O(H)$ 个 $q$ 取并再积分，得上述最大值的 $2k$ 范数 $O(1+\log(2H)+k)$。这些最大值在不同颜色间独立，故每个有号项的范数至多 $O_j(k(1+\log(2H)+kj)^{j-1}H/T_0)$。对各项和染色均值取三角不等式，得到 (4) 的首项。

回到物理目标时，先对实权展开第 $2k$ 次幂。每项涉及至多 $2kj$ 枚带内素数，周期至多 $T_1^{2kj}$。对周期为 $d$ 的非负函数 $f$，逐类点数给 $|\mathbb E_{\mathrm{phys}}f-\mathbb E_{\mathrm{CRT}}f|\le(d/H)\mathbb E_{\mathrm{CRT}}f$。展开项取绝对系数后的 CRT 主量之和恰为

$$ \mathbb E_{\mathrm{CRT}}\left(\sum_q|w(q)|(P_j(n-q)+\mu_j)\right)^{2k}. $$

这里 $P_j(p)\le (\sum_{\ell\in\mathcal P}g_\ell(p))^j/j!$，以上述指数矩再次对 $q$ 取并，得 $2k$ 次根上界 $O_j(H(1+\log(2H)+kj)^j)$。乘周期费用后取 $2k$ 次根，给出 (4) 的第二项。复权仍同样分别处理实部和虚部。这个比较先控制展开的非负 CRT 均值，保留了整段素数的总倒数规模。

## 低筛的绝对逼近

由 (1) 选固定 $0<t<1$、$\lambda>0$ 和 $0<\theta<1$，使

$$ 2b_0\nu c^2<\lambda<1-t,\qquad \lambda/(1-t)<\theta. $$

令 $m=2\lfloor\lambda L/(2\log T_0)\rfloor$。从 $T_0$ 往下在 $T_0^{t^i}$ 处分块，直到端点不超过固定常数 101，底部素数精确处理。块数 $R=O_t(1+\log\log T_0)$，每块 $\sum_\ell \mathbb E g_\ell\ll_t1$。对每块用第 $m$ 阶偶 Bonferroni 上权 $U_i$，相邻差 $E_i$ 是第 $m+1$ 阶的非负标记和。记 $a_b$ 为底部精确筛，$U=a_b\prod_iU_i$。区块真指示介于 $U_i-E_i$ 与 $U_i$ 之间且非负，逐块换入真指示给

$$ 0\le U-a_{T_0}\le a_b\sum_iE_i\prod_{v\ne i}U_v. \tag{6} $$

右侧 CRT 均值为 $O_t(R\Delta\exp(R\Delta))$，其中 $\Delta=C_t^{m+1}/(m+1)!$。所有展开项的低平方自由模数 $d$ 都至多 $O(T_0^{(m+1)/(1-t)})\le X^\theta$，因为各块最多使用 $m+1$ 枚素数，块上沿指数之和至多 $1/(1-t)$。上权的模数系数 $\lambda_d$ 满足 $|\lambda_d|\le1$，右侧的系数至多 $R$。逐模数数实际左变量区间上的根，边界合计 $O(R X^\theta(1+\log X))$，所用 $\sum_{d\le Q}2^{\omega(d)}\le\sum_{d\le Q}\tau(d)\le Q(1+\log Q)$。又

$$ m\log m=\left(\frac{\lambda}{2b_0c^2}+o(1)\right)D. $$

因此某个固定 $\eta>0$ 下，对任何含全部物理左差的长度 $O(X)$ 区间，

$$ \sum_p |U(p)-a_{T_0}(p)|\ll Xe^{-(\nu+\eta)D}. \tag{7} $$

## 同一目标低掩码如何保留

令 $Z_j(p)=P_j(p)-\mu_j$。在 $p(p+2)\ne0$ 的物理范围，$|Z_j(p)|\ll_j (1+L/D)^j$，因为 $p(p+2)$ 所含带内素数至多 $O(L/D)$。用 (7) 将 $a_{T_0}Z_j$ 换成 $U Z_j$，与 $FI$ 卷积后对每个目标误差皆为 $o(M)$。若允许 $p=0,-2$，两点在真掩码上为零，各自在替换式中的绝对误差至多 $X^\theta(1+T_1)^j=X^{\theta+o(1)}$，也可支付。

展开 $U=\sum_d\lambda_d \prod_{\ell\mid d}g_\ell$。固定一个低模 $d$ 和其一个坏根 $a$，考虑

$$ C_{d,a,j}(n)=\sum_{q\equiv n-a\ (d)} F(q)
                              Z_j(n-q). $$

在目标类 $n=b+dn'$ 中，置 $q=b-a+dq'$。带内 $\ell$ 与 $d$ 互素，故 $g_\ell(a+d(n'-q'))$ 仍是两个不同坏根的指示，且局部平均仍是 $2/\ell$。在 $n'$ 上 (4) 的目标及右支撑长度均按 $H_d\asymp X/d$ 计。对所有 $b$ 的归一矩取加权平均，即得同一范数界。这里每次只针对一个低进程取高矩，整体低模只用一次。

固定容斥最大阶 $J$。取 $k=\lfloor\kappa L/D\rfloor$，$\kappa>0$ 固定且足够小，使 $(1-\theta)/(2\kappa)>J b_1+b_0+2$。对每个 $d\le X^\theta$，有 $H_d\gg X^{1-\theta}$ 及 $T_1^2\ll H_d$；(4) 的物理比较项在归一后 $\ll L^{C_J}e^{-(b_0+1)D}$。对所有 $d,a$ 用 Minkowski，进程长度损失为 $X/d$，而

$$ \sum_d\frac{2^{\omega(d)}|\lambda_d|}{d}
\le\prod_{\ell\le T_0}(1+2/\ell)\ll (1+\log T_0)^2. $$

所以 $\|\sum_q F(q)U(n-q)Z_j(n-q)\|_{2k}\ll_J Xe^{-b_0D}L^{C_J}$。固定物理指示 $I$ 只多 $O(L)$。具体是取周期 $P\asymp X$ 且大于全部有符号差的跨度，把 $I$ 展开为离散 Fourier 级数。区间指示的 Fourier 系数绝对和为 $O(1+\log P)$，由几何级数即可见。每个频率只调制 $F(q)$ 并在目标端乘模为一的相位，(4) 对这类复权仍一致。

因为 $b_0>\nu$，对 $j\le J$ 和任意固定 $\delta'>0$，(7) 与 Markov 不等式给

$$ \left|\sum_q F(q)I(n-q) a_{T_0}(n-q) P_j(n-q)-\mu_j K_0(n)\right|\le\delta' M \tag{8} $$

除至多 $O(X^{1-\rho})$ 个目标外成立，例如可取 $\rho=\kappa(b_0-\nu)/4$。第 0 阶精确。由于 $\sum_{\ell\in\mathcal P}2/\ell\ll1$，模型的 Bonferroni 截断偏差由 $\mu_{J+1}\le C^{J+1}/(J+1)!$ 控制。选一对相邻奇偶阶使偏差至多 $\delta$，再在 (8) 选 $\delta'\le\delta/(J+1)$，对非负权 $F I a_{T_0}$ 作 Bonferroni，便得 (2)。

## 接到原窗真陈左端

取 $b_0=1+\epsilon,\ b_1=2+\epsilon,\ \nu=1$，并用官网的全范围 $q\le n$。固定 $0<\epsilon'<\min(\epsilon,1/2)$、$1<\gamma<(2+\epsilon)/(2+\epsilon')$，令 $D'=\gamma D$，$T'=e^{(2+\epsilon')D'}<T_1$。先将 $c$ 固定得足够小，使旧任意右库真陈转移可取该 $D'$。则每个好目标上

$$ K(T')\ge K_1\gg K_0\ge Xe^{-D}\gg Xe^{-D'}. $$

因此旧转移给同一整份 $F$ 内至少 $\gg K_0(D/L)^2$ 个不同的真正陈左端，仍可要求两左式固定正幂粗糙，合并后的例外仍有幂次节省。这里旧门槛通过 $D'>D$ 支付了两级筛的固定比例损失。原真实右库的 $K_0\ge Xe^{-D}$ 仍是冻结题所需的供给条件。[旧转移对任意右库的末段](../Chen39SubexponentialTrueLeft.md#全右窗只需更小的预筛)

## 任意固定 $c$ 的窄库、单模与边界

- **无低掩码与近门槛的稀库。** 只用 (4) 的 $d=1$ 情形，在任意固定 $c$ 且 $b_0>\nu$ 时，带内筛后的数为 $V N_n+O(\delta N_n+\delta M)$，幂次例外同样有效，此处 $N_n=\sum_qF(q)I(n-q)$。带内通过数加 $K_0$ 再减 $N_n$ 是 $K_1$ 的下界。因此若 $K_0\ge M$ 且 $K_0\ge (1-v_*/4)N_n$，其中 $v_*=(b_0/b_1)^2$，则 $K_1\ge (v_*/4)K_0$，除同类幂次例外。固定的 $N=\sum F\le M/(1-v_*/4)$ 是一个充分条件。
- **完整单进程。** 若 $F$ 是固定右窗内一个完整等差类，任一 $n$ 的物理窗口内达到 $K_0\ge Xe^{-D}$，则该类步长 $m_0\ll e^D$。若某个 $\ell\mid m_0$ 强制命中低根，则 $K_0=0$。否则 $K_i=H_n V_i(1+o(1))$，其中 $H_n$ 是窗口内整数项数，$V_i$ 是省去 $\ell\mid m_0$ 的局部积；若在相应截止内有强制根，则该筛后数为零。证明是直接在该进程上用 (6) 的上下权，取一个固定小的 $\lambda>0$，频率换元后的低根数至多 2。采用各自的 $T_i$，均值夹差 $O(H_n e^{-\eta_iD})$，逐模数的端点误差 $X^{\theta+o(1)}$；因 $H_n\ge Xe^{-D}$ 且 $V_i\gg(1+\log T_i)^{-2}$，两者皆为相对小量。若 $b_0>1$，带内素数与 $m_0$ 互素，即得逐目标 $K_1=(V+o(1))K_0$，适用于任意固定 $c$。
- **任意库的单素模费用。** 每个带内素数在每个目标最多删 $O(X/\ell+1)$ 个右端。若保留真低掩码，由 $F\le1$ 上界为在两个实际模 $\ell$ 的长度 $\asymp X/\ell$ 的完整左进程筛 $p,p+2$。上一条的区间上权给 $O(X/[\ell(1+\log T_0)^2])$，因 $\ell$ 与低素数互素。总共 $o(e^{(b_0-\nu)D}(1+\log T_0)^2)$ 枚素数也只能删 $o(M)$ 个点。这个计数排除了一枚高素数模的集中构造。
- **首指数低于 1 时，密度反例可保留真子库。** 取 $T_0=e^{bD}$，$b<1$，并取一枚 $T_0<m\asymp e^{(b+\xi)D}<T_1$ 的素数，$b+\xi<1$。从同一相容固定轮的任何已有右库 $C$ 中取模 $m$ 最大的一类 $F$，只须 $|C|/(mM(1+\log T_0)^2)\to\infty$，其中 $M=Xe^{-D}$。选同余目标 $n$ 使 $n-q\equiv0\pmod m$，并保留兼容的小轮。对每个固定 $q\in F$，在此目标进程筛 $p,p+2$，由上一条的区间模型及其长度 $\asymp X/m=X^{1-o(1)}$，得 $\gg X/[m(1+\log T_0)^2]$ 个低筛命中。交换求和，$K_0<M$ 的目标合计至多 $O(MX/m)$，是总量的小量。再用 $K_0(n)\le|F|$，推出 $\gg X/[m(1+\log T_0)^2]=X^{1-o(1)}$ 个目标有 $K_0\ge M$，而 $K_1=0$。相容右窗可取原中央窗，使所有左差为正。若 $C$ 原有真右端条件，则子库也保留这些条件；所需的密度下界仍是一项前提。任意库的无条件反例可把相容窗内整行取作 $C$。[原来单进程反例与真左转移](../Chen39SubexponentialTrueLeft.md)

当 $b_0=1+\epsilon$、$\nu=1$ 而 $2b_0c^2\ge1$ 时，上述低掩码逼近的可用阶数给不了低于 $Xe^{-D}$ 的绝对误差；稀库或单进程特例仍适用。对任意预选库的该参数区间，本文未推出结论。正库和负库可以分别应用 (2)，两次误差按两库总通过数支付。净有号量若有额外抵消，本估计不给相对误差，也不给原固定差六的真实供给下界。

有限复核覆盖 384 个颜色多项式实例、8,400 个低进程换元实例、9 个物理与 CRT 的偶次矩比较，以及 18,003 个分块上权与缺额的逐点实例。解析依据为以上推导。
