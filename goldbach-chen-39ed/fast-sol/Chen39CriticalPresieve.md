# 临界预筛的共同阻塞和真右库高矩

设 $L=\log X$，$J=1+\log L$，$D=c\sqrt{L\log L}$，$M=Xe^{-D}$。沿用 $p=n-q$、$g_\ell(p)=1_{\ell\mid p(p+2)}$、$a_T=\prod_{\ell\le T}(1-g_\ell)$ 和 $K_n(T)=\sum_q F(q)I(n-q)a_T(n-q)$。$F$ 在看目标前固定。原窗可取固定相容轮，或全范围 $q\le n$。$q$ 的实际区间及 $I$ 的端点为 $O(X)$。

## 共同阻塞的尖锐量级

先取原中央右窗 $I_q$、固定相容小轮 $W_0$ 和一个目标小轮类。设 $\log T\sim D$，令 $\mathcal S\subset(T,T']$ 为任意非空素数族，$W=\prod_{\ell\in\mathcal S}\ell=X^{o(1)}$，记

$$ h(\mathcal S)=1-\prod_{\ell\in\mathcal S}(1-2/\ell),\qquad
   V_0(T)=\prod_{\ell\le T,\ \ell\nmid W_0}(1-2/\ell)\asymp D^{-2}. $$

这里 $W_0$ 包含 2，且两左式在所取相容行避开 $W_0$ 的全部素因子。对任意目标 $n$，该右行内通过低筛又被 $\mathcal S$ 至少一枚素数阻塞的整数容量是

$$ (1+o(1))\frac{|I_q|}{W_0} V_0(T)h(\mathcal S). \tag{1} $$

确实，模 $W$ 恰有 $Wh(\mathcal S)$ 个命中至少一个坏根的类。每个类和固定小轮合并后，实际右区间有 $\asymp X/W$ 项，低根和局部乘积相同。对每类直接作 [分块 Bonferroni 上下夹](Chen39MiddlePrimeConcentration.md#低筛的绝对逼近)，取低秩为 $\asymp L/\log T$、模级小于 $X^{1/2}$，每类的 CRT 夹差为 $o(X/(W D^2))$，区间端点合费也为同阶小量。相对误差对类与 $n$ 一致，可直接在所有命中类相加。任意子库的容量由 (1) 上界。反向固定一个 $n_0\bmod W$，把全部满足 $q\equiv n_0$ 或 $n_0+2\pmod\ell$（至少一枚 $\ell\in\mathcal S$）的右窗点取为 $F$，在目标行 $n\equiv n_0\pmod W$ 上恰达到 (1)，且 $K_n(T')=0$。取原中央右窗时，每个这类目标的左差为正。

写 $T=e^D/A$ 且 $\log A=o(D)$。由 $|\mathcal S|\le\log W/\log T$ 和 $h(\mathcal S)\le2|\mathcal S|/T$ 得

$$ \frac{\text{共同阻塞容量}}M\ll \frac{A\log W}{D^3}. \tag{2} $$

若 $A=O(D^3/L)$，任何 $W=X^{o(1)}$ 的共同素数族只可挡住 $o(M)$。若 $A/(D^3/L)\to\infty$，取 $k=\lceil C D^2/A\rceil$ 枚 $(T,2T]$ 内的素数，其中 $C$ 是充分大的固定常数。固定比例素区间的素数定理保证供给，且 $\log W\ll D+D^3/A=o(L)$。这时 $h(\mathcal S)\asymp k/T$，(1) 给 $K_n(T)\ge M$，而 $K_n(T')=0$，只须 $T'\ge2T$。全行有 $\asymp X/W=X^{1-o(1)}$ 个原目标。因此共同阻塞模型的转折在 $A\asymp D^3/L\asymp_c \sqrt L(\log L)^{3/2}$。[素数定理原文](https://books.google.com/books/about/Recherches_analytiques_sur_la_th%C3%A9orie_d.html?hl=en&id=7e0GAAAAYAAJ&output=html_text) · [Mertens 原文](https://gdz.sub.uni-goettingen.de/id/PPN243919689_0078?tify=%7B%22view%22%3A%22info%22%2C%22pages%22%3A%22%5B50%5D%22%7D)

若要保留一个已有真库 $C_0$，可平均 $n_0\bmod W$，选出含至少 $h(\mathcal S)|C_0|$ 枚右端的被阻塞子库 $F$。对每个固定 $q\in F$ 反向在该目标行筛左式，仍有 $\gg X/(W D^2)$ 个低筛命中。若 $h(\mathcal S)|C_0|/(M D^2)\to\infty$，换序和 $K_n(T)\le|F|$ 给 $\gg X/(W D^2)$ 个目标有 $K_n(T)\ge M$ 且 $K_n(T')=0$。这一步保留所有真实右端条件，所需原库密度是单独前提。

## 真实双陈右库的进程容量

记 $\mathcal F=\{q:q,q+6\in\mathbb P,\ \Omega(q+2),\Omega(q+8)\le2\}$。固定 $\beta_0,\sigma>0$。对任何 $F\subset\mathcal F\cap[X^{\beta_0},CX]$、右区间 $B$ 和模数 $m\le CX$，若 $H=|B|/m\ge X^\sigma$，则一致有

$$ \#(F\cap B\cap\{q\equiv b\pmod m\})\ll_{\beta_0,\sigma}H J^6/L^4. \tag{3} $$

取固定小 $v>0$ 而 $z=X^v$，满足 $z^2=o(X^{\beta_0})$。对每个 $q+2,q+8$，若无 $\le z$ 素因子，则保留为粗的一式；若带 $r\le z$，它的余因子为真素数且大于 $z$。每个伴随在实际点至多有一个这样的标签。若标签整除 $m$，所取类强制该标签；同一个伴随若在模 $m$ 已强制两枚不同 $\le z$ 的素数，本类为空。未强制标签按 $1/r$ 支付。固定两标签后用步长 $m'$，即 $m$ 与标签的最小公倍数。若两标签相同，素数整除 $(q+8)-(q+2)=6$，额外代价为常数。除去整除 $6m'$ 的素数，四条线性式是四个不同坏根。已换成真素商的两式仍与原分支配对。

对这些四根作上筛足够。为得到一致性，把 $z$ 以下的素数按平方根端点分块，跳过 $\ell\le7$ 和 $\ell\mid m'$，第 $i$ 块取偶秩 $2(i+2)$。每块坏根均值和有绝对上界，存活积有绝对正下界；偶上权相对误差由可求和的阶乘尾控制。各块上权乘积的模级 $z^{C_1}$，其中 $C_1$ 绝对固定，因为 $\sum_{i\ge0} (i+2)2^{-i}<\infty$。端点误差至多 $z^{C_1}(1+\log z)^{O(1)}$，按各模的 $4^{\omega(d)}$ 个根求和即可。选 $v$ 小到 $(C_1+3)v<\sigma/2$ 后，这个误差对固定标签行可吸收到筛主量。

未删去的四根积上界为 $\ll J^4/L^4$。确实，跳过的素数中 $\ell\le L^2$ 的代价由 Mertens 控制，$\ell>L^2$ 且 $\ell\mid m'$ 的附加倒数和为 $O(1/L)$。每个非强制标签的倒数和为 $O(J)$，强制标签每伴随至多一个。两标签和上即得 (3)。该证明只调用实际一元进程的整数点上筛。

同样的计数还给任意真实右库的共同阻塞上界。逐个 $\ell\in\mathcal S$ 在两条模 $\ell$ 进程上作上筛，并在素数 $\le T$ 上额外保留 $p,p+2$ 两根。右四根一直筛到 $z$。除去整除 $m'\Delta(n)$ 的素数后，每个额外根与右四根互异，其中 $\Delta(n)=\prod_{\gamma\in\{0,2,6,8\}}(n+\gamma)(n+2+\gamma)$，原窗内 $0<|\Delta(n)|\ll X^8$。采用六根的同一分块上权，局部积上界 $O(J^6/(L^4D^2))$，标签和仍为 $O(J^2)$。故真右库的共同阻塞容量至多

$$ \ll \frac{XJ^8}{L^4D^2}\sum_{\ell\in\mathcal S}\frac1\ell
    \ll M\frac{A\log W}{D^3}\frac{J^8}{L^4}. \tag{4} $$

这里每条模 $\ell$ 行须有正幂长度，足以覆盖 $\ell\mid W=X^{o(1)}$ 的共同阻塞情形。真实子库没有无条件匹配的密度下界。

## 临界线上的单标记高矩和较小门槛

固定 $0<c<1/\sqrt 2$，取 $\alpha,\beta\ge0$、$\alpha+\beta<3/4$。设

$$ T=e^D/L^\alpha,\qquad M'=Xe^{-D}/L^\beta. $$

对任意预选真实 $F\subset\mathcal F$，对每个固定的上沿指数 $b_1>1$，除 $O(X\exp[-\eta L\log L/D])$ 个原目标外，$K_n(T)\ge M'$ 蕴含

$$ K_n(e^{b_1D})\gg K_n(T). \tag{5} $$

阈值的任意固定正倍数亦可用，所有常数对库一致。主要步骤只需估计第一层。选小的固定 $\xi>0$，$1+\xi<b_1$，取中点 $R=e^{(1+\xi)D}$，使 $2\log(1+\xi)<1/4$。忽略右端 $q<X^{1/4}$ 的总损失 $O(X^{1/4})=o(M')$。定义

$$ Z(p)=\sum_{T<\ell\le R}(g_\ell(p)-2/\ell),\qquad
   Y(n)=\sum_q F(q)I(n-q)a_T(n-q) Z(n-q). $$

先将 $a_T$ 换成 [低筛上权 $U$](Chen39MiddlePrimeConcentration.md#低筛的绝对逼近)。可固定 $\theta<1$，用到 $d\le X^\theta$ 的低模数，使 $\sum_p|U-a_T|\ll Xe^{-(1+\eta_0)D}$，其中 $\eta_0>0$。这是因为 $2c^2<1$，同时 $\log T=D+O(\log L)$，所以低秩仍有固定严格余量。物理 $p(p+2)\ne0$ 时 $|Z(p)|\ll 1+L/D$。两点 $p=0,-2$ 的替换费至多 $X^\theta(1+R)$。故逐目标的替换误差都是 $o(M')$。

固定一个低模 $d$、根 $a$、目标余类 $b\bmod d$，在 $n=b+dn'$、$q=b-a+dq'$ 上取高矩，物理目标长度 $H\asymp X/d$。先把 $q'$ 限在任一固定短窗，长度 $G\ge X^s$，其中 $s=(1-\theta)/4$。对理想 CRT 上的每枚高素数 $\ell$、该余类的均值零随机变量 $Z_\ell$，(3) 在模 $d$ 及 $d\ell$ 的应用给

$$ 
 \max |Z_\ell|\ll \frac{GJ^6}{\ell L^4},\qquad
 \sum_\ell\mathbb E |Z_\ell|^2\ll \frac{G^2J^6}{T^2 L^4}.
 \tag{6}
$$

方差用加法大筛，$R^2=X^{o(1)}\ll G$，右系数平方和由 (3) 给 $O(GJ^6/L^4)$。模 $d\ell$ 的短窗长度仍至少 $X^{s/2}$，相同的容量上界一致适用。独立明细用 Bernstein 指数矩并积分，$2k$ 次范数至多常数乘 $\sqrt k$ 倍标准差和 $k$ 倍单项上界，即

$$ \left\|\sum_\ell Z_\ell\right\|_{2k,\mathrm{CRT}}ll \frac GT\left(\frac{\sqrt k J^3}{L^2}+\frac{kJ^6}{L^4}\right). \tag{7} $$

物理比较沿用 [偶矩的 CRT 计数](Chen39MiddlePrimeConcentration.md#高素数层的高矩)，此处每项周期至多 $R^{2k}$，误差取 $2k$ 次根至多 $O(G(L+k)(R^{2k}/H)^{1/(2k)})$。取 $k=\lfloor\kappa L/D\rfloor$，固定 $\kappa$ 使 $(1-\theta)/(2\kappa)>4+\xi$，这个误差比 (7) 的右端小。

移动边界可直接保留。将 $q'$ 的整个支撑放入长度 $O(H)$ 的二进区间包络，长度 $G_j\asymp H2^{-j}$ 的第 $j$ 层有 $O(2^j)$ 个块。任何区间每层至多用两个块；对该层最大值取 $2k$ 范数，只多 $O(2^{j/(2k)})$。乘 $G_j$ 后对所有层求和，所费仍为 $O(H)$。在 $G_j<X^s$ 停下，边界绝对费为 $O(X^s(1+R))$ 每低根。再对所有低根和目标余类合并，这一边界总费为 $X^{\theta+s+o(1)}=o(M')$。故 $I(n-q)$ 与右端的物理窗可随 $n$ 选任意一个区间，低进程的范数保持 (7) 的尺度。整个过程在同一预选 $F$ 里进行。

对低模根求 Minkowski，费用至多 $\sum_d2^{\omega(d)}|\lambda_d|/d\ll (1+\log T)^2$。除逐点 $o(M')$ 余项，$Y$ 的范数于是满足

$$ \|Y\|_{2k}\ll \frac XT\left((D/L)^{3/2}J^3+(D/L^3)J^6\right)
      =\frac XT L^{-3/4+o(1)}. \tag{8} $$

因此 $|Y|\le M'/8$ 的失败比例至多 $\exp(-\eta L\log L/D)$，用到 $\alpha+\beta<3/4$。第一段平均 $\mu=\sum_{T<\ell\le R}2/\ell=2\log(1+\xi)+o(1)$。在原低掩码上直接用并集上界得 $K_n(R)\ge(1-\mu)K_n(T)-Y(n)\gg K_n(T)$。从 $R$ 到 $e^{b_1D}$ 用 [原两级筛定理](Chen39MiddlePrimeConcentration.md#定理与原窗)，取 $1<\nu<1+\xi$ 并把 $\xi$ 固定得足够小，使 $2(1+\xi)\nu c^2<1$。其门槛 $Xe^{-\nu D}=o(M')$。移动窗用下节的端点格将这一步统一，舍入损失 $o(M')$，另添的幂次例外可以吸收。这样得到 (5)；式 (8) 在当前次指数尺度给的例外是 $X\exp(-\eta' D)$。

同法若只保有右进程 $O(HJ^C/L^3)$ 的容量，把 $3/4$ 改为 $1/4$ 仍可闭合。当前真双陈条件给的是四根容量，低掩码和伴随在同一个点保留。原陈真左转移可按旧稿继续接入，只须 $c$ 足够小，最终例外仍受临界首段约束。[旧真陈真左转移](../Chen39SubexponentialTrueLeft.md#全右窗只需更小的预筛)

也可交换库存门槛与例外大小。固定 $0<u<1/2$，改取 $k=\lfloor L^u\rfloor$，在 $D\asymp\sqrt{L\log L}$ 下物理比较更小，(8) 的因子变成 $L^{-1+u/2+o(1)}$。于是 $\alpha+\beta<1-u/2$ 时同一真库结论成立，例外为 $O(X\exp[-\eta L^u\log L])$。

## 任意目标选择尺度时的共用例外集

先固定 $b_1>b_0>\nu>0$、$C>0$ 且 $2b_0\nu C^2<1$。存在固定 $B$、$\rho>0$，使原两级筛（取任意固定小误差容忍）可在共用的 $O(X^{1-\rho})$ 个目标例外之外，对所有

$$ B\log L\le D\le C\sqrt{L\log L} \tag{9} $$

同时推出 $K_n(e^{b_0D})\ge Xe^{-\nu D}\Rightarrow K_n(e^{b_1D})\gg K_n(e^{b_0D})$。$D$ 可在看到目标后任意选择。低秩 $m\sim\lambda L/(b_0D)$ 的 $m\log m/D$ 在 (9) 上最小量级出现在右端，仍有固定严格余量。高矩 $k=\lfloor\kappa L/D\rfloor$ 的模级和指数节省在全段一致。取 $B$ 大到把各固定次幂的 $L$ 吸收到指数节省，便能用统一 $\rho$。对每个单位格 $[D_j,D_{j+1}]$，在低端取 $e^{b_0D_j}$，高端取 $e^{b_1D_{j+1}}$，以 $Xe^{-\nu D_{j+1}}$ 为门槛，证明只多固定常数。由于 $K_n$ 随截止单调，右端命中数大于等于高端格点的命中数，低端实际库存小于等于低端格点库存。再对 $O(\sqrt{L\log L})$ 个格取并即可。

临界 (5) 也可在 $C<1/\sqrt2$ 的对应全段用交叉格端。取 $B$ 更大，使 $\log T/D\ge1-\alpha/B$ 且 $2\log((1+\xi)/(1-\alpha/B))<1/4$，并把低替换误差中的固定次幂及 $L^\beta e^{-(\nu-1)D}$ 吸收掉。式 (8) 的增益在最大的 $D$ 最弱，故全段一致。临界共用例外是 $O(Xe^{-\eta''\sqrt{L\log L}})$；若只用 $D\le B_2\log L$ 的固定倍数区间，首段的 $\exp(-\eta L\log L/D)$ 给出的也是幂次例外。

若真右库是一个全局预选集，截窗可随 $X$ 变化。对每个二倍区间 $Y_0\le X\le2Y_0$，用一次长 $\asymp Y_0$ 的共同目标窗，门槛取 $Y_0e^{-\nu D}$ 或对应的临界门槛。右窗与左窗都可用端点格逼近，格距取 $o(Y_0 e^{-\nu D_{\max}})$（临界门槛另乘 $L^{-\beta}$）仍只需 $Y_0^{o(1)}$ 个端点，四端点舍入为门槛的小量。预选的全局 $F$ 保持固定。对超临界定理取并仍保留幂次，随后并各二倍区间，得到一个全局例外集 $E$ 满足 $\#(E\cap[1,N])\ll N^{1-\rho'}$。临界首段用上一节的最大区间范数统一端点，其余段仍用超临界格。按同样的二倍区间求和得临界全局例外 $O(N\exp[-\eta_1\sqrt{\log N\log\log N}])$。若让 $F$ 在每个尺度任意重新预选，以上共用例外集只保证对每二倍块内事先列好的至多 $Y_0^{o(1)}$ 份库的超临界结论。临界情形可同样合并 $\exp(o(\sqrt{\log Y_0\log\log Y_0}))$ 份预选库。

## 尚缺的原题输入

共同固定阻塞模型在 $T=e^D$ 的容量不足。临界真库高矩给出 $Xe^{-\eta'D}$ 量级的例外。对式 (8) 的对数幂范数节省，若只依靠 Markov 获得幂次例外，需要 $k\gg L/\log L$；当前物理逐项比较的周期 $R^{2k}$ 只允许 $k=O(L/D)$。真实差六右库的逐目标起始供给仍是独立条件；这些结论只用于比较同一库的两级非负筛。

有限复核用三素数完整 CRT 周期核对 (1)，并核对 33,024 个二进区间分解、517 个实际双陈右端上的标签类型和 73,422 个六根实例。以上渐近结论来自解析证明。
