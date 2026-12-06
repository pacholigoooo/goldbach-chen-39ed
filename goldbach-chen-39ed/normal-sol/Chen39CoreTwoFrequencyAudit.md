# 39ed B 支中心的二频与固定零位移

取 $6\mid m$、$0<r<m$、$(r,m)=(5r-2,5m)=1$。固定 $0<c<C$，令物理窗为 $(cX,CX]$；在 $u=r+mk$ 一行上，它对应 $K_0<k\le K_1$，其中 $K_i=\lfloor(E_i-r)/m\rfloor$，$E_0=cX,E_1=CX$。记 $H=K_1-K_0$，$P(t)=1_{\mathbb P}(t)\log t$。两行权为 $f(k)=P(mk+r)$、$g(k)=P(5mk+5r-2)$，$F,G$ 为这两列在该窗内的指数和。固定系数
$$
 W_r=\sum_{K_0<k\le K_1} f(k)g(k)=\int_0^1 F(\theta)\overline{G(\theta)}\,d\theta
$$
精确统计所需的共同核心。移动 $k$ 一格等于将两物理数的关系 $5u-v=2$ 变为 $5u-v=2+5m$。以下估计均保留原共同核心的固定零位移。

## 官仓的实际输入和固定一行的相位

官仓 Task83b0918 在 commit 75740829da384ed4c35c28b6f2798fcf17ae2e19。InsideProgression.MinorSupInput 假设 $q\ge3$、$q(\log N)^{48}\le\sqrt N$、$0\le a<q$、$(a,q)=1$。在整数参数 $Q=(\mathrm{Nat.log}_2(N+2))^{12}$、内层长度 $M=\lfloor N/q\rfloor$ 所定义的主弧补集上，直接输出真素对数和的范数界 $O(M/\log^4 N)$。uniform_of_grh 明取 Goldbach.GRH，冻结定理调用已注册的 LFunction_eq_zero_re。actual_fourth_from_minor_sup 积分的是独臂和的四次方模。[点态输入](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75740829da384ed4c35c28b6f2798fcf17ae2e19/lean/Conjectures/Cuts/Task83b0918ec06adfbe3b67046d.lean#L1552) · [GRH 入口](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75740829da384ed4c35c28b6f2798fcf17ae2e19/lean/Conjectures/Cuts/Task83b0918ec06adfbe3b67046d.lean#L1660) · [冻结调用](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75740829da384ed4c35c28b6f2798fcf17ae2e19/lean/Conjectures/Cuts/Task83b0918ec06adfbe3b67046d.lean#L1768)

分别使用 $(q_1,a_1)=(m,r)$ 和 $(q_2,a_2)=(5m,5r-2)$。每个窗口端点传入 $N_j=q_jK_i+a_j$，所以两端两行的指数坐标都是 $k$。取四个端点的最大 $Q$ 和共用主弧半宽 $Q/K_0$。当 $m\le c_0\sqrt X/(\log X)^{48}$ 且 $c_0>0$ 只依赖 $c,C$ 并足够小，$K_0\asymp H\asymp X/m$，相减得到两行共用小弧上的点态 $O(H/\log^4 X)$。[实窗差与公共小弧](Chen39Center83SmallArcs.lean#L22)

令 $F_*(\alpha)=\sum_{u\in(cX,CX]}P(u)e(u\alpha)$，$G_*(\alpha)=\sum_{u\in(cX,CX]}P(5u-2)e(u\alpha)$，都用 $u$ 作指数坐标。对每个 $r$，
$$
 m^2F(\theta)\overline{G(\theta)}
 =\sum_{j,l\bmod m}
 e\!\left(\frac{(l-j)r}{m}\right)
 F_*\!\left(\frac{\theta+j}{m}\right)
 \overline{G_*\!\left(\frac{\theta+l}{m}\right)} .
$$
两臂因重排都带 $e(-r\theta/m)$，乘积恰好消去这一相位。固定行保留 $j\ne l$ 项。对全部 $r\bmod m$ 等权求和后，内核为 $m\,1_{j=l}$，因此归一化为 $1/m$；再积分用 $d\theta=m\,d\alpha$ 消去这个因子。任意行权 $w(r)$ 则留下 $\sum_r w(r)e((l-j)r/m)$。若改用 $v$ 作为第二臂的物理频率，整圆精确式需用 $e(-2\beta)F_*(5\beta)\overline{\sum_{v\in5(cX,CX]-2,\ v\equiv-2(5)}P(v)e(v\beta)}$。[固定行与加权行的 Lean 恒等式](Chen39CoreTwoFrequency.lean)

## 同一模数范围内的主弧和实际小弧预算

以下是对官仓真素 GRH 区间输入的纸面代入。设 $\lambda_j=q_j/\varphi(q_j)$，$E=\sqrt X(\log X)^2$，$V(\beta)=\sum_{K_0<k\le K_1}e(k\beta)$。在主弧 $\theta=b/d+\beta$，$(b,d)=1$，先按 $k\bmod d$ 分成真素进程，再作 Abel 求和，得到
$$
 F_j(\theta)=B_j(d,b)V(\beta)+O\!\left(dE(1+H|\beta|)\right),\qquad
 B_j(d,b)=\frac{q_j}{\varphi(q_jd)}
 \sum_{\substack{t\bmod d\\(q_jt+a_j,d)=1}} e(bt/d).
$$
非单位的真素值只可能是模数 $q_jd$ 的素因子，合计 $O(\log^2 X)$，已吸收。若 $(d,q_j)=1$ 且 $d$ 平方自由，$B_j(d,b)=\lambda_j\mu(d)e(bz_j/d)/\varphi(d)$，其中 $z_j$ 是该行的根；其他本原频率系数为零。两个根相差 $-2/(5m)\pmod d$，故相同分母的混合主量在本原分子上求和给出 $c_d(2)$。[官仓真素区间 Abel 定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75740829da384ed4c35c28b6f2798fcf17ae2e19/lean/Conjectures/Cuts/Task83b0918ec06adfbe3b67046d.lean#L747)

主弧在圆上两两不交，因为 $Q^3=o(H)$，并可把 $0,1$ 的两个半弧拼在一起。每弧有 $\int |V|^2=H+O(H/Q)$ 与 $\int |V|(1+H|\beta|)\ll Q$。按分母处理线性误差，用 $\sum_{b\bmod d}^{*}|B_j(d,b)|\le\lambda_j$；平方误差用 $\sum_{d\le Q}\varphi(d)d^2\ll Q^4$。由此
$$
\begin{aligned}
\operatorname{Re}\int_{\mathfrak M}F\overline G
 &=H\Sigma_m+
 O\!\left(\lambda_1\lambda_2H Q^{-1/2}
      +(\lambda_1+\lambda_2) E Q^3+\frac{E^2Q^7}{H}\right),\\
\Sigma_m
 &=\frac{5m^2}{\varphi(m)\varphi(5m)}
   \prod_{p\nmid5m}\left(1-\frac1{(p-1)^2}\right).
\end{aligned}
$$
尾和可由 $\varphi(d)\gg d^{3/4}$ 支付。因为 $6\mid m$，无限乘积有统一正下界。取 $Q\asymp(\log X)^{12}$ 时，时间窗允许的最小 $H\gg\sqrt X(\log X)^{48}$ 已使两个 GRH 误差除以 $H\lambda_1\lambda_2$ 后分别为 $O((\log X)^{-10})$ 与 $O((\log X)^{-8})$。例如 $m=6,r=5$ 的每索引常数是 $\frac{45}{4}\prod_{p\ge7}(1-(p-1)^{-2})$；每物理整数的常数还要除以 $6$。

独臂主弧能量为 $O(\lambda_j^2H\log(2Q))$，使用 $\sum_{d\le Q}1/\varphi(d)\ll\log(2Q)$。独臂真素全能量经同一进程素数定理为 $(1+o(1))\lambda_j H\log X$。由于 $\lambda_j\ll\sqrt{\log X}$，小弧自能量仍是 $(1+o(1))\lambda_jH\log X$。因此独立 Cauchy 的半径为 $(1+o(1))\sqrt{\lambda_1\lambda_2}\,H\log X$。加性大筛在每个共同平移频率的混合绝对和支付 $(\pi H+Q^2)\sqrt{\mathcal E_1\mathcal E_2}$，$\mathcal E_j$ 为独臂自能量。把一个独臂的 $O(H/\log^4 X)$ 点态界与另一臂的 $L^2$ 直接相乘，得到 $O(\sqrt{\lambda_j}H^{3/2}/\log^{7/2}X)$。固定 $m$ 时，已编两线性上筛给出 $0\le W_r\ll_m H$。[加性大筛确切签名](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/AnalyticLargeSieve.lean#L924) · [已编共因子素对上界](../../tools/Chen39WeightedLift.lean#L128)

全模数范围也有同量纲的真权上界。只筛 $7\le p\le z$、$p\nmid5m$，每素数恰有 $\nu(p)=2$ 个禁根。用 $D=\lfloor H^{1/5}\rfloor$，$z=D^{1/10}$，$P$ 为这些素数的积。令 $g(d)=\prod_{p\mid d}2/p$、$h(d)=\prod_{p\mid d}2/(p-2)$、$G(D)=\sum_{d\le D,d\mid P}h(d)$。Selberg 主二次型为 $\sum_{\ell\le D,\ell\mid P}y_\ell^2/h(\ell)$，其中 $y_\ell=\sum_{\ell\mid d}\rho_d g(d)$，$\rho_1=1$。取 $y_\ell=\mu(\ell)h(\ell)/G(D)$，反演给 $|\rho_d|\le h(d)/g(d)\le2^{\omega(d)}$，主项为 $H/G(D)$。CRT 余项至多 $(\sum_{d\le D}4^{\omega(d)})^2\le D^2(1+\log D)^6$。

在全部 $d\mid P$ 上以 $h(d)$ 作乘法概率，$\mathbb E\log d=2\sum_{p\mid P}\log(p)/p\le4\log z$。最后一步由 $\lfloor z/p\rfloor\ge z/(2p)$ 和 $\log(\lfloor z\rfloor!)\le z\log z$。故至少 $3/5$ 的质量满足 $d\le D$，
$$
 G(D)\ \ge\ \tfrac35\prod_{p\mid P}(1-2/p)^{-1}
 \ \gg\ \frac{(\log D)^2}{\lambda_1\lambda_2}.
$$
乘积下界用 $\prod_{p\le z}(1-1/p)^{-1}\ge\sum_{n\le z}1/n$，以及剔除 $p\mid5m$ 后的因子比 $\prod_{p\ge7}(1-(p-1)^{-2})>0$。所有实际素对在该筛中存活。因 $H\gg\sqrt X$，乘回两个对数给 $W_r\ll H\lambda_1\lambda_2\asymp H\Sigma_m$。结合主弧，这为小弧提供 $O(H\Sigma_m)$ 的实际绝对预算。有号下界目前为 $-H\Sigma_m+o(H\Sigma_m)$，等价于用主弧误差把 $W_r\ge0$ 改写。

## 两尺度零频

令 $R(h)=\sum_k f(k)g(k-h)$，把窗外系数设为零。模 $D$ 的网格给出精确量
$$
 \frac1D\sum_{a\bmod D}F(a/D)\overline{G(a/D)}
 =\sum_{\nu\bmod D}\left(\sum_{k\equiv\nu(D)}f(k)\right)
                  \left(\sum_{k\equiv\nu(D)}g(k)\right).
$$
在 $m$ 固定时，逐类 GRH 给出这一量的主项 $H^2\Sigma_{m,D}/D$，其中 $\Sigma_{m,D}$ 只乘 $p\mid D,\ p\nmid5m$ 的因子。展开两边各自的 AP 误差，可得 $O_m(HE+DE^2)$，故在 $D=o(H/E)$ 有相对 $o(1)$，这时 $W_r$ 至多占主项的 $O_m(D/H)$。对于 $D\ge H$，该网格确实单独恢复零位移。两个网格同时施加条件会把模变成 $\operatorname{lcm}(D_1,D_2)$；直接做归一化线性组合则在该最小公倍数位移仍保留完整系数 $1$。把两个可估小网格相乘在频率侧使用合成分母，逐类 AP 误差需按合成后的模重新支付。到 $\operatorname{lcm}\ge H$ 时，两列残差的同点协方差就是原缺项。[网格、合成模和有限对角恢复](Chen39CoreZeroMode.lean)

## 已付的三个真权截断项和第一条缺失估计

这一段取 $m,r$ 固定。令
$$
 L_R(n)=\sum_{\substack{d\mid n\\d\le R}}\mu(d)\log(R/d),\qquad
 A(k)=L_R(mk+r),\qquad B(k)=L_S(5mk+5r-2).
$$
取 $R=X^\eta,S=X^\xi$，$0<\eta,\xi<1/2$ 固定。由于两行同时为单位类且 $6\mid m$，$d\mid u,e\mid5u-2$ 强制 $(d,m)=(e,5m)=(d,e)=1$。每个合法 $(d,e)$ 给出一条模 $de$ 的 $k$ 行。另两项保留一边真素，并分别使用模 $me$ 和 $5md$ 的一个互素根。因此下列三项有显式可复算系数：
$$
\begin{aligned}
\sum fB &=
 Hm\sum_{\substack{e\le S\\(e,5m)=1}}
 \frac{\mu(e)\log(S/e)}{\varphi(me)}
 +O_m(SE),\\
\sum Ag &=
 5mH\sum_{\substack{d\le R\\(d,m)=1}}
 \frac{\mu(d)\log(R/d)}{\varphi(5md)}
 +O_m(RE),\\
\sum AB &=
 H\!\!\sum_{\substack{d\le R,e\le S\\(d,m)=(e,5m)=(d,e)=1}}
 \frac{\mu(d)\mu(e)\log(R/d)\log(S/e)}{de}
 +O(RS).
\end{aligned}
$$
最后一项用了 $\sum_{d\le R}\log(R/d)\le R$。三项中乘 $H$ 的系数都趋于 $\Sigma_m$。复算方法是将一元或二元 Dirichlet 级数除以相应的 $1/\zeta(1+s)$ 和 $1/\zeta(1+t)$，剩下绝对可和系数。双截断在 $p\nmid5m$ 的商为 $(1-x-y)/((1-x)(1-y))$，$x=p^{-1-s},y=p^{-1-t}$，在 $s=t=0$ 给出 $1-(p-1)^{-2}$。若 $p\mid m$，商是 $((1-x)(1-y))^{-1}$；若 $p=5$ 且 $5\nmid m$，商是 $(1-y)^{-1}$。单真权的相应局部商在大素数是 $(1-\frac{p^{-s}}{p-1})/(1-p^{-1-s})$。交换绝对可和卷积与极限只用有界的 $\sum_{n\le t}\mu(n)\log(t/n)/n\to1$。后一结论也可由 $\sum_{d\le t}(\mu(d)/d)H_{\lfloor t/d\rfloor}=1$ 得到：用 $H_{\lfloor y\rfloor}=\log y+\gamma+O(1/y)$，在 $d\le\epsilon t$ 直接给 $O(\epsilon)$；其余用 $\sum_{n\le v}\mu(n)=o(v)$ 对 $d/t\in[\epsilon,1]$ 上的有界变差权分部求和。对 $\sum \mu(d)/d=o(1)$ 同理使用 $\sum_{d\le t}\mu(d)\lfloor t/d\rfloor=1$。[已形式化的 Möbius 低阶平均](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/ChenOppositeShifts.lean#L16117)

由有限恒等式，实际中心为
$$
 W_r=H\Sigma_m+\sum_k(f(k)-A(k))(g(k)-B(k))+o(H).
$$
要在线性主量尺度得到正份额，第一条缺失估计是对同一 $k$ 的双残差给出 $\sum(f-A)(g-B)\ge-(\Sigma_m-\delta)H$，其中 $\delta>0$。若只需较小的正库存，也要用具体的正余量胜过所取截断误差。独立的方差估计在这里还有一个真权障碍。任取有限个固定幂次都小于 $1/2$ 的 $L_R$，其任意常系数线性组合在大真素和两真因素都超过所有 $R$ 的半素上取同一个值。对任一合法固定行，分别有 $\gg_m H/\log X$ 个这样的真素和粗半素。后者取较小因子 $p$ 在 $(X^\alpha,X^\beta]$，$\max(\eta,\xi)<\alpha<\beta<1/2$，较大因子 $p'>p$ 在由物理窗决定的定模素数进程中；对小因子求 $\sum_p1/p\sim\log(\beta/\alpha)>0$。在两组上真实权分别至少 $\frac12\log X$ 和恰为零，故任何此类预测的平方残差 $\gg_m H\log X$。有限方差不等式已形式化；粗半素库存和三项主量以上述纸面推导为准。[有限残差恒等式与方差下界](Chen39CoreZeroMode.lean)

若将双残差再拆到 Möbius 长因子，$\Lambda(n)-L_R(n)$ 等于 $\log(n/R)\sum_{d\mid n,\ d\le R}\mu(d)$ 加 $\sum_{d\mid n,\ d>R}\mu(d)\log(n/d)$；和真素权的差只在高次素幂。按 $\tau(n)\ll_\epsilon X^\epsilon$，素幂在固定窗的这些乘积中可并入 $o(H)$。两边长因子的具体项为
$$
 \sum_{a\ll X/R,\ b\ll X/S}\log a\log b
 \sum_{\substack{d>R,\ e>S\\cX<ad\le CX,\;ad\equiv r(m)\\5ad-be=2}}
 \mu(d)\mu(e).
$$
非空 $(a,b)$ 行的 $(5a,b)=1$，可写 $d=d_0+bmj$、$e=e_0+5amj$，每行长度至多 $H/(ab)+1$（以整数端点计）。例如 $m=6,r=5,a=7,b=11$ 的行是 $\mu(23+66j)\mu(73+210j)$；$ab>H$ 的行至多一项。现成乘积 BV 的 $a(d)b(e)\mathrm{highKernel}(de)$ 预算需要独立系数和单个乘积根，上式还要求固定 $5ad-be=2$。对保留这个约束的余项取得集体的有号估计，才会改进固定零位移下界。[官仓乘积 Type-II 的精确输入](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/ChenOppositeShifts.lean#L2647)
