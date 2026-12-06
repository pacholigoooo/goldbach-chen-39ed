# 逐真实伴随的双标记抵扣与右中心 Buchstab 式

仍用 39ed 困难 B 行。写 \(p=5w-2=n-v,\ v=5u-2,\ i+j=k(n)\)，固定左、右原窗 \(I_p,I_v\) 和原可容行 \(w=b+Wi,\ u=a_{\rm row}+Wj,\ m_0=5W\)。用 \(P_0\) 保留真 \(p\) 和原左窗，\(L=\log X\)。在实际伴随为 \(v+8=ts\) 时，\(t\le s\) 唯一，含平方。\(Z=L^{40}\)，\(Z<t\le X^\kappa\)。沿用原 \(B_{\pm,t}\)、完整单位 \(\Xi\) 及两根参考 \(\mathcal Z_{B_{\pm,t}}\)。以下从固定的正参数选择 \(\kappa,\eta>0\)，目标集大小 \(M=|E|\asymp X^{1-\eta}\)。[真实伴随的原定义及联合谱转移](../Chen39CompanionFibers.md)

## 负侧两因子库存的真实上界降到 5.614

固定 \(a=1/10,\ \theta=.499,\ s=\theta/a=4.99,\ c=s-4=.99\)。记 \(S_a=\mathbf1_{P^-(w)\ge X^a}\)，\(A_2=P_0S_a\mathbf1_{\Omega(w)\le2}\)。取两枚不同真标记 \(r<q\)，其中 \(\alpha_r=\log_Xr\)、\(\alpha_q=\log_Xq\) 均至少为 \(a\)，且 \(\alpha_r+\alpha_q\le\theta-2a=.299\)。标记对只在 \(rq\mid w\) 时计，权为 \(2\alpha_r\alpha_q/(1-a)\)。定义左权

$$
F_2(w)=P_0 S_a(w)\frac{2}{1-a}
\sum_{\substack{r<q,\ rq\mid w\\
\alpha_r,\alpha_q\ge a,\ \alpha_r+\alpha_q\le\theta-2a}}
\alpha_r\alpha_q .
\tag{1}
$$

每个标记对强制 \(w/(rq)>1\)，因为 \(w\asymp_W X\) 且 \(rq\le X^{.299}\)。即使 \(w\) 有平方，也有 \(\Omega(w)\ge3\)。对所有参与的不同标记，令 \(A\) 为它们的指数和。实际整积整除 \(w\)，故 \(A\le1+O_W(1/L)\)。若有标记则 \(A\ge a\)，且

$$
2\sum_{r<q}\alpha_r\alpha_q
\le A^2-aA\le(1-a)+O_W(1/L).
$$

因此 \(P_0S_a\mathbf1_{\Omega(w)\ge3}\ge (1+O_W(1/L))^{-1}F_2(w)\)，可将 \(O_W(1/L)\) 选为非负上界。这是对同一个真实 \(w\) 的重复计数，方根和真素权不变。

### 同时适用于每个实际 \(n,t\) 的模型

用余级 \(X^\theta/(rq)\)、筛限 \(X^a\) 的 Rosser 下权。两枚标记的真因子在全部高筛素之上，且在整个展开式中唯一是最大的两枚。因此联合除数系数绝对值不超过 1，因最多的标记指数是 \(\theta-3a=.199\)，标记权本身也小于 1。第 2 位满足 \(S_2+\alpha_2\le\theta-2a+.199<\theta\)。第 3 位虽是余下下权的首项，\(S_3+\alpha_3\le\theta-2a+2a=\theta\)。后续每项从余下 Rosser 的本项或前项受检得到同一界。低块进入第一模数，只增加 \(o(1)\) 的指数。最大因子小于 \(X^{1/3}\)，因此对每个 Vaughan 长边可用原贪心分裂，第二模数仍在固定余类 \(-2\)。

以项目 Dirichlet GRH 及原 \(Q=X^{1/20000}\) 付实际主弧非主误差。原 \(n,t\) 联合谱估计使用的条件逐项成立。主字符仍只有 \(w=0,p=0\) 两根，固定公因子后的未定系数以 \(O(L)\) 绝对上界控制。小弧用原命题 6.6 的真实模对，且除数上限 \(X^{\theta+o(1)}\)。对新下权及原上下权可共同缩小 \(\eta,\kappa\)，以便逐真实 \(n,t\) 取绝对值。低块的硬指示恢复沿用 \(B_t\) 支撑不交。整个过程没有引入左标记和真实右端之间的联合素数渐近。[双标记支撑的实算](Chen39RosserPairRefund.md#双标记下权可在同一真右库上转移) · [逐标签绝对误差](../Chen39CompanionFibers.md#其余弧与物理窗) · [Shao–Teräväinen 命题 6.6](https://arxiv.org/pdf/2006.05954#page=29)

CRT 中每枚标记给 \(1/(r-1)\) 或 \(1/(q-1)\)。令 \(x=\alpha_r/a,\ y=\alpha_q/a\)。剩余深度 \(s-x-y\in[2,2.99]\)，用 \(f(z)=2e^{\gamma_{\rm E}}\log(z-1)/z\)。两次素倒数部分求和中 \(\alpha_r\alpha_q=a^2xy\) 抵消 \(1/(xy)\)，无序标记给 \(1/2\)。结果是 \(F_2\) 的实际下模型系数

$$
C_2=\frac{2a}{1-a}\int_0^c \frac{(c-u)\log(1+u)}{2+u}\,du .
\tag{2}
$$

由 \(\log(1+u)\ge2u/(2+u)\)，再用权 \(u(c-u)\) 关于 \(c/2\) 对称，并对凸函数 \(1/(2+u)^2\) 用 Jensen，得

$$
C_2\ge\frac{2ac^3}{3(1-a)(2+c/2)^2}>.0115 .
\tag{3}
$$

粗糙总库存 \(P_0 S_a\) 的原上模型系数为

$$
C_{\rm up}=\frac{2}{\theta}
\left(1+\int_0^{1.99}\frac{\log(1+u)}{2+u}\,du\right)<5.625 .
$$

这里用上筛延迟方程和 \(2\le z\le4\) 的 \(f(z)\) 首式。被积函数递增，因为 \(1+1/(1+u)\ge4/3>\log3\)。8192 个右端点矩形与下文的有理对数证书给严格上界。于是有非负误差 \(e_{\pm,t}(n)\)，其在 \(E\) 和保留的全部 \(t,\pm\) 上绝对和为 \(o(MX/L^4)\)，满足

$$
\begin{aligned}
((P_0S_a\mathbf1_{\Omega(w)\ge3})*B_{\pm,t})(k(n))
&\ge .0115\,\mathcal Z_{B_{\pm,t}}(n)-e_{\pm,t}(n),\\
(A_2*B_{\pm,t})(k(n))
&\le 5.614\,\mathcal Z_{B_{\pm,t}}(n)+e_{\pm,t}(n).
\end{aligned}
\tag{4}
$$

误差常数可共同扩大。下式用 \(5.625-.0115<5.614\)，严格间隔已吸收统一的线性筛和 Mertens 趋零项。特别可对每个 \(n,t\) 将原 \(5.64\,\mathcal Z_{B_{-,t}}(n)-D_{-,t}(n)\) 换为 \(5.614\,\mathcal Z_{B_{-,t}}(n)-D_{-,t}(n)\)，并和原直接真素上界取较小值。这笔抵扣来自真实至少三因子层，仍需真正的 \(D_{-,t}\) 下界。[原按 \(n,t\) 计费式 (5)](../Chen39CompanionFibers.md#如何用于原有号差) · [线性筛函数](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/weighted-sieves-with-switching/986429394BA969687D48224E177E2F1C)

## 右中心按唯一最小标签的 Buchstab 恒等式

仍取 \(D=\lfloor\sqrt X/L^5\rfloor,\ Y=\exp(L/(1+\log L)^4)\)。固定实际 \(n,t\)，令 \(W_{n,t}(v)\) 保留 \(v\) 的原右约化行、原右窗、反射后的原左窗、\(t\mid v+8\)、真 \(s=(v+8)/t\ge t\)、真 \(u=(v+2)/5,v+6\) 和 \(\log u\)。物理交窗为

$$
I_v\cap[n-P_+,n-P_-)\cap[t^2-8,\infty),\qquad I_p=(P_-,P_+] .
$$

可再乘任意只依赖同一左点的 \(P_0,A_2\) 或真素 \(w\) 指示。以下将 \(B_{\pm,t}(v)\) 都限制在同一交窗，等式对这些共同乘子逐点成立。对真 \(Y<r\le D/Y\) 且 \(r\mid v\)，写 \(m=v/r\)，设

$$
G_r(m)=\mathbf1_{\{P^-(m)>r,\ P^-(m)\ge m/D\}},\qquad
Q_r(m)=G_r(m)\mathbf1_{\{m=\ell^2,\ \ell\ {\rm prime}\}} .
$$

两个实际尺度不等式为 \(v>D^2\) 和 \((D/Y)^3>\sup I_v\)，对充分大 \(X\) 一致成立。前者保证 \(m>D\) 且 \(m>r\)。后者保证真实正三素的最小标签也在 \(r\le D/Y\)。对所有这些 \(r\)，

$$
\frac{\max(r,m/D)^3}{m}\ge \frac{v}{D^2}>1 .
\tag{5}
$$

当 \(r\le m/D\) 时，用 \(m^2\ge vD\)。当 \(r\ge m/D\) 时，用 \(r^2\ge v/D\)。因此 \(G_r=1\) 时 \(m\) 至多有两个素因子。若有两个，其较大者不超过 \(D\)，较小者严格大于 \(r\)。每个正三素的 \(\log v\) 整笔记给唯一最小因子，负半素的 \(\log r\) 原样保留。所需 Buchstab 等式为

$$
\begin{aligned}
G_r(m)-\mathbf1_{\mathbb P}(m)
&=\sum_{\substack{r<\ell\le\sqrt m,\ \ell\ge m/D\\
\ell\mid m,\ \ell\ {\rm prime}}}
\mathbf1_{P^-(m/\ell)\ge\ell},\\
B_{+,t}(v)-B_{-,t}(v)
&=W_{n,t}(v)\sum_{\substack{Y<r\le D/Y,\ r\mid v\\ r\ {\rm prime}}}
\left[\log v\,G_r(m)-(\log v+\log r)\mathbf1_{\mathbb P}(m)
      -\log v\,Q_r(m)\right].
\end{aligned}
\tag{6}
$$

第一式按唯一最小真因子计，\(P^-\) 条件含等号以保留平方，(5) 强制余因子真素。第二式扣去 \(m=\ell^2\)，以符合原三枚互异的定义。平方中心 \(v=r\ell^2\) 的总个数至多 \(O_W(X^{2/3})\)，由 \(r^3<v\) 和 \(\sum_{r\le c_W X^{1/3}}\sqrt{X/r}\) 得出。每目标乘全部实际权的总平方误差为 \(O_W(X^{2/3}L^2)\)，无需假设伴随标签的分布。式 (6) 对每个 \(n,t,v\) 保留同一个点。[原右中心分解、排序和物理权](../normal-sol/39ed-中段半素与三素真权常数.md#升序因子和原权的常数)

### 裸余因子确有主项，以及实际五形限制的缺口

固定实际 \(r,t\)，设 \(N=X/r\)、\(\alpha=\log_X r\) 位于 \((0,1/3)\) 的任一固定紧子区间。取 \(\kappa<\min(\inf\alpha,1/6)\)。先只保留物理交窗 \(I\) 与真标签 \(t\) 所给的同余条件。模数 \(Q=m_0t\)，有单位类 \(m\equiv c_r\bmod Q\)。左、右的额外真素指示在这一笔只用作下一步的待证乘子。给任何宏观子窗 \(I\) 及其任意前缀，已用 Dirichlet GRH 对裸 \(\mathbf1_{\mathbb P}(m)\) 给出密度 \(dv/[r\varphi(Q)\log(v/r)]\)，累计误差 \(O_W(N^{1/2}L^C)\)。

裸的真两素 \(m=\ell s'\)、\(r<\ell<s'\le D\) 则固定最小 \(\ell\)，另一真素 \(s'\) 在约化类 \(c_r\bar\ell\bmod Q\)。因 \(\ell\ge\max(r,v/(rD))\ge X^{1/4+o(1)}\)，它与 \(Q\) 互素。自由素数的实际窗为 \(I/(r\ell)\cap(\ell,D]\)。同一 GRH 对每个 \(\ell\) 的误差 \(O((N/\ell)^{1/2}L^C)\)，求和 \(\ell\le O_W(\sqrt N)\) 得 \(O_W(N^{3/4}L^C)\)。相对主级 \(N/(\varphi(Q)L)\) 有固定幂省，因为 \(\kappa<1/6\)。先交换实际 \(v\) 积分，再对 \(\ell\) 用固定幂窗的素倒数部分求和。令

$$
\alpha_v=\frac{\log r}{\log v},\quad d_v=\frac{\log D}{\log v},\quad
u_v=\max(\alpha_v,1-\alpha_v-d_v).
$$

裸确切双素的密度，除以同一原点的裸素密度，给

$$
\log\frac{1-\alpha_v-u_v}{u_v}+o(1)
$$

当 \(u_v\ge(1-\alpha_v)/2\) 时取零。误差一致于上述固定幂窗及原宏观窗口。把 \(\log v\) 整笔给最小标签后，与原负标记权 \(\log r\) 比较，极限比为

$$
\mathcal R(\alpha)=
\begin{cases}
\alpha^{-1}\log(1/(1-2\alpha)),&0<\alpha\le1/4,\\
\alpha^{-1}\log((1-2\alpha)/\alpha),&1/4\le\alpha<1/3.
\end{cases}
\tag{7}
$$

首段比值严格大于 \(2\)。次段的唯一过 1 点在 \((.2986,.2988)\)，由 \(1-2\alpha-\alpha e^\alpha\) 严格下降和有理对数证书可核。也可用部分求和乘平滑的 \(\log u,\log v\) 重得 (7)。这里得到的是裸余因子在同一个真实物理模 \(m_0t\) 上的渐近。它同时涵盖随 \(X\) 增长的 \(t\) 及实际窗口。[项目真素进程 GRH](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/GrhProgressionError.lean#L3897)

若只要上述裸进程误差对 \(t\) 的绝对和，可以改用经典 BV。在素余因子行取长度尺度 \(N\)。双素行固定 \(\ell\) 后，按 \(N/\ell\ge c_W\sqrt N\) 取最大前缀的 BV，故 \(m_0X^\kappa\) 低于所有行的半级且有固定幂次裕量。固定 \(\ell\) 的误差对 \(t\) 求和为 \(O_{A,W}(N/(\ell L^A))\)。再用 \(\ell\) 在固定正幂窗上的 \(\sum1/\ell=O_W(1)\)。素余因子行和双素余因子行，各对 \(t\) 的最大窗误差绝对和都为 \(O_{A,W}(N/L^A)\)，其中普通 PNT 的积分替换误差也已计入。相同固定幂窗的 \(r\) 再求和，只花 \(\sum_r1/r=O_W(1)\)。裸误差可这样无条件合并至 \(O_{A,W}(X/L^A)\)，恢复真 \(s\) 后才有原纤维的不交性。[Bombieri 原文](https://doi.org/10.1112/S0025579300005313)

回到真实 \(W_{n,t}\) 后，固定 \(r\) 的共同形状必须逐点保留 \((rm+2)/5,rm+6,(rm+8)/t\) 为真素。仅恢复真伴随 \(s\)，在负侧已要估计 \(rm+8=ts\) 中同时为素的 \(m,s\)。若比较最终真素左贡献，还要保留 \(n-rm\) 及 \((n-rm+2)/5\) 为真素。在任意实际 \(n,t\) 选择子集上，所需的新输入是对这些乘子加权后的 (6) 作单侧估计。写 \(H_{n,t,r}(m)=W_{n,t}(rm)\) 乘最终左真素掩码。固定一个选定的标记区间 \(\mathcal R_0\subset(Y,D/Y]\)，可取 (7) 为正的固定幂区。以 \(B_{-,t}^{\rm late}\) 记最小真标签在 \(\mathcal R_0\) 外的真实负库。对所选实际对集 \(\mathcal U\)，一个明确充分输入是

$$
\sum_{(n,t)\in\mathcal U}\sum_{\substack{r\in\mathcal R_0\\r\ {\rm prime}}}\sum_m
H_{n,t,r}(m)
\big[\log(rm)G_r(m)-(\log(rm)+\log r)\mathbf1_{\mathbb P}(m)\big]
\ \ge\ 4.009\sum_{(n,t)\in\mathcal U}
\mathcal Z_{B_{-,t}^{\rm late}}(n)+\epsilon_0\sum_{(n,t)\in\mathcal U}\Xi(n,t)
\tag{8}
$$

其中 \(\epsilon_0>0\) 固定，\(\Xi(n,t)\) 为原同标签参考单位。因为左真素 \(w\) 必通过 \(X^{\theta/2}\) 粗筛，\(4.009>2/.499\) 足以按晚区自己的实际双根量支付原负库，绝对误差和仍为 \(o(MX/L^4)\)。晚区真实正量可保留。对全保留标签取 \(\mathcal U\) 时，(8) 的净余量可吸收 \(O_W(MX^{2/3}L^2)\) 的平方费，随后按原规则扣去省略的真实伴随两端。这里 \(\mathcal R_0\) 先固定于右变量，\(\mathcal U\) 才允许依所见 \(n,t\) 选择。已有 GRH 已核通裸进程，实际 (8) 需要联合的五份真素指示。即便假设固定 \(r,n,t\) 的联合母列有相对余行长度 \(N\) 的半级分布，直做 \(G_r\) 的普通下筛深度也至多

$$
\frac{1-\alpha}{2\max(\alpha,1/2-\alpha)}\le\frac32.
$$

它不给严格正的普通下筛系数。在最佳 \(\alpha=1/4\) 附近，必须超过相对 \(N\) 的 \(2/3\) 级，直做粗筛才进入正区。本轮的裸主项及右中心恒等式不使用这一未证输入。

## 负库真半素下界的直接两标签门槛

保持真实 \(D_{-,t}\) 定义。令 \(v=n+2-5\rho\sigma\)。原两标签和为

$$
\sum_{\substack{\rho,\sigma\ {\rm prime},\ X^a\le\rho\le\sigma\\
\rho\sigma\equiv b\bmod W,\quad
5\rho\sigma-2\in I_p,\quad v\in I_v}}
\mathbf1_{\mathbb P}(5\rho\sigma-2)\,B_{-,t}(v).
\tag{9}
$$

这里 \(B_{-,t}\) 按实际 \(v\) 索引。它仍要求 \(v=qP\) 的真分解、真实 \(u,v+6\) 与同一个 \(t,s\)。当 \(t<X^a\) 且 \(t\mid(n+8)(n+10)\) 时，(9) 逐点为零。其余行在 \(t\) 上要求 \(\sigma\equiv(n+10)(5\rho)^{-1}\bmod t\)。原左、右窗共同决定 \(\sigma\) 的区间，不能用独立的素数库存替换。

只有两枚标记已强制真半素时，标记积就是 \(w\asymp X\)。它超出 (1) 所用的 \(X^\theta\) 级。只固定一枚指数为 \(\alpha\) 的标记时，余行素性需筛过其平方根，原 \(X^\theta/\rho\) 级给出的深度 \(2(\theta-\alpha)/(1-\alpha)<1\)。反向从两个真素组成的裸 \(w\) 出发，对 \(p=5w-2\) 作普通下筛也遇到同一真素性缺口。于是 (4) 的实际抵扣、(6) 的点态恒等式和 (7) 的裸主项均已核实。对 (9) 的正下界或实际 (8) 的净余额，仍需额外的带真素掩码相关估计。

### 有理常数复验

~~~python
from fractions import Fraction as F

def log_bounds(x):
    t = (x - 1) / (x + 1)
    v = 2 * sum(t**(2*j + 1) / (2*j + 1) for j in range(16))
    return v, v + 2*t**33/(33*(1-t*t))

def ceiling(x):
    return -(-x.numerator // x.denominator)

n, scale = 8192, 10**12
h = F(199, 100*n)
upper = sum(ceiling(scale*log_bounds(1+i*h)[1]/(2+i*h)) for i in range(1,n+1))
c_up = F(2000, 499)*(1+h*F(upper,scale))
c, a = F(99,100), F(1,10)
refund = 2*a*c**3/(3*(1-a)*(2+c/2)**2)
assert c_up < F(45,8) and refund > F(23,2000)
assert F(45,8)-F(23,2000) < F(2807,500)
lo, hi = F(1493,5000), F(747,2500)
assert log_bounds((1-2*lo)/lo)[0] > lo
assert log_bounds((1-2*hi)/hi)[1] < hi
~~~

数值上有 \(C_{\rm up}<5.62476626\) 与 \(C_2>.01154597\)，只用有理上下界即可核实所报小数。另逐点复算了 56,304 个有限中心、51,242 个实际标签，含 157 次中心平方扣项。解析转移及渐近均为纸面推导。
