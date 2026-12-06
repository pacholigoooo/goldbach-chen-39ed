# 低轮两根筛只测短乘积的真右点对

固定相容原目标及右行。记 $L=\log X$、$y=cL$、$M=\prod_{7<\ell\le y}\ell\le X^{1/10}$。先取一份真实右库 $F$，其每一枚右端在每个 $\ell\mid M$ 上避开四右根 $0,-2,-6,-8$。这包括困难 A 支上从任何 $s>y$ 的真实小因子族取得的库，只要其他伴随无小因子。设 $m=|F|\ge X/L^A$，$\mu$ 为 $q\bmod M$ 的均匀抽库分布，$\rho$ 为模 $M$ 的四根允许类均匀分布。对每个 $d\mid M$ 写

\[
 R_d=\prod_{\ell\mid d}(\ell-4),\qquad C_d=\Pr_{q,q'\in F}(q\equiv q'\bmod d),\qquad
 A_d=\sum_{e\mid d}\mu_{\mathrm{M\ddot ob}}(d/e)R_e C_e.
\]

抽两点允许相等。$A_d\ge0$ 是恰在组成 $d$ 的坐标上非平凡的边际平方。任选 $M_0\mid M$。令 $m_u^{(0)}$ 为实际 $F$ 通过 $\ell\mid M_0$ 左两根的数，$G_u^{(0)}$ 为对应四右根模型通过率。若多数所需的低轮类已满足 $m_u^{(0)}\ge a_0 mG_u^{(0)}$，其余类允许 $O(M X^{-\delta_0})$ 枚，并且对某个固定 $\eta,\delta_1>0$ 有

\[
 \sum_{\substack{d\mid M,\,d\le X^\eta\\d\nmid M_0}}
       A_d\prod_{\ell\mid d}\frac{4}{(\ell-2)(\ell-6)}\ll X^{-\delta_1},       \tag{1}
\]

则 $m_u\ge (a_0/2)mG_u$ 的失败类仍只占幂次小比例。这里 $G_u$ 和 $m_u$ 使用全部 $\ell\mid M$。允许 $M_0$ 随 $X$ 变，或取 $M_0=1$ 从而 $a_0=1$。只需要真右点对的同余数，无须控制同模每个类的最大误差。已有的粗低轮偏差逐项原样保留，待检只含至少一枚 $M_0$ 之外的素因子。$X^\eta$ 可取任意固定正幂，未检长乘积的平方尾至多 $X^{-2\eta+o(1)}$。

在困难 A 支标签 $s\in[L^\beta,2L^\beta]$ 且固定 $\beta>1$ 的例子，真实总库 $m\gg X/(L^4J^2)$ 加上 (1)，即能把原窗例外降为 $O(X^{1-\delta})$，其余每目标有 $\gg mG_u(J/L)^2$ 个完整真表示。此处 $J=1+\log L$。证明将 $m_u\gg mG_u$ 接到上一稿的窄标签带准则。这两个真实右输入都仍开放。[按标签分解的真左转移](真实和集-Sol-带权真标签低轮.md#只测标签容量和实际库存)

## 逐素条件期望及平方和

在每枚 $\ell\mid M$ 上取右变量 $x$ 于 $R=\ell-4$ 个允许类内均匀，左目标变量 $n$ 取模 $\ell$ 均匀。以 $x\notin\{n,n+2\}$ 条件化整个二元分布。右边缘仍均匀，目标边缘为 $\nu_\ell(n)=b_n/(\ell\bar b)$，其中 $b_n=1-|\{n,n+2\}\cap\mathcal R_\ell|/R$，$\bar b=1-2/\ell$。记 $T_\ell$ 为由右到左的条件期望。对右边缘均值为零的 $f$，$T_\ell f$ 在目标边缘均值也为零，且

\[
 \|T_\ell f\|_{2,\nu_\ell}^2
 =\frac{1}{\ell\bar b R^2}\sum_n\frac{|\sum_{x\in\{n,n+2\}\cap\mathcal R_\ell}f(x)|^2}{b_n}
 \le \frac{4}{(\ell-2)(\ell-6)}\|f\|_{2,\rho_\ell}^2.
\]

最后一步用每点只出现两次和 $b_n\ge(\ell-6)/R$。令 $T=\bigotimes T_\ell,\ \nu=\bigotimes\nu_\ell$，取 $f=d\mu/d\rho$。则 $(Tf)(u)=m_u/(mG_u)$ 恰成立。取 $f_0=\mathbf E_\rho(f\mid q\bmod M_0)$，有 $(Tf_0)(u)=m_u^{(0)}/(mG_u^{(0)})$。把 $f$ 按活跃素坐标正交展开。模 $e$ 条件边际的平方范数为 $R_e C_e$。用 Möbius 反演便得到活跃素积恰为 $d$ 的平方范数 $A_d$。各活跃素积在作用 $T$ 后仍正交，因每个活跃输出坐标仍中心化。

故 $\|Tf-Tf_0\|_{2,\nu}^2$ 由 (1) 的左边及未检长乘积控制。对长乘积，每个乘积系数至多 $d^{-2+o(1)}$，整个未加权平方和为 $\|f\|_2^2\le R_M(X/M+1)/m\ll L^A$，仅用原窗物理格点上界。于是得到 $\|Tf-Tf_0\|_{2,\nu}^2\ll X^{-\delta_1}+X^{-2\eta+o(1)}$。逐素比值 $\nu_\ell(n)/(1/\ell)\ge1-O(\ell^{-2})$，故 $\nu$ 给每个低轮类的权至少是均匀权的固定倍。由切比雪夫得到所述失败类数，再按每类 $O(X/M)$ 枚物理目标还原。

## 直接保留两根方向

可用更精确的真右点对量取代 (1) 的各项。令 $B_n=\mathcal R_\ell\cap\{n,n+2\}$，$u_n=|B_n|/R$，以及

\[
 H_\ell(x,x')=\frac1{\ell\bar b}\sum_n
 \frac{(\mathbf1_{x\in B_n}-u_n)(\mathbf1_{x'\in B_n}-u_n)}{b_n}.
\]

这是两根通过指示相对其模型均值归一后，在目标轴的中心 Gram 核。在任一右坐标上以 $\rho_\ell$ 平均为零。对 $d\mid M$，令 $E_d=\mathbf E_{q,q'\in F}\prod_{\ell\mid d}H_\ell(q,q')$。则 $E_d$ 恰为活跃积 $d$ 的输出平方范数，$0\le E_d\le A_d\prod_{\ell\mid d}4/((\ell-2)(\ell-6))$。因此 (1) 可直接改验 $\sum_{1<d\le X^\eta,\,d\mid M,\,d\nmid M_0}E_d\ll X^{-\delta_1}$。也可一次用真点对验证完全等价的全轮式

\[
 \|Tf-Tf_0\|_{2,\nu}^2=\mathbf E_{q,q'\in F}
 \left[\prod_{\ell\mid M}(1+H_\ell(q,q'))-
       \prod_{\ell\mid M_0}(1+H_\ell(q,q'))\right].
\]

右核在同一个 $d$ 上保留两个左根相差 2 的交叉，而不会把整个实际余类偏差按绝对值收费。

## 只验固定阶边际时缩小低轮

另给一条不用 (1) 的有限阶正向判据。保留上面的 $y=cL$，取固定 $k\ge1$，$w=c_kJ^{k/(k+1)}$，$z=Le^{-w}$，$c_k>0$ 为足够小的固定数。对目标 $b\bmod M_z$，令 $F_b$ 是实际通过 $\ell\le z$ 左两根的真右库，$m_b=|F_b|$。令 $C_F=X\sum_{\mathbf s}1/s_*\,/L^4$ 为指定标签族的容量，允许某个标签库为空，缺标时相应成本因子为 1。每枚有标素数均要求 $>y$，标签上截止仍为足够小的固定幂。记 $G_b$ 为较小轮的四右根通过模型。假设已在除幂次小比例之外的较小轮类给出
\[
                   m_b\ge a C_FG_b/J,\qquad a>0\text{ 固定}.                 \tag{2}
\]

对 $b$ 的任一细轮提升 $u\bmod M_y$，在中段 $z<\ell\le y$ 置
\[
 S_{\ell,u}(q)=\frac{\mathbf1_{q\not\equiv u,u+2\, (\ell)}}{b_\ell(u)}-1,
 \quad P_{b,k}(u)=1+\sum_{1\le|S|\le k}\frac1{m_b}
                    \sum_{q\in F_b}\prod_{\ell\in S}S_{\ell,u}(q),
\]
其中 $b_\ell(u)$ 是上一节的模型通过率。只需这批真实边际满足 $P_{b,k}(u)\ge\epsilon>0$，容许再有幂次小比例的细轮坏类，便可推出 $m_u\gg C_FG_u/J$。无标签时这达到原 $y=cL$ 的真陈转移门槛。若实标签采用 $[L^\beta,2L^\beta]$ 中所有素数、$\beta>1$ 固定，也达到前稿的 $Q_u/J^2$ 门槛。于是两种情况下原窗仍只有幂次小的目标例外。同一真库存及这些实际边际仍待算术证明。

只用真右容量即能支付全部未验阶。对固定的中段完整右余类，四根上筛并在粗低轮按允许类计数，给上界 $O(C_FG_b/R_{M_y/M_z})$。证明时每个物理进程步长至多 $WM_y s_*$，四根局部因子在低位只被去掉一次，再将 $R_{M_z}G_b$ 个粗低右类相加。标签在轮外，仍各付 $1/s$。端点因 $M_y\le X^{1/10}$ 和固定小筛级逐类吸收。由 (2)，实际 $F_b$ 在中段的概率密度相对于允许均匀乘积至多 $C_a J$。

逐点乘积 $\prod_{z<\ell\le y}(1+S_{\ell,u}(q))$ 给该 $q$ 在中段的精确通过指示除以 $\prod b_\ell(u)$。在允许均匀类上，$\mathbf E|S_{\ell,u}|=2|\{u,u+2\}\cap\mathcal R_\ell|/(\ell-4)\le4/(\ell-4)$。因此实际展开的所有高阶项绝对和至多
\[
 C_a J\sum_{j>k}\frac{(C\sum_{z<\ell\le y}1/\ell)^j}{j!}
 \ll_{a,k}J(w/J)^{k+1}=O_{a,k}(c_k^{k+1}).
\]
取 $c_k$ 使末项 $<\epsilon/2$，即得所述真低通过下界。每项只查询保持粗轮通过的真库在至多 $k$ 枚新素数上的边际，附加模至多 $y^k$。特别 $k=1$ 时，各项只依赖一个新目标坐标。若需保证粗轮的所有提升，只须把每枚素上的实际最低值相加，完全不查联合边际。此时 $w=c_1\sqrt J$，可在相同 $1/J$ 相对容量门槛上把实库存轮的素截止从 $cL$ 缩至 $Le^{-c_1\sqrt J}$。

## 只在较小轮测真右点对离散度

上节的细轮有号正性还可只由每份 $F_b$ 的有限阶真实点对能量给出。让 $f_b$ 是其在 $z<\ell\le y$ 的密度，按允许乘积展开为正交分量 $f_{b,S}$。对固定 $t$ 记
\[
 E_{b,t}=\sum_{|S|=t}\|f_{b,S}\|_2^2,
 \qquad \Lambda=\sum_{z<\ell\le y}1/\ell.
\]
每个分量用本文的模 $d=\prod_{\ell\in S}\ell$ 点对公式计算，只把 $F$ 改为真实 $F_b$。对任意细轮提升 $u$，一枚中心化输出的评估核为 $S_{\ell,u}$，独立允许测度下的平方范数恰为 $u_\ell/(1-u_\ell)$，其中 $u_\ell=|\{u,u+2\}\cap\mathcal R_\ell|/(\ell-4)$，至多 $2/(\ell-6)$。张量 Cauchy 后按阶相加，故
\[
 \big|\sum_{|S|=t}(T f_{b,S})(u)\big|
 \le \sqrt{E_{b,t}(C\Lambda)^t/t!}.
\]
因此只要 $\sum_{t=1}^k\sqrt{E_{b,t}(C\Lambda)^t/t!}\le1-\epsilon$，便在此粗类的所有细轮提升上有 $P_{b,k}\ge\epsilon$。未验阶仍由上节容量付清。特别 $k=1$ 且 $w=c_1\sqrt J$ 时，只须该粗类的单素边际离散度总和 $E_{b,1}\ll\sqrt J$，取相应的小固定常数。这里不需要每枚素数单独均匀，也不需要枚举较大轮的目标提升。若粗类例外本身有幂次节省，仍接到原真目标的幂次例外。

## 边际相对熵足以直接给全部较大轮提升

仍对较小目标轮的真实 $F_b$ 检查 (2)，中段的各枚标签仍都在 $y$ 以外。取真实边际 $\mu_{b,\ell}$ 和四右根允许均匀边际 $\rho_\ell$。令
\[
 \mathcal E_b=\sum_{z<\ell\le y}D(\mu_{b,\ell}\|\rho_\ell),\qquad
 U=\sum_{z<\ell\le y}2/(\ell-4).
\]
若 $U\to0$ 且 $\mathcal E_b\le(1-\epsilon)\log(1/U)$，则该较小轮类的每个细轮提升都还有 $\gg_\epsilon m_b$ 枚实际低通过点。因此达到上文空标或 dyadic 标签的原真左转移门槛，未要求这些素数的实际右边际相互独立，也未测联合余类。

确实，对每个 $u$，令 $B_{u,\ell}=\{u,u+2\}\cap\mathcal R_\ell$。相对熵的变分不等式对任意 $t>0$ 给
\[
 \sum_{z<\ell\le y}\mu_{b,\ell}(B_{u,\ell})
 \le \frac{\mathcal E_b+(e^t-1)U}{t}.
\]
取 $t=(1-\epsilon/2)\log(1/U)$，右侧小于 $1-c_\epsilon$。实际去掉的右点比例至多左侧，这一步只用并集上界。若 $\mathcal E_b\le a_1\log J$，$0<a_1<1$ 固定，可以取任一固定 $0<c<1-a_1$，$z=L\exp(-J^c)$，此时 $\log(1/U)=(1-c+o(1))\log J$。若每个较小轮好类的 $\mathcal E_b$ 都有同一个固定上界，则可取固定 $\beta_0<1$ 足够接近 1，直接令 $z=L^{\beta_0}$。后者的 $U$ 虽为小固定数，取固定较大的 $t$ 令 $\mathcal E_b/t<1/2$，再选 $\beta_0$ 使 $(e^t-1)U/t<1/4$ 即可。这里只测真实单素概率的总相对熵，容许个别素数有偏置。真实较小轮库存与这些熵上界均仍未获证。

若允许幂次少的坏提升，可直接按真实边际的取值分布检验，避免要求对每个目标坐标都收小。令 $v_{b,\ell}(a)=\mu_{b,\ell}(\{a,a+2\})$。若存在固定 $c,\epsilon>0$，在 $t=cL$ 处有
\[
 \sum_{z<\ell\le y}\log\Big(\ell^{-1}\sum_{a\bmod\ell}e^{t v_{b,\ell}(a)}\Big)
 \le (1-\epsilon)t,
\]
则 CRT 上至少 $1-X^{-c\epsilon/2}$ 比例的提升满足 $\sum v_{b,\ell}(u)\le1-\epsilon/2$。这是对均匀目标余类的指数矩，独立性用在目标坐标。因此真实右库仍可任意跨素相关。较大轮的完整周期小于原窗，物理目标的同一幂次节省由每类至多 $O(X/M_y)$ 枚直接还原。
