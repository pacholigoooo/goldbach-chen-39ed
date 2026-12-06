# 同一真实右端上的线性筛与至多三个左因子

沿用 39ed 困难 B 行 $p=5w-2,\ v=5u-2,\ p+v=n$，$P_0$ 要求真素 $p$ 及原左窗。$B_+,B_-$ 均保留原中心排序、真 $u,v+6$、原对数权与同一点上的完整 $v+8$ 伴随，$C=B_+-B_-$。设 $L=\log X,\ J=1+\log L$，$E$ 为原目标集，$M=|E|\asymp X^{1-\eta}$。写 $S_z(w)=\mathbf1_{P^-(w)\ge z}$，$\mathcal Z_B$ 为保留实际右点的增长轮双根库存，$\Xi$ 为含完整伴随的原参考单位。在下文固定参数后取充分小的 $\eta>0$。解析估计沿用项目的 Dirichlet GRH。[增长轮和原库存](normal-sol/39ed-原光滑高壳的补弧与增长双根轮.md) · [最小素因子换序及逐目标上筛](Chen39LeastComposite.md)

## 两个真实库存的上下界

固定 $0<a<1/3,\ 2a\le\theta<1/2$，令 $s=\theta/a,\ z=X^a$。$\omega$ 表示 Buchstab 函数，$\rho$ 表示 Dickman 函数。对 $B=B_+$ 或 $B_-$，存在每目标误差 $e_B^\pm$，其在 $E$ 上的绝对和为 $o(MX/L^4)$，以及只依赖固定参数的 $b_X=O_{a,\theta,W}(L^{-1/3})$，使
$$
 \left(\frac{e^{-\gamma}}a f(s)-b_X\right)\mathcal Z_B(n)-|e_B^-(n)|
 \ \le\ ((P_0S_z)*B)(k(n))\
 \le\ \left(\frac{e^{-\gamma}}a F(s)+b_X\right)\mathcal Z_B(n)+|e_B^+(n)|.
 \tag{1}
$$
这里 $F,f$ 为一维线性筛的上、下函数。因而同一原有号右权满足
$$
 \sum_E\left| ((P_0S_z)*C)(k(n))-\frac{\omega(s)}a\,\mathcal Z_C(n)\right|
 \le \left(\frac{\rho(s-1)}{\theta}+o(1)\right)
       \bigl(\mathcal Z_{B_+}(E)+\mathcal Z_{B_-}(E)\bigr)+o(MX/L^4).
 \tag{2}
$$

### 普通 Rosser 权的实际除数

取 $\mathcal P=\{\ell\text{ 素}:Z<\ell<z,\ \ell\nmid m_0\}$，$Z=L^{40}$，支持水平 $\mathcal D=X^\theta$。对平方自由 $d=p_1\cdots p_k\mid\prod_{\mathcal P}\ell$，素数严格递减，记 $\alpha_i=\log_Xp_i,\ S_i=\sum_{j\le i}\alpha_j$。Rosser 上权在每个奇数 $i$ 检查 $S_{i-1}+3\alpha_i<\theta$，下权在每个偶数 $i$ 检查。全部通过时取 $\mu(d)$，其余取零。二者的除数和逐点夹住大素块的实际筛指示。原论文第 3 节的引理 2、3 给出这两份权及其模型界，紧接的注 2 也给出支撑分解。[Iwaniec 原论文，第 3 节](https://bibliotekanauki.pl/articles/1393119.pdf#page=7)

在任一非零支撑上 $t=S_k\le\theta$。单素的下权用 $a<\theta$；若末项未受检且 $k\ge2$，用前一项条件。对每个 $i\ge2$ 都有
$$
 S_i+\alpha_i=S_{i-1}+2\alpha_i\le\theta.
 \tag{3}
$$
受检项由本项条件推出，余项用 $\alpha_i\le\alpha_{i-1}$ 及上一项。取很小固定 $e>0$，使 $2\theta+2e<1,\ a<1/3-2e,\ \theta+2e<1/2$。Vaughan 长边指数 $m\in[1/2-O(1/L),\,2/3+O(1/L)]$。令 $l=2t-m+e,\ h=1-m-e$。最大素因子先选入，指数不超过 $h$，且 $t\ge l$；$d=1$ 直接取 1。其余各枚按从大到小贪心，能塞进 $h$ 即选入。第 $i$ 枚后尚余总和 $t-S_i$，由 (3)
$$
 \alpha_i-(t-S_i)\le\theta-t\le1-2t-2e=h-l.
$$
若跳过当前因子，已选和加余下因子总和仍至少 $l$。得到真实除数 $u_0\mid d$，其指数落在 $[l,h]$。故 $u_0\le X^{1-m-e}$ 且 $d^2/u_0\le X^{m-e}$。排进长边的因子可随该长边改变。[后缀选择](Chen39SieveCutoff.lean) · [实际子列与连续两项检查](Chen39RosserLeast.lean)

### 从模型回到真实窗

小素块 $\ell\le Z$ 沿用偶秩 $K=2\lceil(\log L)^2\rceil$ 的 Bonferroni 上权 $U_*(w)\ge0$。以它代替 $\mathbf1_{(w,H_Z)=1}$，在配非负 $B$ 时，每目标的绝对代价至多
$$
 O_W(L^2 2^{-K}\sum_{w\ll X}4^{\nu(w)})\ll_W X L^5 2^{-K},
$$
其中 $\nu$ 数不同素因子。这个界先用于 $U_*$ 乘实际的大素筛指示。再用 $U_*$ 乘 Rosser 大素上、下权夹逼，避免对可取负的下权作错误的乘法。乘积的每个系数绝对值至多一，因小、大素数的范围不交。小块除数 $g\le Z^K=X^{o(1)}$ 与 $d$ 互素，把 $g$ 并入第一模数 $m_0gu_0$，第二模数为 $d/u_0$，其固定类恒为 $-2$。两个模数的限制仍有固定裕量，故原真实小弧估计适用。主弧分母取 $Q=X^\lambda$，其中 $0<\lambda<\min(.02,\,1/2-\theta)$，GRH 逐频误差为 $O(X^{1/2+\theta+\lambda+o(1)})$。Gram 证明中剔除大分母的截点 $\exp((\log L)^3)$ 仍小于 $Q$，其余截尾及大筛上界也适用较小的 $Q$。[实际模数和物理窗](fast-sol/Chen39SplitSmoothDivisorBand.md#分裂模数的小弧界与真实主项) · [Shao–Teräväinen 命题 6.6](https://arxiv.org/pdf/2006.05954#page=29)

对每个筛权固定主分母与除数的公因子。CRT 完成、指数尾和整数窗延回只用系数的绝对值不超过一。精确整数主项的小素部分为 $U_*(w)\mathbf1_{(p,H_Z)=1}$ 乘 $m_0H_Z/\varphi(m_0H_Z)$；大素部分为常数 $M^\pm=\sum_d\lambda_d^\pm/\varphi(d)$。再次以同一矩估计恢复小素实际指示。计算 $M^\pm$ 用 $g_\ell=1/(\ell-1)$。任意 $2\le u<v$ 上的一维维数上界对本题删去所有 $\ell\le Z$ 后仍一致成立，因为删素只减少逆乘积，完整乘积用 Mertens 公式。由 Iwaniec 引理 3，$V f(s)-O(V L^{-1/3})\le M^-\le V\le M^+\le V F(s)+O(V L^{-1/3})$，其中 $V=\prod_{\ell\in\mathcal P}(1-g_\ell)$，各固定参数下误差常数一致。以完整 Mertens 乘积恢复原双根归一得到 $e^{-\gamma}/a$，相对误差 $O_W(1/L)$，因完整版乘积是在 $X^a$ 处取值，轮内各因子此前已精确补齐。[相同 CRT 的逐点系数与两个 Mertens 因子](Chen39LeastComposite.md#在原有号右权上使用小幂筛)

写 $s(F+f)/(2e^\gamma)$ 和 $s(F-f)/(2e^\gamma)$，由两条线性筛延迟方程，它们分别为 $s\omega(s)$ 和 $\rho(s-1)$。在 $1\le s\le2$ 两者的初值为 1，此后延迟导数分别为和的移位除以 $s-1$，以及差的负移位除以 $s-1$。代入两个真实非负库存的上下界给 (2)。[线性筛函数和延迟方程](https://bibliotekanauki.pl/articles/1393119.pdf#page=2)

例如取 $a=1/13,\theta=23/50$，误差系数 $\rho(249/50)/\theta<1/1000$。取 $a=1/11,\theta=9/20$ 时系数 $\rho(79/20)/\theta<13/1000$。两处数值均以整数量化和单调积分上下和验证。[有理数核验与全部参数](../tools/CheckChen39LeastComposite.py)

## 消去四因子

先取 $a=1/5,\theta=49/100$。因 $w<X$，筛过 $z$ 的 $w$ 最多有四个素因子，按重数计。此时 $s=49/20$，(1) 的正下系数为 $(200/49)\log(29/20)$，上系数为 $200/49$。要控制恰含四个素因子的部分，可将筛限往上移动。

取 $0<\delta<1/100$，$a=1/4-\delta,\ \theta=1/2-\delta$。令 $D_j=\mathbf1_{P^-(w)\ge X^a,\ \Omega(w)=j}$。对每个原目标，两库存中四素项的实际收费满足
$$
 ((P_0D_4)*B_\pm)(k(n))\ll_W
 [\delta^2(1+\log(1/\delta))+J/L]\,\Xi(n)+O_W(X^{1-c})
 \tag{4}
$$
对充分大的 $X$ 成立，$c>0$ 和隐常数均可与 $\delta$ 无关，先固定 $\delta$。将四枚按重数排序为 $\rho_1\le\rho_2\le\rho_3\le\rho_4$。由于 $w<X$，各因子都在 $[X^{1/4-\delta},X^{1/4+3\delta}]$ 内，且 $k_0=\rho_1\rho_2\le\sqrt{w}<\sqrt X$。此素区间的倒数质量 $h\ll\delta+1/L$，故所有允许 $k_0$ 的倒数和至多 $h^2$，含 $\rho_1=\rho_2$ 时按实际模数 $\rho_1^2$。若某枚标签还整除 $v$ 或 $v+8$，则整除 $(n+2)(n+10)$；每目标此类素数只有常数枚，整行总付 $O_W(X^{.76}L^2+L^2)$。

对其余标签，按 $k_0\mid w$ 固定整条进程。原六根上筛、真伴随及中心排序与最小素因子的逐目标费用相同，现将其中单枚 $\rho$ 替换为 $k_0$。负库对中心小素数 $\le X^{1/20}$ 时一同固定，较大时整条中心都粗糙，主费用 $\ll_W h^2\Xi(n)$。正库把最小中心素数按 $r_1\le X^\epsilon$、$X^\epsilon<r_1\le X^{1/20}$、其余三段分开，$\epsilon=\min(1/20,\max(h^2,1/L))$。首段放宽左标签，仍保留粗糙性，固定 $r_1r_2$ 的倒数费用为 $O_W(\epsilon+J/L)$。中段仅固定 $k_0$ 与 $r_1$，其余中心因子都超过固定小幂筛限，费用为 $O_W(h^2[1+\log((1/20)/\epsilon)])$。末段只固定 $k_0$，费用 $O_W(h^2)$。$k_0$ 的允许值至多 $\sqrt X$ 个，每个 $k_0$ 只对应一对有序素因子（含平方），所以单行取整余项的总尺度和原单素标签相同。固定筛限 $X^{1/200000}$ 时至多 $X^{.58+o(1)}$。由此得 (4)。[逐行筛、中心小段及取整余项](Chen39LeastComposite.md#最小素因子接近平方根的费用)

设 $R_{\le3}=S_z-D_4$，这里 $5a>1$，故其中恰含素数和按重数的二素、三素。在任一真实非负右库 $B$ 上，
$$
 \sum_E ((P_0R_{\le3})*B)(k(n))
 \ge \frac{2}{\theta}\log(1+\delta/a)\,\mathcal Z_B(E)
 -O_W\!\left([\delta^2(1+\log(1/\delta))+J/L]\Xi(E)\right)
 -o(MX/L^4).                                                     \tag{5}
$$
主系数与 $16\delta$ 之比趋于 1。对任何给定 $\kappa>0$，若真实库存 $\mathcal Z_B(E)\ge\kappa\Xi(E)$，先选充分小的固定 $\delta$，(5) 就给出原目标集上的正下界。由 (1) 的上界和 $R_{\le3}\le S_z$，还可在同一 $E$ 上取正库的 (5) 减去 $(2/\theta)\mathcal Z_{B_-}(E)$ 及其误差，得到原有号差的下界。左真素为 $A=P_0(R_{\le3}-D_2-D_3)$；消去四因子后，两因子、三因子与实际右差的同目标比较仍是原证明的缺口。

## 按真实右库计价的单素标签

固定 $1/3<\theta<1/2,\ \theta/4\le a<\theta/2,\ a<b<1/3$。对 $B=B_+$ 或 $B=B_-$，把左边 $X^a$-粗的 $w$ 中每枚不同的真素因子 $\rho\in[X^a,X^b)$ 各标记一次。其总权记为 $T_{a,b;B}(E)$，仍保留 $P_0$。则
$$
 T_{a,b;B}(E)\le
 \left[\frac{2}{\theta}\log\frac{b(\theta-a)}{a(\theta-b)}+o(1)\right]\mathcal Z_B(E)
       +o(MX/L^4).
 \tag{6}
$$
若只取一部分标签，两臂分别有同样的上界，其中主系数可保留为该集合上 $2\sum_\rho[(\rho-1)(\theta-\log_X\rho)]^{-1}$。这使实际选定的小标签区间可直接按该臂的 $\mathcal Z_B$ 收费。

对每枚 $\rho$ 令 $x=\log_X\rho$，除去它以后使用水平 $X^\theta/\rho$、筛限 $z_\rho=X^{\min(a,\theta-x)}$ 的上 Rosser 权，配固定的共同小素上权。被标记的 $w$ 的余因子必经过这个筛；因为 $z_\rho\le\rho$ 且使用严格小于，所有被筛素的整除性在 $w$ 和 $w/\rho$ 上一致。乘上 $\rho\mid w$ 并对素标签求和。联合除数中最大的素数唯一为 $\rho$，故大素系数仍为 $0$ 或 $\pm1$。按完整除数的序号看，标记的 $\rho$ 位于第一位，余因子的上权从第二位开始隔项检查 $S_{i-1}+3\alpha_i<\theta$。于是 (3) 适用于所有 $i\ge2$，最大标签也因 $b<1/3$ 能放入第一模数。小素块的粗略误差至多多一个 $1/a$ 的固定因子，每个真实整数至多含这么多不同标签。

完成物理窗 CRT 后，标签贡献 $1/(\rho-1)$，余下筛的深度
$$
 1\le s_\rho=\frac{\theta-x}{\min(a,\theta-x)}
 \le \max(1,\theta/a-1)\le3 .
$$
因此在整段上 $F(s_\rho)=2e^\gamma/s_\rho$。上模型相对于同一 $\mathcal Z_B$ 的系数至多 $[2/(\theta-x)+o(1)]/(\rho-1)$，误差对 $x$ 一致，因 $\theta-b>0$。求和并用素倒数部分求和得到 $2\int_a^b dx/[x(\theta-x)]$，即 (6)。这一步同时允许对真实库存内某些右点先取子集，只需子集预先固定于右变量，沿用该子集自己的参考库存。

若尝试从整份粗筛下界扣去区间里所有单标签，常数损失有精确表达。这里 $2<s=\theta/a\le4$，故粗筛下系数为 $(2/\theta)\log((\theta-a)/a)$。减去 (6) 的上系数，所得仅为
$$
 \frac{2}{\theta}\log\frac{\theta-b}{b}.
$$
一旦 $b>\theta/2$ 这个数就是负的，与起始 $a$ 无关。原项本身的符号仍由实际中心和伴随决定。如果要保住正的真素左下界，必须利用标记落在同一三素或二素分解的附加信息，或在两个实际右库之间作有符号比较。[按最小标签和粒度复核下筛深度](review-astra/Rosser支撑与真实伴随扣项复核.md)
