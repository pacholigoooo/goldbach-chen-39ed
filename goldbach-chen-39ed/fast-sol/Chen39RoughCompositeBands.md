# 真实左粗合数与右中心的分段估计

保留 39ed 困难 B 行的原窗、相容轮 \(W\)、左 \(p=5w-2\in(X/2,X]\)、右中心 \(v=n-p=5u-2\)，以及真 \(u,v+6,(v+8)/t\)、唯一真实伴随 \(t\) 与原对数权。令 \(L=\log X,\ J=1+\log L,\ Z=L^{40}\)。采用原来的 \(G(w)=\Lambda_2(w)/\log^2 w\) 和 \(g(w)=\mu(w)G(w)\)。右库 \(B_{\pm,t}^{I}\) 另外要求右中心的唯一最小素因子 \(r\) 满足 \(\log_X r\in I\)，其中 \(I\) 是预先固定的区间。它自己的双根参考记作 \(\mathcal Z_{\pm,t}^{I}(n)\)。解析部分沿用项目 Dirichlet GRH，任取 \(E\) 为 \(M\asymp X^{1-\eta}\) 个原目标，保留 \(Z<t\le X^\kappa\)，其中 \(\eta,\kappa>0\) 固定充分小。下文所有卷积都在实际 \(p+v=n\) 上取值。[原二次权和实物公因子费用](../Chen39QuadraticMobius.md) · [原粗筛谱和逐标签误差](../Chen39SiftedParity.md) · [右中心分段及其真实参考](Chen39TrueCenterBands.md)

## 对一个左因子区间共用上下权

固定 \(0<a<b<\theta/3\)、\(0<\theta<1/4\)，令 \(J_{a,b}(p)=\mathbf1_{X^a\le P^-(p)<X^b}\)。充分大的 \(X\) 上，在原窗此指示只计合数。对每个固定右区间 \(I\) 和两臂各自都有

$$
\left|\sum_{p+v=n}J_{a,b}(p)G(w)\mu(wv)B_{\pm,t}^{I}(v)\right|
\le [D_\theta(b)-D_\theta(a)+o(1)]\mathcal Z_{\pm,t}^{I}(n)+e_{\pm,t,I}(n),
\qquad
D_\theta(x)=\frac{2}{\theta}\rho(\theta/x-1).
\tag{1}
$$

误差 \(e_{\pm,t,I}\ge0\)，在 \(E\)、全部保留标签、两臂和任一固定有限个右区间上相加为 \(o(MX/L^4)\)。主系数的 \(o(1)\) 一致于 \(n,t\)，起算阈值可依赖固定参数。取 \(\theta=.249,\ a=.040,\ b=.0415\)，整段系数可严格取 **.001332**，且 \(D_\theta(a)<.001519,\ D_\theta(b)<.002850\)。因此把待估粗合数的截点提高到 \(X^{.0415}\) 后，总费仍低于 \(.003\) 倍参考权。这里依照提高后的水平重新取充分小的固定 \(\eta,\kappa\)。对有号谱本身可用主弧指数 \(\lambda=.002\)、幂省 \(\sigma=.0004\)，满足 \(\eta+\kappa<2\sigma,\ \kappa<\lambda/4\)。沿用原 \(\theta=.24\) 时，区间 \([.040,.041)\) 的整段系数可取 \(.001465\)，总费可取 \(.004421\)。

**唯一最小因子。** 原整数上的恒等式为

$$
J_{a,b}(p)=
\sum_{\substack{X^a\le\ell<X^b\\\ell\ \mathrm{prime}}}
\mathbf1_{\ell\mid p}\mathbf1_{P^-(p/\ell)\ge\ell}.
\tag{2}
$$

实际平方 \(\ell^2\mid p\) 也只标记一次。对 \(x=\log_X\ell\)，把 \(\ell\mid p\) 固定，对 \(Z<q<\ell\) 的素数用普通 Rosser 上下权，水平 \(X^\theta/\ell\)，深度 \(s_\ell=\theta/x-1>2\)。被筛素取严格小于 \(\ell\)，故整除 \(p/\ell\) 与整除 \(p\) 等价。乘与原文相同的共同非负低权 \(U_*(p)\) 再求和，得到 \(S^-_{a,b},S^+_{a,b}\)。每个高展开除数 \(d=\ell d'\) 的最大素数就是唯一的标记 \(\ell\)，所以其系数绝对值至多 1，且 \(d\le X^\theta\)。低权合入后仍平方自由、系数绝对值至多 1、总水平 \(X^{\theta+o(1)}\)。暂时只筛大于 \(Z\) 的素数时，每个 \(p\) 至多有一个高标记满足真实高筛。恢复真实低指示的费用仍由原整数矩 \(2^{-K}\sum_{p\ll X}4^{\omega(p)}\) 支付一次。[普通 Rosser 上下权](https://matwbn.icm.edu.pl/ksiazki/aa/aa37/aa37127.pdf#page=7) · [原物理低筛与反演](../Chen39SiftedParity.md#反演和真实粗筛)

**有号模型。** 设 \(g_q=1/(q-1)\)，记 \(m_\ell^\pm\) 为余筛的系数对 \(1/\varphi(d')\) 的期望，\(V_\ell=\prod_{Z<q<\ell}(1-g_q)\)。固定 \(a,b,\theta\) 后，\(s_\ell\) 位于 \((2,\infty)\) 的紧区间。Rosser 模型给 \(|m_\ell^\pm|\ll V_\ell\ll_{a,W}J/L\) 一致成立。因此高系数的总期望 \(m^\pm=\sum_\ell m_\ell^\pm/(\ell-1)\) 为 \(O_{a,b,\theta,W}(J/L)\)。计算 \(c_{WdH}-c_{WH}\) 时，其带绝对的矩仍由

$$
\sum_{d\le X^\theta}\frac1{\varphi(d)}\sum_{\substack{q\mid d\\q>Z}}\frac{\log q}{q}
\ll L(1+\log Z)/Z
$$

控制。原谱的单除数 CRT、Mellin 和 Gram 估计只使用系数绝对值及总水平。把高系数换成这里的成组系数，原式 (5) 中两个高矩也满足原界。故反演后的有号模型逐点仍是 \(O_W(J^{O(1)}/L^3)\)，且对各自 \(B_{\pm,t}^{I}\) 的两份 \(S^\pm_{a,b}g\) 联合绝对和仍为 \(o(MX/L^4)\)。限制右区间只缩小右范数，仍在同一条 \(j\bmod t\) 上，标签物理支撑仍不交。[完整有理系数、平方分母与原窗](../Chen39SiftedParity.md#单一除数的完整有理谱) · [逐真实标签的右范数](../Chen39CompanionFibers.md#同余进程给出每个标签所需的平方根)

**真素主项和间隔。** 乘非负的实际右权后取上下权中点。误差至多 \(\tfrac12(S^+-S^-)|g|\) 与同一右权的卷积。在原窗 \(|g|=g+2\mathbf1_{\mathbb P}(w)\)，所以有号部分由上一步支付，真素部分只需一遍上下权间隔。这里在真 \(w\) 上使用同一个 Mellin 论证。单除数 \(e\) 的真素 CRT 系数是原有号式 (3) 去掉 \(2(c_{We}-\log u)\)，只留平方自由分母。非单位类没有真素，因为相应模数低于窗内的 \(w\)。高次素幂在全部除数上花 \(O_W(X^{1/2+\theta+o(1)})\)。共同积分改用 \(dw/\log w\)。原 \(\sqrt{r(1+X|\beta|)}\) 的字符误差、约化分子的 Gram 界和小轮补齐随即适用。物理反演给 \(WH\,\mathbf1_{(w,H)=1}U_*(p)m^\pm/(\varphi(WH)\log w)\)，再恢复真实低指示。轮上筛两根后的参考仍是原 \(\mathcal Z_{\pm,t}^{I}\)，原窗 \(\log w/L=1+O_W(1/L)\)。

标记 \(\ell\) 在这份真素模型中收取 \(1/(\ell-1)\)，与余筛素互素。它的上下间隔由 \(V_\ell(F(s_\ell)-f(s_\ell)+o(1))\) 上盖。对照原双根 Mertens 归一、再对素数部分求和，得到同一参考单位的总间隔

$$
\begin{aligned}
\sum_{X^a\le\ell<X^b}
\frac{e^{-\gamma}\big(F(\theta/x-1)-f(\theta/x-1)\big)}{x(\ell-1)}+o(1)
&=2\int_a^b\frac{\rho(\theta/x-2)}{x(\theta-x)}\,dx+o(1)\\
&=D_\theta(b)-D_\theta(a)+o(1).
\end{aligned}
\tag{3}
$$

第一行的和在素数上取。第二个等号用 \(u\rho'(u)=-\rho(u-1)\) 对 \(D_\theta\) 求导。最后在每臂乘实际 \(\mu(v)=\mp1\)，把 \(g(w)\mu(v)\) 换为 \(G(w)\mu(wv)\)。公共素因子只在 \(\ell'\mid n+2,\ \ell'>Y\) 时发生，原式 (2) 支付所有实际标签和有限右区间共 \(O_{A,W}(X/L^A)\) 每目标。这样得到 (1)。固定的任意素标记子集也可直接用 (3) 第一行相应的有限和付费，前提是该标记子集在卷积之前确定。[原真素的两个根与双根归一](../Chen39RosserLeast.md#从模型回到真实窗) · [Dickman 延迟方程](https://tenenb.perso.math.cnrs.fr/PPP/Psi%2B.pdf#page=1)

## 晚右段上的非负交叉上界

这一段无条件。令 \(A_{\pm}^{c,J}\) 为 \(p\) 通过 \(J_{a,b}\)、\(w\) 真素时与原 \(B_{\pm,t}^{I}\) 的实际卷积。令 \(D_{\pm}^{c,J}\) 为同一左条件、\(w\) 为两个不同真素之积时带 \(G(w)\mu^2(wv)\) 的实际卷积。取 \(1/25\le a<b\le1/20\)，\(t\nmid(n+8)(n+10)\)，\(\kappa<1/25\)。沿用右区间的 \(A_\pm(I)\) 与 \(\mathfrak U_t(n)=X\mathfrak S_{a,n}/(tL^4)\) 单位，逐原目标和实际标签有

$$
A_\pm^{c,J}+D_\pm^{c,J}
\ll_W (b-a+1/L) A_\pm(I)\mathfrak U_t(n)
      +X^{.82}+L^2(X^{1-a}/t+1).
\tag{4}
$$

固定 \(\ell=P^-(p)\)。负臂固定 \(k=r\)，正臂固定 \(k=r_1r_2\) 为原升序的前两枚。固定真实伴随 \(t\)。如果 \(w\) 真素或其最小因子大于 \(X^{1/20}\)，便直接在 \(w\) 上筛。否则固定实际最小素 \(\rho_w\le X^{1/20}\)，筛 \(w/\rho_w\)，保留 \(G\ll_W\log\rho_w/L\)。在非碰撞情形用步长 \(5W\ell tk\) 或 \(5W\ell tk\rho_w\)，行筛限 \(z_s=X^{1/100000}\)。筛 \(p,u,v+6,(v+8)/t,v/k\) 和 \(w\) 或 \(w/\rho_w\)。条件 \(P^-(p)\ge X^a\) 保证首式通过筛限。其余式或为足够大的真素，或已通过同一筛限。逐行六根依次来自 \(n,-2,-6,-8,0,n+2\)，忽略固定步长里的素数只损失 \(O_W(1)\) 倍。

碰撞中，\(t\mid k\) 与 \(v\equiv-8\bmod t\) 不相容，\(t=\ell\) 被尺寸排除，\(t=\rho_w\) 被好标签排除。因 \(p=5w-2\)，\(\ell=\rho_w\) 不可能。实际 \(\rho_w\mid k\) 的行由 \(\mu^2(wv)\) 置零。仅余 \(\ell\mid k\)，这迫使 \(\ell\mid n\)。同一原 \(n\) 至多 \(O(1)\) 枚这样的 \(\ell\)，而 \(v\) 仍同时在模 \(\ell,t\) 的指定类，每行权 \(\ll_W L^2\)，支付 (4) 末项。

行主项用 \(\sum_{X^a\le\ell<X^b}1/\ell\ll b-a+1/L\) 和 \(\sum_{\rho_w\le X^{1/20}}\log\rho_w/(L\rho_w)\ll1\)。负臂恢复 \(\log u\log r\)，正臂恢复 \(\log u\log v\) 并按 \(r_2\) 的原排序与 \(D\) 界部分求和，分别正好得到 \(A_-(I)\) 与 \(A_+(I)\)。行取整的指数至多 \(2/3+b+1/20+4128/100000+o(1)<.82\)。两项带幂省的费用对全部保留 \(t\) 相加，仍为每目标 \(o(X/L^4)\)。因此对 \(I_\ell=[1/3-\delta,1/3+\delta]\)，同一个真实晚段还分别有 \((b-a+1/L)(\delta+1/L)^2\) 和 \((b-a+1/L)(\delta+1/L)\) 的主费用。式 (4) 同时适用于两份非负库存，因而可与 (1) 在同一格取较小上界。[原 \(r_2\) 的物理带宽及权](Chen39TrueCenterBands.md#真-pt-上晚段的二次相关误差) · [六根有限进程上筛](../../tools/ChenEightSieve39.lean#L278)

## 逐格下界及未选负库

令 \(A_\pm\) 为 \(p,w\) 都真素在本格 \((n,t,I)\) 与 \(B_{\pm,t}^{I}\) 的卷积，\(V_\pm\) 是原来 \(p\) 真素且带 \(G(w)\mu^2(wv)\) 的卷积。现在用下标 \(c\) 专指 \(p\) 合数、\(P^-(p)\ge X^{.0415}\)，记 \(A_\pm^c\) 为其真素 \(w\) 权，\(D_\pm^c\) 为其平方自由两素 \(w\) 权，定义同 (4)。原窗中的真素 \(w\) 自动与 \(v\) 互素。逐行有

$$
G(w)\mu(wv)=\mu(v)G(w)\mu^2(wv)\mu(w),
\qquad
U_c=A_+^c-D_+^c+D_-^c-A_-^c .
\tag{5}
$$

真素 \(p\) 通过 \(X^{.040}\) 粗筛，故把原真素 \(p\) 有号项转成反号的粗合数项，再由 (1) 去掉 \([X^{.040},X^{.0415})\)。在每臂各自应用，得到

$$
\left|2A_\pm-(V_\pm+D_\pm^c-A_\pm^c)\right|
\le d\,\mathcal Z_{\pm,t}^{I}+e_\pm,\qquad d=.002850 .
\tag{6}
$$

\(d\) 可直接取 \(D_\theta(.0415)+o(1)\) 的严格上界。把截点和中间段合账，系数 \(D_\theta(.040)+[D_\theta(.0415)-D_\theta(.040)]\) 也给同一上界。误差仍有上述联合绝对和。选择 \(n,t,I\) 在 (6) 的误差取绝对值之后进行。

每个保留格的真负权同时有 \(A_-\le V_-\) 和 \(A_-\le 4.009\mathcal Z_{-,t}^{I}+e'_-\)。第二式把原 \(w,p\) 真素对放进以真 \(p\) 为母列、在 \(w\) 上深度 2 的实际 Rosser 上筛，取水平 \(X^{.499}\)，用 \(2/.499<4.009\)。正侧已有 \(V_+\ge .14655\mathcal Z_{+,t}^{I}-e'_+\)。写 \(Q_-=\min(V_-,4.009\mathcal Z_{-,t}^{I}+e'_-)\)。将右中心分成预先固定的有限不交区间，把全部保留格分成所选集 \(\mathcal U\) 与余集。好格的联合单侧式为

$$
\begin{aligned}
2\sum (A_+-A_-)\ \ge\
&\sum_{\mathcal U}\Big[
\big((.14655-d)\mathcal Z_{+,t}^{I}+D_+^c-A_+^c-e_+-e'_+\big)_+\\
&\qquad-\min\big(2Q_-,\,V_-+D_-^c-A_-^c+d\mathcal Z_{-,t}^{I}+e_-\big)\Big]\\
&-2\sum_{\mathcal U^c} Q_- .
\end{aligned}
\tag{7}
$$

左边覆盖所有这些好格。若只关心所选格的差，去掉最后一项。若还要恢复原来的全标签差，坏的保留标签 \(t\mid(n+8)(n+10)\) 的 \(A_\pm\) 都准确为零。截去的真素伴随、\(t\le Z\)、\(t>X^\kappa\) 在左边是两倍计数，照原逐目标真左上界支付负侧即可。式 (7) 在余集保留了真实负账。右最小素因子超过 \(v^{1/3}\) 时正库为空，负库仍按这个账本支付。晚带可用 (4) 进一步压低已去掉左因子段的费用，也可用右段上界支付 \(V_-\)。[原 \(V_+\) 下界](../Chen39QuadraticMobius.md#有供给的非负权与明确容差) · [真负权上盖和未保留伴随](../Chen39CompanionFibers.md#如何用于原有号差) · [晚带实物上盖](Chen39TrueCenterBands.md#真-pt-上晚段的二次相关误差)

原窗仍需证明 (7) 的正侧超出实际负侧及未选负库。一项足够的输入是对所选早段的 \(D_+^c-A_+^c\) 给下界、对同格 \(D_-^c-A_-^c\) 给上界，并用净差支付 (7) 中的其余费用。现在 \([.040,.0415)\) 这段的真实带号账已付，可把待估范围限定到 \(P^-(p)\ge X^{.0415}\)。边际真素进程或裸右中心的早段常数无法给出这个联合比较。

## 有理数复算

由单调性和 \(u\rho(u)=\int_{u-1}^u\rho(v)\,dv\) 作左右矩形。下界的右端矩形含当前格，将其移到左边后分母为 \(j-1\)。全程用整数向外取整。

~~~python
from fractions import Fraction as F

def coefficients(theta, a, b, grid):
    scale = 10**24
    point_a = int(grid * (theta / a - 1))
    point_b = int(grid * (theta / b - 1))
    assert F(point_a, grid) == theta / a - 1
    assert F(point_b, grid) == theta / b - 1
    lower = [scale] * (grid + 1)
    upper = lower.copy()
    lower_sum = (grid - 1) * scale
    upper_sum = grid * scale
    for j in range(grid + 1, point_a + 1):
        lower.append(lower_sum // (j - 1))
        upper.append((upper_sum + j - 1) // j)
        lower_sum += lower[j] - lower[j - grid + 1]
        upper_sum += upper[j] - upper[j - grid]

    def interval(j):
        return (2 * F(lower[j], scale) / theta,
                2 * F(upper[j], scale) / theta)

    a_low, a_high = interval(point_a)
    b_low, b_high = interval(point_b)
    return (a_low, a_high), (b_low, b_high), (b_low - a_high, b_high - a_low)

(a_low, a_high), (b_low, b_high), (gap_low, gap_high) = coefficients(
    F(".240"), F(".040"), F(".041"), 41 * 4096)
assert F(".0029559") < a_low <= a_high < F(".0029562")
assert F(".0044204") < b_low <= b_high < F(".0044208")
assert F(".0014643") < gap_low <= gap_high < F(".0014648")

(a_low, a_high), (b_low, b_high), (gap_low, gap_high) = coefficients(
    F(".249"), F(".040"), F(".0415"), 40 * 4096)
assert F(".0015179") < a_low <= a_high < F(".0015181")
assert F(".0028490") < b_low <= b_high < F(".0028493")
assert F(".0013310") < gap_low <= gap_high < F(".0013314")
print("Outward rational bounds verified.")
~~~
