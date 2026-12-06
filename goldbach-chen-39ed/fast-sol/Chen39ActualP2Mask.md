# 真 P₂ 掩码的尺度、逆扣与同点反算

固定困难 A 行 \(n\equiv16\bmod1050\)、原右行 \(q\equiv647\bmod1050\)，\(I=(\lfloor5X/6\rfloor,\lfloor7X/8\rfloor]\)。令 \(L=\log X,\ J=1+\log L,\ t=q+6,\ u=(q+8)/5,\ v=(q+2)/s\)，其中 \(L^\beta<s\le2L^\beta\) 为预选真素标签，\(\beta\ge1\) 固定。规定 \(q\equiv-2\bmod s,\ s\nmid v\)。低轮截止 \(z=L^\alpha\)，\(0<\alpha<1\) 固定。在原目标类 \(b\bmod W_z\) 排除右余数 \(b,b+2\)，其中 \(W_z=\prod_{7<\ell\le z}\ell\)。记 \(P_z(b)\) 为在四根 \(\{0,-2,-6,-8\}\) 以外再排除这两个余数的条件密度积。原粗母集 \(\mathcal R_{s,b}\) 再要求 \(q,t,u,v\) 均无 \(\le Z=X^\xi\) 素因子。

在这条标签行上，真实伴随掩码逐点等于

\[
 M(q)=\mathbf1_{\Omega(q+2)\le2,\ \Omega(q+8)\le2}
     =\mathbf1_{u,v\ {\rm 均为真素数}} .
\]

这是 \(\Omega(sv)=1+\Omega(v)\)、\(\Omega(5u)=1+\Omega(u)\) 的直接结果，两个商在原窗都大于 1。令 \(I_1=1_{q\ {\rm prime}}\)、\(I_2=1_{t\ {\rm prime}}\)。取分段稿第一行的 \(\eta=.095,\ g=.312\) 权 \(B(t)\)。真素点权为 1，允许的真半素数 \(t=r\ell\) 按 \(r\le X^g\) 或 \(r>X^g\) 取 \(1/2\) 或 1。其余点取零。在目标筛选、真陈左端和 \(M\) 都固定在同一枚 \(q\) 时，\(I_2=B(t)(1-\mu(t))/2\) 仍是精确恒等式。[同点分段权及原来的有号账](Chen39SegmentedSecondPrime.md#单素校准与原目标的量词)

## 加真掩码后保留的份额

使用一个与 \(\xi\) 无关的局部基准。设 \(d_s=(s-1)/(1050s^2)\)、\(\kappa_s=\prod_{\ell\mid1050s}(1-1/\ell)^{-1}\)，定义

\[
 \mathcal D_{s,b}^{*}
 =\frac{|I|d_s\kappa_s^4}{L^4}\,P_z(b)
   \prod_{\substack{\ell>7\\ \ell\ne s}}
       \frac{1-4/\ell}{(1-1/\ell)^4}.
                                                               \tag{1}
\]

\(d_s\) 来自 \(s^2\) 上的 \(s-1\) 个允许提升。四式在 \(2,3,5,7,s\) 上均为单位。式 (1) 与 \(XP_z(b)/(sL^4)\) 同阶，只定义局部尺度。

原 \(\eta=.095\) 证书在双素局部模型 \(\mathfrak H_{12}\) 上保住

\[
 \sum_{\mathcal R_{s,b}} I_1 B
 \ \ge\ .09548\,\frac{2}{.4999}\,\mathfrak H_{12},
 \qquad
 \mathfrak H_{12}=(1+o_\xi(1))e^{-2\gamma_{\rm E}}\xi^{-2}\mathcal D_{s,b}^* .
                                                               \tag{2}
\]

第二式是逐素乘积换算。整数四根粗集在 \(\ell\le Z\) 有因子 \((1-4/\ell)\)，排除 \(2,3,5,7,s\) 后用 Mertens 得 \(e^{-4\gamma_{\rm E}}\xi^{-4}\mathcal D_{s,b}^*\)。把 \(q,t\) 各换成一枚单素的局部单位类模型，分别乘 \((1+o_\xi(1))e^{\gamma_{\rm E}}\xi\)。在 \(\ell\le z\) 左部碰根仍直接乘 \(P_z(b)\)。相同计算也给 \(N\rho_1\rho_2\rho_3\rho_4=(1+O(\epsilon_0)+o_\xi(1))\mathcal D_{s,b}^*\)，其中先选低块精度 \(\epsilon_0\)，再取足够小的固定 \(\xi\)。[原素边际及局部换算](../astra-central/marked-loss-1203/CalibratedSecondPrime.md#同一个原小轮上的两因子下界)

取一个与 \(\xi\) 无关的充分小固定 \(\zeta<.095\)。在 \(I_1BM>0\) 的点，\(q,u,v\) 真素，\(t\) 也无 \(\le X^\zeta\) 的素因子。故原进程上的四根上筛直接给

\[
 \sum I_1 B M \ll \mathcal D_{s,b}^*,\qquad
 \sum I_1 B\,1_{u\ {\rm prime}}\ll \xi^{-1}\mathcal D_{s,b}^*,\qquad
 \sum I_1 B\,1_{v\ {\rm prime}}\ll \xi^{-1}\mathcal D_{s,b}^* .
                                                               \tag{3}
\]

前一式对四条式统一筛至 \(X^\zeta\)。后两式只要求其中一商真素，在 \(\ell\le Z\) 筛四根，在 \(Z<\ell\le X^\zeta\) 筛三根。低轮兼容右余类数为 \(\prod_{\ell\mid W_z}(\ell-4)P_z(b)\)。每类同 \(s^2\) 提升合成 CRT 进程，均值保留 \(1/s\) 和 \(P_z(b)\)。根筛总模级可取 \(X^{1/16}\)，取整余项在 \(W_z(s-1)X^{1/16+o(1)}\) 内，是幂省。后两式的 Euler 乘积为 \(O((\xi L)^{-4}(\xi/\zeta)^3)\)。常数可独立于充分小的固定 \(0<\xi<\zeta\) 选定，充分大门槛可依 \(\xi\)，各式对 \(s,b\) 一致。[同一根集和标签进程的容量估计](Chen39CoarseHeavyTagAudit.md#粗轮容量与任意细轮提升)

由 (2)、(3)，两商真掩码最多保留 \(O(\xi^2)\) 比例的未掩码正权。一条真商最多保留 \(O(\xi)\) 比例。这个结论针对同一批物理 \(q\)。在未掩码单位里，直接扣掉失败伴随会损掉 \(1-O(\xi^2)\) 的原量。原 \(0.1498D_b\) 使用另一个已乘边际 \(\rho_3\rho_4\) 的单位，在那个单位上还需真实的伴随相关。

## 真实半素数坏项的三根反换

令 \(E\subset[.095,1/2]\) 为区间，\(t=r\ell\)、\(r<\ell\) 为真素数。该段的权为 \(w_2(x)=1/2\) 当 \(x\le.312\)，其余为 1，\(x=\log_Xr\)。称 \(V_{s,b}(E)\) 为 \(q\) 真素、\(M=1\) 且 \(x\in E\) 的这笔真实半素数权。可以无条件证明

\[
 V_{s,b}(E)
 \ \le\
 \left(384\int_E\frac{w_2(x)}{x(1-x)}\,dx+o(1)\right)\mathcal D_{s,b}^* .
                                                               \tag{4}
\]

对同样的未加权半素数计数，式 (4) 用 \(w_2(x)=1\)。误差对原 \(s,b\) 一致，也可对 \(E\) 的两个端点一致。后一说法的误差是 \(o(\mathcal D_{s,b}^*)\)，允许区间缩小时使用同一绝对误差。

反换母列是在 \(t\in I+6\) 的排序两素积，真实最小因子指数落在 \(E\)。逐个固定最小因子，对较大因子用素数定理，再分部求和，角质量为 \(\int_E w_2(x)/(x(1-x))\,dx\)。在本段 \(t<X\)，最小因子指数到 \(1/2\) 为止，平方点至多 \(O(\sqrt X)\)。以真正的两素积 BV 处理算术进程，筛同一个 \(t\) 上的三条真素式 \(t-6,(t+2)/5,(t-4)/s\)。它们在 \(\ell>7,\ell\ne s\) 的非零余数里有三个不同根 \(6,-2,4\)。取 \(T_0=L^{B_0}\) 超过 \(s,z\)，在 \(\ell\le T_0\) 实施三根及左轮的精确低筛模型。用偶深 \(O(J^2)\) 的 Bonferroni 上权，模数为 \(X^{o(1)}\)。左根的碰撞按原并集给 \(P_z(b)\)。

在 \(\ell>T_0\) 用半径 \(X^\sigma\) 的三维 Selberg 平方，固定 \(\sigma<1/4\)。含 \(s^2\)、低块与平方展开的模数至多 \(X^{2\sigma+o(1)}\)。BV 用带除数权的最大单位余类误差，物理两端之差可分别处理。若筛模数含有母积的一个因子 \(r>X^{.095}\)，单位主项改成全母项的总代价由 \(\sum_{r>X^{.095}} L^{O(1)}/r^2\) 型稀疏界支付，绝对量为 \(O(X^{1-.095}L^{O(1)})\)。剩下的 Selberg 除数和给 \(3!/\sigma^3\) 的上界常数。对每个高素数有

\[
 \frac{1-3/(\ell-1)}{(1-1/\ell)^3}
      =\frac{1-4/\ell}{(1-1/\ell)^4}.
\]

把低部、\(s^2\) 提升及物理体积乘回，恰在 (1) 的尺度上。先固定 \(\sigma\) 再令 \(\sigma\uparrow1/4\)，得 \(\limsup\) 上系数 384。区间端点先取一个固定网格，用正权外夹，再令网格宽度趋零。因 \(\eta>0\) 固定，角密度有界，这给上述一致误差。这个证明只分布裸两素积，三个真素条件全由反换上筛支付。[高部 Selberg 分母和低根归一](../astra-central/pure-reverse-1203/PureTripleDebit.md#无条件上界与裸库存的容量) · [素积 BV 引理 2](https://arxiv.org/pdf/1504.00533#page=10)

这里有一条可单独检验的充分输入。令 \(G_{s,b}\) 是原标签行中 \(q,u,v\) 均真素、左粗轮通过，且 \(P^-(t)>X^{.4999}\) 的真实计数。此时 \(t\) 只有素数、真半素数和平方三类。借 (4) 的无权版与

\[
 384\log(5001/4999)<.153601 ,
\]

若每个所需低轮行 \(b\) 有 \(\sum_s G_{s,b}\ge .160\sum_s\mathcal D_{s,b}^*\)，则实际四素数的合计下界至少为 \(.006\sum_s\mathcal D_{s,b}^*\)。这可直接接原固定右库的粗轮和真左转移。\(G_{s,b}\) 只筛 \(t\) 的小因子，它的这条真实下界仍待证明。在 \(\eta=.095\) 半素区全段采用同一个 384 上界时账远超局部单位，所以这里需要很窄的半素端或真正更强的带掩码相关。[合计标签的原窗转移](Chen39CoarseHeavyTagAudit.md)

还可以两中心都只查 \(P^->X^{.4999}\)，保留两个商始终真素。任一中心为半素数时，以它的两素积为母列。另一个中心已筛到 \(X^{.4999}\)，必通过半径 \(X^\sigma\) 的 Selberg 上筛，故完全相同的上界仍可用。若反换母列为 \(q\)，三根改成 \(-6,-8,-2\)，固定轮、两条左根和 \(P_z(b)\) 的归一仍相同。两个坏中心用并上界，合计系数小于 \(.307202+o(1)\)。因此若每个所需 \(b\) 的双中心粗计数合计至少为 \(.320\sum_s\mathcal D_{s,b}^*\)，同点实际四素数就至少有 \(.012\sum_s\mathcal D_{s,b}^*\)。这个版本的正向输入只设置两商的真实素性，两个中心只设置粗糙度。

## 保留真陈左端也会翻号的八点实例

取 \(X=30{,}000{,}000,\ s=19\)，有限粗截止为 \(41\)，\(b\bmod(11,13,17)=(6,1,5)\)。在原 \(q\bmod1050=647\) 和实际右窗，经低筛的 \(\mathcal R_{s,b}\) 恰有下面八点。\(2B\) 为第一行分段权的两倍。

| \(q\) | \(I_1\) | \(I_2\) | \(2B\) | \(M\) |
| ---: | ---: | ---: | ---: | ---: |
| 25045247 | 1 | 1 | 2 | 0 |
| 25304597 | 0 | 0 | 0 | 1 |
| 25563947 | 0 | 0 | 2 | 1 |
| 25623797 | 1 | 0 | 1 | 1 |
| 25883147 | 1 | 0 | 2 | 1 |
| 25962947 | 1 | 1 | 2 | 0 |
| 26142497 | 0 | 1 | 2 | 1 |
| 26222297 | 0 | 0 | 1 | 0 |

实际 \(\rho_1=c_w=1/2\)。对任意 \(c\)，未掩码中心化有号和为 \((1-c)/2\)，在完全相同的点乘真实 \(M\) 后有号和为 \(-1/2+c/4\)。所以 \(c=.4\) 和本行实际的 \(c=.5\) 都翻号。掩码中有两枚 \(q\) 真素且 \(B>0\)，它们的 \(t\) 都为真半素数。

再固定实际目标 \(n=45{,}828{,}316\)。它属于原目标轮及上述低轮类。在这个八点格内，同时保留 \(q\) 真素、\(B(t)>0\) 和真陈左端的恰有下列两点。表中每个因子都经试除为素数。

| \(q\) | 左端 \(p\) | \(p+2\) | \(q+6\) | \(q+2\) | \(q+8\) |
| ---: | ---: | --- | --- | --- | --- |
| 25045247 | 20783069 | \(47\cdot442193\) | \(25045253\) | \(19\cdot281\cdot4691\) | \(5\cdot5009051\) |
| 25623797 | 20204519 | \(397\cdot50893\) | \(73\cdot351011\) | \(19\cdot1348621\) | \(5\cdot5124761\) |

真左端和真 \(q\) 下的未中心化有号和为 \(1-3c/2\)。乘真实 \(M\) 后为 \(-c/2\)。所以 \(0<c<2/3\) 均翻号，\(c=1/2\) 时是 \(+1/4\) 和 \(-1/4\)。这个反算的范围是该实际目标上的这条标签格。

下列独立小循环可复现八点和真左端分解。

~~~python
from fractions import Fraction
from math import prod

def factors(value):
    result = []
    divisor = 2
    while divisor * divisor <= value:
        while value % divisor == 0:
            result.append(divisor)
            value //= divisor
        divisor += 1
    if value > 1:
        result.append(value)
    return result

X, s, n = 30_000_000, 19, 45_828_316
lo, hi = 5 * X // 6, 7 * X // 8
first = lo + 1 + (647 - lo - 1) % 1050
first += 1050 * (-(first + 2) * pow(1050, -1, s) % s)
assert X + X // 2 < n <= 2 * X and n % 1050 == 16
assert tuple(n % p for p in (11, 13, 17)) == (6, 1, 5)
rows = []
actual_left = []
for q in range(first, hi + 1, 1050 * s):
    if any((q - n) % p in (0, 2) for p in (11, 13, 17)):
        continue
    qf, tf, uf, vf = map(factors, (q, q + 6, (q + 8) // 5, (q + 2) // s))
    if any(p <= 41 for p in qf + tf + uf + vf):
        continue
    i1, i2 = int(len(qf) == 1), int(len(tf) == 1)
    mask = int(len(uf) == len(vf) == 1)
    b2 = 2 * i2
    if len(tf) == 2 and tf[0] < tf[1] and tf[0]**200 > X**19:
        b2 = 1 if tf[0]**125 <= X**39 else 2
    rows.append((q, i1, i2, b2, mask))
    p = n - q
    if i1 and b2 and len(factors(p)) == 1 and len(factors(p + 2)) <= 2:
        actual_left.append((q, p, factors(p + 2), tf, factors(q + 2), factors(q + 8)))
c = Fraction(2 * sum(row[2] for row in rows), sum(row[3] for row in rows))
rho = Fraction(sum(row[1] for row in rows), len(rows))
bare = sum((i1 - rho) * (i2 - c * Fraction(b2, 2)) for _, i1, i2, b2, m in rows)
masked = sum(m * (i1 - rho) * (i2 - c * Fraction(b2, 2))
             for _, i1, i2, b2, m in rows)
left_q = {row[0] for row in actual_left}
left_bare = sum(i2 - c * Fraction(b2, 2) for q, i1, i2, b2, m in rows if q in left_q)
left_masked = sum(m * (i2 - c * Fraction(b2, 2))
                  for q, i1, i2, b2, m in rows if q in left_q)
assert len(rows) == 8 and len(actual_left) == 2
assert c == rho == Fraction(1, 2)
assert (bare, masked) == (Fraction(1, 4), Fraction(-3, 8))
assert (left_bare, left_masked) == (Fraction(1, 4), Fraction(-1, 4))
assert all(prod(fs) == k for q, p, pf, tf, sf, uf in actual_left
           for fs, k in ((pf, p + 2), (tf, q + 6), (sf, q + 2), (uf, q + 8)))
print(rows)
print(actual_left)
~~~

## 剪去半素大端后，模幂检验的绝对误差

用上一轮 \(r\le X^{.48}\) 的剪尾权 \(B_*(t)\)，仍取 \(\eta=.095\)。固定 32 个不同的素数底 \(a_j\)，定义 \(\Phi(t)=\prod_j1_{a_j^{t-1}=1\bmod t}\)。对每个 \(t\in I+6\) 的真素，充分大时 \(B_*\Phi=1\)。在整个物理右窗内，\(B_*\Phi\ne I_2\) 的支持至多

\[
 O(X^{.495}/L).
                                                               \tag{5}
\]

证明时设 \(h_\ell\) 为这 32 个底在 \(\mathbb F_\ell^\times\) 生成的子群阶。对 \(h_\ell\le U\)，在边长 \(\lceil U^{1/32}\rceil+1\) 的指数盒中找两个同余的底幂积。差指数向量只有 \(O(U)\) 种。每个非零向量给一个底幂积之差的非零整数，其对数 \(O(U^{1/32})\)，因为底为固定互异素数，乘法独立。取 \(\ell>X^{.095}\)，得到 \(\#\{\ell:h_\ell\le U\}\ll U^{33/32}/L\)。若 \(r\ell\) 为通过的半素数，则 \(h_\ell\mid r-1\)。取 \(U=X^{.48}\)，每枚 \(\ell\) 至多有 \(U/h_\ell\) 种 \(r\)。部分求和后总数 \(\ll U^{33/32}/L=X^{.495}/L\)。这是在整个物理整数母集上的绝对误收，任意真实 \(I_1,M,C(n-q)\) 和左低筛只会缩小它。标签不交时对全部标签也只支付一次。[五底估计及真实掩码下的使用方式](../astra-central/marked-loss-1203/CalibratedSecondPrime.md#四短底检验及其真实均方)

因此这份剪尾权的模幂代理在实际 \(P_2\) 掩码上保持幂次精度。仍需为该代理在真 \(q\) 和真 \(M\) 下给出正量，或为上面 \(G_{s,b}\) 给出原窗尺度的下界。
