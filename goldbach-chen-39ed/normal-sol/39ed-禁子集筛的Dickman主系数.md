# 39ed 禁子集筛的 Dickman 主系数

在原物理轮上记 \(w_i=b_{\rm row}+Wi,\ p_i=5w_i-2,\ m_0=5W\)，并沿用 \(i+j=k(n)\)、两端物理窗和真实有号右权 \(C=B_+-B_-\)。右权保留 \(u,v+6\) 真素、\(v=5u-2\) 的原中心分解及排序，以及 \(v+8\) 真素或唯一升序真素对。记 \(P_0(i)=\mathbf1_{p_i\in I_p,\ p_i\ {\rm prime}}\)、\(L=\log X,\ J=1+\log L\)。[两份实际右权和增长轮库存](39ed-原光滑高壳的补弧与增长双根轮.md)

固定 \(2/5<b<1/2\)，取足够小的固定正数 \(\delta,\lambda\)，可令 \(\lambda<\delta/3\)。记
\[
T_*=b+\lambda,\qquad \gamma=1-b-2\lambda,\qquad
\zeta=\tfrac13-\delta,\qquad z=X^\zeta,\qquad a_*=\gamma-T_*>0.
\]
取 \(\zeta<b<2\zeta\)、\(\zeta+2\gamma/3>b\)。对一组互异的 \(P<z\) 真素，写 \(x_P=\log_X P\)、\(S_A=\sum_{P\in A}x_P\)。本文的禁标签集合由以下条件定义，所有阶数统一用此条件。
\[
 |A|\ge2,\qquad S_A\le T_*,\qquad S_A+\min_{P\in A}x_P>\gamma .
\tag{1}
\]
短部 \(F^\mathcal H_{\le b}(i)\) 为 \(P_0(i)\) 乘 \(\sum_{d\mid w_i,\ d\le X^b}\mu(d)\)，其中 \(P^+(d)<z\) 且素标签支持不含任何 (1)。下面给出此短部的实际窄主弧系数。固定参数下先取 \(X\to\infty\)，Dickman 各分段公式再让 \(\lambda,\delta\to0\)。

## 逆卷积与有序域

在互异素标签上，以 \(z_P=P^{-s}/(P-1)\) 为 Euler 变量。由只允许无禁子集的支持形成多重仿射多项式，再除以完整 \(\prod_P(1-z_P)\)。对所有素因子低于 \(z\) 的单项式，令 \(A\) 为其不同标签支持，则商系数为
\[
\sum_{\substack{U\subseteq A\\ U\text{ 不含禁子集}}}(-1)^{|U|}.
\tag{2}
\]
支持的总指数 \(t=S_A\le T_*<\gamma\) 时，若 \(U\subseteq A\) 禁止，则 \(t-S_U<\min_{P\in U}x_P\)。因此 \(U\) 必是按素数升序排出的尾段，所有禁子集成链。直接在 (2) 中按是否包含最小标签配对：一个含最小标签的真子集 \(V\) 满足 \(S_V+\min A\le t<\gamma\)。于是除全支持外，加入最小标签不会引入新禁子集。非空 \(A\) 的系数只在 \(A\) 禁止而去掉最小一枚后的余集允许时非零，此时恰为 \((-1)^{|A|+1}\)。空支持系数为 \(1\)。

一个有非零系数的非空支持若有重复素因子，总指数至少是 \(S_A+\min A>\gamma>b\)，精确出窗。大于等于 \(z\) 的素因子只由完整 Euler 乘积的逆因子补回。由 \(2\zeta>b\)，短窗最多出现其中一枚；由 \(S_A>2\gamma/3\) 及 \(\zeta+2\gamma/3>b\)，它也无法与非零的低素支持共现。这里 \(S_A>2\gamma/3\) 来自 \(\min A\le S_A/2\)。这些排除发生在真实整数乘积层面。

写 \(a_t=\gamma-t\)。固定 \(t\) 在 \(b\) 左邻域，按 \(x_1<\cdots<x_k\) 排列低素标签。全支持极小禁的精确条件为
\[
x_1>a_t,\qquad x_k<\zeta,\qquad
x_i\le a_t+\sum_{j<i}x_j\quad (2\le i\le k-1),\qquad
\sum_{i=1}^k x_i=t .
\tag{3}
\]
第三项逐个检验长度至少为二的真尾段。记此有序域为 \(\mathcal D_k(t)\)，以 \(x_k=t-\sum_{i<k}x_i\) 代入，短部的密度核为
\[
K_{\lambda,\delta}(t)
=\frac1t+\sum_{k\ge2}(-1)^{k+1}
\int_{\mathcal D_k(t)}\frac{dx_1\cdots dx_{k-1}}{x_1\cdots x_k}.
\tag{4}
\]
单枚 \(P\ge z\) 给 \(1/t\)，因为此处 \(t>\zeta\)。各禁标签均大于 \(a_*\)，所有参与项满足 \(k\le b/a_*\)。式 (4) 的升序已经对真实分解去重。

## 两处第一临界值

先在 (4) 去掉封顶 \(x_k<\zeta\) 和真尾段判别。把每个积分对称化后乘 \(t=\sum_i x_i\)，令 \(c_t=t/a_t\)。第 \(k\) 项的绝对系数成为
\[
 I_{k-1}(c_t-1),\qquad
 I_m(v)=\frac1{m!}\int_{\substack{y_i\ge1\\\sum_{i=1}^m y_i\le v}}
 \frac{dy_1\cdots dy_m}{y_1\cdots y_m},\qquad I_0(v)=1\quad(v\ge0).
\]
对称性给 \(vI_m'(v)=I_{m-1}(v-1)\)（\(v>1\)）。所以母系数乘 \(t\) 等于 \(\sum_{m\ge0}(-1)^m I_m(c_t-1)=\rho(c_t-1)\)，其中 \(\rho\) 满足 Dickman 延迟方程。其任意有限正参数上的严格正性也可从 \(v\rho(v)=\int_{v-1}^v\rho(u)\,du\) 及首个零点反证得到。[Dickman 函数的标准归一](https://tenenb.perso.math.cnrs.fr/PPP/Psi%2B.pdf#page=1)

若一个禁真子集有 \(k\ge2\) 枚，外面还有 \(h\ge1\) 枚，且全支持也禁，则外面总指数大于 \(h a_t\)，里面每枚大于 \((h+1)a_t\)。所以必有
\[
 c_t>k+h+kh .
\tag{5}
\]
首次嵌套是 \(k=2,h=1\)，即 \(c_t>5\)。在当前 \(\zeta\) 下可取一枚刚高于 \(a_t\)，其余两枚略作分离且都大于第一枚加 \(a_t\)，故此门槛恰可实现。主系数切片 \(t=b\) 的条件是 \(11b+10\lambda>5\)；全证书预算 \(t\le b+\lambda\) 的条件是 \(11b+16\lambda>5\)。两者在零缓冲极限都始于 \(b>5/11\)。例如 \(b=.46,\lambda=\delta=0\) 时，\((.09,.18,.19)\) 的全支持和最大的二素子集都严格命中 (1)，正三素系数 \(+1\) 因而在一块正测度域精确变为 \(0\)。

以下写 \(a=1-2b,\ c=b/a\) 表示零缓冲极限，记 \(\bar K(b)=\lim_{\lambda,\delta\downarrow0}K_{\lambda,\delta}(b)\)。

- \(2/5<b\le4/9\) 时，所有含至少两枚标签的积分都满足 \(x_k\le b-a\le1/3\)，(5) 也无嵌套。于是 \(b\bar K(b)=\rho(c-1)\)。若 \(3\le c\le4\)，它等于 \(1-\log(c-1)+\tfrac12\int_1^{c-2}\log(c-1-x)\,dx/x\)。在 \(c=3\) 以下，三素积分为空。
- \(4/9<b\le5/11\) 时，四素尾段仍按极小禁集的符号 \(-1\) 进入。封顶删去二素负域的上端，实际首系数为
  \[
   b\bar K(b)=\rho(c-1)+D_2(c),\qquad
   D_2(c)=\log\frac{(b-a)(b-1/3)}{a/3}
              =\log\frac{(c-1)^2}{2c+1}.
  \tag{6}
  \]
  例如 \(b=.45\) 的增量为 \(\log(49/40)\)。任意固定参数下，二素封顶的激活条件为 \(t-a_t>\zeta\)。
- \(5/11<b\le7/15\) 时，封顶仍只作用于二素项，(5) 新增的嵌套只有三枚包二枚。于是
  \[
   b\bar K(b)=\rho(c-1)+D_2(c)-H_3^0(c),\qquad
   H_3^0(c)=\int_1^{(c-2)/3}
   \left(\frac1x+\frac1{c-x}\right)\log\frac{c-2x-1}{x+1}\,dx .
  \tag{7}
  \]
  积分来自令最小指数为 \(ax\)，中间指数除以 \(a\) 后从 \(x+1\) 到 \((c-x)/2\)。此段的三枚上盖由 \(b-2a\le1/3\) 自动满足。\(b>7/15\) 后，三素封顶和四枚包三枚都开始，仍用 (3) 和 (4) 计数。

## 严格正系数的有理证书

由下述界，\(\bar K(b)>0\) 对每个 \(2/5<b\le11/23\) 成立。式 (4) 在本范围的零缓冲极限由有限积分的有界收敛给出，每个固定 \(b\) 因此可选足够小的固定 \(\delta,\lambda>0\) 使 \(K_{\lambda,\delta}(b)>0\)。

到 \(c=5\) 由 Dickman 的正性和 (6) 即得。对 \(5<c\le7\)，(7) 左边的积分权 \((1/x+1/(c-x))\) 至多 \(5/4\)，对数至多 \(\log((c-3)/2)\)。分别在 \(c\le6\) 和 \(6\le c\le7\) 有
\[
 H_3^0(c)\le \tfrac5{12}\log(3/2)<\log(16/11)\le D_2(c),
 \qquad
 H_3^0(c)\le \tfrac56\log2<\log(25/13)\le D_2(c).
\]
中间的两条严格不等式分别由 \(16^{12}2^5>11^{12}3^5\) 和 \(25^6>13^6 2^5\) 核验。

对 \(7\le c\le11\)，先将母系数的所有阶数一次封顶。因 \(b<2/3\)，超过 \(1/3\) 的标签至多一枚。固定这枚指数，剩余标签的交替和仍是 Dickman 母核。因此归一后的封顶增量恰为
\[
 D_{\rm cap}(c)=\int_{1}^{(c-1)/3}
 \left(\frac1y+\frac1{c-y}\right)\rho(y-1)\,dy.
\tag{8}
\]
这里 \(y=(b-x)/a\)，\(x\) 是越盖标签的指数。然后只在封顶后的域中删除非极小支持。删除偶数阶支持只增加系数。由 (5)，\(c\le11\) 时需扣减的奇数阶支持只有三枚包二枚和五枚包四枚。前者扣减至多 \(H_3^0(c)\)。对于后者，固定全局最小标准化指数 \(x\)，其余四枚都需超过 \(x+1\)。扣减至多
\[
 U_5(c)=
 \frac{c(c-9)_+^4}{4!\,3!\,2^4\,20}.
\tag{9}
\]
具体地，去掉其余四枚的封顶，将它们各减 \(x+1\)。三维切片单纯形的体积是 \((c-5x-4)^3/3!\)，升序除 \(4!\)，四个分母乘积至少 \(2^4\)，最小标签分母至少 \(1\)。在 \(1\le x\le(c-4)/5\) 积分给 \((c-9)_+^4/20\)。故
\[
 b\bar K(b)\ \ge\ \rho(c-1)+D_{\rm cap}(c)-H_3^0(c)-U_5(c).
\tag{10}
\]
以下有理界对整段一致，给 (10) 严格正余量。

| \(c\) 的区间 | \(D_{\rm cap}\) 下界 | \(H_3^0\) 上界 | \(U_5\) 上界 | 矩形数 |
| --- | ---: | ---: | ---: | ---: |
| \([7,9]\) | \(82/100\) | \(79/100\) | \(0\) | 8 |
| \([9,10]\) | \(106/100\) | \(102/100\) | \(1/1000\) | 8 |
| \([10,11]\) | \(112/100\) | \(1098/1000\) | \(4/1000\) | 48 |

在一行 \([\ell,r]\) 中，(8) 在 \([1,2]\) 的积分至少为 \(\log(2(r-1)/(r-2))\)。对 \([2,\min(3,(\ell-1)/3)]\)，用 \(\rho(y-1)=1-\log(y-1)\)，将 \(c\) 换成 \(r\) 后取递减被积函数的右端矩形。对 \(H_3^0\)，上界积分到 \((r-2)/3\)，把倒数项中的 \(c\) 换成 \(\ell\)、对数项中的 \(c\) 换成 \(r\)，取递减乘积的左端矩形。对 \(\log v\) 置 \(q=(v-1)/(v+1)\ge0\)。有理下界为 \(2(q+q^3/3+q^5/5)\)，上界将末项 \(q^5/5\) 换成 \(q^5/(5(1-q^2))\)。这两式由对数的幂级数逐项比较。

以下证书仅用小整数和有理数。

~~~python
from fractions import Fraction as F


def log_lower(q):
    return 2 * (q + q**3 / 3 + q**5 / 5)


def log_upper(q):
    return 2 * (q + q**3 / 3 + q**5 / (5 * (1 - q**2)))


rows = (
    (7, 9, 8, F(82, 100), F(79, 100), F(0)),
    (9, 10, 8, F(106, 100), F(102, 100), F(1, 1000)),
    (10, 11, 48, F(112, 100), F(1098, 1000), F(4, 1000)),
)
for lo, hi, count, cap_floor, triple_ceiling, five_ceiling in rows:
    triple_width = F(hi - 5, 3 * count)
    cap_width = (min(F(3), F(lo - 1, 3)) - 2) / count
    triple = F(0)
    cap = log_lower(F(hi, 3 * hi - 4))
    for index in range(count):
        x = 1 + index * triple_width
        triple += triple_width * (1 / x + 1 / (lo - x)) * log_upper(
            (hi - 2 - 3 * x) / (hi - x)
        )
        y = 2 + (index + 1) * cap_width
        cap += cap_width * (1 / y + 1 / (hi - y)) * (
            1 - log_upper((y - 2) / y)
        )
    five = F(hi * max(hi - 9, 0)**4, 24 * 6 * 16 * 20)
    assert triple < triple_ceiling
    assert cap > cap_floor
    assert five <= five_ceiling
    assert cap_floor > triple_ceiling + five_ceiling
~~~

## 增长双根轮上的实际主弧

取 \(Z=L^{40}\)、\(H_Z=\prod_{\ell\le Z,\ \ell\nmid m_0}\ell\)（只过素数）、\(N=m_0H_Z\)，记 \(S_N(U)=\sum_{d\le U,(d,N)=1}\mu(d)/\varphi(d)\)。令 \(T_N^\mathcal H(U)\) 在这和中加上 (1) 的允许支持及 \(P^+(d)<z\) 两条件。对 \(U\le X^b\)，精确的逆卷积为
\[
\begin{aligned}
T_N^\mathcal H(U)
 &=S_N(U)+\sum_{\substack{z\le P\le U\\P\ {\rm prime},\ (P,N)=1}}
           \frac{S_N(U/P)}{P-1}\\
 &\quad+\sum_{\substack{A\text{ 极小禁},\ P_A\le U\\
                        P_A=\prod_{P\in A}P,\ (P_A,N)=1}}
   (-1)^{|A|+1}\frac{S_N(U/P_A)}{\prod_{P\in A}(P-1)} .
\end{aligned}
\tag{11}
\]
所有补偿素数均大于 \(X^{a_*}\) 或大于等于 \(z\)，所以增长轮从素数和中自动消失。窄弧取 \(Q=X^\theta\)，\(\theta<\min(a_*,\zeta)\)。若先按实际小分母 \(r\le Q\) 提出 \(g=(d,r)\)，则 \(g\) 的任何标签也进不了 (1)，只需在 (11) 的截点换 \(U=X^b/g\)。

逐变量换真素积分时展开 \(S_N\)，其前缀绝对系数和 \(O(L)\)。固定其他变量之后，当前标签的范围由有限个线性不等式给出。素数对数指数均有固定正下界，故加权 PNT 在各浮动端点的一致误差可取 \(O(e^{-c_1\sqrt L})\)。开闭端点和若对称化时引入的相等标签，绝对代价可用一个 \(O(X^{-a_*})\) 的倒数因子吸收。把 \(1/(P-1)\) 换 \(1/P\) 同阶可付。记 \(R=\exp((\log L)^3)\)、\(V=\exp(L^{1/3})\)。对 \(g\le R\)，前轮一致 Mertens 尾及一阶绝对矩给
\[
 T_N^\mathcal H(X^b/g)=
 \frac1L\int_1^V S_N(v)\,
 K_{\lambda,\delta}\!\left(b-\frac{\log g+\log v}{L}\right)\frac{dv}{v}
 +O_{b,\lambda,\delta}(e^{-c_2 L^{1/6}}).
\tag{12}
\]
这里裸 \(S_N(X^b/g)\) 也由同一尾界支付。[增长轮 Mertens 矩](39ed-原光滑高壳的补弧与增长双根轮.md#大轮首项及左小根误差)

式 (3) 的有序闭包是固定多胞体按 \(\sum_i x_i=t\) 取切片。按顶点高度剖段后，左邻域内切片顶点在 \(t\) 中仿射，固定三角剖分后的雅可比是多项式，分母坐标一致大于固定正数。故左支在 \(b\) 解析延拓，导数满足 \(O_{b,\lambda,\delta}(C^m m!)\)。各等式边界在 \(t=b\) 处的切片测度为零，端点的自然积分等于左值。式 (12) 只使用这一左支。若 \(p_i\) 命中轮根，原完整轮核精确为零。其余格取 \(G=(w_i,H_Z)\)。对 \(G=1\) 用 (12) 及 \(\int S_N(v)\,dv/v=\nu_N\)，归一前首阶为 \(\nu_N K_{\lambda,\delta}(b)/L\)。若 \(1<G\le R\)，先在积分内取 \(m=\omega(G)\) 阶有限差，再用 \(m!\prod_{\ell\mid G}\log\ell\le(\log G)^m\)。所得归一前核为 \(O_{b,\lambda,\delta}(J^{O(1)}/L^2)\)。\(G>R\) 由原整数矩支付。

主字符的分母剪尾和物理反演只需 \(\lvert T_N^\mathcal H\rvert\ll L\) 及同一平方自由局部根系数，故仍适用。归一因子为 \(\kappa_0\prod_{\ell\mid H_Z}\ell/(\ell-2)\)。恢复原 \(\log p_i,\log w_i\) 后，首项为 \(K_{\lambda,\delta}(b)Z_{H_Z}(n)\)，主字符的合计余量为 \(O_{b,\lambda,\delta,W}(N_E XJ^{O(1)}/L^5)\)。这里 \(N_E=|E|\)，且 \(Z_{H_Z}\) 带实际两根及每个目标的同一份 \(C(j)\)。[实际分母剪尾和整数反演](39ed-原光滑高壳的补弧与增长双根轮.md#主字符在小轮外的有号谱) · [库存定义](39ed-原光滑高壳的补弧与增长双根轮.md)

原非主字符装配允许任意绝对值至多一的除数子权。取平滑宽 \(X^{-\theta-\epsilon}\)、有效零高 \(X^{\theta+2\epsilon}\)、远零线 \(1-b-\theta-\epsilon>1/2\)。实际模 \(m_0[d,r]\le m_0X^{b+\theta}\)，原两端、初始公式、平滑及远零给合计 \(N_E X^{1-\epsilon+o(1)}\)，Mellin 阶数取足够大。取 \(N_E\asymp X^{1-\eta}\)。导子 \(f>X^{.01}\) 用原密度指数
\[
\frac{\eta}{2}-\frac x2-\Delta+(x+\theta)A(\Delta),\qquad
.01\le x\le2b+\theta+o(1),\quad 0\le\Delta\le b+\theta+\epsilon ,
\]
其中 \(A(\Delta)=5\Delta/2\) 至 \(.2\)，之后 \(A(\Delta)=3\Delta/(1+\Delta)\)。在 \(\eta=\theta=\epsilon=0\) 时两个 \(x\) 端点的最大值分别为 \(-.005\) 和 \(\max(-.2,-2b(1-2b)/(1+b))<0\)。后一个计算使用 \(b>.4\) 时 \(-\Delta+6b\Delta/(1+\Delta)\) 在 \([.2,b]\) 单增。固定 \(b<1/2\) 后，可同时选择足够小的正 \(\theta,\epsilon,\eta\) 保持节省。导子 \(f\le X^{.01}\) 的粗零数为 \(X^{.02+\theta+2\epsilon+o(1)}\)，每个零点按公开的 \(7/8\) 无零界付 \(N_E X^{7/8+o(1)}\)，取 \(\theta+2\epsilon<.105\) 即有幂省。[原物理窗非主装配及密度分层](39ed-三分之一前后的真除数谱.md#同一窄主弧可处理到-dx45) · [固定提交的 \(7/8\) 定理](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/DirichletL/Nonvanishing.lean#L15-L28)

于是对此短部、原 \(C\) 和足够小的固定正 \(\eta\)，有实际窄主弧式
\[
\sum_{n\in E}\left|
\int_{\mathfrak M_Q}\widehat F^\mathcal H_{\le b}(\alpha)\widehat C(\alpha)
  e(-k(n)\alpha)\,d\alpha-K_{\lambda,\delta}(b)Z_{H_Z}(n)
\right|=o(N_E X/L^4).
\]
本次为纸面推导和有理数复核。原式的后续账仍涉及此禁子权的小弧、跨全部原 \(d\) 的实际校正，以及同一右权下的长部。
