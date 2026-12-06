# 39ed 真差六权下的负尾和平滑比较

## 保留原窗的记号

沿用共同物理窗 \(I=(L_0,U]\)、\(H=U-L_0\asymp X\) 和硬主弧分母上限 \(P\asymp(\log X)^{12}\)。记 \(\lambda=\log P\)，
\[
b_A(u)=w(5u-8)w(5u-2),\qquad b_B(u)=w(5u-2)w(5u+4),\qquad b=b_A+b_B .
\]
两个 \(w\) 都是真素数对数权。对平方自由分母，\(K_d=\mu(d)c_d(u)/\varphi(d)\) 是局部因子 \(K_p\) 的乘积，其中 \(p\mid u\) 时 \(K_p=-1\)，否则 \(K_p=1/(p-1)\)。令 \(K_T^{(M)}=\sum_{d\le T,(d,M)=1}K_d\)。取 \(M=\prod_{p\le z}p\)，用
\[
 \mathcal K_T(u)=\frac{M}{\varphi(M)}\mathbf1_{(u,M)=1}K_T^{(M)}(u)
\]
表示归一核。原频率区域保持不变。由上轮已经核过的投影，普通 \(u\) 为唯一主频的两项合计为 \(\sum_I b K_P-2\sigma H+o(X)\)，只有算术投影核会在下文移动。 [原硬截断投影](CentralBandSignedBudget.md#准确的剩余单侧估计)

以下反复使用同一个一侧整数筛。若 \(F\) 是由 \(\{p\le P:p\mid u\}\) 决定的非负函数，\(F\le P^A\) 对固定 \(A\)，则
\[
 \sum_{u\in I} b(u)F(u)\ll_A X\mathbb E_*F + O_A(X^{1-10^{-6}}).
\]
\(\mathbb E_*\) 取模小素数的独立允许类。两支的整除概率同为 \(0,1/2,1/5\)（\(p=2,3,5\)）和 \(1/(p-2)\)（\(p\ge7\)）。底权是每支两个真素的乘积，向模型转移只用上界。 [一般模式的一侧上筛](Chen39CentralNegativeTail.md#2-对任意低素数整除模式的加权上筛)

## Ford 区间控制和所有标签数的定位

取 \(Y\in[P\exp(-\lambda^{1/16}),P]\)、\(B=\exp((\log Y)^\rho)\)，其中
\(1/16<\rho<\delta_F/(1+\delta_F)\)，且 \(z\ll\lambda^{1/16}\)。
写 \(D(u)=\prod_{z<p\le Y,\,p\mid u}p\)，圈出两个事件。

1. 在 \(z<p\le B\) 中少于两枚标记。
2. \(D(u)\) 有除数落在 \((Y/B^3,Y]\)。

第一事件的模型概率至多 \(O(\lambda^{-\rho}(1+\log\lambda)^2)\)。零标概率由 \(\prod_{z<p\le B}(1-1/(p-2))\ll\log(2z)/\log B\) 给出，再乘上 1 加标记比率和处理一标。

对第二事件用 Ford 第 1(v) 项。取其参数 \(y=Y/B^3\)、上沿 \(Y\)，参数比 \(\log(Y/y)/\log y\asymp\lambda^{\rho-1}\)，满足 \(2y\le Y\le y^2\)。在每个固定 \(P\) 先取整数的自然密度，普通整除模型的概率至多 \(C\lambda^{-\delta_F(1-\rho)}\)。只要求平方自由除数给出的事件包含在 Ford 事件中。普通整除概率 \(1/p\) 改成允许类下的 \(1/(p-2)\)，对应密度比有一致的任意固定 \(L^r\) 矩。单素数 \(r\) 阶矩的线性项抵消，余项为 \(O_r(p^{-3})\)。取 \(r\) 足够大使 \((1-1/r)\delta_F(1-\rho)>\rho\)，Hölder 给第二事件的允许类概率 \(O(\lambda^{-\rho})\)。 [Ford 主定理第 1(v) 项](https://arxiv.org/pdf/math/0401223#page=5)

在两个事件都不发生的点上，任选 \(r_1,r_2\le B\) 的不同标记。准确写成
\[
 K_Y^{(M)}(u)=
 \sum_{d\mid D(u)/(r_1r_2)}\mu(d)
   \left[A_{MD}(Y/d)-A_{MD}(Y/(r_1d))-A_{MD}(Y/(r_2d))
                +A_{MD}(Y/(r_1r_2d))\right],
\]
其中 \(A_m(t)=\sum_{n\le t,(n,m)=1}\mu^2(n)/\varphi(n)\)，\(t<1\) 时为零。\(d>Y\) 的项全零，余下的 \(d\le Y/B^3\)。因此所有非零项的四个自变量均至少 \(B\)。在 \(A_m(t)=\varphi(m)m^{-1}\log t+C_m+O(t^{-1/4}F(m))\) 中，\(F(m)=\prod_{p\mid m}(1+p^{-3/4})\)，对数和常数在四项中消去。余项的绝对模型期望至多
\[
 (B^2/Y)^{1/4}F(M)\sum_{d\le Y/B^3}d^{1/4}
            \mathbb E_*[F(D)\mathbf1_{d\mid D}]
      \ll B^{-1/4}\exp(O(z^{1/4})).
\]
这里对期望内的整除条件用独立性和正乘法权的除数展开，给
\(\sum_{d\le T}d^{1/4}\mathbb E_*[F(D)\mathbf1_{d\mid D}]\ll T^{1/4}\)。这是模型平均，不能逐点删去除数数量。轮内条件独立，且 \((M/\varphi M)\mathbb P_*((u,M)=1)\ll1\)。因此在两个事件外，**任意标签数**的实际权绝对质量满足
\[
 \sum b(u)|\mathcal K_Y(u)|
    \ll X\exp(-c\lambda^\rho)+X^{1-10^{-6}} .
\]
这一步不仅处理恰三标。 [四项差及卷积余项](CentralBandSignedBudget.md#硬分母的可变小素数消元)

在两个例外事件上，用 \(\mathbb E_*|K_Y^{(M)}|^2\ll\lambda\) 和 Cauchy–Schwarz。轮内条件仍独立，最后一次性转回真实权，得到
\[
 \sum_{u\in I} b(u)|\mathcal K_Y(u)|\ll
     X\lambda^{(1-\rho)/2}(1+\log\lambda)+X^{1-10^{-6}}.
\]
例如 \(\rho=3/40,r=32\) 可取右侧 \(O(X\lambda^{37/80}(1+\log\lambda))\)。对任意固定 \(\epsilon>0\)，也可用 \(O_\epsilon(X\lambda^{1/(2(1+\delta_F))+\epsilon})\)。这是对真实总负部的严格改进，仍高于 \(X\) 尺度。

## 可支付的平滑区间和更大的轮

在 \(Y=P\) 的同一证明中把两枚短标签改为一枚 \(r_1\le B\)，另一差改为从 \(P\) 到 \(P/a\) 的截止差。对 \(D_a=K_P^{(M)}-K_{P/a}^{(M)}\) 而言，归一矩阵给 \(\mathbb E_*D_a^2\ll1+\log a\)。无标签事件的概率为 \(O(\log(2z)\lambda^{-\rho})\)，近除数事件仍由 Ford 支付。其余点上的四项差用 \(r_1,a\)，余项仍指数小，因为 \(a\le B\)。

对任意固定 \(0<\gamma<\delta_F/(1+\delta_F)\)，取 \(\gamma<\rho<\delta_F/(1+\delta_F)\) 并令 \(z=c\lambda^\gamma\)，其中 \(c>0\) 足够小保证 \(\log M\le\lambda^\gamma\)。就可以在真素对加权 \(L^1\) 中，把 \(K_P\) 换成 \(\mathcal K_{P/a}\)，统一于 \(1\le a\le\exp(\lambda^\gamma)\)，误差为 \(o(X)\)。推导是先作精确展开 \(K_P=\sum_{e\mid M}K_e K_{P/e}^{(M)}\)，再用上述 \(D_a\) 估计替换每个截止。轮内外独立，故成本只多 \(\sum_{e\mid M}\mathbb E_*|K_e|\ll(\log(2z))^2\)。合并为一个点态 \(\le P^3\) 的非负模式后，再转移一次到真实权。

明确取 \(\gamma=1/16,\rho=1/15,r=6\)，Ford 的条件等价于 \(\delta_F>3/35\)，给
\[
 \boxed{\displaystyle
  \sum_I b(u)|K_P(u)-\mathcal K_{P/a}(u)|
       \ll X\lambda^{-1/500},
  \qquad 1\le a\le\exp(\lambda^{1/16}),\quad z=c\lambda^{1/16}.}
\]
均匀模型的主损失为 \(\lambda^{-1/480}(\log(2z))^{5/2}\)，足以达到上式。对这一 \(a\) 范围的任意概率平均可在点态取绝对值后积分，仍有同一误差。这给出可复用的非负**系数**平滑范围。计算仍在原来的硬主弧投影以后进行。 [扩大区间的独立推导](Chen39NonnegativeCutoffAudit.md#4-实际可转移的软化区间还能扩大)

## A/B 合并后的实际质量

记 \(b_\vee=\max(b_A,b_B)\)、\(b_\cap=\min(b_A,b_B)\)，逐点有 \(b_A+b_B=b_\vee+b_\cap\)。交集中 \(5u-8,5u-2,5u+4\) 都是真素。对该三式使用同一个两段筛，在 \(p\ge7\) 时有三个互异的非零禁根，条件下标记概率为 \(1/(p-3)\)。轮外归一前的模型二次矩至多 \(O(\lambda/\log(2z))\)，乘轮内允许概率 \(O(1/\log(2z))\) 及归一化的平方后仍为 \(O(\lambda)\)。三维筛密度额外给一阶 \((\log X)^{-1}\)，于是
\[
 \sum_I b_\cap\ll X/\log X,qquad
 \sum_I b_\cap|\mathcal K_Y|^2\ll X\lambda/\log X .
\]
这里已吸收 CRT 的幂次余项。故 \(\sum_I b_\cap|\mathcal K_Y|\ll X\sqrt\lambda/\log X\)。物理投影可以用 \(b_\vee\) 去重，双主项仍扣 \(2\sigma H\)。这个节约的尺度是 \(o(X)\)。

两臂共用真素数 \(5u-2\)，但精确交换另外两项需要分母为 5 的平移或反射。在 \(p\ge7\) 的局部允许类，交换 A、B 禁根的反射会挪开 \(u=0\) 标记根。保留标记根的乘法置换也不存在。两组局部禁根各乘以 5 后为 \(\{8,2\}\) 和 \(\{2,-4\}\)，两种配对均迫使 \(p\mid18\) 或 \(p\mid12\)。故不能用 CRT 置换在真权上配出相反符号。 [实际三素交集和置换](ABThreeMarkBudget.md#-ab-同点与非零移位的实际交数) · [有限根条件 Lean](source/Chen39ABThreeMark.lean)

## 恰三标还能支付的边带

恰三枚标签时，按 \(\log Y\) 归一的排序为 \(0\le x_1\le x_2\le x_3\le1\)，设 \(s=x_1+x_2+x_3\)。其主项的负部精确为
\[
 \max(0,\min(x_1,1-x_3,s-1,2-s)).
\]
保留任意一支或两支的真权，在 \(x_1\le\epsilon\) 的负质量为
\[
 O\left(\epsilon X+\frac{X(1+\log\log Y)^6}{\log Y}+X^{1-10^{-6}}\right).
\]
验证方法是先对较大两枚标签的倒数求和。若 \(x_2\ge1/4\)，这一倒数和有界。否则条件 \(s>1\) 强制 \(x_3>1-2x_2\)，最大标签的倒数和为 \(O(x_2+1/\log Y)\)，再对第二枚求和也有界。最后用 \(\sum_{p\le Y^\epsilon}\log p/p\ll\epsilon\log Y\)。在另外三条边上用同一负部公式也可支付，纸证给出更细的带宽平方界。取任意如 \(\epsilon=\lambda^{-1/100}\)，四条边在真实权上均为 \(o(X)\)。 [实际边带预算](ABThreeMarkBudget.md#可无条件扣除的实际边带)

## 非负核的真实比较代价

记 \(\mathcal T\) 为恰有三枚不同素因子 \(\le P\) 且三枚均在 \([P^{0.52},P^{0.55}]\) 的点，令 \(W_{\mathcal T}=\sum_{I\cap\mathcal T}b(u)\)。在该域，任何两个标签的积都超过 \(P\)。对数截止 \(t=\log T/\log P\) 的归一核主项因而是
\[
 f(t)=t-\sum_{j=1}^3(t-x_j)_+,qquad x_j=\log p_j/\log P .
\]
其误差对 \(t\in[0,1]\) 和本轮增长的轮都为 \(o(\lambda)\)。可直接用 \(A_m(y)=\varphi(m)m^{-1}(\log y)_++O((\log(2z))^2)\) 的绝对卷积对数矩，归一化再乘 \(O(\log(2z))\)。因此任何已支付的近截止平均仍逐点 \(\le-(0.35-o(1))\lambda\)。即使在 \((P/a,P]\) 内任取 \([0,1]\) 的分母系数，只要其余系数等于 1，也只能逐点改动 \(O(1+\log a)=o(\lambda)\)。因为一个分母含至多一枚标签，分成至多四个组后余分母的 \(1/\varphi\) 短带和为 \(O(1+\log a)\)。此处的点态结论与加权 \(L^1\) 可支付性分别成立。

作为逐点非负的实例，可用 Abel 衰减 Euler 核
\[
 A(u)=\frac M{\varphi(M)}\mathbf1_{(u,M)=1}
       \prod_{z<p\le P}\bigl(1+p^{-1/\lambda}K_p(u)\bigr)\ge0 .
\]
其分母系数为 \(d^{-1/\lambda}\)，支撑为这些素数的所有平方自由乘积。只在允许类模型中，\(A\) 与 \(K_P\) 的一阶平均都趋于同一个正 Euler 乘积 \(\prod_p(1+m_p)\)。这是因为轮内归一概率是 \(\prod_{p\le z}(1+m_p)\)，轮外主项对应 \(\prod(1+p^{-1/\lambda}m_p)\)，而 \(m_p=O(p^{-2})\)。然而在 \(\mathcal T\) 上，Abel 核本身为 \(\asymp\lambda\)：三个标记因子都有正下界，非标记因子的乘积由 Mertens 给 \(\asymp\lambda/\log(2z)\)，归一化补回 \(\log(2z)\)。

因此任一真正非负的比较核 \(G\)，无论是否为此 Abel 形式，都满足实际窗里的
\[
 \boxed{\displaystyle
 \sum_I b(u)|K_P(u)-G(u)|\ \,\ge\,\,(0.35-o(1))\lambda W_{\mathcal T}.}
\]
任意非负核的最小可能代价正好是 \(\sum_I b(K_P)_-\)，由 \(G=(K_P)_+\) 取得。若想用非负截断在这一域取得 \(o(X)\) 比较，至少要有 \(W_{\mathcal T}=o(X/\lambda)\)。已知的真素对上筛为 \(O(X/\lambda)\)。局部模型在此域的概率是 \(\asymp1/\lambda\)，模型中的非负化代价有正常数下界。该概率没有被用于真实权下界。 [真实比较、宽移动和局部格点上的全局障碍](Chen39NonnegativeCutoffAudit.md#2-消负需要的移动幅度与实际代价) · [非负比较的 Lean 不等式](source/Chen39NegativeTailShape.lean)

因此，在合并后的物理投影中，用 \(b_\vee\) 的正部质量扣除余下负尾，若能达到 \(2\sigma H-\eta X+o(X)\)，便得到这两条单主频项之和的下界 \(-\eta X+o(X)\)。还未得到的是在真差六权上对这一差值的有符号估计。局部可容整数上的符号证明、二次矩上筛以及两支去重都只供应相应的辅助预算。
