# 39ed 只在公共素数频率取主弧的中央带

## 真差六权下的任意分母系数

沿用共同物理窗 \(I=(L,U]\)、\(H=U-L=X/120+O(1)\)。记主弧分母上限为 \(P\asymp(\log X)^{12}\)，半宽 \(\Delta\asymp P/X\)。A、B 两支的实际真素对权分别是
\[
b_A(u)=w(5u-8)w(5u-2),\qquad b_B(u)=w(5u-2)w(5u+4),
\qquad w(n)=\mathbf1_{\mathbb P}(n)\log n.
\]
记 \(b=b_A+b_B\)，沿用已核验的联合容量 \(\sum_I b\ll X\)。这里所有估计只用于普通 \(u\) 谱为唯一主频的部分。 [真差六容量](../../../tools/Chen39PhysicalZeroAudit.md)

令 \(K_d(u)=\mu(d)c_d(u)/\varphi(d)\)。其平方自由局部因子 \(K_p\) 在 \(p\mid u\) 时取 \(-1\)，否则取 \(1/(p-1)\)。对任意实系数 \(|c_d|\le1\) 和 \(d\le P\)，写 \(K_c=\sum_{d\le P}c_d K_d\)。在右端真素对的低素数 CRT 模型中，模 \(p\) 按两式的允许类均匀，彼此独立。两支的 \(m_p=\mathbb E K_p\)、\(v_p=\mathbb E K_p^2\) 相同。对应 \(p=2,3,5\) 的三个二元组为 \((1,1),(-1/4,5/8),(0,1/4)\)。对 \(p\ge7\) 有
\[
 m_p=-\frac{2}{(p-1)(p-2)},\qquad v_p=\frac{p+1}{(p-1)^2}.
\]
写 \(v(d)=\prod_{p\mid d}v_p\) 和 \(\mathcal B(c)=\sum_{d\le P,\ d\,\mathrm{sf}} |c_d|^2v(d)\)。
对平方自由 \(d,e\)，归一化的相关矩阵为
\[
 \frac{\mathbb E K_d K_e}{\sqrt{v(d)v(e)}}=
 \prod_{p\mid d\triangle e}\frac{m_p}{\sqrt{v_p}},
\]
其中 \(d\triangle e\) 指素因子集合的对称差。取全低素数幂集补齐任一行，其绝对值行和正好是 \(\prod_{p\le P}(1+|m_p|/\sqrt{v_p})\)。好素数的非平凡项为 \(O(p^{-3/2})\)，因此行和一致有界。对称矩阵的二次型用 \(2|x_dx_e|\le |x_d|^2+|x_e|^2\)，得到 \(\mathbb E|K_c|^2\ll\mathcal B(c)\)。这一步允许任意依 \(X\) 选择的系数。通常 \(v(d)\) 不能逐点换成 \(O(1/d)\)，但 \(d v(d)=\prod_{p\mid d}(1+O(1/p))\) 的正除数展开给 \(\sum_{d\le P}v(d)\ll\log(2P)\)，而 \(v(d)\ge1/d\)。 [有限矩阵和局部实数恒等式的 Lean 源码](source/Chen39CentralBandGram.lean)

将二次型代回两段上筛。平方展开中的系数仍以 1 为上界，低位 Bonferroni 的截断和每个高筛 CRT 行的绝对误差原样适用。因此对任意实子区间 \(J\subset I\)、长度 \(Y\)，任意固定 \(N>0\)，
\[
 \sum_{u\in J} b(u)|K_c(u)|^2
 \ll_N Y\bigl(\mathcal B(c)+P^{-N}\bigr)+X^{1/6}.
\]
取 \(K_c=1\) 同步得到 \(\sum_J b\ll Y+X^{1/6}\)。Cauchy–Schwarz 给出本轮需要的带端点版本
\[
 \sum_{u\in J} b(u)|K_c(u)|
 \ll_N Y\sqrt{\mathcal B(c)+P^{-N}}+X^{7/12}.                 \tag{1}
\]
两支的区间和均由这一个联合式控制。 [完整 CRT 与筛误差](CoreMajorDenominatorBands.md#从低模型到真素对的统一二阶矩)

## 绝对可付的分母和偏移

对每个约分分母 \(d\le P\) 保留所有约分分子，令 \(E_i(c)\) 是该弧赋系数 \(c_d\)、其余两频均在小弧的零滞后积分。在整条主弧带上先积分横频，严格留下同一个 \(u\) 的 \(b_i(u)\)。记
\[
 V(\beta)=\int_L^U e(\beta x)\,dx,\qquad
 D_t(u)=\int_{-t}^{t}V(\beta)e(-\beta u)\,d\beta.
\]
于是整带的主项为 \(\sum_I b_i K_c D_\Delta\)。单轴展开用 \(\|\widehat b_i\|_\infty\le W_i\ll X\)。所有约分分母在 polylog 范围，Siegel–Walfisz 给统一 \(O_N(X/\log^N X)\) 的积累误差。 [真素对投影](OneMajorProjection.md) · [Siegel–Walfisz 的真素权范围](https://arxiv.org/pdf/2108.10878#page=3)

扩大横频后多出的交集至少有两频在旧主弧。先按完整分母三元组汇总分子，组系数 \(C(d_0,d_1,d_2)\) 满足 \(\sum |C|\sqrt{d_0}<\infty\)，其中 \(d_0\) 是 \(u\) 频率的分母。将 \(|c_{d_0}|\le\sqrt{\mathcal B(c)/v(d_0)}\le\sqrt{d_0\mathcal B(c)}\) 代入，就把交集主项也控制在 \(O(X\sqrt{\mathcal B(c)})\)。实际三谱展开误差一致于系数和下文的偏移带，因为这些限制与组内分子无关。分母平方自由支撑之外的单轴模型系数为零。由 \(\sup_{u\in I}|D_\Delta(u)|=O(1)\) 和 (1)，
\[
 |E_i(c)|\ll X\sqrt{\mathcal B(c)+P^{-N}}+X^{7/12}
                         +O_N(X/(\log X)^N).                \tag{2}
\]
特别是，任意分母族若 \(\sum_{d\in\mathcal D}v(d)=o(1)\)，可以按完整分母汇总后整体取绝对值支付 \(o(X)\)。例如 \(P^+(d)>P/M\) 的任意子族，在 \(M=\exp((\log P)^{1/3})\) 时给 \(O(X(\log P)^{-1/6})\)。这个族的对角和至多 \(C(1+\log M)^2/\log P\)，由 \(d=pm\) 及 \(\sum_{m\le M}v(m)\ll1+\log M\) 得到。 [分母组绝对尾界](MajorBoxNormalization.md#先聚合同分母分子再作绝对收敛) · [高素分母细节](CoreMajorDenominatorBands.md#高素因子分母带的绝对-ox)

另一个新量级来自保持原窗端点的 \(D_t\)。对 \(0<A\le1\)，\(|D_{A/H}(u)|\le 2A\)。对 \(1\le B\le H\Delta\)，由正弦积分尾界，
\[
 |D_\Delta(u)-D_{B/H}(u)|\ll
 \min\left(1,\frac{H}{B\,\mathrm{dist}(u,\{L,U\})}\right).
\]
端点处右侧取 1。对距任一端约 \(2^jH/B\) 的区间用 (1)，再乘 \(O(2^{-j})\)，相加得整个外带的整带主项上界
\[
 O\left(X\sqrt{\log(2P)}\,\frac{\log(2+B)}{B}+X^{7/12}\right).
\]
内带整带上界为 \(O(XA\sqrt{\log(2P)}+AX^{7/12})\)。
交集主项在 \(|\beta_0|\le A/H\) 时为 \(O(AH)\)。这来自 \(\|V\|_2^2=H\) 控制横频卷积，再用 \(|V|\le H\) 和宽度 \(2A/H\)。在 \(|\beta_0|\ge B/H\) 时为 \(O(H\log(2+B)/B)\)，来自 \(g*g(x)\ll\log(2+|x|)/(1+|x|)\) 对 \(g(x)=(1+|x|)^{-1}\) 的尾积分。以上交集对每个分母三元组用相同的相对偏移区域，分组绝对和有限。

所以原主弧内部可以用
\[
 \boxed{\quad H^{-1}(\log P)^{-1/2-\varepsilon}
       < |\beta| < H^{-1}(\log P)^{1/2+\varepsilon}\quad}
\]
作为新的未付偏移带。任何固定 \(\varepsilon>0\) 下，内外被切掉部分的真实零滞后积分均为 \(O_\varepsilon(X(\log P)^{-\varepsilon}\log\log(3P))+o(X)\)。相比旧的 \((\log X)^{\pm4}/X\) 范围，这一步依赖真差六对的短区间质量与上述二次型。 [旧薄带的范围与实尾](Chen39AP83MixedAudit.md#恰一相位在主弧上的内外薄带)

## 硬分母的可变小素数消元

记 \(\lambda=\log P\)，\(B_0=\exp(\lambda^{1/40})\)，固定足够小的 \(c_0>0\)，取
\[
 z=c_0\lambda^{1/80},\qquad M=\prod_{p\le z}p,qquad
 1\le a\le\exp(\lambda^{1/80}),\qquad Y_0=P/a .
\]
用 Chebyshev 可保证 \(\log M\le\lambda^{1/80}\)。写
\(K_T^{(M)}(u)=\sum_{d\le T,(d,M)=1} K_d(u)\) 及 \(K_P=K^{(1)}_P\)。
本轮加强为
\[
 \boxed{\displaystyle
 \sum_{u\in I}b(u)
 \left| K_P(u)-\frac M{\varphi(M)}\mathbf1_{(u,M)=1}K_{Y_0}^{(M)}(u)\right|
 \ll X\lambda^{-1/200}.}                                      \tag{3}
\]
原频率区域保持原来的硬主弧。式中 \(Y_0\) 只在投影后的分母核中出现。

先在 CRT 允许类模型中证明短分母带的估计，对所有上述 \(a,M\) 一致。设 \(D=K_P^{(M)}-K_{P/a}^{(M)}\)。按二进区间和 \(\sum_{d\le x}d v(d)\ll x\)，有 \(\mathbb E_*D^2\ll1+\log a\ll\lambda^{1/80}\)。模型中在 \(M\) 外未发现任何 \(r\le B_0\) 的素数标记（即 \(r\mid u\)）的概率为 \(O(\log(2z)/\log B_0)\)。此处模型好素数的标记概率 \(1/(p-2)\ge1/p\)，有限坏素数只给常数。Cauchy–Schwarz 支付该段 \(O(\sqrt{\log(2z)}\lambda^{-1/160})\)。

再记 \(b_0=\prod_{p\le P,(p,M)=1,p\mid u}p\)。\(b_0\) 有除数处在 \((P/B_0^3,P]\) 的事件在普通整数的均匀模型下，概率 \(\ll\lambda^{1/40-\delta_F}\)，其中 Ford 的 \(\delta_F=0.086071\ldots\)。用 \(O(\log B_0)\) 个倍长区间覆盖，将对固定 \(P\) 的周期事件看作自然密度即可调用其 \(y\le\sqrt{x}\) 的范围。相对普通整数模型，真素对 CRT 模型的标记分布有统一的 Radon–Nikodym 二次矩，因为好素数的 Bernoulli 参数从 \(1/p\) 改为 \(1/(p-2)\)，每个二次因子为 \(1+O(p^{-3})\)。有限坏素数的二次因子也有界。由两次 Cauchy–Schwarz，该事件给 \(D\) 的绝对模型均值贡献 \(O(\lambda^{1/160-(\delta_F-1/40)/4})\)，小于前一段量级。 [Ford 倍长区间定理 (1.1)](https://arxiv.org/pdf/math/0607473#page=1)

在其余点上选一个 \(r\le B_0\) 且 \(r\mid b_0\)。写
\(A_m(s)=\sum_{n\le s,(n,m)=1}\mu^2(n)/\varphi(n)\)，当 \(s<1\) 时取零。按 \(d\) 与 \(rd\) 成对，
\[
 D(u)=\sum_{d\mid b_0/r}\mu(d)\left[
 A_{Mb_0}(P/d)-A_{Mb_0}(P/(rd))
 -A_{Mb_0}(P/(ad))+A_{Mb_0}(P/(ard))\right].
\]
若 \(d>P\)，这四项都为零。否则在此事件上 \(d\le P/B_0^3\)，所以四个自变量均至少为 \(B_0\)。对 \(s\ge1\) 有
\[
 A_m(s)=\frac{\varphi(m)}m\log s+C_m+
 O\left(s^{-1/4}\prod_{p\mid m}(1+p^{-3/4})\right).
\]
可用 \(A_m\) 的系数对 \(1/n\) 作卷积得出。未限制的素数局部卷积修正仅在 \(p,p^2\) 取 \(\pm1/(p(p-1))\)，限制的素数只在 \(p\) 取 \(-1/p\)。故四项的常数和对数主项消失。令 \(F(n)=\prod_{p\mid n}(1+p^{-3/4})\)，则误差的模型期望至多
\[
 \ll (aB_0/P)^{1/4}F(M)
   \sum_{d\le P/B_0^3}d^{1/4}\mathbb E_*\bigl[F(b_0)\mathbf1_{d\mid b_0}\bigr]
 \ll B_0^{-1/4}\exp(O(z^{1/4})).
\]
最后一步用独立标记，先对 \(F(b_0)\mathbf1_{d\mid b_0}\) 取期望，再对 \(d\) 求和。逐素因子得到 \(d^{-1}\prod_{p\mid d}(1+O(p^{-3/4}))\) 的上界，其相应正除数展开在平均中有界，因此上式的 \(d\) 和为 \(O((P/B_0^3)^{1/4})\)。这一步的估计是模型均值。由三段相加，
\[
 \mathbb E_*|K_P^{(M)}-K_{P/a}^{(M)}|
    \ll \sqrt{\log(2z)}\lambda^{-1/160}.
\]

精确展开 \(K_P=\sum_{e\mid M}K_e K_{P/e}^{(M)}\)。对每个 \(e\) 在模型中把 \(P/e\) 换成 \(P/a\)，用上面的短带估计两次。\(K_e\) 与 \(K_{P/e}^{(M)}-K_{P/a}^{(M)}\) 独立，且 \(\sum_{e\mid M}\mathbb E_*|K_e|=\prod_{p\le z}(1+\mathbb E_*|K_p|)\ll(\log(2z))^2\)。好素数的 \(\mathbb E_*|K_p|=2/(p-1)\)。合并差值后的点态上界可用 \(2P\tau(M)\le P^3\)，所以对**整个绝对模式函数**只作一次真素对上筛转移。其 \(O(X^{1-10^{-6}})\) 误差一致于 \(a,M\)，而模型误差为 \(O(\lambda^{-1/160}(\log(2z))^{5/2})=O(\lambda^{-1/200})\)。最后 \(\sum_{e\mid M}K_e=(M/\varphi(M))\mathbf1_{(u,M)=1}\) 是有限 Euler 乘积，得到 (3)。 [一般模式的真素对上筛、误差与固定轮模推导](Chen39CentralNegativeTail.md)

## 准确的剩余单侧估计

由于同样的端点分层可以把 \(D_\Delta\) 换成 1，此项误差 \(O(X\sqrt{\lambda}\log P/P)+O(X^{7/12})\)。三频共同主弧和恰两频主弧的已知误差也小于 \(X\lambda^{-1/200}\)。因此每支只在 \(u\) 频率取主弧的原零滞后项为
\[
 E_i=\frac M{\varphi(M)}
   \sum_{\substack{u\in I\\(u,M)=1}} b_i(u)K_{Y_0}^{(M)}(u)
       -\sigma H+O(X\lambda^{-1/200}).                           \tag{4}
\]
对已缩窄的中央带可取 \(\varepsilon>1/200\)，将新增角宽误差也归入同一误差。\((u,M)=1\) 对充分大的尺度自动包含 \(u\equiv5\pmod6\) 和 \(5\nmid u\)，并排除所有 \(p\le z\)。

若只要求 \(E_i\ge-\eta X+o(X)\)，所需的最弱单侧估计是 (4) 的真权和下极限至少为 \(\sigma H-\eta X\) 的尺度。等价地，以 \(X\) 除后，该权和减 \(\sigma H\) 的下极限至少为 \(-\eta\)。若目标只是取得超过 \(-\sigma H\) 的固定正余量，真权和达到 \(\delta X\) 即可。用本轮二次矩反推，这已要求 \(\gg_\delta X/(\log^2 X\log P)\) 个物理真差六对。两支合计可直接用 \(b_A+b_B\)，同时扣 \(2\sigma H\)。

也可只给一个更易定位的充分条件。对 \((u,M)=1\) 的零标、一标、二标（标记 \(z<p\le Y_0\) 且 \(p\mid u\)），\((M/\varphi M)K_{Y_0}^{(M)}\) 分别有主项 \(\log Y_0\)、\((1-1/p)\log p\)、\((1-1/p)(1-1/q)(\log(pq/Y_0))_+\)，都非负。这里统一误差为 \(O((\log(2z))^3)\)。可由卷积修正的绝对和、绝对对数一阶矩及 \(\sum_{p\le z}\log(p)/p\ll\log(2z)\) 得到，在 \(s<1\) 按 \((\log s)_+=0\) 延拓。低标签各类在模型下总概率为 \(O((1+\log\lambda)^2/\lambda)\)，因此真实权下的累计替换误差为 \(o(X\lambda^{-1/200})\)。

保留这些非负主项，只扣有至少三枚标签的实际负部，即可得到 (4) 的单侧充分条件。这个负部在 CRT 模型中确实可以有单位尺度。恰有三枚标签都在 \([Y_0^{0.52},Y_0^{0.55}]\) 时，二标签乘积都超出截断，归一化核主项至多为 \(-0.35\log Y_0\) 乘 \(1+o(1)\)，模型概率为 \(\asymp1/\log Y_0\)。从只有上界的模型转移无法控制真实差六对是否集中在该负域。此步骤始终只处理 \(u\) 为唯一主频，左陈条件和其它缺失零滞后项仍对应各自的真权。
