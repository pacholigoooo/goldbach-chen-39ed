# 39ed 逆向三素积 BV 的 Lean 接口

**reverse_sieve_remainder_log_saving** 已证明实际逆筛的互素中心余项对任意固定 \(A>0\) 为 \(O_A(X/\log^A X)\)。**actual_reverse_sieve_remainder_small** 在下文的整数阈值和级别给出 \(o(X/\log^6 X)\)。起点对目标 \(n\)、筛行和绝对值不超过 1 的带符号系数一致。[实际逆筛余项](Chen39TripleBVClosed.lean)

**actual_reverse_sieve_full_remainder_small** 将两个误差合成，把中心改为完整的 \(C(J)\)。**actual_reverse_stock_upper** 接受逐点上筛权，直接给逆向扣项的上界
\[
 \sum_{t\in J,\ \mathrm{keep}(t)} B_J(t)
 \ \le\ C(J)\sum_R \lambda_R
       \frac{|\mathcal R_n(R)|}{\varphi(1050d_A d_T)}
       +\varepsilon\frac{X}{\log^6 X}.
\]
其中大块素数止于 \(S=\lceil X^{1/6}\rceil\)，\(D_A\le X^{1/1000},D_T\le X^{249/500}\)。\(\lambda_R\) 允许有正有负，\(|\lambda_R|\le1\)，其行和须逐点支配 \(\mathbf1_{\mathrm{keep}}\)。行条件仍使用 \(n\) 的实际模 \(1050\) 余类及两块局部根。**distinct_reverse_debit_le_stock** 给平方自由的一低两高扣项逐点恢复重数 1。先用此式将该扣项送入同一乘积窗的 \(\mathrm{keep}\) 库存，再取上述上界。三个定理都已用 Lean 4.36.0 在关闭 autoImplicit、将警告作为错误的设置下编译，公理检查仅见 propext、Classical.choice、Quot.sound。[全库存上筛入口](Chen39TripleBVReverseSieve.lean#L73) [平方自由扣项](Chen39TripleBVReverseSieve.lean#L131) 编译日志

## 固定轮与两个积端点

设 \(A=\lfloor X/6\rfloor,\ B=\lfloor7X/40\rfloor\)，\(L=5A-2,\ U=5B-2\)。取 \(Z=\lceil X^{1/11}\rceil\)、\(Y=\lceil X^{1/3}\rceil\)。库存权为
\[
 B_J(t)=\tfrac12\,\mathbf 1_{\{L<t\le U\}}
     \#\{(r,s,v):rsv=t,\ r\in[Z,Y),\ s,v\in[Y,X],\ r,s,v\text{ 真素}\}.
\]
三个因子区间分别截断。\(U\le X\) 且所有因子为正，所以两枚高素的上端 \(X\) 等价于开放上端。若 \(Y\) 恰为素数，等号属于高素一侧。

**switchError** 是该约化类的库存减去同一合成模数的互素库存除以 \(\varphi(h)\)。**centeredError_eq_prefix_sub** 对 AP 项和互素中心同时取两端点差。**switch_cutoff_eventually** 证明 \(h\le1050X^{499/1000}\) 在两个积端点都落入平方根除任意固定对数幂的范围。较早的接口 **switch_actual_bv_at_sieve_levels** 将 Heath-Brown–Li 所提供的 **OrderedPrimeProductBV 3** 写成显式前提。实际筛用的无条件版本直接取 \(D_A\le X^{1/1000}\)、\(D_T\le X^{249/500}\)，并保留物理轮 \(1050\)。[两个端点的通用接口](Chen39TripleSwitchBV.lean) [实际筛闭合](Chen39TripleBVClosed.lean) [Heath-Brown–Li §3.5 引理 2](https://arxiv.org/pdf/1504.00533#page=10)

## 实际所需的余量

对筛行 \(R=(d_A,d_T)\) 设 \(h_R=1050d_A d_T\)、\(\mathcal R_n(R)\) 为该行实际使用的约化 CRT 类，写 \(\Delta(h,a)\) 为上述中心化误差。保留原窗和目标时，足够的估计是
\[
 \sum_R |\lambda_R|\left|\sum_{a\in\mathcal R_n(R)}\Delta(h_R,a)\right|
   =o(X/\log^6 X).
\]
每个 \(h_R\) 唯一确定两筛块，实际类数恰为 \(\prod_{\ell\mid d_A}(\nu_\ell(n)-1)\)，并有 \(5^{\omega(d_A)}\le\tau(h_R)^3\)。对实际类的包络 \(E(h)\ge\max_{a\in\mathcal R_n(R)}|\Delta(h,a)|\)，有限 Cauchy 给
\[
 |\textstyle\sum_R\lambda_R\sum_a\Delta(h_R,a)|
 \le\Big(\sum_h E(h)\Big)^{1/2}
 \Big(\sum_R25^{\omega(d_A)}E(h_R)\Big)^{1/2}.
\]
可将字符包络和点态 \(O(X/\varphi(h))\) 取较小值。点态界来自每个积的有序重数有界、\(h=o(X)\) 及每类最多 \(X/h+1\) 个整数。按平方自由的 \(d_A,d_T\) 放开实际行，纸面得到
\[
 \sum_R\frac{25^{\omega(d_A)}}{\varphi(h_R)}
 \le\frac1{\varphi(1050)}
 \prod_{7<\ell\le w}\Big(1+\frac{25}{\ell-1}\Big)
 \prod_{w<\ell<z_s}\Big(1+\frac1{\ell-1}\Big)
 \ll(\log X)^{25}.
\]
**actual_secondMoment_eventually** 已证明这个二次矩界，**abs_switchError_le_two_div_totient** 给出点态常数 \(2\)。将导子包络和点态包络取最小后，无权对数指数 \(2A+25\) 经 Cauchy 得到带符号余项的指数 \(A\)。[CRT 余数类与两块重数](Chen39TripleBVCompression.lean) [真实模数的二次矩](Chen39TripleBVSecondMoment.lean) [带符号装配](Chen39TripleBVAssembly.lean)

两枚高素均与轮模及两筛块的素因子互素，唯一可能同模数不互素的是 \(r\)。当 \(w<Z\) 时，\((rsv,h_R)=1\iff r\nmid d_T\)。**stockDefect_le_cutoff** 直接给逐模 \(0\le C(J)-C_h(J)\le X/(\gamma Z)\)，其中 \(h\le X\)，\(Z\ge X^\gamma\)。**signed_full_center_change_small** 对绝对值至多 1 的系数求和，给出 \(o(X/\log^6 X)\)。这一步使用同一个有限库存，包括两枚高素相等时的半重数。[互素库存的有限恒等式](Chen39TripleBVCompression.lean) [替换为全库存的误差](Chen39TripleBVStockChange.lean)

## 官仓高导子与低导子可复用部分

官仓 **RoughFifthMass** 的 **triangular_primitive_mean_le** 支持任意有限复系数和逐行截断。**hyperbolaBlock_primitive_mean** 与 **convolution_primitive_mean** 将其用于一般有界双曲线卷积，**high_conductor_strip** 按原始导子 \(d\) 与商 \(q/d\) 拆诱导字符，两个系数分别乘自身互素掩码。**high_conductor_dyadic_bound** 后续按导子区间求和，覆盖**全部** \(d>P\)。除有限对数因子外得到
\[
 \frac{U}{P}+\frac{U}{\sqrt{T+1}}+Q\sqrt U ,
\]
其中两个系数在 \(T\) 以下为零。对实际低素乘一枚高素的系数，逐值至多 1，第二枚高素也用真素指标。取 \(T=Y-1\)、\(Q\asymp X^{0.499}\) 时，后两项分别为 \(X^{5/6}\)、\(X^{0.999}\) 的尺度。取 \(P\) 为量级 \((\log X)^B\) 的二次幂，第一项给所需的对数节省。[官仓原始字符三角形大筛](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01bfbd42f7b68b42a969c7418fbecd3adcf72391/lean/Conjectures/Goldbach/RoughFifthMass.lean#L41744) [高导子 Lean 证明](Chen39TripleBVPrimitive.lean) [实际库存应用](Chen39TripleBVApplication.lean)

低导子 **prime_window_siegelWalfisz** 从官仓已证 \(\Lambda\chi\) 通过离散 Abel 及素数幂误差推出无权真素窗。对 \(m=rs\) 的精确窗口是
\[
 a_m=\max(Y-1,\lfloor L/m\rfloor),\quad b_m=\lfloor U/m\rfloor,\qquad (a_m,b_m].
\]
只有 \(a_m<b_m\) 的行有质量。这些行有 \(a_m\ge Y-1,\ m\le U/Y\)。对当前模数，高素自动与轮及两筛块互素，抬升字符的互素掩码只留在 \(rs\) 系数。**switch_error_le_conductor_bands** 用确切的互素库存作为主字符项，将每个实际 CRT 类的绝对误差接到两个积端点的高导子和及整窗的低导子和。**low_window_all_moduli_le** 证明若每个低导子字符的误差至多 \(M\)，则全部实际模数的低导子和至多 \(MP(\sum_{j\le Q}1/j)^2\)。因为
\[
 \sum_{1<d\le P}\varphi(d)\sum_{j\le Q/d}\frac1{\varphi(jd)}
 \le P\sum_{j\le Q}\frac1{\varphi(j)}
 \ll P(\log X)^2 .
\]
**low_window_bv_eventually** 对有质量的行统一用 \(b_m\ge X^\eta\)，以 \(\sqrt{b_m}\le X^{-\eta/2}b_m\) 将 SW 的幂次余项和对数余项都化为一个调和求和。**high_stock_budget_eventually** 取同一个二次幂 \(P\asymp(\log X)^{A+6}\)，同时控制原窗两个积端点，并将 \(Q\sqrt U\) 的上界吸收到所需的对数余量。二者和模数二次矩合成上述无条件结果。[无权 SW 桥](Chen39PrimeProductBVLibrary.lean#L142) [高低导子分解](Chen39TripleBVApplication.lean) [低导子总量](Chen39TripleBVLowBudget.lean) [高导子总量](Chen39TripleBVHighBudget.lean)

## 全库存主量

记 \(C(J)=\sum_{t\in J}B_J(t)\)。Lean 已证明按 \(r,s\) 相加的精确内层计数
\[
 \pi\!\left(\left\lfloor\frac{U}{rs}\right\rfloor\right)
 -\pi\!\left(\max\left(Y-1,\left\lfloor\frac{L}{rs}\right\rfloor\right)\right),
\]
其中差在 \(\mathbb N\) 内截为零。Lean 同时给出所有端点 \(v\ge X^\eta\) 的统一 PNT 相对误差，以及 \(s=v\) 的有序库存上界 \(U/(Y-1)\)。[库存的精确展开和 PNT 接口](Chen39TripleBVStockAudit.lean)

纸面上，在 \(rs\le L/Y\) 的区域对两端用统一 PNT。两个端点均为 \(X/(rs)\) 的常数倍，因此内层差等于 \((U-L)/(rs\log(X/(rs)))+o(X/(rs\log X))\)，对 \(r,s\) 一致。其余有质量的行必有 \(L/Y<rs\le U/Y\)。在这一区域，以及将 \(rs\) 截断改成 \(rs\le X^{2/3}\) 时的差集中，\(rs\) 均处于常数比例的 \(X^{2/3}\) 区间。固定 \(r\) 后，素数 \(s\) 位于一个常数比例区间且 \(s\gg X^{1/3}\)。从 PNT 上界得其倒数和为 \(O(1/\log X)\)，再对 \(r\) 用固定指数带的 Mertens 倒数和 \(O(1)\)，故相应的库存代价为 \(O(X/\log^2 X)\)。

令 \(h=\log r/\log X,\ k=\log s/\log X\)。固定矩形上的两重素数倒数和由 Mertens 收敛到 \(dh\,dk/(hk)\)。用有限矩形网格逼近 \(h+k\le2/3\)，横穿斜边的网格面积趋零，且 \(1/(1-h-k)\) 有界。于是在纸面得到
\[
 C(J)=\frac{U-L}{\log X}(I+o(1)),\qquad
 I=\frac12\int_{1/11}^{1/3}\int_{1/3}^{2/3-h}
     \frac{dk\,dh}{hk(1-h-k)}
   =\int_{1/11}^{1/3}\frac{\log(2-3h)}{h(1-h)}\,dh .
\]
第二个等号使用两枚高素指数的对称性。\(U-L=5(B-A)\) 与 \(\varphi(1050)=5\varphi(210)\) 给出相对于正向库存的比率 \(I+o(1)\)。薄带求和与二维带权网格极限尚未在 Lean 合成。用于逆向扣项只需这个库存渐近的上界。[库存积分与有理数上界](39ed-Heath-Brown-Li-P2交叉核验.md)

## 排除的官仓近邻

官仓审计点为 01bfbd42f7b68b42a969c7418fbecd3adcf72391。迁移源码的 **convolution_bombieri_vinogradov** 在其误差中只对单素数计 AP，素积用作模数及其权重。迁移源码的 **balanced_common_profile_primeCentered_natural** 有合适的因子端点，但模数权为 \(\mu(h)^2 3^{\omega(h)}\)，所以 \(25\mid1050\mid h\) 时整个权为零。官仓 **ChenOppositeShifts.typeII_all_moduli** 的高导子定义要求导子有一枚大于 \(P\) 的素因子。直接配合 \(d\le P\) 的 SW 会漏掉 \(d>P\) 的 \(P\)-光滑导子。其社区导入闭包含自身为 17 个，本地隔离编译还遇到一个依赖的 Mathlib 私有 olean 读取失败。本次实际高导子证明使用已缓存的 **RoughFifthMass**。[官仓提交](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/01bfbd42f7b68b42a969c7418fbecd3adcf72391) [原高导子定义](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/01bfbd42f7b68b42a969c7418fbecd3adcf72391/lean/Conjectures/Goldbach/ChenOppositeShifts.lean#L2537)
