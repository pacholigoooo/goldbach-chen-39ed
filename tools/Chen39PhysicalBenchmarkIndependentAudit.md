# 39ed 物理符号校准的独立复核

## 窗口、轮模和局部符号

右端窗口为 \(J_X=(\lfloor5X/6\rfloor,\lfloor7X/8\rfloor]\)。基准的整数坐标是 \(t=q+6\)，其定义已将两个端点都平移 \(+6\)。原 \(q\bmod1050\) 四轮 \(11,311,347,647\) 分别对应 \(t\bmod1050\) 的 \(17,317,353,653\)，皆为约化类。若以 \(t\) 的基准表述计算，就须使用平移后的类。[物理端点和模类计数](../goldbach-chen-39ed/Chen39PhysicalPrimeAP.lean#L10) · [原四轮](../goldbach-chen-39ed/fast-sol/Chen39GapSixCorrelationAudit.lean#L139)

三个短素因子指数区间长度共 \(379/1000\)。在每区间，\(r\le X^{.491}\) 与 \(t\asymp X\) 保证 \(r<s\) 充分大时成立，平方自由 \(t=rs\) 只计一次，\(\Omega(t)=2\)。其基准权为 \(J_2(t)=2\log r\log s/\log^2t\)，符号 \(\mu(t)=+1\)。素数权为 \(1\)，\(\Omega(t)=1,\ \mu(t)=-1\)。令 \(C=(24\varphi(W))^{-1}>0\)，素与半素权分别是 \((1+o(1))CX/\log X\) 和 \((379/500+o(1))CX/\log X\)，故符号比是 \(-121/879\)。源码的边界引理排除了实际素数恰落在六个有理幂端点，且文档已说明该基准只施加模类。[物理排序与权](../goldbach-chen-39ed/Chen39ActualSecondMoment.lean#L40) · [固定约化轮的符号基准](../goldbach-chen-39ed/Chen39PhysicalSignedBenchmark.lean#L75)

## 真实掩码已改变基准绝对质量的对数阶

在原窗口固定任一轮，给裸基准额外要求同一 \(q=t-6\) 真素。素项和三个半素项的**各自总权**均为 \(O(X/\log^2 X)\)。这个估计也允许乘任意取值于 \([0,1]\) 的掩码，包括 \(q+2,\operatorname{stripFive}(q+8)\) 和真左陈。所有常数对逐目标 \(n\) 一致。

证明取 \(z=\lfloor X^{1/10000}\rfloor\)。素项以 \(s=t\) 为变量，筛 \(s\) 与 \(s-6\)。半素项固定真正较小的素因子 \(r\in[X^{.105},X^{.491}]\)，在
\[
 \bigl(\lfloor(\lfloor5X/6\rfloor+6)/r\rfloor,\ 
        \lfloor(\lfloor7X/8\rfloor+6)/r\rfloor\bigr]
\]
上以 \(s\) 为变量筛 \(s\) 与 \(rs-6\)。为了上界可放掉轮模。每行的两个真实素数都大于 \(z\)，且半素行有 \(r>z\)。在每个 \(\ell\le z\) 上禁根为 \(0,6r^{-1}\)，素项取 \(r=1\)。两根只在 \(2,3\) 重合，每个局部密度都至多 \(1/2\)。剩余 Euler 积至多
\[
 3\prod_{\ell\le z}(1-1/\ell)^2\le 3/(\log(z+1))^2 .
\]
最后一步使用官仓的素倒数乘积下界。官仓四根区间上筛的误差 \(z^{2080}\) 对这组二根适用。每行长度为 \(O(X/r+1)\)，因而素项直接为 \(O(X/\log^2 X)\)。半素项以真实 \(r\) 求和，Mertens 给固定幂带 \(\sum 1/r=O(1)\)，所有误差合计 \(O(X^{.491+.208})\)。\(J_2(rs)\le1/2\) 将此计数上界传给权。上述量级与裸 \(X/\log X\) 主项配合，量化了加掩码这步所需的重新归一。它不给出重归一后的两个符号的相对大小。[区间上筛与余项](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L32403) · [素数 Euler 乘积下界](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L32608) · [Mertens 素倒数估计](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/RoughFifthMass.lean#L44224)

## 行稳定性究竟比较哪个量

实际行 \(A_h\) 数同一个真实右支持中的 \(q\) 且 \(h\mid(n-q)(n-q+2)\)。特别地 \(A_1\) 是真正右支持的大小。该支持要求 \(q,q+6\) 为陈素数，故二者均真素。上一节的素项上筛直接给 \(A_1=O(X/\log^2X)\)，任何进一步的左条件或右条件只会缩小集合。[逐 \(n,h\) 的反射行](../goldbach-chen-39ed/Chen39FareyPhysicalRows.lean#L14) · [右支持定义](../goldbach-chen-39ed/Chen39FareyPhysical.lean#L12) · [同一个 \(q\) 上的真右条件](../goldbach-chen-39ed/Chen39OneDimensionalTransfer.lean#L61)

稳定性给 \(|\mathrm{mix}(w,A)-\mathrm{mix}(w,B)|\le H_D^4\sum_{h\le Y}|A_h-B_h|\)。这里 \(d\) 的平方自由是筛权支撑条件，\(h\mid d\) 时令 \(m=d/h\) 约去 \(h\)，根数和内部标签数各至多 \(\tau(m)\)。它与实际 \(t\) 的 \(\Omega\) 层无关。比较定理另要求真实的总行误差预算。以未重归一的裸 \(X/\log X\) 主项赋给 \(B_1\) 时，仅 \(h=1\) 就相差 \(\gg X/\log X\)，且 \(D\ge1\) 保证 \(H_D^4\ge1\)。当 \(Z=\lfloor X^\kappa\rfloor\)，固定 \(\kappa>0\)，六根 Euler 积统一 \(O_\kappa(1/\log^2X)\)，因为 \(\ell>7\) 始终至少含 \(0,-2\) 两个不同禁根。故该裸赋值无法达到比较定理的 \(aXV(n,Z)\) 预算。行稳定性定理本身不需要这项未证的算术替换。[实核的稳定性界](../goldbach-chen-39ed/Chen39PhysicalRowStability.lean#L38) · [模型主项与真实行误差前提](../goldbach-chen-39ed/Chen39APComparison.lean#L14)

## 原中心库存的短对数正分量

对平方自由 \(t\)，定义
\[
 F(t)=\sum_{\substack{d\mid t\\d\le t^{.492}}}
     \mu(d)\left(1-\frac{2\log d}{\log t}\right).
\]
取已证原窗真陈左端与真素 \(q\) 的中心 \(P_2\) 库存，保留同一个 \(t=q+6\) 的形状和所有伴随条件。对充分大 \(X\)，有 \(X/2\le t\le X\) 及 \(\log X\ge500\log2\)，于是 \(X^{.105}\le r\le X^{.491}\) 保证 \(t^{.105}\le r\le t^{.492}\)。若 \(t\) 真素，\(F(t)=1\)。若 \(t=rs,\ r<s\) 是该库存中的半素，则恰有 \(1,r\) 两个短除数且 \(F(t)=2\log r/\log t\ge.21\)。原中心库存给出同点的纸面正供给，已含真左陈 \(p=n-q\)、真素 \(q\) 及两个伴随的所列 \(P_K\) 上限。以下可直接乘同一非负真掩码 \(W_t\)。若再把两个伴随都收紧为原题的 \(P_2\)，该进一步掩码的总质量也须估计。
\[
 \sum_{t\in A}W_tF(t)\ge .21\sum_{t\in A} W_t,\qquad
 \sum_{t\in A}W_tF(t)-\sum_{t\in A}W_t\mu(t)F(t)
    =2\sum_{\substack{t\in A\\t\ {\rm prime}}}W_t .
\]
这给出了真实中心库存上无条件有量级的正第一项，并在 \(P_2\) 层避免一般 \(P_{11}\) 判据的截断误差。要从该式推出原窗同点素 \(t\)，仍须控制实际有符号第二项。即使只要求在无界尺度上该式右侧为正，也会给原轮上无穷多个真正固定间距六素对 \(q,q+6\)。[中心库存的实际条件与量词](../goldbach-chen-39ed/astra-central/Chen39CentralResult.md#L1) · [点态与带掩码有限和](Chen39FiveDilatedPrimePositive.lean)

## 换用短对数权时，裸校准的符号也翻转

在完全相同的约化类与三个原指数区间，只把半素的 \(J_2\) 换成 \(F\)，素项仍取 \(1\)。写 \(x=\log r/\log t\)。逐点 \(F(t)=J_2(t)/(1-x)\)。在一个带 \((a,b]\) 上，\(x\ge a\)，故新半素权至少是原权除以 \(1-a\)。三个带的归一化合计下极限至少为
\[
 C\left(\frac{2(.290-.105)}{1-.105}+
         \frac{2(.400-.296)}{1-.296}+
         \frac{2(.491-.401)}{1-.401}\right)
 = (1.0093632014\ldots)C,\qquad C=(24\varphi(W))^{-1}.
\]
于是对于充分大 \(X\)，短分数的裸有符号分子至少为 \((C/200)X/\log X\)。这个符号和 \(J_2\) 基准相反。

进一步细分原确定区间也给纸面精确极限。按 \(\log_X r\) 等分为有限小带，在每带用 \(F/J_2=1/(1-x)\) 的上下包络，先令 \(X\to\infty\) 后令网格趋细。因为 \(\log t=\log X+O(1)\) 一致成立，极限因子为
\[
 K=2\log\frac{1-.105}{1-.290}
  +2\log\frac{1-.296}{1-.400}
  +2\log\frac{1-.401}{1-.491}
   =1.10844206149\ldots .
\]
短权的裸符号比因此趋于 \((K-1)/(K+1)>0\)。上述比较均在真实 \(t\) 的物理窗内。掩码仍需另证。[短权裸三段的 Lean 比较](Chen39ShortScoreBenchmark.lean)
