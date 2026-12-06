# 39ed 原窗真素数 \(q\) 的三素切换扣费

令 \(w=\text{sharedCut}(K,X)\)，\(Z=\lceil X^{.091}\rceil\)。记 \(F\) 为真素母列 \(q\) 在原窗
\[
  \lfloor5X/6\rfloor<q\le\lfloor7X/8\rfloor,\qquad
  q\bmod1050=\text{rightWheel}(n)
\]
中的任意有限子集。要求 \(q\le n\)，\(q,q+2,\text{stripFive}(q+8),n-q,n-q+2\) 均通过 \(w\) 的低筛，且 \(q+6\) 无不超过 \(\lfloor X^{.091}\rfloor\) 的素因子。将同窗前向主单位记为
\[
 M = \frac{X/24}{\varphi(1050)}\,
      \text{forwardFareyModel}(n,K,w)\,\text{bandDensity}(w,Z).
\]
对固定 \(K\) 与任意 \(\varepsilon>0\)，所有充分大的整数 \(X\) 同时对任意 \(n,F\) 给出
\[
  \frac12\sum_{\substack{q\in F\\\mathtt{SwitchedTriple}(X,q+6)}}\log q
       \le .101e^\gamma M+\varepsilon\frac{X}{\log^5 X}.
 \tag{1}
\]
左侧采用已验 P₂ 点态权中的同一个三素积指示。 [归一化扣费](Chen39PrimeQReverseNormalize.lean)

## 换边与约化类

取 \(t=q+6\)。右素数的高门在 \(t\) 坐标为 \(t\not\equiv6\pmod\ell\)。轮类是 \((\text{rightWheel}(n)+6)\bmod1050\)，是约化类。低门使用
\[
  \{0,-2,4,6,n+6,n+8\}\setminus\{0\}.
\]
去掉 0 的反母列已经在约化类中计数。其余低根分别检测 \(q+8,q+2,q,n-q,n-q+2\)。对 \(\ell>7\)，剥掉 5 后的 \(q+8\) 和原式在 \(\ell\) 上有相同的整除关系。高门取 \(S=\lfloor X^{.249}\rfloor\)，真实母列上的素数 \(q>S\) 自动通过高门。

对逐行固定的低、高平方自由模，普通组的逆向余项只依赖约化类的边界与个数。低根不动，任意约化轮类和任意非零单高根仍有同一个 CRT 类数，且类数至多 \(5^{\omega_{\rm low}}\)。带符号余项由 log 幂节省的 conductor 绝对包络、乘积库存的点上界、真实二阶密度矩和全库存中心修正共同支付。这里对 \(t\) 使用原来的三素积序列，直接保留 \(t=q+6\) 的数值。 [逐行 CRT](Chen39PrimeQReverseRows.lean) · [实际余项](Chen39PrimeQReverseBudget.lean)

若 \(\mathtt{SwitchedTriple}(X,t)\) 成立，其低素因子 \(r\) 满足 \(r^3<X\)。等号会使另两个高因子令整体积大于 \(X\)。因此 \(r<\lceil X^{1/3}\rceil\)。由真 \(q\) 侧的高筛，\(r\ge\lceil X^{1/11}\rceil\)。两个高素因子均大于立方根且不相等，两个顺序在库存里合计恰为 1。真实 \(q+6\) 窗超过逆向库存上端的部分至多有 12 个整数，库存每个整数权至多 1。最后乘原 Chen 权中的 \(1/2\)。 [实际原窗与点态桥](Chen39PrimeQReversePointwise.lean)

## 主项系数

\[
  \text{bandDensity}(w,S)
   \le \left(\frac{.091}{.249}+.0001\right)\text{bandDensity}(w,Z).
\]
于是反向半权的系数可用严格有理比较
\[
 \frac{.548263}{2}(1.001)
    \left(\frac{.091}{.249}+.0001\right)<.101.
\]
原窗尾的 \(6\log X\) 由 \(\varepsilon X/\log^5X\) 吸收。所有参数在不少于某个固定整数 \(X_0(K,\varepsilon)\) 后统一成立。

最优 Selberg 平方权也可用于该实际逆向余项。固定 \(w=\lfloor X^\kappa\rfloor\) 后，每个高模 \(d\le X^{.498}\) 的高素数个数不超过 \(\lceil1/\kappa\rceil\)。因此平方权系数的 \(3^{\omega(d)}\) 可用固定常数控制。把带权余项的容差缩小这个固定倍数即可。对高根 \(t=6\)、任意约化轮类、满足级别的低门上权 \(A\) 和 Selberg 半径 \(R\)，实际库存上界的主项由官方最优权精确给为
\[
  \frac{\text{fullStock}}{\varphi(1050)}
     \frac{\text{smallModel}(n,A)}{G(R)} ,
\]
余项为 \(\varepsilon X/\log^6X\)。这个单高根接口没有放开原低门，也没有改变 \(q+6\) 数值。 [真实 Selberg 余项](Chen39PrimeQReverseSelberg.lean) · [实际 Selberg 上筛](Chen39PrimeQReverseSelbergApplication.lean)

## 同窗双素库存和剩余前向项

排序双素库存映射为 \(q=rs-6\)，由素因子分解的唯一性保持基数，并精确落在真 \(q\) 的原窗。其物理计数在 \(0<a<b\le1/2\) 的小因子幂带里保留极限
\[
 \frac1{24}\left(\log\frac ba+\log\frac{1-a}{1-b}\right)
\]
作为以 \(X/\log X\) 归一的总质量。再加 \(q\) 真素、模 1050 和左门约束是此投影库存的子集操作。该总质量极限本身未给这些条件下的双素分布。 [双素投影](Chen39PrimeQReverseBand.lean)

同一平方自由子族 \(F\) 的前向净权若能在真素母列上达到 \( .106 e^\gamma M-\varepsilon X/\log^5 X\)，则 (1) 和原 P₂ 点态权已经推出实际 P₂ 子族对数质量至少 \( .005 e^\gamma M-2\varepsilon X/\log^5 X\)。主要待付项是将真实前向基本下筛、低筛间隙和逐枚标记的加权 AP 余项接到真 \(q\) 的约化类，保持同一个 \(F\) 和 \(M\)。 [P₂ 合并接口](Chen39PrimeQReverseNormalize.lean)
