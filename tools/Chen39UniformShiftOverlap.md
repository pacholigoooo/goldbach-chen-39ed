# 39ed 的统一四式交集界

记 \(J(Y)=1+\log(2+\log Y)\)。固定 \(\alpha>0\) 后，对所有充分大的 \(Y\) 和每个 \(0<\Delta\le 3Y\)、\(6\mid\Delta\)，同时满足
\[
b,\quad b+2,\quad b+\Delta,\quad b+\Delta+2
\]
四式均无 \(\ell\le Y^\alpha\) 的素因子且 \(Y<b\le2Y\) 的 \(b\)，至多有 \(C_\alpha YJ(Y)^2/\log^4Y\) 个。\(C_\alpha\) 和尺度门槛共用于所有这些 \(\Delta\)。

[四式 Lean 模块](Chen39UniformShiftOverlap.lean) · [原有限左样本的交集注入](../goldbach-chen-39ed/fast-sol/ChenFiniteShiftAmplification.lean#L14) · [已验 Mertens 积上界](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L32633)

### 局部因子和一致性

取 \(E=2\Delta(\Delta-2)(\Delta+2)\)，它是正整数。四个禁根为 \(0,-2,-\Delta,-(\Delta+2)\)。六个成对差值都整除 \(E\)，故 \(p\nmid E\) 时恰有四根。令 \(g_p=(1-1/p)^{-1}\)，以 \(\nu(p)\) 表示禁根个数。好素数给
\[
(1-4/p)g_p^4=1-\frac{(2p-1)^2+2p^2}{(p-1)^4}\le 1.
\]
奇坏素数至少保留 \(0,-2\) 两根，故
\[
(1-\nu(p)/p)g_p^4\le (1-2/p)g_p^4
   =g_p^2-\frac{p^2}{(p-1)^4}\le g_p^2.
\]
素数 \(2\) 只有一根，多付一个因子 \(2\)。素数 \(3\) 只有两根，因 \(6\mid\Delta\)。这也核实了区间筛所需的所有局部质量至多 \(4/5\)。

当 \(Y\ge90\) 且 \(\Delta\le3Y\)，有 \(E\le90Y^3\le Y^4\)。在 \(Z=\lceil\log Y\rceil\) 处分割坏素数。\(p\le Z\) 的积 \(\prod g_p\) 由官仓的已验 Mertens 积上界控制为 \(O(1+\log(Z+1))=O(J(Y))\)。\(p>Z\) 的每个因子至多 \(\exp(1/\log Y)\)。不同坏素数的乘积整除 \(E\)，故它们至多有 \(\log E/\log 2\) 个，大素数部分的积至多 \(\exp(4/\log 2)\)。平方并乘以 \(2\) 后，四式筛密度在截断 \(w\ge2\) 处至多为 \(C\,J(Y)^2/\log^4(w+1)\)。可取 \(w=\lfloor Y^\beta\rfloor\)，其中 \(\beta=\min\{\alpha,1/131072\}\)。原官仓区间筛的余项 \(w^{2080}\) 可吸收进 \(Y/\log^4Y\)。

### 真样本和可增长族

若 \(q<r\)，同一个真目标 \(n\) 的两枚左端为 \(b=n-r\) 和 \(a=n-q=b+(r-q)\)。两枚原本各自都来自真陈粗糙样本，所以四式均保留，包含 \(a+2=b+(r-q)+2\)。差值 \(r-q\) 是六的正倍数，因为两枚右端同余 \(5\bmod 6\)。

允许每个右端使用不同的尺度 \(Y(q)=\lfloor(2X-q)/2\rfloor\)。若 \(q,r\le X\)、\(X\ge3\)，则 \(X/3\le Y(r)\le Y(q)\le X\)，并且 \(r-q\le X\le3Y(r)\)。取 \(b\) 的块尺度 \(Y(r)\) 可使四式统一过筛。对充分大的 \(X\)，\(\log Y(r)\ge\tfrac12\log X\) 且 \(J(Y(r))\le J(X)\)，故交集的统一上界是 \(B XJ(X)^2/\log^4 X\)。

若每个右端在原窗有至少 \(aX/\log^2 X\) 个真目标，取 \(m\) 个右端时，即使按有序对重复扣交集，只要
\[
 m-1\le \frac{a}{2B}\frac{\log^2X}{J(X)^2},
\]
仍有至少 \(\frac{am}{2}X/\log^2 X\) 个不同的真目标。因此在右端供应允许时，交集估计可支撑至 \(\min\{\#\mathcal Q(X)\,X/\log^2X,\ X/J(X)^2\}\) 的量级，其中 \(\mathcal Q(X)=\{q\le X:q\equiv5\bmod6,\ \mathrm{IsChen}(q),\ \mathrm{IsChen}(q+6)\}\)。这一交集证明对 \(\#\mathcal Q(X)\) 的增长不作假设，数量结论另外使用逐行的真供给和真右端库存。
