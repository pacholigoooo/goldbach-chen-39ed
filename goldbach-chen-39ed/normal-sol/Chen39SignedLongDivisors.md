# 固定间隔 6 的带符号长除数核验

以下官仓引用锁定在 `d32e2e18154abcd2ae2fa69e52d9fcfd05cf2fd6`。令 $c(d)=-\mu(d)\log d$，$S_D(r)=\sum_{d\mid r,\ d\le D}c(d)$，$L_D(r)=\sum_{d\mid r,\ d>D}c(d)$。分析对象是固定 $q+6$，并保留随目标 $n$ 变化的共同加数和陈条件。[官仓快照](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/d32e2e18154abcd2ae2fa69e52d9fcfd05cf2fd6)

## 已入库接口的量词与截断

| 接口 | 实际结论及对 39ed 的用途 |
|---|---|
| [DivisorNearSquareRootStrip](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d32e2e18154abcd2ae2fa69e52d9fcfd05cf2fd6/lean/Conjectures/TwinPrimes/DivisorNearSquareRootStrip.lean#L12375) | 假设 RH 和 Dirichlet-GRH。仍对同一窄窗和 $p+2$，只证明 $X^{1/3}<d\le\sqrt X/\log^5(2+X)$ 的带符号除数和归一化后趋于零。平方根以上以及这一截断至开根之间的长项仍需控制。 |
| [DivisorApErrorToSquareRoot](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d32e2e18154abcd2ae2fa69e52d9fcfd05cf2fd6/lean/Conjectures/TwinPrimes/DivisorApErrorToSquareRoot.lean#L4324) | 假设 Dirichlet-GRH，经普通素数对 $d\mid p+2$ 的级数误差求绝对值，对奇 $d\le\sqrt X/\log^5(2+X)$ 加 $\log d$ 权。内部引理改用互素的 $-6$ 余类有依据。逐目标的陈权仍需独立估计。 |
| [LongDivisorLargeBasePowerTail](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d32e2e18154abcd2ae2fa69e52d9fcfd05cf2fd6/lean/Conjectures/TwinPrimes/LongDivisorLargeBasePowerTail.lean#L100) | 对 $Y\ge2$、底数 $p>\lfloor Y^{1/10}\rfloor$ 和幂次 $a\ge2$ 的非负 $\tau$ 尾，给常数 216 的 $O(\log^3(2+Y)/Y^{1/10})$ 界。一次素数和含多个不同素因子的平方自由数超出这项尾估计。 |
| [ReflectedDivisorExactSplit](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d32e2e18154abcd2ae2fa69e52d9fcfd05cf2fd6/lean/Conjectures/Goldbach/ReflectedDivisorExactSplit.lean#L49) · [ReflectedLongComplementWindow](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d32e2e18154abcd2ae2fa69e52d9fcfd05cf2fd6/lean/Conjectures/Goldbach/ReflectedLongComplementWindow.lean#L3) | 前者允许任意实权 $\eta(p)$，但在 $p<N$、$p$ 素、$(p,N)=1$ 的集合上把 $\eta(p)\Lambda(N-p)$ 精确拆成短级数和完整带符号长项。后者对 $N/3\le p\le2N/3$ 和 $N-p=dm$、$d>D$ 只给 $Dm<N$ 与乘积窗，供互补除数重排。两条结论保留长项，尚需额外估计。 |
| [MobiusComplementaryCutoffs](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d32e2e18154abcd2ae2fa69e52d9fcfd05cf2fd6/lean/Conjectures/Goldbach/MobiusComplementaryCutoffs.lean#L80) · [FiniteMajorSignedErrorDivisorFold](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d32e2e18154abcd2ae2fa69e52d9fcfd05cf2fd6/lean/Conjectures/Goldbach/FiniteMajorSignedErrorDivisorFold.lean#L482) | 前者对平方自由 $r>1$ 和实截断 $t$ 给 $\Lambda(r)=T_r(t)-\mu(r)T_r(\log r-t)$，其中 $T_r(t)=\sum\mu(d)(t-\log d)_+$。换成长短互补仍保留 $\mu(r)$ 的符号。后者对任意有限单位剩余类权 $F$ 做精确 Ramanujan 折叠，和中的符号为 $\mu(q/d)$，还需分析这些同余纤维和的大小与符号。 |

较新的 `ChenForcedThree` 已给单个偶目标的二元表示幂次例外界，端点要求 $p>3$ 为素数、$9\nmid p+2$，并在 $3\mid p+2$ 时先除一个 3，再要求至多两个素因子。对 $n\equiv4\pmod6$，两枚端点都只能模 6 余 5，因此恢复普通陈端点，例外指数为 $1/10000$。该结论仅对 $p+q=n$ 要求两个端点，仍需共同 $q$ 的 $q+6$ 条件。[ChenForcedThree](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d32e2e18154abcd2ae2fa69e52d9fcfd05cf2fd6/lean/Conjectures/Goldbach/ChenForcedThree.lean#L43736)

反射拆分可以直接取 $N=n+6$、$p=n-q$，此时 $N-p=q+6$。把陈条件写入 $\eta(p)$ 就得到同一 $q$ 的精确恒等式。若 $p,q+6$ 均为真素数，$(p,N)=1$ 的唯一例外是 $p=q+6$，因为 $p\mid N$ 会推出 $p\mid q+6$，这对应每个目标至多一个 $q$。在这个接口上仍缺带 $\eta$ 的级数主项和完整带符号长项的逐目标估计。[反射分割原式](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d32e2e18154abcd2ae2fa69e52d9fcfd05cf2fd6/lean/Conjectures/Goldbach/ReflectedDivisorExactSplit.lean#L49)

## 能迁移至固定 6 的短基线和中段

这是从已入库引理得到的纸面推导，假设仍为 RH 和 Dirichlet-GRH。`TwinAPShortGRH.grh_progression_error` 对任意模 $d>0$、任意互素剩余类 $a$ 及端点 $X\ge2$ 给 Λ 的前缀误差 $O(\sqrt X\log^2(2dX))$。在同一窄窗取两个前缀之差，再把 Λ 换成普通素数的 $\log p$，素数幂的损失为 $O(\sqrt X\log^2 X)$。因此对 $(d,6)=1$ 可以取 $a\equiv-6\pmod d$。对 $d$ 被 2 或 3 整除的项，窗内 $p>3$ 为素数，$d\mid p+6$ 无解。在 $D\le\sqrt X/\log^5(2+X)$ 求和，归一化的误差至多 $O(D\log^3 X/\sqrt X)=O(\log^{-2} X)$。[通用剩余类引理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d32e2e18154abcd2ae2fa69e52d9fcfd05cf2fd6/lean/Conjectures/TwinPrimes/DivisorApErrorToSquareRoot.lean#L3865)

记 $A_o(Y)=\sum_{d\le Y,\ 2\nmid d}-\mu(d)\log d/\varphi(d)$，$U_o(Y)=\sum_{d\le Y,\ 2\nmid d}\mu(d)/\varphi(d)$。相应地以 $(d,6)=1$ 替换奇数限制，得 $A_6,U_6$。`HardCutoff` 给 $A_o\to2C_2$。同一来源的 `hc_factor` 把 $U_o(Y)$ 写为 $\sum_{d\le Y}g(d)M_o(\lfloor Y/d\rfloor)$，其中 $M_o(x)=\sum_{n\le x,\ 2\nmid n}\mu(n)/n\to0$ 且 $\sum|g(d)|<\infty$，从有界性和可和性得 $U_o\to0$。[奇数 Möbius 矩](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d32e2e18154abcd2ae2fa69e52d9fcfd05cf2fd6/lean/Conjectures/TwinPrimes/HardCutoff.lean#L6180) · [卷积因子分解](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d32e2e18154abcd2ae2fa69e52d9fcfd05cf2fd6/lean/Conjectures/TwinPrimes/HardCutoff.lean#L6314) · [可和性](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d32e2e18154abcd2ae2fa69e52d9fcfd05cf2fd6/lean/Conjectures/TwinPrimes/HardCutoff.lean#L6915) · [奇数硬截断极限](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d32e2e18154abcd2ae2fa69e52d9fcfd05cf2fd6/lean/Conjectures/TwinPrimes/HardCutoff.lean#L7339)

按 $d=3e$ 分解，$3^2\mid d$ 时 $\mu(d)=0$，余下得到

\[
 U_o(Y)=U_6(Y)-\tfrac12U_6(Y/3),\qquad
 A_o(Y)=A_6(Y)-\tfrac12A_6(Y/3)+\tfrac{\log3}{2}U_6(Y/3).
\]

约定上限取整，$Y<1$ 的和为零。先迭代第一式得到 $U_6\to0$，再迭代第二式得到 $A_6\to4C_2$。系数 $2^{-j}$ 可和，且每一步的驱动项有界，故两次迭代的换极限均可用尾和控制。于是对固定 $+6$ 的普通素数权，截到 $\lfloor X^{1/3}\rfloor$ 的归一化短基线为 $4C_2/50$，从此到 $\lfloor\sqrt X/\log^5(2+X)\rfloor$ 的带符号中段为 $o(1)$。再限制起点 $p\equiv5\pmod6$ 时，可用模 $6d$ 的互素余类，$\varphi(6d)=2\varphi(d)$ 使短基线减半。这个推导仍缺超过平方根的长项，以及用真实陈掩码保留每个目标所需的正下界。

## 真素数长项的符号与共享见证

Lean 按分割恒等式核对了 $S_D(r)+L_D(r)=\Lambda(r)$。当 $r>D\ge1$ 是素数，$S_D(r)=0$ 且 $L_D(r)=\log r$。当 $r=ab$、$a,b$ 为素数且 $a\le D<b$，则 $S_D(ab)=\log a$、$L_D(ab)=-\log a$。这里 $ab$ 平方自由，所以负长项同样存在于排除所有高次素数幂以后。对于任意有限真实的 $q,q+6$ 素数对和任意权，$q>D$ 时两枚素数的带权乘积质量均等于长项乘长项。高次幂尾界与这一段所需的符号估计控制不同的项。[Lean 截断核验](Chen39SignedLongDivisors.lean)

`ReflectedShiftedPairMoment` 的输入允许取 $h=3$，因此确实处理目标位移 $2h=6$。它给的是主弧量 $R_N(m)R_N(m+6)$ 在偶目标带内的平均，误差为任给 $\varepsilon$、存在起点 $T$。对真实两次表示的计数乘积，展开会同时包含 $p=p'$ 和 $p\ne p'$ 两类，共享见证只取前者。Lean 核对了这个拆分。主弧目标矩、真实共享对角和右端点的固定移位属于不同层面的计数。[目标移位矩](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d32e2e18154abcd2ae2fa69e52d9fcfd05cf2fd6/lean/Conjectures/Goldbach/ReflectedShiftedPairMoment.lean#L2267) · [Lean 对角拆分](Chen39SignedLongDivisors.lean)

单权的均匀 Fourier 误差也不足以估计固定移位的带符号相关。取 $M=2^k$ 和递推 $P_0=Q_0=1$、$P_{j+1}=P_j+z^{2^j}Q_j$、$Q_{j+1}=P_j-z^{2^j}Q_j$。在单位圆上 $|P_{j+1}|^2+|Q_{j+1}|^2=2(|P_j|^2+|Q_j|^2)$，故 $P_k$ 的 $M$ 个系数 $s_j\in\{-1,1\}$ 的 Fourier 和一致有界于 $\sqrt{2M}$。置 $u(18j+5)=s_j$、$u(18j+11)=-s_j$，其余为零。于是 $\|\widehat u\|_\infty\le2\sqrt{2M}$，而 $\sum_q u(q)u(q+6)=-M$，取同号则为 $M$。这直接说明需要独立的固定移位相关估计，超出单权 Fourier 上界的内容。

## 本地复核

```powershell
Set-Location 'goldbach-two-sol-1130/lean'
$source = 'goldbach-chen-39ed/normal-sol'
$env:LEAN_NUM_THREADS = '1'
& $lake env lean '-DautoImplicit=false' '-DwarningAsError=true' "--root=$source" "$source/Chen39SignedLongDivisors.lean"
```
