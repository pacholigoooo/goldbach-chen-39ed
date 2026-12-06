# 39ed 固定差六的实际右端库存

记 \(C(q)=\mathbf1_{\{q\ {\rm prime},\ \Omega(q+2)\le2\}}\)，\(\Omega\) 按重数计。固定差六的库存要求同一个 \(q\) 有 \(C(q)C(q+6)=1\)。在困难行 \(n\equiv16\bmod30\)，大端点的两种可能余类为 \(q\equiv17,23\bmod30\)，记作 A、B。下文用辅助右窗
\[
 J_X=(L,U],\qquad L=\lfloor5X/6\rfloor,\quad U=\lfloor7X/8\rfloor .
\]
A、B 的计数只计算右端及两项 \(P_2\)。接冻结见证时还须有同一目标的左陈素数。

## 官仓实际给出的两端计数

2026 年 12 月 3 日最终复核的官仓 `main` 是 `b68f86bd194ff557bee7d231b7ef0c10e3339ca0`。比上次审计点 `0120cd5b1a0a834c07588b2629ce4229cf4ac772` 只多一次提交，变更为 Erdős 任务索引和 16 份任务 JSON。以下 Lean 声明用前一固定提交的行号。最接近本次问题的是 `ChenPairAdmissibleShifts`。对固定 \(H\)，它对 \(|h|,|k|\le\log^H X\) 的非零偶移位给幂次例外。每个通过的偶目标 \(T\) 有真素 \(p,q\) 满足
\[
 p+q=T,\qquad 1<p+h,\ 1<q+k,\qquad
 \Omega(p+h),\ \Omega(q+k)\le2 .
\]
同一 \(T\) 的两个伴随确实同时为 \(P_2\)。\(h,k\) 移动的是两枚加数各自的伴随，\(p-q\) 仍由表示选择。取 \(h=k=2\) 得普通双陈表示。`ChenOppositeShifts` 给 \(+2,-2\) 的另一种二元和，`ChenTailGrh` 给单陈素数前缀，`ShiftedChenSwitching` 给带未结算扣项的下筛。此版本的具名固定差六切分仍保留真实普通素对供给作为输入。[官仓比较](https://github.com/CGandGameEngineLearner/goldbach-proofs/compare/0120cd5b1a0a834c07588b2629ce4229cf4ac772...b68f86bd194ff557bee7d231b7ef0c10e3339ca0) · [两独立伴随移位](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0120cd5b1a0a834c07588b2629ce4229cf4ac772/lean/Conjectures/Goldbach/ChenPairAdmissibleShifts.lean#L5831) · [反向伴随](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0120cd5b1a0a834c07588b2629ce4229cf4ac772/lean/Conjectures/Goldbach/ChenOppositeShifts.lean#L35645) · [固定差六切分](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0120cd5b1a0a834c07588b2629ce4229cf4ac772/lean/Conjectures/Cuts/Cut7b96dda1d95004bda32283b1.lean#L8)

还能从该文件内部的下筛和均方界直接读出实际表示的重数。令 \(I_N=(N,2N]\)，\(D_N(T;h,k)\) 是上述 \((p,q)\) 限于 \(I_N^2\) 的有序表示数。对固定 \(H\) 和任意 \(\epsilon>0\)，存在 \(\delta_H>0\)，使每个充分大的 \(N\) 中，除去 \(O_H(N^{1-\delta_H})\) 个目标，对每个 \(h,k\) 合格的局部可容 \(T\in[5N/2,7N/2]\) 同时有
\[
 D_N(T;h,k)\gg N^{1-\epsilon}.                         \tag{1}
\]
这里是同一组目标例外，可同时对至多 \(O_H(\log^{2H}N)\) 种 \(h,k\) 取并。

具体地，源码固定 \(\kappa>0\) 后允许任取 \(e>0\)。下筛不等式与主项差给
\[
 (\nu_h*\nu_k)(T)\ge
 N^{1-e}+(u_h*\nu_k)(T)+(u_k*m_h)(T).
\]
后两项各自的平方和至多 \(N^{3-2\kappa+2e}\)，来自 \(u\) 的傅里叶界 \(N^{1-\kappa}\) 及另一个因子的 \(\ell^2\) 平方界 \(N^{1+2e}\)。每项以 \(N^{1-e}/4\) 作阈值，逐 \(h,k\) 的坏目标合计至多 \(32N^{1-2\kappa+4e}\)。取 \(e\le\min(\kappa/8,\epsilon/4)\)，吸收移位并集的对数因子。真实权 \(\nu_s\) 是在 \(I_N\) 上的 \(\log(3N)\) 倍指示，逐项除以 \(\log^2(3N)\) 后得到 (1)。令 \(N=\lfloor7X/12\rfloor\)，冻结目标窗整体落在该 \(T\) 窗内。\(h=k=2,\ T\equiv4\bmod6\) 时局部可容，对 \(2,3\) 取 \(p,q\equiv5\bmod6\)，对 \(\ell\ge5\) 至多有四个禁根。[实际权](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0120cd5b1a0a834c07588b2629ce4229cf4ac772/lean/Conjectures/Goldbach/ChenPairAdmissibleShifts.lean#L3679) · [下筛闭合](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0120cd5b1a0a834c07588b2629ce4229cf4ac772/lean/Conjectures/Goldbach/ChenPairAdmissibleShifts.lean#L438) · [块参数与权的实际选取](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0120cd5b1a0a834c07588b2629ce4229cf4ac772/lean/Conjectures/Goldbach/ChenPairAdmissibleShifts.lean#L5277) · [平方和计算](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0120cd5b1a0a834c07588b2629ce4229cf4ac772/lean/Conjectures/Goldbach/ChenPairAdmissibleShifts.lean#L5533)

## 保留幂次例外计数的真实子库

存在一个固定的真实素数子集 \(\mathcal P_\star\)，其中没有差六对，但把 (1) 中的素数端点都限制到 \(\mathcal P_\star\)，仍有原来的幂次例外与 \(N^{1-\epsilon}\) 量级。更确切地，令 \(D_N^\star\) 为在 \(D_N\) 中多要求 \(p,q\in\mathcal P_\star\) 的计数。对所有充分大的整数 \(N\)，一致于 \(T\le4N\) 和 \(|h|,|k|\le N\)，
\[
 D_N^\star(T;h,k)=\tfrac14 D_N(T;h,k)+O(\sqrt{N\log N}).
 \tag{2}
\]
同一子库对每个 \(|d|>18\) 也保留 \(I_N\) 内 \((p,p+d)\) 的四分之一计数，允许两点各有同样的 \(P_2\) 伴随测试，误差仍为 \(O(\sqrt{N\log N})\)，一致于 \(d,h,k\)。

构造从所有 \(v>5\)、\(v\equiv1,5\bmod6\)、\(5\nmid v\) 的整数开始。在各条模 6 行上，每逢 5 的倍数就断开，余下的连续段长至多四点，整数直径至多 18。各段独立等概率保留奇位或偶位，再与真实素数相交。若两个大素数恰差 6，它们在同一段而位置奇偶相反，所以不能同时保留。

对于 (2)，两个端点来自不同段时保留概率为 \(1/4\)，同段的有序 \((p,q)\) 至多 19 对，因为 \(|2p-T|\le18\)。每段翻转只影响至多八对，每点在 \(p\) 与 \(q\) 各至多出现一次。暴露各段选择，用有界差分不等式，偏差超过 \(K\sqrt{N\log N}\) 的概率至多 \(2N^{-K^2/32}\)，这里有至多 \(N\) 个相关段，每段的差分上界为 8。取足够大的固定 \(K\)，对 \(O(N^3)\) 个 \(T,h,k\) 求和，再对整数 \(N\) 求和。Borel–Cantelli 给出一次固定选择，使所有充分大尺度一致成立。对 \((p,p+d)\) 计算相同，每段仍至多影响八对，且 \(|d|>18\) 已排除同段。两类坏事件可放进同一个可和上界内。

因此，就算输入保留了真实的两个 \(P_2\)、几乎线性的原目标表示数、幂次例外和大位移的同点计数，这些输入仍允许固定差六整条相关为零。这个结论只使用真实素数取子集，伴随的因子分解仍按普通整数计算。

## 已发表的可变公差三陈组

Green–Tao 定理 1.2 的证明在第 6 节给 \(Y^2/\log^6Y\) 量级的三项陈素数等差组。实际支撑要求每个 \(p+2\) 是素数，或两个大于 \(p^{3/11}\) 的素因子之积。对大端点，\(p,p+2\) 必均避开 5。若公差 \(d\equiv\pm1\bmod5\)，
\[
 \{0,2,d,d+2,2d,2d+2\}\bmod5=\mathbb Z/5\mathbb Z.
\]
所以 \(d=6\) 在该证明的粗糙支撑上严格被排除。原证明还在同一 \(b\bmod W\) 中取三点，因此原公差必被 \(W\) 整除。[Green–Tao 定理 1.2 及第 6 节](https://www.numdam.org/article/JTNB_2006__18_1_147_0.pdf#page=20) · [定量计数](https://www.numdam.org/article/JTNB_2006__18_1_147_0.pdf#page=22)

这个可变公差下界也能与 (2) 同时留在 \(\mathcal P_\star\) 中。对 \(p_1<p_2<p_3\le Y\) 的实际三陈等差组，去掉公差至多 18 或首项至多 5 的 \(O(Y)\) 组。余组各跨三个独立段，按 \(1/8\) 保留。翻转一段至多影响 \(12Y\) 个三项组，因为每个点至多可占三个位置，公差至多 \(Y\)。于是保留计数等于原计数的 \(1/8\)，误差为 \(O(Y^{3/2}\sqrt{\log Y})\)，由同一有界差分与可和概率证明。误差为 \(o(Y^2/\log^6Y)\)。这表明连真实三点联合供给也与差六为零相容。

## 有限库存和精确亏项

以精确整数筛核对全部 \(5\le q\le10^8,\ q\equiv5\bmod6\)。一遍用奇数素数位图及所有有序下因子 \(r\le s\) 的乘积作 \(P_2\) 测试，另一遍分块试除、逐次剥掉素因子，独立计算 \(\Omega\)。两遍的完整右端清单逐项一致，包含平方伴随。两支边界与三点计数也交叉核对。[复算脚本](chen39_gap_six_inventory.cjs)

| \(X\) | 前缀中全部差六对 | 前缀 A | 前缀 B | \(J_X\) 内 A | \(J_X\) 内 B |
| ---: | ---: | ---: | ---: | ---: | ---: |
| \(10^5\) | 456 | 106 | 96 | 3 | 5 |
| \(10^6\) | 2,204 | 463 | 436 | 14 | 11 |
| \(10^7\) | 12,314 | 2,400 | 2,291 | 67 | 86 |
| \(10^8\) | 74,539 | 13,380 | 13,161 | 429 | 454 |

逐窗扫描用每个 \(q\) 的精确进出事件。\(q\in J_X\) 当且仅当 \(\lceil8q/7\rceil\le X<\lceil6q/5\rceil\)。在 \(1\le X\le10^8\) 内 A、B 和两支并集最后一次为空的 \(X\) 依次为 \(242796,119306,116796\)。因此每个 \(242797\le X\le10^8\) 的窗两支均有点。每个 \(10^6\le X<10^7\) 的窗两支合计至少 20，对 \(10^7\le X\le10^8\) 合计至少 132。

对 \(a\equiv17\bmod30,\ L<a\le U-6\)，在真实三点 \(a,a+6,a+12\) 上记 \(D_{\ge2}\) 为至少两个点真陈的底数，\(N_{12}\) 为两个外侧点真陈的底数，\(T_3\) 为三个点都真陈的底数。逐点使用三枚布尔指示可得
\[
 |A\cap J_X|+|B\cap J_X|=D_{\ge2}-N_{12}+2T_3+\varepsilon_X,
 \qquad 0\le\varepsilon_X\le2.                         \tag{3}
\]
\(\varepsilon_X\) 来自 A 在 \(U-6<a\le U\) 或 B 的底数 \(a=q-6\) 在 \(L-6<a\le L\)。每段长 6 且只有一个模 30 余类，各至多补一个。当 \(X=116796\)，真实窗 \(J_X=(97330,102196]\) 有 \(D_{\ge2}=N_{12}=11\)，\(T_3=\varepsilon_X=0\)，两支皆空。比如 \(a=97367\) 时三枚起点都是真素，两个外侧伴随 \(97369,97381\) 都素，中间伴随却是 \(97375=5^3\cdot19\cdot41\)。

在 \(X=10^8\) 时，(3) 实测为 \(2752-1921+2\cdot26=883\)。要让这条路线给渐近右端库存下界，必须在同一 \(a\) 窗上结算 \(D_{\ge2}-N_{12}+2T_3\) 的正量。现有可变公差与双陈和的下界未给这个差量，有限计算所证的尺度到 \(10^8\) 为止。
