# 模 3 定向半素扣项

## 固定同余模型的主项

固定正整数 \(M\)，令 \(3\mid M\)。设 \(W\) 是模 \(M\) 的有界实权，支撑在 \(t\equiv2\pmod3\) 的单位类。把 \(W\) 周期延拓，记
\[
\delta_W=\frac{1}{\varphi(M)}\sum_{r\in(\mathbb Z/M\mathbb Z)^\times}W(r),\qquad
A_W(T)=\sum_{T<t\le2T}W(t)\Lambda(t)\log t .
\]
对于 \(i=1,2\)，设
\[
B_i(T)=\sum_{\substack{T<ab\le2T,\ a<b\\a\equiv i\ (3)}}
  W(ab)\Lambda(a)\Lambda(b).
\]
由支撑条件，\(b\) 在另一个非零模 \(3\) 剩余类。卷积项的总质量恰为 \(2(B_1+B_2)\)。

固定模数的素数定理给 \(A_W=\delta_W T\log T+O_{M,W}(T)\)。对 \(a\le\sqrt T\)，条件 \(ab>T\) 已推出 \(b>a\)，且 \(b\) 的下端 \(T/a\ge\sqrt T\)。乘以单位 \(a\) 置换模 \(M\) 单位类。对任意固定 \(K>0\)，逐类应用 Siegel–Walfisz 得
\[
\sum_{T/a<b\le2T/a}W(ab)\Lambda(b)
=\delta_W\,T/a+O_{M,W,K}\bigl(T/(a\log^K T)\bigr).
\]
对外层求和时，\(\sum_{a\le\sqrt T,(a,M)=1,a\equiv i\ (3)}\Lambda(a)/a
=\tfrac14\log T+O_M(1)\)。最后一段 \(\sqrt T<a\le\sqrt{2T}\) 的绝对值至多
\(O_W(T\sum_{\sqrt T<a\le\sqrt{2T}}\Lambda(a)/a)=O_W(T)\)，这里 \(b\) 的和可用 Chebyshev 上界。因此
\[
2B_i(T)=\tfrac12\delta_W T\log T+O_{M,W}(T),\qquad
A_W(T)+2B_1(T)+2B_2(T)=2\delta_W T\log T+O_{M,W}(T).
\]
取 \(M=3,W=1_{\{2\bmod3\}}\) 时 \(\delta_W=1/2\)。两种较小素因子取向各贡献全卷积主项的一半。逐点只扣一个取向会保留另一个取向的半素数。上面的主项和误差仍适用于将 \(a,b\) 限制为素数以及将 \(A_W\) 限制为真素权，素数幂可借 \(\psi-\theta\) 在上述素数定理中支付。对于固定 \(M\)，这些误差可对有统一 \(\|W\|_\infty\) 的目标局部权取统一常数。 [固定模数的官仓 Siegel–Walfisz 输入](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/TwinPrimes/UnconditionalShort.lean#L3730)

若外层进一步限于 \(T^\alpha<a\le T^\beta\)，其中 \(0<\alpha<\beta\le1/2\) 固定，对两个端点做分部求和给
\[
B_i(T;T^\alpha,T^\beta)=\frac{\delta_W(\beta-\alpha)}{2}T\log T
  + O_{M,\|W\|_\infty,\alpha,K}\bigl(T/\log^K T\bigr)
\]
对每个固定 \(K\) 成立。先在素数定理中使用比 \(K+1\) 更大的指数，可以支付内外两次求和。这里两种取向的差只出现在误差内。整体从 \(a=1\) 开始时，绝对差一般只保证 \(O(T)\)，因为小素因子的两个调和常数可以不同。

## 目标局部核和小因子

在强制五分支令 \(t=q+6\)，\(q+8=5u\)，\(p=n+6-t\)。在每个素模 \(\ell\ge7\)，其余五式的禁根为
\[
B_\ell(n)=\{6,4,-2,n+6,n+8\}\pmod\ell .
\]
素数模型中的 \(t\) 在单位类上均匀。固定切换因子 \(a\not\equiv0\pmod\ell\) 时，\(b\mapsto ab\) 把单位类置换到自身，两者的局部合格率精确同为
\[
1-\frac{\#(B_\ell(n)\setminus\{0\})}{\ell-1}.
\]
当素因子 \(a=\ell\) 时，五式在该模要么全部避开零，要么整片失效，后者恰发生于 \(\ell\mid(n+6)(n+8)\)。在全积平方自由支路，\(t\) 与 \((n+6)(n+8)\) 互素，故这些失效素因子已经排除。设 \(D=(n+6)(n+8)\)，则对 \(Y\ge1\)
\[
\sum_{\substack{a\mid D,\ a\ {\rm prime}\\a\ge Y}}\frac{\log a}{a}
\le \frac{\log D}{Y}.
\]
取 \(Y=\log D\)，下段用 Chebyshev 后全带为 \(O(1+\log\log D)\)。在 \(a\ge X^\alpha\) 带，直接得到 \(O(X^{-\alpha}\log X)\)。Lean 文件还核验了复合模数 \(M\) 上任意有限权的置换恒等式，以及指定两个模 3 取向后的等式。[Lean 局部核与坏因子界](ChenModThreeDirectedLocal.lean)

实际逐目标上筛可以在 \(a\le w\) 时只从六根筛中删去这个素模，再走 \(q\equiv-6\pmod a\) 的间隔。假设另外四锚 \(w\)-粗、\(u\) 和较大的因子 \(b\) 都是大于 \(w\) 的素数，其他素模的六根保留。令 \(V_6(n,w)\) 为相应的未删局部积。由一般模数的已核验 Brun 上筛，切片上界为 \(O((X/a+1)V_6(n,w)+w^{4128})\)，删去一因子最多付常数 \(5\)。保留逐片 \(2\log a\log b\) 后，\(a\le Y\) 的总成本为
\[
O\bigl(XV_6(n,w)\log X(1+\log Y)+Yw^{4128}\log^2X\bigr).
\]
任意另外的非负真权可乘其逐点上界。取 \(Y\) 为固定对数幂，第一项比 \(XV_6(\log X)^2\) 小 \(O(\log\log X/\log X)\)。取 \(Y=X^\alpha\) 时，第一项的系数为 \(O(\alpha)\)，仍需支付剩余的中段。 [带删素模的实际切片上界](ChenBalancedSemiprimeDebit.lean)

## 强制五分支的下界范围

若固定 \(q=347\)，则 \(q+2=349\)、\(q+6=353\) 均为素数，且 \(q+8=5\cdot71\)。左端数值见证 \(p_0=17,29\) 分别对应目标 \(4,16\pmod{30}\)，并且 \(p_0(p_0+2)\) 均与 \(30\) 互素。已有固定右端定理由此给两条原窗进度各自的 \(\gg X/\log^2 X\) 真成功数。[固定右端见证接口](ChenFixedRightEndpoint.lean#L126)

对于 \(q\asymp X\) 的同一右端真权，下界在 \(u,5u-8\) 两式中已经要求同时为素数。要令 \(t\) 为素数还要保留 \(5u-2\)。以裸 \(u\) 素权起筛，即使授予层次 \(D=X^{1/2-o(1)}\)，用 \(z\asymp X^{1/2}\) 保证 \(t\asymp X\) 的素性时也只有 \(s=\log D/\log z\le1+o(1)\)，而线性下筛函数在 \(s\le2\) 时为零。向量筛仍需同一个 \(u\) 的真陈标记分布。固定同余权的正主项因此要接到 \(q\asymp X\) 的原目标，还需控制加入 \(q\)、\(n-q\) 真陈权和 \(\Lambda((q+8)/5)\) 后的联合质量。 [线性筛函数及切换条件](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/weighted-sieves-with-switching/986429394BA969687D48224E177E2F1C)
