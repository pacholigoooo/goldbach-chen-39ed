# 固定差六与带标记的素余因子

沿用官仓所用的 Dirichlet GRH。纸面复核给出，对每个预先固定的 \(k\ge1011\)，在 \((x,2x]\) 中有 \(\gg_k x/\log^2 x\) 个真素数 \(q\)，其 \(q+6\) 恰有 \(k+1\) 个互异素因子。原参数给 \(k=1210\)。固定物理窗和对数幂模数的扩展也已逐项复核，所需精度须先于秩选定。下文的渐近定理仍是纸面证明。[两型、进程及固定秩的独立复核](队员进展/独立复核-Astra-20261203详录.md#正主项实际秩与可用窗口)

## 两个正权

令 \(x\to\infty,\ L=\log x,\ H=\log L,\ Z=\lfloor\exp(L^{3/10})\rfloor\)，\(V_Z=\prod_{\ell\le Z}(1-1/\ell)\)，乘积取素数。取弧估计的固定精度 \(A_{\rm pat}=6,\ A_{\rm box}=10\)，以及它选出的 \(k\ge1\)。当 \(x\) 足够大，固定 \(J=\{0,\ldots,3k-1\}\)。源码的 \(j\) 号区间为 \(e^{2^jL^{1/10}}<s\le e^{2^{j+1}L^{1/10}}\)，取与 6 互素的素数 \(s\)。令 \(\mathcal A\) 在第 \(0,3,\ldots,3k-3\) 号区间各取一素数相乘。每个 \(a\) 平方自由，\(a=x^{o(1)}\)，且 \(\sum_{a\in\mathcal A}1/a\to(\log2)^k\)。[源码区间与取标规则](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ebe419a3/lean/Conjectures/Goldbach/MoebiusShiftedPrimesLargeShift.lean#L1888)

写 \(R_Z(u)=1_{P^-(u)>Z}\)。定义

\[
 w_1(u)=1_{u\ge x^{4/5}}1_{u\ {\rm prime}},\qquad
 w_0(u)=1_{u\ge x^{4/5}}\frac{R_Z(u)}{V_Z\log u},\qquad
 F_i(v)=\sum_{a\mid v,\ a\in\mathcal A}w_i(v/a).
\]

区间外的权取零。充分大时 \(0\le w_i\le1\)。两权均要求余因子没有 \(\le Z\) 的素因子，故每个 \(v\) 至多有一项非零。事实上若 \(au=bv\)，两短因子均仅由 \(\le Z\) 的素数组成，两余因子均 \(Z\)-粗，则 \(a\mid b,\ b\mid a\)。在 \(x<q\le2x\) 上，\(u\ge x^{4/5}\) 自动成立。[有限恒等式](Chen39MarkedPrimeComparison.lean)

在这里的无扭转倍区间设定中，源码给出一个明确的 \(k\)。qg2 向 qfy_subexp 传 \(A=2A_{\rm box}+20=40,\ C_\beta=2\)。后者取 \(E_0=A+4(C_\beta+1)+2=54\)，再取 \(k=\lceil20(E_0+6)\rceil+10=1210\)。因此本组参数针对的是 1211、1212 两层。后面若要求更高的对数级误差精度，需要重新选 \(k\)。[小弧参数](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ebe419a3/lean/Conjectures/Goldbach/MoebiusShiftedPrimesSubexpShift.lean#L8709) · [代入数值的位置](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ebe419a3/lean/Conjectures/Goldbach/MoebiusShiftedPrimesSubexpShift.lean#L9992)

## I 型逐模匹配

令 \(W=F_1-F_0\)。Vaughan 分解需要对 \(1\le d\le x^{1/10}\)、\((d,6)=1\)、\(N_1\le N_2\le2x/d\) 一致地估计

\[
 \left|\sum_{N_1<m\le N_2} R_Z(m)1_{(m,6)=1}W(dm+6)\right|
 \ll_A x/(dL^A).
\]

筛掉 \(m\) 的小素因子时，取截深 \(J_0=2\lceil H^2\rceil\)。由 \(|W|\le1\)，首遗漏项绝对总量至多 \((2x/d)(\sum_{\ell\le Z}1/\ell)^{J_0+1}/(J_0+1)!\)，小于任意固定对数负幂的预算。对 \(m\) 的互素条件可先保留，或在 \(Z\ge3\) 时合并进筛。展开给出 \(D=de,\ e\le Z^{J_0}=x^{o(1)}\)。若 \(D\) 与 \(6\) 不互素，等式 \(au\equiv6\bmod D\) 强迫 \(2\mid u\) 或 \(3\mid u\)，两权皆零。若 \((a,D)>1\)，两者的公共素因子须除 6，也无解。余下的 \(u\) 在一个约化类 \(6a^{-1}\bmod D\) 及一个区间 \(I_a\subset[x^{4/5},(2x+6)/a]\) 内。

Dirichlet GRH 的等差素数定理在该类给
\(\phi(D)^{-1}\int_{I_a}dt/\log t+O(x^{1/2}L^{O(1)})\)，含端点取整。[Ernvall-Hytönen 与 Palojärvi 的等差素数估计](https://arxiv.org/abs/2003.01925)

对粗余因子用同深度 Bonferroni，对 \(t\) 的计数以 CRT 并入 \(D\)，再对 \(1/\log t\) 作分部求和。模型主项为

\[
 \frac{1}{D}\prod_{\ell\mid D,\ \ell\le Z}(1-1/\ell)^{-1}
       \int_{I_a}\frac{dt}{\log t}.
\]

两主项的比值为 \(\prod_{\ell\mid D,\ell>Z}(1-1/\ell)=1+O(L/Z)\)。对 \(a,e\) 累加这项时，用 \(\sum_a1/a=O_k(1)\)、\(\sum_e1/e\le\prod_{\ell\le Z}(1+1/\ell)\ll\log Z\) 和 \(D/\phi(D)\ll H\)，保留所需的 \(1/d\)。内筛的模型首遗漏项由同一阶乘尾控制，含约化类的期望以 \(x/(aD)\) 为单位。所有取整和素数定理的绝对误差之和为 \(x^{1/2+o(1)}\)，因为总标签数、截断筛模数和 \(1/V_Z\) 均为 \(x^{o(1)}\)。此误差对于 \(d\le x^{1/10}\) 足够。\(1/\log t\) 随 \(t\) 变化应全程保留，提前换成 \(1/\log x\) 会损失逐模匹配精度。[Vaughan 短轴所需假设](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ebe419a3/lean/Conjectures/Goldbach/MoebiusShiftedPrimesLargeShift.lean#L4817)

## II 型需替换的源码一步

在矩形 \(m,n\) 及短因子 \(a\) 的 dyadic 光滑分块上，源码的 \(B_j(u)\)（q8c）汇总 \(mn+6=au\) 的行。把权 \(w=w_1-w_0\) 留在余因子上，得到精确分组，再用

\[
 \left|\sum_{u\in U_j}w(u)B_j(u)\right|^2
 \le |U_j|\sum_{u\in U_j}|B_j(u)|^2.
\]

qmo 的前半利用 Möbius 和三个一组的占用模式构造该分组。本比较从短因子的和直接出发，所以只需要后半的分组及 Cauchy；q68 仍是同一份未加余因子权的二次矩。\(J\) 仍取全 \(3k\) 个区间作为 q68 的合法参数，但 jx 的实际乘积只含 \(k\) 个素数。qma 的第一轴 \(\mu(m)R_Z(m)1_{(m,6)=1}m^{it}\) 原样使用，第二轴也沿用原系数。截取矩形边界所用的绝对值界由 \(|W|\le1\) 提供。[qmo 分组](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ebe419a3/lean/Conjectures/Goldbach/MoebiusShiftedPrimesLargeShift.lean#L5250) · [q68 与矩形界](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ebe419a3/lean/Conjectures/Goldbach/MoebiusShiftedPrimesSubexpShift.lean#L9562) · [qma 的权与大、小弧合并](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ebe419a3/lean/Conjectures/Goldbach/MoebiusShiftedPrimesSubexpShift.lean#L9840)

将这一替换和 I 型输入代回 qfs、qgx，按上述固定精度得到
\(\sum_{x<n\le2x}\Lambda(n)W(n+6)\ll_k x/L^6\)。这里 \(k\) 依赖所选精度。官仓的最终 Möbius 定理没有把 \(W\) 作为自由参数；这里扩展其证明，在 qmo 处替换整份原模式权，在 q68 处使用未加余因子权的二次矩。[合并处](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ebe419a3/lean/Conjectures/Goldbach/MoebiusShiftedPrimesSubexpShift.lean#L9987)

## 正模型的常数

对真素 \(q\) 在 \(a\mid q+6\) 的一类内筛 \((q+6)/a\)。对 \(\ell\mid6\)、\(\ell\mid a\)、\(\ell\nmid6a\)，命中 \(\ell\) 的密度依次为 \(0,1/\ell,1/(\ell-1)\)。第二项来自模 \(a\ell\) 中提高了一次 \(\ell\) 的幂。先用带 \(\log q\) 权的等差素数定理，再按上述阶乘尾截断，全部 \(a\) 与筛模数乘积为 \(x^{o(1)}\)。每个 \(a\) 的局部乘积除以 \(V_Z\phi(a)\) 为

\[
 \frac{\mathfrak S_6(Z)}{a}\prod_{\ell\mid a}\frac{\ell-1}{\ell-2},\qquad
 \mathfrak S_6(Z)=\prod_{\ell\mid6}(1-1/\ell)^{-1}
 \prod_{\substack{\ell\le Z\\\ell\nmid6}}\left(1-\frac{1}{(\ell-1)^2}\right).
\]

\(\mathfrak S_6=\lim\mathfrak S_6(Z)>0\)，标记素数均趋于无穷。物理窗中 \(\log((q+6)/a)=(1+o(1))L\)。故模型的对数加权主项是 \(\mathfrak S_6(\log2)^k x/L\)。由上述 II 型扩展换回 \(F_1\) 并部分求和，真 \(q\) 的个数即为 \((\mathfrak S_6(\log2)^k+o(1))x/L^2\)。每一行的 \(q+6\) 平方自由，恰有 \(k+1\) 个素因子。再在未用过的一个区间取一素数 \(s\)，把 \(w(u)\) 换成 \(\sum_{s\mid u}w(u/s)\)。分解仍唯一，I 型把 \(as\) 作为短因子处理，由此得到相邻的 \(k+2\) 层及额外的 \(\log2\) 因子。

39ed 需要 \(q+6\) 恰有一个素因子，并要求同一点上的陈素数伴随条件。以上权重给出对隐藏合数的具体识别；把 \(k\) 置零会失去控制 q68 的小弧估计。有限分组、唯一性、因子数与局部因子有单独的 Lean 文件。逐模素数计数和 II 型扩展尚未作为完整渐近定理在 Lean 中核验。

## 对原窗口的条件推论

取 \(x=\lfloor X/2\rfloor\)，固定 \(\psi\in C_c^\infty((1.69,1.72))\)，使 \(0\le\psi\le1\)、\(\int\psi>0\)。权 \(\psi(q/x)\) 支撑在原物理窗内部。按复核中的角色扭转、CRT 与 Mellin 分离，上述比较对每个 \(D\le L^B\) 及每个满足 \((c(c+6),D)=1\) 的余类 \(c\) 有一致 \(O_A(x/L^A)\) 的对数加权绝对误差，允许按 \(A,B\) 选 \(k\)。[角色与固定进程的详细复核](队员进展/独立复核-Astra-20261203详录.md#对照成稿中的相邻层与规定进程)

令 \(h(D)=\#\{c\bmod D:(c(c+6),D)=1\}\)。对于上述每个好类，正模型的主项精确等于同一个未按类拆分的主项 \(\mathcal M_x\) 除以 \(h(D)\)。这里 \(\mathcal M_x\) 应保留各个 \(a\) 对应的积分 \(\int\psi(t/x)\,dt/\log((t+6)/a)\) 和有限局部乘积。所有标记素最终都大于 \(D\)，故 \(a\) 与 \(D\) 互素。指定 \(q\bmod D\) 带来 \(1/\phi(D)\)，每个 \(\ell\mid D,\ \ell\nmid6\) 的余因子筛已经自动通过，应除回其原存活率 \(1-1/(\ell-1)\)。乘起来恰为 \(1/h(D)\)，包括非平方自由模数。坏类在这份真素 \(q\) 和已标记的 \(q+6\) 上没有大点。这个精确因子可在加权筛的正负项里共用。

\[
 \mathcal M_x=\mathfrak S_6(Z)
 \sum_{a\in\mathcal A}\frac1a\prod_{\ell\mid a}\frac{\ell-1}{\ell-2}
 \int \frac{\psi(t/x)}{\log((t+6)/a)}\,dt .
\]

对每个原目标类，沿用真左转移的轮。取 \(q\equiv11\) 或 \(47\bmod150\)，后者在 \(q+8\) 剥去恰一枚 5；模 7 避开六个禁根。原轮外每个 \(\ell>7\) 的素母行有 \(\ell-2\) 个可行余类。左两式去除 \(\ell\le L^{B_0}\) 的至多两个根，要求右伴随对数幂粗时，再去除 \(\ell\le L^R\) 的至多两个根。平方筛到 \(Y=L^4\)，每个好模 \(\ell\) 残类有 \(\ell\) 个提升，每条右伴随对模 \(\ell^2\) 只添一个坏提升。超过 \(Y\) 的平方用全整数尾 \(O(X/Y+\sqrt X)\) 支付。因而在共同主项上，定深分块下筛可留下 \(\gg H^{-2}\)，加两条右粗度时留下 \(\gg_R H^{-4}\)。所有需用的模数和根数总共为固定对数幂。先从左转移以输入阈值 \(X/L^3\) 固定 \(B_0\)，再定筛深、所需的 \(B,A\)，最后选择 \(k\)，避免循环。沿用 \(\mathcal M_x\asymp x/L\)，去 log 权后得到粗左计数 \(K_n\gg X/(L^2H^2)\) 或 \(X/(L^2H^4)\)。

若比较从 \(\Lambda\) 权出发，须先按每一原始进程去掉高次素数幂，误差 \(O(\sqrt X L^2)\) 可经固定对数幂次的筛展开吸收。平方尾的对数加权费用是 \(O(L(X/Y+\sqrt X))\)。每尺度按轮和标记层预先固定右库，仅有左两式的小筛随目标变化。

真左转移在幂次例外以外再留下 \(\gg(H/L)^2 K_n\) 个同一 \(q\)。因此，在项目所用的 Dirichlet GRH 及上述比较下，每个其余目标都有 \(\gg X/L^4\) 个真陈 \(p=n-q\)、真素 \(q\)、\(q+2,q+8\) 均平方自由且 \(q+6\) 恰有 \(k+1\) 个素因子的合数点；若加入右伴随对数幂粗度则为 \(\gg_R X/(L^4H^2)\)。同一 \(k\) 在第 1 号区间再取一枚素数的比较另给出同阶的 \(k+2\) 层。两层各有自己的 \(\mathcal M_x\)，可以合并有限个例外集。最小素因子均位于第一标记区间 \(e^{L^{1/10}}<s\le e^{2L^{1/10}}\)，故这批点全部落在近立方筛的外面。[粗左计数向真陈左端的转移](Chen39LogSparseTrueLeft.md) · [带角色的源码复核](队员进展/四根上筛-Sol-20261203详录.md#模六符号对数级模数与真陈左端) · [有限模型检查](CheckChen39MarkedPrimeComparison.py)
