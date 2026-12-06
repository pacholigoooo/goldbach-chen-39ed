# 同一个右窗内的对数二次幂下界

设 \(W_X=[X+\lfloor X/2\rfloor+1,2X]\cap\mathbb N\)，\(L_X=1+\log(3X+1)\)。存在 \(c>0\)，使每个充分大的 \(X\) 的 \(W_X\) 中至少有 \(cX/L_X^2\) 个不同的 \(n\equiv16\pmod{30}\)，其中 \(p=n-5\) 是陈素数，右端点 \(5,11\) 也都是陈素数。`right_window_sixteen_five_hits_log_two` 直接计数这个集合。[Lean 定理](Chen39NextPositive.lean)

对旧稀疏目标证明所构造的 \(\nu=\mathrm{onBlock}\,X\,(\mathrm{genuine}\,(3X)\,w)\)，同时保留下列信息。

- \(0\le\nu\le\log(3X)\)，非零支撑在 \((X,2X]\) 的真实 Chen 素数。构造参数可保证 \(w\ge5\)，非零时 \(p,p+2\) 都无不超过 \(w\) 的素因子，因而 \(p\pmod5\in\{1,2,4\}\)。
- \(\sum_{X<p\le2X}\nu(p)\le GX/L_X\)。对同一个 \((X,2X]\) 使用 `RoughModel.interval_upper`，每个素模的禁根取 \(0,-2\)。除二以外的局部因子满足 \(1-2/r\le(1-1/r)^2\)，模二给常数修正二。利用 `RoughModel.log_le_prime_product` 得密度上界 \(2/(\log(w+1))^2\)。`SmallBounds` 保证 \(\log w\gg L_X\) 及 \(w\le(2X)^{1/131072}\)。官方上筛的取整误差至多 \(w^{2080}=o(X/L_X^2)\)。[真实权重质量](Chen39NextPositiveSieve.lean) [保留质量的四权构造](Chen39NextPositiveBlocks.lean)

线性目标带取 \(T=30(\lfloor X/10\rfloor+1+j)+22\)，其中 \(0\le j<\lfloor X/120\rfloor\)。充分大时至少有 \(X/240\) 个目标，而且 \(3X<T\le7X/2\)。每个目标满足旧筛的模六与物理窗条件。卷积主项在这里至少为 \(aX/L_X^2\)。Parseval、旧傅里叶一致界及 Cauchy–Schwarz 使带内总绝对误差小于总主项的一半，给出 \(\sum_T(\nu*\nu)(T)\gg X^2/L_X^2\)。

每个非零项对应唯一的有序素数对 \((p,q)\)，满足 \(p+q=T\)。由于 \(T\equiv4\pmod6\) 且两素数大于三，两者均模六余五。由于 \(T\equiv2\pmod5\)，在允许的模五集合 \(\{1,2,4\}\) 中只可能余数 \(1+1\)。又因 \(T>3X\)，至少有一端大于 \(X+\lfloor X/2\rfloor\)，并且该端模三十余十一。对每个这样的右窗端点，所有搭配合计至多 \(\log(3X)\sum\nu\le GX\)，有序对的两种端点方向只带常数二。因此这类 Chen 素数的个数至少为 \(\gg X/L_X^2\)。平移五只丢掉至多五个上边界点。这里使用两行真实素数的求和与原右窗边界，模五只用来选定剩余类。

同一个结果给真实逆矩的无条件减项

\[
 \sum_{n\in S_X}\frac1{1+R(n)} \le \frac X{12}-\frac{c'X}{L_X^2}
\]

其中 \(c'>0\)，成立于每个充分大的 \(X\)。真实成功属于 \(S_X\)，且对逆矩的每项贡献至多一半。这个减项保留线性基线。幂次上界还需要几乎所有匹配目标具有许多个真实共同端点。[逆矩减项的 Lean 定理](Chen39NextPositive.lean)

三个模块依次使用 `Chen39NextPositiveSieve`、`Chen39NextPositiveBlocks`、`Chen39NextPositive`。解析输入来自官仓的 `Taskbce67d4a088a33fc40a0cd0d`。线性目标的卷积 Parseval 复用官仓 `ChenPrescribedProgressions` 的有限重排证明。对数四次幂主项沿用本地已有的 `ChenHitsLogarithmic` 密度下界及其真实四权构造，新增的质量上界用同一个构造参数。[官仓固定快照](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L32403)
