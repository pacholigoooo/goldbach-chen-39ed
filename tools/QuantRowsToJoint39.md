# 39ed 的幂次粗糙双陈提升

这份推导使用官仓同一物理块的双陈筛权，把两个额外右移位同时筛到固定幂次。12 月 2 日完成了该结论的 Lean 证明。39ed 还要求同一个右端的第一个移位为素数且第二个移位至多有两个素因子。[固定幂次主定理](QuantRowsToJoint39Final.lean#L34) · [含重数的结论](../goldbach-chen-39ed/Chen39PowerPositive.lean#L32)

六根相对矩、舍入误差、辅助上筛、Fourier 掩码、实际权的相对误差、全块装配及最后的秩选择均已用 Lean 4.36 核验。程序实际固定 $H=Q$，再取充分大的固定 $Q$ 并令块尺度趋于无穷。普通 Lean 证明重做上游十项推导，显式给出 Fourier 指数。另一个定理逐目标删除平方因子或共用素因子造成的坏见证，仍保留一半下界。核心结论的公理清单只有 `propext`、`Classical.choice`、`Quot.sound`。[普通 Fourier 证明](audit39public/portable/Chen39SourceFourier.lean#L782) · [秩费用](QuantRowsToJoint39DebitBudget.lean) · [保留平方自由的计数](QuantRowsToJoint39Squarefree.lean#L171)

## 命题

存在 \(\gamma,\delta,c>0\) 和整数 \(K\)，每个充分大的 \(X\) 都满足以下结论。取 \(N=\lfloor3X/5\rfloor\)，\(B=3N\)。在原窗
\[
X+\lfloor X/2\rfloor+1\le T\le2X,\qquad T\equiv4\pmod 6
\]
中，除 \(O(X^{1-\delta})\) 个目标外，每个目标有至少 \(cX/(1+\log X)^6\) 个不同的真实陈素数 \(q\)，其 \(p=T-q\) 也是真陈素数，且两者均在 \((N,2N]\)。同一个 \(q\) 的 \(q+6\) 与 \(g(q)=\operatorname{stripFive}(q+8)\) 均无 \(\le B^\gamma\) 的素因子。当 \(5\mid q+8\) 时，\(5^2\nmid q+8\)。因此
\[
\Omega(q+6)\le K,\qquad \Omega(g(q))\le K,\qquad \Omega(q+8)\le K+1 .
\]
这里 \(\Omega\) 按重数计。最终内核定理用 \(\lfloor X^\gamma\rfloor\) 作为筛点，在原窗取 \(K=\lfloor1/\gamma\rfloor\)。所证常数尚未给出实用的数值。

## 定标、真权和小素数

对固定大整数横向秩 \(Q\)，官仓小切点为 \(w=\lfloor B^{2\alpha}\rfloor\)，其中 \(\alpha=Q^{-3}\)。按原来的选择顺序，先固定 \(\eta,\tau,c_0,C_w,c_{\rm rate},A,s\)，再固定足够大的底秩 \(b\)，最终固定 \(Q\)，之后才趋于 \(X\to\infty\)。原始构造给出物理块上的 \(\nu,m,u,v\)，满足
\[
\nu,m,v\ge0,\quad \nu\le L=\log B,\quad m+u-v\le\nu,\quad
m=m_0\,1_{\mathrm{Clean}_w(t,t+2)},\quad
c_0\alpha^2 L\le m_0\le G_Q L.
\]
\(\nu\) 的支撑来自真实陈素数且两本身小筛位置 \(t,t+2\) 均 \(w\)-粗糙。\(G_Q\) 和误差前置常数关于 \(Q\) 为固定次多项式，误差率 \(\delta_Q=O(e^{-c_1Q})\)，\(c_1>0\)。平方费用以 \(z\ge B^{1/16}\) 截至，费用为 \(O(L(B/z+\sqrt B))\)。[官仓权与原块装配](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L36488) · [原逐行权与校准](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/ChenPrescribedProgressions.lean#L1554)

可沿原证明对所有足够大的固定 \(Q\) 保留 \(\|\widehat u\|_\infty\le N^{1-\kappa}\) 的指数 \(\kappa=\alpha/2^{28}\)，其中 \(N\) 的门槛可以随 \(Q\) 变化。原权装配用 \(\rho=\min(\alpha/2,\eta/32,\tau/32)=\alpha/2\)。prime 与 switched 的 remove-presieved 证明各自取 \(\rho/(4\cdot8388608)=\rho/2^{25}\)，两次 Rosser 包装均传递各自同一指数。medium 的参数 \(\tau/32\) 固定，故其正指数在 \(Q\) 大时超过 \(\rho/2^{25}\)。two-box residual 取 \(\min\{1/(64Q\cdot2097152),\alpha/16\}=\alpha/16\)。block-fourier 取以上两类最小值再除以 \(4\)。这段指数运算已形式化为 `source_exponents_at_large_rank`。原构造的 choose-rank 条件对所有足够大的 \(Q\) 成立，因此可附加这里的门槛。官网这些定理的外部声明只保证存在正指数。要让最终 Lean 定理使用该数值，还需将证明中的见证逐层传出。[prime 上游指数](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L27738) · [switched 上游指数](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L28225) · [two-box 指数](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L33999) · [最终四分之一](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L36588) · [指数定标](QuantRowsToJoint39Auxiliary.lean#L341)

每个 \(T\) 选一个模 \(1050=150\cdot7\) 的右余数行。模 150 的已验小表选 \(q\equiv47\) 当 \(T\bmod5\in\{1,4\}\)，其余选 \(q\equiv11\)。令 \(p\equiv T-q\)。这保证 \(p,p+2,q,q+2,q+6\) 都避开 2、3、5，并保证 \(g(q)\) 避开这三素数和 \(25\nmid q+8\)。模 7 中六个线性式至多禁六个余数，取一个幸存者再用 CRT。此时六个量也都避开 7。模 5 条件足以让 \(g\) 在线上由同一个仿射式给出。对一切 \(\ell>7\) 有 \(\ell\mid g(q)\iff\ell\mid q+8\)。[真实旧式的小表](../goldbach-chen-39ed/ChenNearRightRows.lean#L17)

令 \(R_T(\ell)\) 是六式的禁根集合，\(\ell\le7\) 取空。任一方向以 \(q\) 或 \(p\) 作变量都可以，同一个素数下取仿射反射，根数相同。写
\[
V_T(t)=\prod_{\ell\le t}(1-|R_T(\ell)|/\ell).
\]
有根数至多六且局部质量 \(\le4/5\)。标准六根匀称窗口下筛适用于 1050 行内长 \(\gg B/1050\) 的真实交集 \(I_N\cap(T-I_N)\)。当 \(w\) 的指数足够小时，误差 \(O((1+\log B)w^{4128})\) 可吸收。已验六根密度定理给出 \(V_T(w)\gg(1+\log B)^{-6}\)。比较不同截断仍可用较宽的 \(V_T(t)/V_T(w)\ll((1+\log B)/(1+\log(t+1)))^{30}\)。这些式子对目标及两方向一致。[六根有限尺下筛](../goldbach-chen-39ed/ChenSixRoughWindow.lean#L86) · [六根有限尺上筛](ChenSixUpper39.lean#L131) · [六根密度下界](../goldbach-chen-39ed/ChenSixLocalDensity.lean#L112) · [Euler 比较](QuantRowsToJoint39Moment.lean)

## 六根相对矩

取同一固定 1050 行和物理区间的任意子集 \(S\)，要求所有六式避开 \(\le t\) 的素数，\(1\le t\le w\)。若 \(F_1,\ldots,F_j\) 是收费一端的相邻两式，或是右四式 \(q,q+2,q+6,g(q)\)，则对固定整数 \(J\ge0\) 有一致上界
\[
\sum_{x\in S}\prod_{i=1}^j\tau(F_i(x))^J
\ll B\,V_T(w)\left(\frac{1+\log B}{1+\log(t+1)}\right)^{D_J}.
\tag{1}
\]
常数和 \(D_J\) 与 \(T,w,t,Q\) 无关。这里只需要上界，可以在最后计数时放宽 1050 行。

验证如下。令 \(Z=B^{1/128}\)。对正数 \(f\le B+8\)，其大于 \(Z\) 的素因子至多 \(256\) 个。其余按重数的素因子依次装成乘积至多 \(Z^2\) 的组，每个已封组的乘积超过 \(Z\)。由除数函数次乘性，存在依赖 \(J\) 的常数 \(C\) 和整数 \(J'\)，使
\[
\tau(f)^J\le C\sum_{u\mid f,\ u\le Z^2}\tau(u)^{J'}.
\]
各个 \(u\) 的素因子均大于 \(\max(t,7)\)。对于两个收费式，\(u_1,u_2\) 的公素因子必须整除 \(2\)，因此互素。对于右四式，先将 \(u_4\mid g(q)\) 等价地换成 \(u_4\mid q+8\)，公素因子必须整除某个非零且绝对值不超过 \(8\) 的移位差，因此各 \(u_i\) 两两互素。其联合模数 \(D_0=\prod_i u_i\le B^{1/16}\) 和 \(t\) 的素数乘积互素。每个除数标签组在 \(0\le x\le B\) 留一个模 \(D_0\) 的真实余数类。六根 progression 上筛给 \(O((B/D_0+1)V_T(t)+t^{4128})=O(BV_T(t)/D_0)\)，因为 \(\alpha\) 可固定得足够小。然后使用正项 Euler 除数和
\[
\sum_{\substack{u\le Z^2\\p\mid u\Rightarrow t<p\le B+8}}\frac{\tau(u)^{J'}}u
\ll \left(\frac{1+\log B}{1+\log(t+1)}\right)^{D'_J}.
\]
它跟随已验 divisor Euler bound 和 prime-product band。最后把 \(V_T(t)\) 补至 \(V_T(w)\)。Lean 用两组相邻式证明同一个四式矩。写 \(a=\tau(q)^J\tau(q+2)^J\)，\(b=\tau(q+6)^J\tau(g(q))^J\)，用 \(2ab\le a^2+b^2\)。由于 \(g(q)\mid q+8\)，\(b^2\) 可用 \(\tau(q+6)^{2J}\tau(q+8)^{2J}\) 作上界。把后一组平移 6 后，六根乘积逐素数保持相等，重根仍按集合计数。\(q+8\) 允许因子 \(5\)，因此在 Euler 积中加入固定因子 \(5/4\) 的固定幂。该变动沿用原短标签、同余上筛和 \(t^{4128}\) 舍入。平移后用 \(B+6\le2B\) 和 \(1+\log(B+9)\le2(1+\log(B+3))\) 把比较还原至 \(B\)。两组固定常数可合为 \(C_1+2C_2\,2^{D_2}\)，共同指数 \(D_1+D_2\)。[除数 Euler 和](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L32589) · [六根互素步长计数](ChenSixUpper39.lean#L184) · [四式相对矩及物理块接口](QuantRowsToJoint39FourMoment.lean)

在辅助块 \(j\) 上，形式化接口取 \(B=3N\)、\(t=\lfloor Y^{2^{-j-1}}\rfloor\) 和参考截断 \(w=\text{smallCut}(B,Q)\)。候选 \(q\) 在 \(I_N\)，且 \(q\le T\)，属于原模 \(1050\) 行。接口接收大于 7 且不超过 t 的素数对六式的非整除性。模 \(150\) 的两支是 \(q\equiv11\) 时 \(g(q)=q+8\)，以及 \(q\equiv47\) 时 \(q+8\equiv5\pmod{25}\) 且 \(g(q)=(q+8)/5\equiv11\pmod{30}\)。此接口的密度与模 \(1050\) 仿射下筛所用的乘积相同。[两支与物理块接口](QuantRowsToJoint39FourMoment.lean)

## 辅助掩码和两类费用

取 \(H=\lceil C_H\log(Q+2)\rceil\) 和固定 \(b'\ge1\) 待定。令
\[
\gamma=\frac{\alpha}{2^{40}(H+b'+1)},\qquad Y=\lfloor B^\gamma\rfloor .
\]
\(f(q)\) 是右四式对 \(7<\ell\le Y\) 全粗糙的指示函数。由于这些素数均与 5 互素，第四式总用 \(q+8\) 写局部条件。这样 \(f\) 和下面的 \(U\) 只依赖右端 \(q\)，与目标 \(T\) 无关。用 \(Y^{2^{-j}}\) 分块，在第 \(j\) 块对禁素因子指示作 \(2(H+b'j)\) 阶偶截断容斥，所有块相乘得 \(U(q)\ge f(q)\)。每个模数的系数是 \(\pm1\)，展开的模数大小至多 \(Y^{4(H+b')}\)。每个模数 \(D_0\) 至多对应 \(4^{\omega(D_0)}\le D_0^2\) 个余数。因此余数类展开的系数绝对值总和 \(\ll Y^{12(H+b')}\)，并由这个实际规模与 Fourier 掩码得到
\[
\|\widehat{uU}\|_\infty\ll N^{1-\kappa}Y^{12(H+b')}\le N^{1-\kappa/2}.
\tag{2}
\]
模 1050 的额外行掩码也保持这个估计。Lean 把 \(U\) 写成命中素数的平方自由积上的原 Brun 上筛。逐块偶截断恰为 \(1\)（空块）或 \(\binom{h-1}{k}\)（命中数 \(h>0\)、秩 \(k\)）。每个模数支持上的系数绝对值逐余数恰为命中全部素因子的指示。Lean 使用官仓的较宽模数界 \(D_0\le Y^{8(H+b')}\)，每个模数至多 \(D_0\) 个余数，故总费用至多 \(Y^{16(H+b')}\)。选定的 \(\gamma\) 仍可保留 \(\kappa/2\)。`power_cutoff_log_scale` 同时给出 \(\log Y\ge (\gamma/4)\log(B+3)\) 的取整后下界。[逐余数 Fourier 掩码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L19055) · [精确支撑](QuantRowsToJoint39Auxiliary.lean#L142) · [幂次掩码](QuantRowsToJoint39Auxiliary.lean#L412)

点态使用以下带方向的下筛。这里 \(p+q=T\)，下标表示直接代入。
\[
\begin{aligned}
\nu_p\nu_qf_q \ge {}
&m_pm_q f_q+u_p\nu_q f_q+m_pu_qU_q\\
&-v_p\nu_qf_q-m_pv_qf_q-m_p|u_q|(U_q-f_q).
\end{aligned}
\tag{3}
\]
前两次替换用非负因子 \(\nu_q f_q\) 与 \(m_p f_q\) 乘原点态下界。最后一步用 \(u_q(f_q-U_q)\ge-|u_q|(U_q-f_q)\)。两项原 debit 都乘真实 \(f\)。[已验点态比较](QuantRowsToJoint39Moment.lean#L361)

先付原 debit。对任一收费方向，原来的 tolerance-envelope 按最低占用的旧块切片。本身两式已经 \(w\)-clean 的项费用为 \(\delta_Q\)，其余块 \(j\) 的费用系数至多
\[
\frac{(2j+3)^2}{2^{2b(Q+j+1)}} .
\]
收费位置的两式在旧块底部 \(t_j=\lfloor w^{2^{-j-1}}\rfloor\) 均 clean，伙伴两式已有 \(w\)-clean，附加两式已有 \(Y\)-clean。故应用 (1) 时取 \(t=\min(Y,t_j)\)，好项取 \(t=Y\)。对数比至多 \(C\gamma^{-1}2^{j+1}\)，原点态除数矩的指数固定。取底秩 \(b>D_J+3\)，逐层相加，两项原 debit 的非平方部分为
\[
O\big(BL^2V_T(w)\operatorname{poly}(Q)\gamma^{-D_J}(\delta_Q+2^{-Q})\big).
\tag{4}
\]
平方部分乘伙伴权后用 \(O_Q(L^2(B/z+\sqrt B))\)，因 \(z\ge B^{1/16}\) 所以 \(o(BL^2V_T(w))\)。[原占用块点态收费](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L33670) · [已验双截断相对收费](QuantRowsToJoint39Debit.lean#L20)

再付 \(U-f\)。原 \(u\) 有点态控制
\[
|u(q)|\ll \operatorname{poly}(Q)L\,\tau(q)^6\tau(q+2)^6.
\tag{5}
\]
在原 envelope 中，任何空块的 raising 差项严格为零。每个非空块的差项至多 \(2\tau(q)\)，而非空块数至多 \(\omega(q)\le\tau(q)\)，所以单 envelope 至多 \(3\tau(q)^2\)。原 raw 的主行、强制行、切换行分别以已验的单行除数界控制，标记素数个数和 switched-count 都至多对应的 \(\tau\)。原 core 由其 scalar 和 \(16C_Q^3L\) 倍 tolerance-envelope-divisorMoment 所控制，且 \(\delta_Q\le1\)。Lean 保留了更强的四次点态式 \( |u(q)|\le (8+149C_Q^3)L\,[\tau(q)\tau(q+2)]^4\)。[raw 的点态逐项界](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L35368) · [core 的点态支配](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L36493) · [已验实际点态式](QuantRowsToJoint39RawBound.lean#L136)

若 \(U_q-f_q>0\)，最低占用的辅助块 \(j\) 命中至少 \(2(H+b'j)+1\) 个不同素因子。令 \(D(q)=\tau(q)\tau(q+2)\tau(q+6)\tau(g(q))\)。偶截断乘积 \(\le D(q)\)，且 \(D(q)\ge2^{2(H+b'j)+1}\)，所以 \(U_q-f_q\le 2^{-2(H+b'j)}D(q)^2\)。六式在 \(t=\lfloor Y^{2^{-j-1}}\rfloor\) 以下都 clean。用 (1)、(5) 后把 \(b'\) 固定大于辅助矩比值指数，求和得
\[
\sum_{p+q=T}m_p|u_q|(U_q-f_q)
\ll BL^2 V_T(w)\operatorname{poly}(Q)\gamma^{-D_*}2^{-2H}.
\tag{6}
\]
Lean 的 `relative_upper_debit_actual` 直接接实际 \(m,u\)，在 \(D+1\le 2b'\) 时给几何系数 \(2(2/\zeta)^D/2^{2H}\)，其中可取 \(\zeta=\gamma/4\)。左两式在 \(w\) 的 clean 条件由实际 \(m\) 的支撑给出。选择 \(C_H\) 足够大时，(4) 与 (6) 的系数均为 \(o(\alpha^4)\) 当 \(Q\to\infty\)。因为 \(\gamma^{-1}=O(Q^3\log(Q+2))\)，前者有指数 rank 误差，后者有可任意加大幂次的 \(2^{-2H}\)。先固定 \(b,b',C_H\)，再选大 \(Q\)，这些余量都与 \(X\) 无关。[已验实际相对费用](QuantRowsToJoint39Auxiliary.lean#L716)

## 回到原窗

在 (3) 的主项中可以把 \(f\) 进一步缩到所有六式 \(w\)-clean。因此主项 \(\gg\alpha^4 BL^2V_T(w)\)。固定合格 \(Q\) 使两类费用至多其一半。两项带正负号的 Fourier 余项分别是 \(u*(\nu f)\) 与 \(m*(uU)\)，各自加指定行的掩码。其 \(\ell^2\) 伙伴分别 \(\ll L\sqrt N\) 与 \(\ll G_Q L\sqrt N\)，并由 (2) 和普通 Parseval 给卷积平方和 \(O(N^{3-\kappa}L^2)\)。取充分小的固定常数乘 \(N L^2/(1+\log B)^6\) 作误差阈值，超过者有 \(O(N^{1-\kappa/2})\) 个。可能的模 1050 行数固定，可合并它们的例外。好目标的真加权卷积 \(\gg N L^2V_T(w)\)，每个真 \(q\) 至多贡献 \(L^2\)。

于是 \(q+6,g(q)\) 的素因子都大于 \(Y\)，数量分别 \(\le\log(B+8)/\log(Y+1)\le2/\gamma\)。这一步直接使用真陈权支撑与精确加法。所得上界为固定 \(K\)，离 \(q+6\) 真素且 \(\Omega(q+8)\le2\) 尚有显著距离。升级到这两个最终条件需要超出目前固定低秩掩码与相对矩可用范围的实在算术输入。

若直接把 \(f(q)\) 换成平移后的真素数权，并用该权的一点 Fourier 近似再次替换，就会出现同一变量上的误差乘积 \(u(q)e_6(q+6)\)。分别的一点 Fourier 上界不控制其指定移位。例如在 \(N=2^h\) 个连续位置上取 Rudin–Shapiro 符号 \(s\)，另把同一符号串平移 6 得 \(s_6\)。递推 \(P_{h+1}=P_h+z^{2^h}Q_h\)、\(Q_{h+1}=P_h-z^{2^h}Q_h\)，从 \(P_0=Q_0=1\) 出发，由 \(|P_{h+1}|^2+|Q_{h+1}|^2=2(|P_h|^2+|Q_h|^2)\) 知两串 Fourier 范数均至多 \(\sqrt{2N}\)。然而 \(\sum_q s(q)s_6(q+6)=N\)。在真权问题中需加入控制这种同变量乘积的估计。上一节的扩展依靠 \(U\) 的小模数展开，因此只支付平方平均能控制的两个加法卷积。
