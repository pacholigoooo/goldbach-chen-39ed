# 原窗中右二阶 Mangoldt 权为零的真陈素数对

## 定理

存在固定常数 \(\beta,c,\rho,\delta,K>0\)。对所有充分大的 \(X\)，在原窗
\[
\mathcal W_X=\{n:X+\lfloor X/2\rfloor+1\le n\le 2X,\ n\equiv4\pmod6\}
\]
中，除至多 \(16X^{1-\delta}\) 个 \(n\) 外，每个目标至少有
\[
K\,B_X,\qquad
B_X=\frac{X}{(1+\log(3X+1))^4\log(\lfloor c\log X\rfloor+2)^6}
\]
个不同的右端 \(q\)，满足以下条件。

1. \(p=n-q\) 与 \(q\) 都是真陈素数，均在 \((\lfloor3X/5\rfloor,2\lfloor3X/5\rfloor]\)。\(q\equiv5\pmod6\)。\(p,p+2,q,q+2\) 均避开不超过 \(\lfloor3X/5\rfloor^\beta\) 的素因子。
2. \(q+6\) 和 \(\operatorname{stripFive}(q+8)\) 都避开不超过 \(z=\lfloor c\log X\rfloor\) 的素因子。六因子乘积 \(p(p+2)q(q+2)(q+6)(q+8)\) 平方自由。
3. 有素数 \(r\in(X^\rho,X^{2\rho}]\) 与 \(s\in(X^{3\rho},X^{4\rho}]\) 同时整除 \(q+6\)。于是 \(\Lambda_2(q+6)=0\)，从而 \(\Lambda_2(q+6)\Lambda_2(q+8)=0\)。

这里 \(\Lambda_2\) 是官仓用 \(\Lambda(t)\log t+\sum_{a\mid t}\Lambda(a)\Lambda(t/a)\) 定义的权。该构造用真 Chen 表示给出与原窗下界同数量级的见证。原窗其余右端的权重仍需独立估计。本节以下为纸面汇总，CRT、标记重数与零权三个有限命题有配套 Lean 证明。[原权定义](../goldbach-chen-39ed/Chen39SymmetricSquareSieve.lean#L13) · [有限 Lean 证书](Chen39RightWeightZero.lean)

## 同一尺度的行下界

取已验证的粗糙真 Chen 单行定理所给的 \(\beta,\kappa,C_0\)，设 \(\theta=\min(\kappa/8,1/64)\)、\(\rho=\theta/16\)。令 \(N=\lfloor3X/5\rfloor\)、\(D=\operatorname{rowModulus}(z)\)。固定足够小的 \(c>0\)，使 \(D\le X^{\theta/2}\) 对所有充分大的 \(X\) 成立。可同时取 \(X\) 足够大使 \(150\le z<X^\rho\)。已验的模数比较把 \(d\le X^\theta\) 转为 \(d\le N^{1/32}\)，且 \(\mathcal W_X\) 整体落在单行定理的目标盒中。[粗糙单行计数](ChenRoughQuantitativeBox39.lean#L286) · [模数增长](../goldbach-chen-39ed/ChenNearRightRows.lean#L97) · [尺度与原窗](ChenPowerRows.lean#L36)

令 \(\mathcal P_X,\mathcal Q_X\) 分别为 \((X^\rho,X^{2\rho}]\)、\((X^{3\rho},X^{4\rho}]\) 中的素数。对每个 \((r,s)\in\mathcal P_X\times\mathcal Q_X\)，置 \(d=D r s\)。有 \(d\le X^{\theta/2+6\rho}=X^{7\theta/8}\le X^\theta\)。每个 \(d\) 有至多 \(d^2\) 条可容行。逐行例外各至多 \(16d^2N^{1-3\kappa/2}\)，所以对固定标签对，所有行的例外并集至多
\[
16d^4N^{1-3\kappa/2}\le16X^{1-\kappa}.
\]
再对全部标签对取并集，个数至多 \(16X^{1-\kappa+6\rho}\le16X^{1-\kappa/2}\)。这一步在选择 \(n\) 之前完成，故之后可以根据 \(n\) 选行。[已验的逐行并集界](../goldbach-chen-39ed/ChenNearRightAbundance.lean#L44)

固定非例外 \(n\)。分别从两带删除整除 \(n+6\) 或 \(n+8\) 的素数。每个数至多 \(X^2\)，大于 \(X^\rho\) 的不同素因子之积整除该数，故至多 \(2/\rho\) 个。每带损失的倒数和因此至多 \(4X^{-\rho}/\rho\)。Mertens 素数倒数和公式给两带的倒数和分别趋于 \(\log 2\) 与 \(\log(4/3)\)。删去以后，每带仍有统一正的倒数和。[素数倒数和定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskdd261e94b6e5103ded88278b.lean#L516)

## 强制六移位含两个素因子

对余下的 \(r,s\)，以及每个基础右余数 \(b\in\operatorname{rightRows}(z,n)\)，施加
\[
q\equiv b\pmod D,\qquad q\equiv-6\pmod {rs}.
\]
由于 \(r,s>z\ge150\)，\(D\) 与 \(rs\) 互素。模 \(D\) 的可容性由原右余数证书保证。模 \(r\) 或 \(s\)，两个右锚点的剩余类为 \(-6,-4\)，两个左锚点的剩余类为 \(n+6,n+8\)。两标签均大于 \(7\) 且在本目标上避开后二数的素因子，所以这条提升后的行可容。其真实见证保留原来的轮筛和四锚点粗糙性。[提升行 Lean 定理](Chen39RightWeightZero.lean#L86) · [基础行证书](../goldbach-chen-39ed/fast-sol/ChenNearRowCRT.lean#L205)

因此每个提升行至少有 \(C_0 N/(D r s\,\operatorname{scaleLog}(N)^4)\) 个真 Chen 对。固定 \(r,s\) 后，不同 \(b\) 的右端互不重叠。基础行数至少是常数倍的 \(D/\log(z+2)^6\)。利用 \(N\ge X/3\) 和 \(\operatorname{scaleLog}(N)\le\operatorname{scaleLog}(X)\)，得到依赖于标签对的下界
\[
\#\{q\ \text{满足原粗糙条件且}\ rs\mid q+6\}\ \gg\ \frac{B_X}{rs}.
\]
在本目标余下的两带上求和，两个统一正的倒数和给 \(\gg B_X\) 个带标签见证。每个 \(q+6\le X^2\)，且两个标签均超过 \(X^\rho\)，所以任何 \(q\) 至多承载 \((2/\rho)^2\) 对标签。去重后仍有 \(\gg B_X\) 个右端。[基础行数](../goldbach-chen-39ed/fast-sol/ChenNearRowDensity.lean#L11) · [标签重数 Lean 定理](Chen39RightWeightZero.lean#L172)

## 平方自由与零权

上述右端都属于原来的粗糙见证集合。逐个 \(n\) 扣掉 \(o(B_X)\) 个不满足两个右移位平方自由性的 \(q\)，再扣掉 \(O_\beta(X^{1-\beta/2})=o(B_X)\) 个存在跨边共有素因子或其他平方因子的 \(q\)。两项扣减都对该尺度上的每个目标一致，故无需增加目标例外集。第一项使用原平方尾和对数分母比较，第二项使用已验的六因子扣减界。[平方尾与扣减](ChenNearRightSquarefreeLogCount.lean#L54) · [分母比较](ChenNearRightRoughLogCount.lean#L63) · [全积扣减界](ChenNearRightProductSquarefree.lean#L170)

剩下的 \(q+6\) 平方自由并且 \(rs\mid q+6\)。已有 \(q>N\ge X/3\) 和 \(rs\le X^{6\rho}\)，故 \(q+6>rs\) 对充分大的 \(X\) 成立。因此它至少有三个素因子。正的 \(\Lambda_2\) 在平方自由数上只支持至多两个素因子，故这里权重为零。[零权 Lean 定理](Chen39RightWeightZero.lean#L26)

这些见证还具有非平凡的加权锚点质量。对每个保留右端，\(\Lambda(p)\Lambda(q)\Lambda_2(p+2)\Lambda_2(q+2)\gg_\beta(\log X)^6\)。其中 \(p,q\asymp X\) 为素数，\(p+2,q+2\) 的每个素因子均至少为 \(N^\beta\)，而平方自由的素数和半素数的 \(\Lambda_2\) 分别是 \((\log r)^2\) 和 \(2\log r\log s\)。故零右权子族的四锚点总质量 \(\gg X(\log X)^2/(\log\log X)^6\)。同一目标还可按 \(\mu(q+6)=\pm1\) 分成两类，其中至少一类保留一半上述右端并继续全为零权。该符号可能随目标变化。[二阶权的半素数计算](Chen39SmallCofactorSupport.lean#L36)

若原小因子预算使用 \(\log Y\le \log X/(1+\log\log X)^7\)，则 \(Y<X^\rho\) 且 \(X^{4\rho}<\sqrt X/Y\) 对所有充分大的 \(X\) 成立。两个强制标签确实落在这两个截点之间。构造允许六移位余因子还有其他较小素因子。小端和高端的现有上界从右权为正的见证出发，因此这些上界无法从零权见证恢复任何正质量。[小端预算接口](../goldbach-chen-39ed/Chen39SmallCofactorEstimate.lean) · [高端截点](../goldbach-chen-39ed/fast-sol/ChenHighBandAsymptotic.lean#L12)
