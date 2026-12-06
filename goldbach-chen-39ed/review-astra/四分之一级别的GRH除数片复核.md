# Dirichlet GRH 下四分之一级别的除数片

2026 年 12 月 3 日。固定相容轮 \(W,b\)、宏观左窗和 \(0<\theta<\kappa<1/4\)。用项目的 Dirichlet GRH，原稿对真素左权 \(F=\mathbf1_{I_L}\mathbf1_{5w-2\ {\rm prime}}\sum_{X^\theta<d\le X^\kappa,\,d\mid w}\mu(d)\) 的全频率幂次节省成立。保留主弧上相容行的实际个数后，可取每个固定 \(\sigma<\min(1/4-\kappa,\theta/2)\)、\(\sigma>0\)，得到 \(\|\widehat F\|_\infty\ll X^{1-\sigma}\)。项目提交 \(\mathtt{51accf7d}\) 在第 56 行将 \(\mathtt{LFunction\_eq\_zero\_re}\) 代入 \(\mathtt{GrhProgressionError}\)，使所有正模数与所有约化类共用一个前缀误差常数。Baker–Harman 引理和以下全频率推导在这次复核中按纸面使用。[队长原稿第 3–20 行](../Chen39GrhDivisorBand.md#L10) · [官仓的实际调用](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/51accf7d3b274610843de61a60e002ca42c67176/lean/Conjectures/Goldbach/RedTeamBCircleSignedMiss.lean#L56) · [进程前缀的完整量词](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/51accf7d3b274610843de61a60e002ca42c67176/lean/Conjectures/Goldbach/GrhProgressionError.lean#L3897)

## 异常有理点与物理平均

把 Dirichlet 截点统一取为 \(H=\lceil C_W\sqrt X\rceil\)，其中 \(H\) 至少是物理左窗上端的平方根。这样同一个既约 \(h/q\) 在所有分部求和前缀 \(x\) 上均满足 \(|\beta|\le 1/(qH)\le x^{-1/2}\)。引理 12 的两个误差 \(\sqrt{xq}\) 和 \(x\sqrt{q|\beta|}\) 都是 \(O_W(X^{3/4})\)。取差、去素幂并除回 \(\log p\) 仅改变对数幂。第 28 行的 \(q\le\sqrt X\) 在这项统一选择下准确写作 \(q\ll_W\sqrt X\)，第 34 行已允许该调整。[原稿第 26–36 行](../Chen39GrhDivisorBand.md#L28) · [Baker–Harman 引理 12](https://doi.org/10.1112/jlms/s2-25.2.201) · [Heath-Brown–Puchta 第 560 页所用原式](https://backoffice.biblio.ugent.be/download/596692/598848#page=26)

需另估的项满足 \(q\ll X^{1/4}\) 及 \(|\beta|\ll X^{-3/4}/q\)。两个候选 \(m_0h/q-j/d\) 若在圆周上不同，距离至少为 \(1/(dd'qq')\)。其到 \(\alpha\) 的两份距离乘 \(dd'qq'\)，合计至多 \(O_W(dd'(q+q')X^{-3/4})=O_W(X^{2\kappa-1/2})=o(1)\)。所以至多有一个候选 \(A/s\)，且 \(s\ll X^{\kappa+1/4}\)。同一候选的每个实际标签均满足 \(m_0|\beta|=\|\alpha-A/s\|_{\mathbb T}\)，包括跨过 0 的弧。[候选及小弧界](../Chen39GrhDivisorBand.md#L36)

记 \(t_j=\operatorname{den}(A/s+j/d)\)。对产生此候选的 \(j\)，有 \(t_j=q/(q,m_0)\)，故 \(1/q\le1/t_j\)。完整物理平均的 \(m_0d\) 个 \(j\) 将每个 \(j\bmod d\) 重复 \(m_0\) 次。补全非负项后，用到的平均有精确式

$$
\frac1d\sum_{j\bmod d}\frac1{t_j}
=\frac1{[s,d]}\prod_{\ell\mid d,\,\ell^2\nmid s}(2-1/\ell).
$$

对平方自由 \(d\)，若 \(\ell\mid d,\ \ell^2\nmid s\)，公分母 \([s,d]\) 中的 \(\ell\) 恰在一个 \(j\bmod\ell\) 处消去。若 \(\ell^2\mid s\)，则该素因子保留。对 \(d\) 求和用 \(\sum_{d\le D}(s,d)/d\le\tau(s)(1+\log D)\)，所以小弧异常项为 \(O_W(X^{1+o(1)}/Q)\)，普通项为 \(O_W(DX^{3/4+o(1)})\)。我另用整数 \(\gcd\) 验算了所有平方自由 \(d\le52,\ s\le58,\ 0\le A<s,\ (A,s)=1\) 的 32,896 个精确平均。

## 主弧的 \(\varphi(e)\) 与一致尾界

置 \(g=(d,r),\, e=d/g\)。由 \(5\mid W,\ (b,W)=1\) 及 \(d\) 平方自由，\((e,m_0r)=1\)。每个可行 \(c\bmod r\) 通过 \(w\equiv0\bmod e\) 唯一提升到 \(i\bmod re\)，且 \(p\equiv-2\bmod e\) 为单位。以 \(p\) 积分时每行的分母正是 \(\varphi(m_0r)\varphi(e)\)。每个 \(d\) 至多有 \(r\) 行，在 \(|\xi|\le Q/(rX)\) 上误差乘数至多 \(r(1+X|\xi|)\le 2Q\)。所以实际素数进程总余项为 \(O_W(DQ\sqrt X\,(\log X)^{O(1)})\)。例如 \(W=210,b=17,d=143,r=187\) 给 \(g=11,e=13\)。17 个满足 \(g\mid w\) 的类中有 16 个可行，各提升一次，\(\varphi(m_0re)/\varphi(m_0r)=12\)。[物理进程与归一](../Chen39GrhDivisorBand.md#L44)

在 RH 下，分部求和给出 \(\sum_{j\le t}\mu(j)/j=O_\epsilon(t^{-1/2+\epsilon})\)。卷积因子在 \(\ell\mid N\) 的素幂上为 \(\ell^{-k}\)，在 \(\ell\nmid N\) 时为 \(-\ell^{-k}/(\ell-1)\)。因此 \(\sum_j|h_N(j)|j^{1/2-\epsilon}\ll_\epsilon N^\epsilon\)，进而 \(|S_N(t)|\ll_\epsilon N^\epsilon t^{-1/2+\epsilon}\)，一致于 \(t\ge1,N\ge1\)。这覆盖两个真实截点和 \(N=m_0r\)。[原稿第 54 行](../Chen39GrhDivisorBand.md#L54) · [Soundararajan 的 RH 下 Möbius 界](https://arxiv.org/abs/0705.0723)

还可在原稿第 52 行保留 \(g\mid b+Wc\) 的限制。因为 \(g\mid r\) 且 \(W\) 在模 \(g\) 下可逆，可行类至多 \(r/g\) 个。因此 \(|b_{r,a}(g)|\le r/(g\varphi(m_0r))\ll_W X^{o(1)}/g\)。两端尾界乘上此系数后，对 \(g\mid\operatorname{rad}(r)\) 只需 \(\sum g^{-1/2-\epsilon}\le\tau(r)=X^{o(1)}\)。主项便为 \(O_W(X^{1-\theta/2+o(1)})\)。取 \(Q=X^{\theta/2}\)，与小弧及进程余项合并即得页首的 \(\sigma\) 范围。[可行类的原系数](../Chen39GrhDivisorBand.md#L46)

具体的 \((\theta,\kappa,\lambda)=(.150,.240,.020)\) 沿用原参数即可。取 \(\sigma=.009,\eta=.010\)，用同一实际有号 \(C\) 及互异目标的 Bessel 界，相对 \(|E|X\) 的费用为 \(O(X^{-.004}\sqrt{1+\log\log X})\)。若按目标集大小另选 \(\sigma<.010\)，此例覆盖每个固定 \(0<\eta<.020\)。在 \(\kappa=1/4\) 处，普通项 \(DX^{3/4}\) 已达 \(X\)，候选间隔也失去严格余量。原题真表示的下界仍取决于剩余有号项。[原目标集与真实右权](../Chen39GrhDivisorBand.md#L14)
