# 39ed 同一右端的符号估计

本轮给出了两类原标记下的无条件片段界，并把新工具库的素模逆元界接到了 \(ab-dm=2\) 的无点权计数。原目标仍缺在同一个 \(q\) 上、保留真陈条件的带符号下尾。下文 \(p=n-q,\ r=q+6\)，\(D=\lfloor X^{1/3}\rfloor\)，\(c(d)=-\mu(d)\log d\)。\(S_D(r),L_D(r)\) 分别为 \(d\le D,d>D\) 的除数和，\(\Gamma_n(q)\) 是 \(p,q\) 为陈素数且 \(\Omega(q+8)\le2\) 的原标记。

## 保留原标记的已编译估计

- 若 \(n\equiv4\bmod6\)、\(n>4\)，除 \(q=3\) 或 \(p=3\) 外，两个素数加数都为 \(5\bmod6\)。此时 \(r\equiv5\bmod6\)，所以 \(r\) 为非素素数幂时，至少是三次幂。总污染至多 \((25\log4+6)(n+6)^{1/3}\)，证明使用 \(\theta(Y^{1/3})+\sum_{k\ge4}\theta(Y^{1/k})\) 的上界。因而只要对任意一个固定 \(\beta>1/3\) 控制低尾 \(L_n\le-S_n+X^\beta\) 到 \(O(X^{1-\delta})\)，即可推出冻结题。取 \(\beta<1\) 才与预期近线性主项相容。原冻结类型已直接赋型。[立方根界与低尾蕴含](Chen39MarkedPowerDebit.lean)
- 若 \(r=s\ell\)、\(1<s<\ell\)、\(\ell>D\) 且 \(\ell\) 是素数，则 \(S_D(s\ell)=S_D(s)\)，\(L_D(s\ell)=-S_D(s)\)。当 \(s\le D\) 时，精确得到 \(S_D(s\ell)=\Lambda(s)\)、\(L_D(s\ell)=-\Lambda(s)\le0\)。这段复合项可以在长短项合并时直接抵掉，乘任何非负的逐点陈权或因子权仍成立。对 \(r\asymp X\)、\(D\asymp X^{1/3}\)，它包括 \(\ell\) 大于 \(D\) 且至少为 \(r/D\) 的真大素因子和非单位小商。\(s=1\) 的真素数质量需要保留。[大素因子精确抵消](Chen39LargePrimeComplement.lean)
- 若 \(d\mid r\) 且 \((d,n+6)>1\)，因为 \(p\) 为素数，该公因子只能是 \(p\)，从而 \(p\mid d,\ p\mid n+6\)。对 \(p\ge H,\ H^2>n+6\) 的整片，至多有一个 \(q\) 的内和非空，每条内和至多 \(\lfloor(n+6)/H\rfloor\) 项。任意除数带及 \(|w(q)|\le W\) 下，绝对值至多 \(W\lfloor(n+6)/H\rfloor\log(n+6)\)。所以 \(p\ge cX\) 的主体区间中，这一整片可以带原标记按 \(O_c(W\log X)\) 支付。[非互素行的实际签名界](Chen39PrimitiveDivisorRows.lean)

正阈值方法还隐含真库存。若在某个尺度至少有一个目标的原分割和大于 \(X^\beta\)、\(\beta>1/3\)，扣掉立方根界后，该目标本身就需要 \(\gg X^\beta/\log X\) 个不同的真右端 \(q\le2X\)，因为每个真端点权至多 \(\log(2X+6)\)。不同参数行或不同目标中的证据不能替代同一 \(q\) 的条件。队长的三端双曲线权在同一 \(q\) 上成立，误差 \(O(X^{3/4}\log^8X)\) 来自全部替换，故立方根改进仅降低原陈硬标记法的阈值。若采用全部替换的较强主项路线，例如可要求主项 \(\gg X/\log^B X\)，它才能自动超过双曲线替换误差。[三端双曲线误差](../Chen39HyperbolaWeights.lean#L416) · [已编译的真实分割](Chen39MarkedDivisorAudit.lean)

新工具库的 `WindowCorrectionKit.window_correction_le` 给任意 \(W\subset[0,n]\) 的两个裸素权的 \(4\sqrt n\,\log^2n\) 修正，只有 \(\Lambda(b)\Lambda(n-b)\) 与其素数支撑版。这一公式可核对裸权污染。带三个陈条件的整体替换采用上面的三端界。[两权修正的精确类型](https://github.com/Crescent12138/goldbach-grh-circle-toolkit/blob/abdda3780ed7657711ed5c21c5bdd15fc70119ed/lean/GoldbachCircleToolkit/WindowCorrectionKit.lean#L52-L60)

## 把长项符号移到互补除数

逐点有 \(-\mu(r)\Lambda(r)=1_{\mathbb P}(r)\log r\)。在同一个 \(\Gamma_n(q)\) 下，乘 \(-\mu(r)\) 可以精确排除非一次素数幂。若 \(r\) 平方自由，\(m=r/d\) 且 \(\mu(r)\mu(d)=\mu(m)\)，所以

\[
  -\mu(r)L_D(r)
   =1_{\mathrm{sf}}(r)\sum_{\substack{m\mid r\\D<r/m}}\mu(m)\log(r/m).
\]

在 \(r>D\) 时，右侧的 \(m=1\) 项是 \(1_{\mathrm{sf}}(r)\log r\)。把长短重新合并，记

\[
P_n=\sum_{\substack{q\in\mathcal A_n\\r\ \mathrm{sf}}}\log r,\qquad
R_n=\sum_{\substack{q\in\mathcal A_n\\r\ \mathrm{sf}}}
\sum_{\substack{m\mid r\\m\ge2}}\mu(m)\log(r/m),
\]

\(P_n+R_n>0\) 与冻结表示等价，因此这一写法的下尾阈值可以取零。即使已经有平方自由正库存 \(P_n\)，仍需 \(R_n>-P_n\) 在幂次例外外成立。它准确标出了还需支付的带符号余项。对长支路若将 \(m=\ell k\) 按最小素因子 \(\ell\) 拆开，条件 \(\ell>\sqrt{r/D}\) 强制 \(k=1\)，这一段每项明确等于 \(-\log(r/\ell)\)。当 \(\ell\le\sqrt{r/D}\) 时，内层仍带 \(\mu(k)\) 和逐目标标记。[互补符号和零阈值等价的 Lean 证明](Chen39MobiusCofactorSign.lean)

## 双曲线权和三个不同的范数

在 \(q+8=ab\)、\(a\le b\) 的因子支路，\(r=ab-2=dm\)。固定 \(a,m\) 时解沿 \(d=d_0+at,\ b=b_0+mt\) 变化。此处实际内和包含 \(\mu(d_0+at)\log(d_0+at)\Lambda(b_0+mt)\) 和两个随同一 \(t\) 变化的陈标记。固定 \(a\) 并仅保留 \(b\) 的素数权时，可用 \(b\equiv2a^{-1}\bmod d\) 和 BV，范围是 \(6d\le(X/a)^\sigma\)，其中 \(\sigma<1/2\)。覆盖 \(D\asymp X^{1/3}\) 要求 \(a\asymp X^\alpha\) 时 \((1-\alpha)\sigma>1/3\)，故 \(\alpha<1/3\)。三个陈条件一起展开后，仅右侧另一因子 \(a_2\mid(q+2)\) 就把 \(b\) 的模数提到 \(6a_2d\)。在 \(d\asymp X^{1/3}\) 且 \(a_2\ge X^{1/6}\) 时已跨过 \(X^{1/2}\)。[全标记转置、普通短主项和 Type-II 余项](Chen39MarkedTypeII.md)

### 固定 \(a\) 的中心化 Gram

对一段共同的 \(b\) 区间 \(I\)，记 \(\beta_n(b)=\Lambda(b)1_{\mathrm{Chen}(ab-8)}1_{\mathrm{Chen}(n+8-ab)}\)；因子权也可纳入此函数。写

\[
v_d(b)=1_{\{ab\equiv2\bmod d\}}-\frac{1_{(b,d)=1}}{\varphi(d)},\qquad
\eta_d=-\mu(d)\log d .
\]

固定 \(a\)、\(d,e\) 均为奇数且 \((a,de)=1\)，令 \(g=(d,e),\ l=[d,e]\)。由单位剩余类计数，对于任意连续整数区间 \(I\) 有

\[
  \sum_{b\in I}v_d(b)v_e(b)=
  \frac{|I|}{l}\left(1-\frac1{\varphi(g)}\right)+O(1).
\]

四项的完整周期主系数依次为 \(1/l,\ 1/(l\varphi(g)),\ 1/(l\varphi(g)),\ 1/(l\varphi(g))\)，第二、三项做减法。短周期误差用包含排除，\(\tau(k)\le\varphi(k)\) 对奇 \(k\) 保证 \(O(1)\) 一致。因而互素非对角的主项严格消失，并可在工具库的跨模 Cauchy 中把真实 \(\beta_n\) 整体留在外层 \(\|\beta_n\|_2\)。对 \(D<d\le2D\)，由 \(\sum_{d,e}(d,e)/(de)\ll\log(2D)\) 得实际保权的粗界

\[
\left|\sum_{b\in I}\beta_n(b)\sum_{D<d\le 2D,\ (a,d)=1,\ 2\nmid d}
 \eta_d v_d(b)\right|^2
 \ll\|\beta_n\|_2^2\,(|I|\log(2D)+D^2)\log^2(2X).
\]

对角仍有 \( |I|(1-1/\varphi(d))/d\) 主项，普通 Chen 上筛只给对数稀疏。这个二范数在现有输入下不能在所需主项量级给出幂次下尾。若取交叉的两模并让 \(a\) 走动，反演核的模数是 \(l=[d,e]\)，一般为合数；零联合频率仍保留上述共享因子。模 \(l\) 中低公因数的 \(d,e\asymp X^{1/3}\) 通常使 \(l\asymp X^{2/3}\)，而 \(a\) 的长度最多 \(O(X^{1/2})\)，即使存在同指数的合数版，也卡在 \(l^{3/4}\) 的边界。[跨模 Cauchy 原式](https://github.com/Crescent12138/goldbach-grh-circle-toolkit/blob/abdda3780ed7657711ed5c21c5bdd15fc70119ed/lean/GoldbachCircleToolkit/WeilDispersionKit.lean#L863-L877)

一个能支付幂次误差的保权片段是两两互素的子块 \(\mathcal D\subset(D,2D]\)，令 \(K=\#\mathcal D\)，\(B=|I|\)。互素非对角只剩 \(O(1)\)，对角和为 \(O(BK/D)\)，因此完整的中心化残差满足

\[
\left|\sum_{b\in I}\beta_n(b)\sum_{d\in\mathcal D}\eta_d v_d(b)\right|
\ll\|\beta_n\|_2\,\log(2D)\left(\sqrt{BK/D}+K\right).
\]

例如取 \(D\asymp X^{1/3}\)、\(a\le X^{1/3-\epsilon}\)、\(B\asymp X/a\)，并取长度 \(O(DX^{-\epsilon})\) 的奇素数模子块，代入真实 \(|\beta_n(b)|\le O(\log X)\) 给 \(O(BX^{-\epsilon/2}\log^2 X)\)。这项结论保留同一 \(b\) 的 Mangoldt 权和两个真陈标记。比较项仍是实际的单位类加权和 \(\sum_{b\in I,(b,d)=1}\beta_n(b)/\varphi(d)\)，完整长支路和对角稠密块尚未获得相同节省。

### 真素模 \(a\) 上可支付的矩形误差

工具库提交 `abdda3780ed7657711ed5c21c5bdd15fc70119ed` 在素模 \(a\) 证明的扭曲非完全逆元和界为
\(2^{1/4}(2L/a^{1/4}+a^{3/4}(1+\log a))\)，无零点假设。对偶数常量 \(-2\) 且奇素 \(a\)，裸等式的投影 \(dm\equiv-2\bmod a\) 可直接用工具。先从两个整数区间 \(I,J\) 各剥掉完整模 \(a\) 周期，它们对以单位类平均为中心的差值贡献为零。对余下长度都小于 \(a\) 的片段，将 \(J\) 指标作模 \(a\) Fourier 展开。非零频率 \(\ell\) 的逆元参数为 \(-2\ell\ne0\)，步长 \(1\)，实扭曲取 \(0\)。利用区间指标的归一化 Fourier \(\ell^1\) 范数 \(O(1+\log a)\) 得纸面推导

\[
\#\{(d,m)\in I\times J:dm\equiv-2\bmod a\}
=\frac{\# I^\times\,\# J^\times}{a-1}+O(a^{3/4}(1+\log a)^2),
\qquad I^\times=\{d\in I:a\nmid d\}.
\]

因此每个 \(a\le C\sqrt X\) 取一个这样的矩形，或取对数个矩形，合计误差分别是 \(O(X^{7/8}\log^2 X)\) 或再乘相应的对数因子。外层任意选素数 \(a\) 和乘只依赖 \(a\) 或矩形的系数均可，误差乘系数上界。这一正负误差界控制的是不带内点权的纤维密度。[素模上界的完整类型](https://github.com/Crescent12138/goldbach-grh-circle-toolkit/blob/abdda3780ed7657711ed5c21c5bdd15fc70119ed/lean/GoldbachCircleToolkit/WeilDispersionKit.lean#L808-L824)

同一裸估计可保留主体乘积窗 \(X\le L_a\le dm\le U_a\le C X\)、\(a^2\le dm+2\) 和任意固定 \(d,m\) 区间。令 \(\rho=X^{-1/16}\)，按比例 \(1+\rho\) 细分 \(d\)，对每个小段取在乘积窗内的最大共同 \(m\) 区间。每个 \(a\) 至多 \(O(\rho^{-1}\log X)\) 个矩形，合计完成误差 \(O(X^{15/16}\log^3 X)\)。内外近似的差只落在两条宽 \(O(\rho X)\) 的乘积边界；对同余纤维每段至多 \(O_\epsilon(X^\epsilon(\rho X/a+1))\) 个整数因子对。单位类模型对边界利用同一普通因子数估计，再除以 \(a-1\)。求和得双方边界误差 \(O_\epsilon(X^{15/16+\epsilon})\)。此处使用整数的 \(\tau(r)\ll_\epsilon r^\epsilon\)，且矩形系数在所用的每个格内必须恒定。

实际点权含 \(\Lambda((dm+2)/a)\)、\(\mu(d)\log d\) 和 \(q=dm-6\) 以及 \(n-q\) 的陈权。若要用相同完成，整模格上的延拓 \(W_a(x,y)\) 必须有可支付的非零 \(y\) 频率 Fourier \(\ell^1\) 范数。单格误差直接是 \(O(a^{3/4}\sum_{\ell\ne0}\sum_k|\widehat W_a(k,\ell)|)\)，这里的主项是 \(a^{-1}\sum_{x\ne0,y}W_a(x,y)\)。只在逆元图上定义真权再零延拓，会让这项模型成为真和的 \(1/a\)。对原标记尚无该谱范数的上界。若仅使用无标记 Type-II 的小弧点界，固定差 \(2\) 的单 Fourier 系数仍需控制 \(\int \widehat U\,\overline{\widehat V}e(-2t)\,dt\)。单边点界 \(X^{1-\kappa}\) 配另一边 \(\ell^2\) 规模 \(X^{1/2}\) 只能给 \(X^{3/2-\kappa}\) 乘对数项，无法通过对位移做 Parseval 平均选中固定的 \(2\)。[无标记小弧定理范围](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d32e2e18154abcd2ae2fa69e52d9fcfd05cf2fd6/lean/Conjectures/Goldbach/FareySemiprimeFactorRectangle.lean#L5168-L5177)

### 仍缺的行与充分误差门槛

原带符号长项的 \(m=1\) 留下 \(d=ab-2\)：

\[
 -\sum_b \mu(ab-2)\log(ab-2)\Lambda(b)\,
 1_{\mathrm{Chen}(ab-8)}\,1_{\mathrm{Chen}(n+8-ab)}\,1_{\{ab-2>D,\ a\le b\}} .
\]

它可以在真 \(b,ab-2\) 子集上用主线上筛给 \(O(B/\log^2 B)\) 的计数上界，其中 \(b\in(B,2B]\) 且 \(a\) 为奇素数。真正的 \(ab-2\) 素权全部在 \(m=1\)，其有符号净值还需要和 \(m\ge2\) 及短项配合。固定 \(n\equiv16\bmod30\) 的 \(q\equiv23\bmod30,\ q+8=ab\) 支路中，有限的小因子集合还会留下正密度目标盲区。已编译的 CRT 下界对 \(D_0\le X/2\) 为 \(\lfloor(X-X/2)/(30\cdot4^{D_0})\rfloor\)，其中 \(D_0\) 是允许的小因子上限。这个障碍针对该支路，\(q+8\) 真素分支和 \(q\equiv17\bmod30\) 的支路仍需另外处理。[真双素上筛](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d32e2e18154abcd2ae2fa69e52d9fcfd05cf2fd6/lean/Conjectures/TwinPrimes/CofactorTwoLinearSieve.lean#L2969) · [固定因子、真实六线性式和 CRT 核验](39ed-固定因子与真素卷积.md)

设 \(A_X(p)\) 是左权、\(T_X(q)\) 是带全部右标记的实际权，在 \(0\le p,q\le2X\) 截断。若候选主项 \(G_X=A_X*M_X\) 在原窗的幂次例外外满足 \(G_X(n)\ge L_X\)，选所需阈值 \(h_X<L_X\)，则需要的充分范数为

\[
\|A_X*(T_X-M_X)\|_2^2\ll X^{1-\delta}(L_X-h_X)^2 .
\]

在小弧上可用 \(\|\widehat A_X\|_\infty^2\|T_X-M_X\|_2^2\)，大弧应估实际的 \(\int|\widehat A_X\,\widehat{T_X-M_X}|^2\)。对原除数核，\(\|T_X\|_2^2\ll X\log^5 X\) 可直接由 \(\tau^2\le d_4\) 得到。三端双曲线展开后，右侧的两个双曲线因子和两个 Mangoldt 或有符号除数因子仅增加固定对数次幂。若 \(L_X\gg X/\log^B X\)，任意固定的 Fourier 幂次节省配相应大弧界都够；稳健的对数节省本身只给对数级例外。若一个参考主项在零频率的质量为 \(L\)，而误差的全频上界小于 \(L\)，该假设已经给真实右端库存。不能以零频未核的裸矩形主项直接替代这个条件。

## 核验范围

本轮以上链接中的原标记误差、除数非互素行、大素因子抵消、互补符号、固定因子及转置用 Lean 4.36.0 严格编译。工具库的应用和中心化算式为纸面推导，工具库本身按指定 Git 对象读源。运行复核可在 `goldbach-two-sol-1130/lean` 由 `lake env` 取得 Mathlib 的 `LEAN_PATH`，再加入旧核验构建根 `.d32e2e-audit-build`；本轮文件用 `-DautoImplicit=false -DwarningAsError=true` 编译。
