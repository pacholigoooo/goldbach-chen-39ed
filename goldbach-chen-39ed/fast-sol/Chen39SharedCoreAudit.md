# 39ed 共享双素核的原窗核验

## 同点与实窗

令 \(J_X=(\lfloor5X/6\rfloor,\lfloor7X/8\rfloor]\)、\(u\) 为同一个素数、
\(c=5u-2\) 为另一枚真素数。A 支取 \(q_A=5u-8\)，冻结条件要求 \(q_A\) 素，
且 \(q_A+2=5u-6\) 为 \(P_2\)。B 支取 \(q_B=c\)，冻结条件要求
\(q_B+6=5u+4\) 素，且 \(q_B+8=5u+6\) 为 \(P_2\)。
强制五伴随在 A 支是 \(q_A+8=5u\)，在 B 支是 \(q_B+2=5u\)。
两支分别保留 \(p_i=n-q_i\) 真素、\(p_i+2\) 为 \(P_2\)、左右物理窗。
这里 \(P_2\) 指含重数的 \(\Omega\le2\)。A/B 可各自再筛轮模，以下上界允许直接丢掉轮模限制。

\(X=58004,\ n=88396,\ u=10151,\ c=50753\) 是严格核验的原窗实例。
\(n\) 在目标窗、\(n\bmod 6=4\)、\(n\bmod 5=1\)、\(n\bmod 7=0\)。
左右端都在原窗，且 \(q_A\bmod1050=347\)。两支同核的实际分解如下。

| 约束 | A 支 | B 支 |
| --- | ---: | ---: |
| 右端 \(q_i\) | \(50747=31\cdot1637\) | \(50753\) 素 |
| 差六项 \(q_i+6\) | \(50753\) 素 | \(50759=193\cdot263\) |
| \(q_i+2\) | \(50749=19\cdot2671\) | \(50755=5\cdot10151\) |
| \(q_i+8\) | \(50755=5\cdot10151\) | \(50761=23\cdot2207\) |
| 真陈左端 \(p_i\) | \(37649\) 素 | \(37643\) 素 |
| \(p_i+2\) | \(37651=23\cdot1637\) | \(37645=5\cdot7529\) |

共享核和所有列明的因子均为真素数。两个可选外项各自恰有两枚素因子。
对这个 \(X,n\)，完整原右窗为 \(J_X=(48336,50753]\)。
若左右两端均为素，\(n\equiv4\bmod6\) 迫使 \(q\equiv5\bmod6\)。
Lean 从这 403 个右点枚举裸右条件的候选表，再核对每个对应左端为合数。
下面的全原窗声明涵盖所有轮模和所有可能的 \(u\)，无需假定 A/B 覆盖原解。

| 可能的 \(q\) | \(p=n-q\) |
| ---: | ---: |
| \(48491\) | \(39905=5\cdot7981\) |
| \(48947\) | \(39449=103\cdot383\) |
| \(49193\) | \(39203=197\cdot199\) |
| \(49871\) | \(38525=5\cdot7705\) |
| \(50411\) | \(37985=5\cdot7597\) |

使用 Lean 4.36.0、`-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`。
`raw_right_whitelist` 用内核归约验证表，无公理。`rightAdmissible_imp_check` 证明真候选通过计算器，
计算器只用有限次试除和乘积 \(\Omega\) 的可加性。`no_original_witness` 和
`actual_shared_core_relaxed_only` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
重编时在 `goldbach-two-sol-1130/lean` 中用 Lean 4.36.0 的 `lake env lean`，
把 `goldbach-chen-39ed/fast-sol/.build` 置于 `LEAN_PATH` 前缀以导入 `Chen39HardUnion`，
并设 `-R goldbach-chen-39ed/fast-sol`。
这是单尺度实例，对冻结的大尺度例外条款不作判断。
[Lean 证书](Chen39SharedCoreAudit.lean)

## 真半素外项的近平衡带可扣除

令 \(L=\log X\) 和 \(L_2=1+\log\log X\)。对任一支，把可选外项
\(a_A=5u-8\) 或 \(a_B=5u+4\) 放宽为 \(P_2\)，继续保留真 \(u,c,p_i\)、
两个实际 \(P_2\) 伴随和所有物理窗。令 \(N_i(X,n;\alpha,\Delta)\) 计数这种真库存
中外项是合数，且其最小素因子 \(r\) 处于
\([X^\alpha,X^{\alpha+\Delta}]\)，其中 \(1/16\le\alpha\le\alpha+\Delta\le1/2\)。
对所有充分大的 \(X\) 和原窗中的 \(n\)，有一致的纸面估计
\[
 N_i(X,n;\alpha,\Delta)
 \ll \frac{X L_2^8}{L^6}\left(\Delta+\frac1L\right)+X^{21/32}L^5.
\]
因此，对任意固定 \(A>0\)，外项满足 \(P^-(a_i)\ge\sqrt X/(\log X)^A\)
的整段合数库存至多
\[
 O_A\!\left(\frac{X L_2^9}{L^7}+X^{21/32}L^5\right)
   =o(X/L^6).
\]
该带中的可选外项 \(\lambda(a_i)=+1\)，计数界也支付其绝对 Liouville 质量。
同一上界适用于进一步加上旧轮模或任意物理子窗后的库存。

证明中固定最小素因子 \(r\)，写真余素 \(s=a_i/r\)，令 \(x=rs\)。
由原物理窗有 \(x\asymp X\) 且 \(x<X\)，所以 \(s\gg X^{1/2}\)。
A/B 每支的六项如下，括号内两项只要求 \(P_2\)。

| 支 | 真素项 | \(P_2\) 项 | 除去标签素数后的 \(x\) 根 |
| --- | --- | --- | --- |
| A | \(s,(x+8)/5,x+6,n-x\) | \(x+2,n+2-x\) | \(0,-8,-6,n,-2,n+2\) |
| B | \(s,(x-4)/5,x-6,n+6-x\) | \(x+2,n+8-x\) | \(0,4,6,n+6,-2,n+8\) |

\(r\ne5\)，故 \(u\) 的整数性约束给出 \(s\) 的单一模 5 类。
每个 \(P_2\) 项 \(y\asymp X\) 的最小素因子若至多 \(X^{1/64}\)，
取它为标签 \(e_i\)，并以真余素 \(y/e_i\) 替代该筛坐标。其余置 \(e_i=1\)，
原项没有小于等于 \(X^{1/64}\) 的素因子。标签均与 \(r\) 互素。
设 \(R=\operatorname{lcm}(e_1,e_2)\)。两个标签可相同，兼容时 CRT 给出 \(s\)
的单一模 \(\operatorname{lcm}(5,R)\) 类，行长 \(\ll X/(rR)+1\ll X/(rR)\)。
各真素数及真商都超过小筛阈值。这样保留了同一个 \(s\) 上的两个共享素性和左端条件。

在行中筛掉所有 \(7<\ell<X^\kappa\)、\(\ell\nmid rR\) 的六个根，
其中 \(\kappa\le1/64\) 固定且充分小。模上述 \(\ell\) 时，\(r\)、行步长
和已除标签均可逆，故根正是表中的 \(x\) 根。
同支固定根间的差至多 8，两移动根相差 2，固定与移动根的差是
\(n,n+2,n+4,n+6,n+8,n+10\) 之一。
碰撞素数都整除
\[
 D_n=210\, n(n+2)(n+4)(n+6)(n+8)(n+10)>0.
\]
每个好 \(\ell\) 的密度为 \(6/\ell\)，一切筛中局部密度 \(\rho(\ell)/\ell\le6/\ell\)。
在 \(s\) 的 CRT 进程内再按平方自由 \(d\) 对 \(\rho(d)\) 类计数，
模型为行长度乘 \(\rho(d)/d\)，余项绝对值 \(\ll\rho(d)\)。
可用六维基本引理，取 \(z=X^\kappa\)、\(z^{s_0}=X^{1/8}\)，其中 \(s_0\) 是固定充分大筛深。
因此每行绝对误差为 \(O(X^{1/8}L^5)\)，因为
\(\rho(d)\le6^{\omega(d)}\le\tau_6(d)\)。标签行至多 \(O(X^{1/2+2/64})\)，
故总误差 \(O(X^{21/32}L^5)\)。这个余项完全来自整数进程计数，
没有使用 BV 支付任何一个真素或 Liouville 条件。
[基本引理的假设与余项](https://arxiv.org/pdf/1504.00533#page=4)

由 Mertens 及 \((1-6/\ell)/(1-1/\ell)^6=1+O(\ell^{-2})\)，
一般局部乘积 \(\ll L^{-6}\prod_{\ell\mid D_n}(1-1/\ell)^{-6}\ll L^{-6}L_2^6\)。
这里 \(\ell>7\)，\(rR\) 去掉至多三枚素，调整可吸收入绝对常数。
余下碰撞乘积上界可直接使用 `ChenQuadLocalLoss.divisor_prime_product_log2`，
再取六次方并用 \(D_n\ll X^6\)。
固定 \(r\)，\(\sum_{e_1,e_2}1/R\ll L_2^2\)。当 \(e_1=e_2>1\) 时
只付一次倒数和，其余情形用两次倒数和的积。最后
\(\sum_{X^\alpha\le r\le X^{\alpha+\Delta},\,r\text{ 素}}1/r\ll\Delta+L^{-1}\)，
可由 `ChenPrimeBandHarmonics.sum_inv_primeBand_le` 整数取整后直接得到。
[碰撞乘积的 Lean 界](ChenQuadLocalLoss.lean#L40) ·
[区间素数倒数和的 Lean 界](ChenPrimeBandHarmonics.lean#L106)

## 当前官仓声明与所缺下界

2026-12-02 01:38:46 UTC 从官网直读。受信索引 6460 项，正文 SHA-256 为
`f51d715addde410ed02ce5d05017ecc16035425a7b95558724bef5426405aeff`。
任务的 `proved=false`、`resolved=false`、`pending_verifications=0`、`imports=[]`。
固定 Git `main` 为 `75740829da384ed4c35c28b6f2798fcf17ae2e19`。
下表八个源码按原始字节核对 SHA-256，均与官网条目相同。
[实时受信索引](https://www.goldbach.tech/verified-imports.json) ·
[原任务状态](https://www.goldbach.tech/api/task?lemma=L-goldbach-cut-39ed11f55ca954f1bb1e72b3) ·
[官仓固定提交](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/75740829da384ed4c35c28b6f2798fcf17ae2e19)

| 声明 | 精确用途与边界 |
| --- | --- |
| [CofactorTwoLinearSieve](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75740829da384ed4c35c28b6f2798fcf17ae2e19/lean/Conjectures/TwinPrimes/CofactorTwoLinearSieve.lean#L2969) | 绝对 \(C>0\)，对 \(Y\ge3\) 和每个奇素 \(r\)，\(\#\{s\in(Y,2Y]:s,rs-2\text{ 素}\}\le CY/\log^2Y\)。置 \(r=5,\ Y=\lfloor X/8\rfloor\)，因物理 \(u\sim X/6\) 至 \(7X/40\)，即给真双核的无条件上界。方向是上界，结论没有外项、左陈和轮模下界。 |
| [UnconditionalShort](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75740829da384ed4c35c28b6f2798fcf17ae2e19/lean/Conjectures/TwinPrimes/UnconditionalShort.lean#L10957) | 对 \(X<p<51X/50\) 的真素 \(p\)，\(\frac1X\sum \log p\sum_{d\mid p+2,\,d\le\lfloor X^{1/3}\rfloor}-\mu(d)\log d\to2C_{\rm twin}/50\)。当 \(p+2\) 为真素时内和为零。该正极限本身由合数点贡献，完整 \(\Lambda(p+2)\) 仍需带符号的大除数尾。 |
| [GrhProgressionError](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75740829da384ed4c35c28b6f2798fcf17ae2e19/lean/Conjectures/Goldbach/GrhProgressionError.lean#L3897) | 全字符 GRH 给所有 \(d>0,(a,d)=1,X\ge2\) 的单素质量 \(X/\varphi(d)+O(\sqrt X\log^2(2dX))\)。项目 `Main` 的零线声明可填入 GRH 参数。若行内权 \(F(u)\) 含 \(\mathbf1_{\mathbb P}(5u-2)\)，需要控制素数误差与 \(F\) 的相关；这一步无法从常数测试的进程界取得。 |
| [RatiosUniformPrimePairs](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75740829da384ed4c35c28b6f2798fcf17ae2e19/lean/Conjectures/Goldbach/RatiosUniformPrimePairs.lean#L441) | 给相同斜率的 \(\sum_{m\le X}\Lambda(m)\Lambda(m+h)\)，对 \(1\le h\le X^{1-\delta}\) 一致，接冻结比值前提及全字符 GRH。证明取零偏移 \(u=v=0,\ a=b=\omega/8\)，比值积分等于 \(Q\)，冻结的第二主项仍有大小 \(\gg Q^{1-3\omega/8}\)，与 \(\varepsilon=\omega/2\) 的误差冲突。纸面使用真正解析正则化比值假设得到的差六渐近也只覆盖相同斜率的差六对，接入 \(u\) 仍需新的同点相关。 |
| [TypeIiSpacingBound](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75740829da384ed4c35c28b6f2798fcf17ae2e19/lean/Conjectures/Goldbach/TypeIiSpacingBound.lean#L301) | 在 \(mk\le N\) 上对分离系数 \(a(m)b(k)e(mkt)\) 给一条 Cauchy 与几何级数核的有限上界。真 \(5mk-2\) 及左右条件是乘积坐标的额外算术权，当前声明不估该权的符号相关。 |
| [FareySemiprimeFactorRectangle](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75740829da384ed4c35c28b6f2798fcf17ae2e19/lean/Conjectures/Goldbach/FareySemiprimeFactorRectangle.lean#L5168) | `minor_arc_bound_strong` 固定 \(A\ge8\)，对 \(1/3\le a'<b'\le1/2\)、\(N\le4M_1\le4M_2\le16N\) 和指定小弧给矩形素因子傅里叶和 \(O_A(N/(\log N)^A)\)。输入为独立的因子矩形，未把同点附加真素筛入。 |
| [PandingEndpointBound](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75740829da384ed4c35c28b6f2798fcf17ae2e19/lean/Conjectures/Goldbach/PandingEndpointBound.lean#L4518) | 对充分大的偶 \(N\) 与 \(3/2<a<2,\ 0<\varepsilon<\min(1/10,(a-1)/(3a)),\ \eta>0,\ \tau=(a-1)/a-\varepsilon\)，计数真素 \(p\ge(1-\varepsilon)N\) 且 \(N-p=rs\)，其中 \(r,s\) 真素、\(N^\tau\le r<s\)、\((rs,N)=1\)。上界为 \((9\varepsilon\log((1-\tau)/\tau)+\eta)\Theta(N)\)，\(\Theta(N)=C_2\prod_{\ell\mid N,\ell>2}(\ell-1)/(\ell-2)\cdot N/(\log N)^2\)，积取素数。[实际卷积 BV](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75740829da384ed4c35c28b6f2798fcf17ae2e19/lean/Conjectures/Goldbach/PandingEndpointBound.lean#L762) 对独立 \(\alpha_m1_{p\in[L,U]}\)，有 \(\lvert\alpha_m\rvert\le1\)、\(L\ge X^{1/8}/2\)、\(U/L\le1+(\log X)^{-20}\) 等前提。它一次测试 \(mp\) 的进程，不能充作三处真素相关。 |

[两次官仓提交比较](https://github.com/CGandGameEngineLearner/goldbach-proofs/compare/01bfbd42f7b68b42a969c7418fbecd3adcf72391...75740829da384ed4c35c28b6f2798fcf17ae2e19) ·
[纸面比值定理 1.2 与 RH 前提](https://arxiv.org/pdf/2611.18825#page=3)

即使忽略左端和所有伴随条件，这条路线中的任一真正增长下界也至少产生无穷
\(u,5u-2\) 同时为素的仿射素对。进入 A 或 B 还需同一 \(u\) 上的第三枚
真素，以及其分支专属的左陈掩码。现有官仓进程、短截断和 Type II 声明
只给上述可支付部分。本证书给出物理库存近平衡带的无条件绝对上界，
仍缺剩余实际 \(u\) 上的联合下尾控制。
