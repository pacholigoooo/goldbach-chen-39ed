# 固定差六、真实库存和单个有号差矩

## 公开定理能固定哪一个差

Goldston–Graham–Pintz–Yıldırım 的定理 3 可预先指定任一偶差，尤其是 6。它保留两端同时为实际 \(P_2\)，所有素因子超过原参数 \(N^{1/10}\)。定理 2 的两端则确为异素半素，但只在给定三条式中选择两条。因此把 \(q,q+2,q+6\) 代入定理 2，所得差可能为 2、4 或 6。Li–Pan 的定理 1.1 固定的是容许簇内的直径上界，伴随因子数门槛见原审查。Bienvenu–Shao–Teräväinen 的真陈等差组允许公差变化。它们的结论没有同时给指定差 6 的两真陈素数。[GGPY 定理 2、3](https://arxiv.org/pdf/math/0609615#page=4) · [Li–Pan 伴随阶数审查](Chen39CompanionRankMomentAudit.md) · [Bienvenu–Shao–Teräväinen 定理 1.1](https://arxiv.org/pdf/2106.09001#page=2)

GGPY 这条固定差在每个充分大的倍增窗有自然量级的正数。令 \(D\) 为固定的 6 的倍数，\(a,a+6\) 都是模 \(D\) 的约化类。对 \(L_1(u)=Du+a,L_2(u)=Du+a+6\) 直接使用原证明的 Hypothesis A：二斜率的素因子一致，截距在该轮为单位，行列式 \(6D\) 的素因子均已在轮内。取 \(u\in(N,2N]\)。其第 8 节给原两列同点分数 \(\gg_D N(\log N)^2\)，正余量 \(0.00266\ldots\)。正点处括号恰为 1，并且 \(\Omega(L_1(u)L_2(u))\le4\)，故至多 16 个非零的除数项。原式 (4.3) 的 \(|\lambda_d|\ll (\log R)^2\) 把每个正点的权控制在 \(O_D((\log N)^4)\)。除掉负点后可得

\[
 \#\{N<u\le2N:L_1(u),L_2(u)\in P_2,\ P^-(L_1(u)L_2(u))>N^{.1}\}
      \gg_D N/(\log N)^2. \tag{1}
\]

这里正向的 \(\varpi\) 确为真素指标；\(\beta\) 是规定因子区间的异素半素指标。若把正分数中的两个 \(\beta\) 都删掉，同一权的常数为 \(J_\varpi/2-J_0=19/60-11/12=-3/5\)。公开勘误题称修正定理 1；这里直接用第 8 节固定两列的正余量与已满足的 Hypothesis A，未调用定理 1 的一般簇归约。[同一有号分数及余量](https://arxiv.org/pdf/math/0609615#page=36) · [系数上界](https://arxiv.org/pdf/math/0609615#page=16) · [定理 9 的素性指标](https://arxiv.org/pdf/math/0609615#page=15) · [作者勘误](https://doi.org/10.1112/plms/pds053)

例如取 \(q\equiv17\pmod{30}\) 于 \([X/6+O(1),X/3+O(1)]\)，以及真陈 \(p\equiv29\pmod{30}\) 于 \((1.51X,1.60X]\)，后者保留固定幂粗度。其笛卡尔积给总数 \(\gg X^2/L^4\) 的原窗表示，均落在 \(n\equiv16\pmod{30}\)，同时 \(q,q+6\in P_2\) 且两中心的每枚素因子 \(>X^{.099}\)。逐 \(n\) 的上盖用四个实际粗式 \(p,p+2,q,q+6\)，给 \(O(X\mathcal S(n)/L^4)\)。跨根冲突只在有限个 \(n+j\) 的素除数，\(\sum_n\mathcal S(n)^2\ll X\) 由平方自由展开、每模至多固定次幂个坏类和绝对收敛的 \(1/d^2\) 主和给出。故 Cauchy 给 \(\gg X\) 个目标，每个有 \(\gg X/L^4\) 个上述表示。这个推论给实际左陈和预定差 6，右伴随 \(q+2,q+8\) 都尚未限制。该结论与 Cai–Li Zhu 的一中心真陈、另一中心 \(P_{11}\) 约束不同。[原固定轮真陈左窗](fast-sol/Chen39WuShortTargets.md) · [同一类四根均方推导](Chen39CaiTrueLeftAndCriticalAudit.md#zheng-的大因子例证与真陈左端)

同一正分数也可放在两条**真实右伴随**上。取 \(L_1(u)=30u+13=q+2,L_2(u)=30u+19=q+8\)，则 \(q\equiv11\pmod{30}\)。在相同的窗口和左库存上得到 \(n\equiv10\pmod{30}\) 的 \(\gg X\) 个目标，每个至少 \(\gg X/L^4\) 个同点，\(p\) 真陈，\(q+2,q+8\) 均为真实 \(P_2\) 且每个素因子都 \(>X^{.099}\)。此时四根上筛为 \(p,p+2,q+2,q+8\)，其同样的碰根二阶界照常适用。两个伴随都没有固定因子 5；两中心的阶数及素性均未由此处得到。

官仓本次只读核至 \(93a2a86b\)。更新是普通 Chebyshev–Mangoldt 显式区间证书。近期 #7997 新的中央半素分类上界和母下界仍作为冻题输入，而且针对普通 Goldbach 的一个右中心。按冻结完整编号检得 #7246；它保留真的小右见证 \(5,11\)，逆矩归约仍为条件。#7270 的差六真素对数量是其共享两素窗口假设的必要推论。这里未找到公开提供两个真正陈中心同时为素的固定六正量。[当期提交](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/93a2a86b9778b4051c6295d51d31f4a38d9705dd) · [#7997](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7997) · [#7246](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7246) · [#7270](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7270)

## 单个有号充分条件

沿用已修正模 150 的 [右端参考模型](Chen39ShortRightFourierCriterion.md)。写 \(L=\log X\)，\(Q=X^\kappa\) 且固定 \(.9707<\kappa<1\)。逐原模 30 行使用其合法右类和预设物理 \([Q,2Q]\)。令 \(C=C_X\) 为规定粗度的真实左陈指示，\(R=R_T\) 为右四根参考，\(\theta=R/\sum R\)。已得 \((C*\theta)(n)\ge c L^{-2}\) 对该行每个原目标成立，使用全模的 Wu 进程分布。取任意预置真实双陈右库 \(F\subset\operatorname{supp}R\)，\(M=|F|>0\)，\(E=\mathbf1_F-M\theta\)。记 \(A_f(h)=\sum_m f(m)f(m+h)\)，全整数求和，无循环绕回。

一条具有相同幂次量词的充分条件是，对某个固定 \(\sigma>0\) 有单个实有号平均的上界

\[
  \mathcal J(C,E):=\sum_h A_C(h)A_E(h)\le M^2X^{1-\sigma}/L^4.\tag{2}
\]

左式既等于 \(\|C*E\|_2^2\)，也等于 \(\int_{\mathbb T}|\widehat C|^2|\widehat E|^2\)。逐原目标的参考量至少 \(cM/L^2\)，坏点若低于其一半便逐点支付 \((cM/(2L^2))^2\)，所以 (2) 给 \(O(X^{1-\sigma})\) 个例外，其余逐目标有 \(\gg M/L^2\) 组真表示。也可对实右库上的 \([0,1]\) 值权作相同操作，\(M\) 此时是总权。只需有限个轮的条件，不需逐目标重选权。

一种仅使用右端配对数的稳妥充分输入可从 (2) 分离。非零 \(A_E(h)\) 只可能在 \(30\mid h\)；因而 \(h\ne0\) 时四条左式的根互异。整数上筛及粗度给

\[
 0\le A_C(h)\ll X L^{-4}\Xi(h),\qquad
 \Xi(h)=\prod_{\ell>5,\ \ell\mid h(h^2-4)}(1+C_1/\ell).
\]

对角 \(A_C(0)\ll X/L^2\)，且 \(A_E(0)=M-M^2/|\operatorname{supp}R|\le M\)。故例外上限是

\[
 \ll XL^2/M+ \frac{X}{M^2}\sum_{h\ne0}\Xi(h)[A_E(h)]_+ .\tag{3}
\]

这只数同一 F 在各差的实际有号偏离。由于 \(\sum_h A_E(h)=0\)，式 (3) 的无左核上盖又蕴含相应全频控制。保留 (2) 中左边真实的符号配对才能真正放宽全频条件。旧稿的目标近差拆分允许依赖目标缩窗的较一般左权；这里利用已证的无条件逐目标参考量，得到无需任何逐进程假设的单个完整有号输入，且实际真假始终由原真指标裁定。[旧近差拆分](normal-sol/39ed-子块聚合与整窗下尾.md#在目标二次矩中先支付右端对角)

另一个纯右测试是固定偶阶能量。对任意固定 \(k\ge2\)，Green–Tao 的延拓定理用于左粗真陈指标给

\[
 \|\widehat C\|_{2k/(k-1)}\ll_k X^{(k+1)/(2k)}L^{-2}.
\]

其两线式为 \(p,p+2\)，指数截断可取 \(X^{1/20}\)，低于实际粗阈。由 Hölder，(2) 可由 \(\|E^{*k}\|_2^2\le M^{2k}X^{-1-k\sigma}\) 推出。这里检查的是一个实际有号 \(k\) 和能量，而不是逐频误差。该检验的对角必要量级 \(\|E\|_2^{2k}\asymp M^k\) 在 \(M\le|R|/2\) 时对应 \(M\gg X^{1/k+\sigma}\)。[Green–Tao 命题 4.2](https://arxiv.org/pdf/math/0405581#page=12)

## 单频和实际有号均方的区别

固定一个有理频率 \(r/d\) 后，取任意固定素数 \(\ell>7\)、\(\ell\nmid30d\)。若唯一实际子库在 \(q=a\bmod\ell\)，则该轮上所有 \(n=a\bmod\ell\) 的左端都被 \(\ell\) 整除且大于 \(\ell\)，所以有 \(\asymp_\ell X\) 个坏点。这个约束不能仅由 \(r/d\) 一处的系数看见。具体的粗参考反例是在 \(R\) 内固定任一可行 \(a\bmod\ell\)。每个有正参考主量的 \(r'\bmod d\) 都可额外满足此条件，容量由固定模的同一四根上下筛给至少原行容量的一个固定正比例。预先选足够小的固定比例，从每个 \(d\) 类按该比例下取整抽取，便有 \(\gg Q/L^4\) 总量，并在归一后以 \(O_d(1)\) 的误差匹配该频率，却保留整条禁目标行。这个反例是整数粗参考上的构造，完整真右标签并未拿来作未知存在断言。

反过来，在真实库上允许一个宏大的频率也可以完全无害。假设一份实际母库 \(G\subset\operatorname{supp}R\)、\(|G|=K\) 满足 (2)，且 \(K\ge X^\eta\) 对某固定 \(\eta>0\)。令 \(g=\mathbf1_G\)。对 \(\alpha\) 取圆周均值有

\[
 \int_{\mathbb T}\|C*(g\,e(\alpha\cdot))\|_2^2\,d\alpha=K\|C\|_2^2.
\]

再由 Parseval，可同时选一个非零 \(\alpha\)，使这笔能量 \(O(K\|C\|_2^2)\)，\(|\widehat g(\alpha)|+|\widehat g(2\alpha)|=O(\sqrt K)\)，以及 \(|\widehat\theta(\alpha)|=O(|R|^{-1/2})\)。取固定 \(0<s<1/2,0<\varepsilon<1/2\)，将 \(q\in G\) 按 \(\pi_q=s[1+\varepsilon\cos(2\pi\alpha q)]\) 独立保留。均值的 Fourier 偏离在 \(\alpha\) 有主项 \(s\varepsilon K/2\)，其余项 \(O(\sqrt K+K/\sqrt{|R|})\)。均值居中模型的卷积能量至多 \(O(\mathcal J(C,g-K\theta)+K\|C\|_2^2)\)。对抽样误差，以实取基数作中心化后，独立性给能量期望

\[
 \sum_{q\in G}\pi_q(1-\pi_q)\|C(\cdot-q)-C*\theta\|_2^2
           \le4K\|C\|_2^2.
\]

与单频及基数的普通方差界一起用 Markov，存在实取 \(F\subset G\) 及 \(M\asymp K\)，使 \(|\widehat E(\alpha)|\gg M\)，同时卷积能量仍 \(O(\mathcal J(C,g-K\theta)+K\|C\|_2^2)\)。因此任何固定 \(0<\sigma'<\min(\sigma,\eta)\) 的 (2) 仍有效，全频相对幂省则失败。这个条件构造保留 G 的所有实际右标签，表明正确的充分输入可以是一类有符号的平均。眼下原题所缺的是先建出符合该平均的真实双陈库存。
