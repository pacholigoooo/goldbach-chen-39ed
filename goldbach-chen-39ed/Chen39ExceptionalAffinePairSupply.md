# 异常零下的固定仿射双素及困难跨余类供给

设 \(\chi\) 为导子 \(Q\) 的本原二次特征，假定有实零 \(\beta=1-1/(\eta\log Q)\)。固定 \(0<\epsilon_0<.01\)，用 \(\eta\to\infty\) 的条件分支讨论。以下先从 Tao–Teräväinen 的证明推出严格的两式仿射版本，再代入困难行的真库存。三枚指定素数的联合估计仍开放。

## 两式仿射估计

取 \(a\in\{-2,-8\}\)，\(L_1(v)=v,\ L_2(v)=5v+a\)。固定 \(M,b\) 且 \(\gcd(b(5b+a),M)=1\)，固定 \(0<c<d\le1/5\)，并令
\[
 Q^{20+1/2+\epsilon_0}\le x\le Q^{\sqrt\eta},\qquad I=(cx,dx].
\]
则
\[
\begin{aligned}
 \sum_{\substack{v\in I\\v\equiv b\bmod M}}\Lambda(v)\Lambda(5v+a)
   &=|I|\,\mathfrak S_{a;b,M}
        + O_{a,M,c,d,\epsilon_0}\bigl(x(\log\eta)^{-1/20}\bigr),\\
 \mathfrak S_{a;b,M}
   &=\frac1M\prod_{\ell\mid M}(1-\ell^{-1})^{-2}
      \prod_{\ell\nmid M}(1-\rho_a(\ell)/\ell)(1-\ell^{-1})^{-2},
 \qquad
\end{aligned}                                                    \tag{1}
\]
对这里的 \(a\)，\(\rho_a(2)=\rho_a(5)=1\)，其余为 2。这一逐固定进程陈述是以下纸面扩展。Tao–Teräväinen 明文定理写同斜率的固定平移；他们在 Conjecture 1.3 后提到了不成比例线性式的版本。[原定理 1.6 与前文约定](https://arxiv.org/html/2109.06291#S1)

**替换误差。** 沿用原文的筛截 \(R_{\rm TT}=x^{1/\log^{1/10}\eta}\)、低截 \(R_0=x^{1/\sqrt{\log\eta}}\) 和 \(D_{\rm TT}=x^{\epsilon_0/20}\)。这里只用 \(k=2,\ell=0\)，无需 §§4、6 的 Liouville 替换。第 5 节对 \(\Lambda\) 的逐点 (5.3)–(5.6) 按各实整数 \(L_j(v)\) 评价。其素幂端点在两轴下都仍是有界重数的子集，乘原权上盖后可忽略。

对 (5.7)、(5.8) 调用的 Lemma 3.4，将 \(\nu(L_j(v))\) 的两份 Selberg 除数按原式展开。两轴的标签条件 \(e_1\mid v,\ e_2\mid 5v+a\) 若相容，必有 \(5\nmid e_2\)、\(\gcd(e_1,e_2)\mid a\)；CRT 给一条模 \([e_1,e_2]\) 的进程，加入固定 \(v\equiv b\bmod M\) 后也只多固定倍数。逐模端点仍为 \(O(1)\)。轮外绝大多数素数的局部测度是两根互异的原式。对强制 \(\ell\mid L_j\) 的任一相容标签，两 Selberg 因子为 \((1-\ell^{-z_j})(1-\ell^{-z'_j})\)，所以原式 (3.17) 的 \(\min(\sigma\log_{R_{\rm TT}}\ell,1)\) 小因子未丢。素数 2、5 如同原有限碰根素数单列。于是 §5 在中等坏素、平方和极小素因子所用的三项上界均保持原量级。

对 (5.9)–(5.10) 的大异常素 \(p^*>\sqrt{2x}\)，标 \(L_1\) 时写 \(v=p^*w\)，剩下两个预筛式为 \(w,5p^*w+a\)。标 \(L_2\) 时写 \(5v+a=p^*w\)，固定 \(w\equiv a(p^*)^{-1}\bmod5\)，再写 \(w=w_0+5s\)。两式变为 \(w_0+5s,(p^*w_0-a)/5+p^*s\)。实际自由区间长度 \(\asymp x/p^*\)（可能再除固定 5）。所有筛素均小于 \(p^*\)；除 2、5 外斜率为单位、两根互异。区间长度至少 \(\gg R_{\rm TT}^{1/2}\)，因此用整数两根上筛仍给原 \(O(x/(p^*\log^2R_{\rm TT}))\) 的费用。继续使用 Corollary 3.6，替换误差保持 \(O(x(\log\eta)^{-1/20})\)。[Lemma 3.4](https://arxiv.org/html/2109.06291#S3.SS2) · [Proposition 5.2 的三项](https://arxiv.org/html/2109.06291#S5)

**Type I 的两个方向。** 在原 Proposition 7.2 中，令 \(m\) 为被换去的中心。若 \(m=v\)，对另一轴的任一除数标签 \(e\) 有 \(m\equiv-a\,5^{-1}\bmod e\)（\(5\mid e\) 时为空）。若 \(m=5v+a\)，另一轴的 \(e\mid v\) 等价于 \(m\equiv a\bmod 5e\)，其中已包含 \(m\equiv a\bmod5\)。在两种情况下，模数至多增加固定倍数，且约化类与模的最大公因数被 \(|a|M\) 控制。剩余的 \(\chi(L_i(v)/e')\) 在新进程下是 \(Q\)-周期权，光滑物理系数的总变差不因固定仿射换元而增大。原 Proposition 7.1 可直接用于这两种物理 \(m\) 的区间，并保留 (2.20) 的余量。此步骤并没有依赖 \(5\nmid Q\)。[Propositions 7.1–7.2](https://arxiv.org/html/2109.06291#S7)

**逐素主量。** 在 §8，若任一展开项保有自由二次特征，CRT 进程外的坏素只整除固定的 \(10aM\) 或本项已合并的模数。其余导子素数上，一枚自由特征是非平凡线性，或两枚的根互异；原 Lemma 3.7 的 Weil 及完成预算因此仍成立。无自由角色时，局部因子 (8.17) 只是两仿射根的实际密度。除 \(2,5,M\) 外等于原互异双根的计算。在 \(\ell=5\nmid M\)，仅 \(L_1\) 有一根，故密度为 \(1-1/5\)，仍由两个 zeta 因子统一正规化；在 \(\ell\mid M\)，两式在固定行上均为单位，除去外侧 \(1/M\) 后局部因子为 1。对实变量按 \(|I|/x\) 取主量；原文的远端截尾以及各 \(Q^{-\delta}\log^{O(1)}x\) 的吸收沿用 \(\log x\le\sqrt\eta\log Q\) 与 Siegel 的 \(\eta\ll_\varepsilon Q^\varepsilon\)。这给 (1)。[Lemma 3.7](https://arxiv.org/html/2109.06291#S3.SS4) · [Proposition 8.1](https://arxiv.org/html/2109.06291#S8)

## 接入困难行的可变间距

取 \(a=-2,\ t=5v-2\)，则 \(t\equiv23\bmod30\) 等价于 \(v\equiv5\bmod6\)。把 \((R,2R]\) 拉回 \(v\) 的实际区间，长度为 \(R/5\)。在 \(3R\) 满足 (1) 的尺度范围时，以 \(x=3R\) 应用。取整平移 \(O(1)\) 的端点费为 \(O(\log^2R)\)。去掉任一中心为指数至少二的素幂的 \(O(R^{1/2}(\log R)^{O(1)})\) 有权项，在该固定比例窗内两个对数均为 \(\log R+O(1)\)。于是
\[
 |\mathcal C_R|
   =\left(\frac38\prod_{\ell\ge7}\left(1-\frac{1}{(\ell-1)^2}\right)
               +o(1)\right)\frac{R}{(\log R)^2} ,
\]
其中 \(o(1)\) 沿 \(\eta\to\infty\) 的异常尺度。若取 \(v\equiv131\bmod210\)，则 \(t\equiv653\bmod1050\)，也给同阶正量。再用 \(q\equiv647\bmod1050\) 的无条件短窗一色下界，要求 \(h=t-q\equiv6\bmod1050\)。对 \(n\equiv16\bmod1050\) 左端 \(p\equiv419\bmod1050\)，两式 \(p,p+2\) 单位，容量稿的两阶论证逐此固定细行照用。对 \(M=6\) 的双素条件直接给原版两条模 30 困难目标行的结论。[困难行容量](Chen39HardCrossGapCapacity.md) · [任意固定相容真实陈进程](Chen39ShortProgressionsActualStock.md#沿实际起点和左余类的对角线)

特别取 \(\log X\asymp \sqrt R/(\log R)^2\)，右侧异常零只在 \(R\) 尺度使用。左侧在更大的 \(X\) 尺度走无条件短窗，未拼接项目 GRH。\(H\asymp R^{.95650}\) 时，有 \(\gg H\) 枚预选间距，每枚都给所述困难行的逐目标窗正比例，且 \(H\asymp(\log X)^{1.913}(\log\log X)^{3.826}\)。这只覆盖异常零右尺度所诱导的 \(X\)，且 \(H/2<h\le H\)。固定 \(h=6\) 还要同时保留另一个指定仿射真素及自由 \(P_2\)。

容量稿中，精确的 \(H/2<h\le H\) 对应 \(q\in[t-H,t-H/2)\)。若用反向半开端点，差至多两个整数，不耗短窗主量。对已选 \(h\)，逐 \(u\) 混合上盖的有限筛模端点费确为 \(R^{1/4}(\log R)^{O(1)}\) 或更小；进程模中标记的素数在局部积删去并按乘积补价。左端二阶中，对角只需两根，右非对角经逐 \(u\) 算术上盖得到 \(|F_h|^2\) 项。逆向使用真实粗左和短右的上盖，保持同一 \(F_h\) 的量词。

## 公开三式来源核查

- Friedlander–Iwaniec《Twin primes via exceptional characters》定理 1.1 给固定正偶差 \(h\) 的两枚 \(\Lambda\)，取 \(x>D^{336000}\)，误项 \(O_h(L(1,\chi)x\log x+x/\log x)\)。表达式 (5.1) 与 (5.5) 的分析是两份除数型权的二元移位卷积。第 6 节对 \(hk\) 的平均是该双相关证明中的辅助步骤，主定理的 \(h\) 确实固定。[原文定理 1.1 与第 6 节](https://www.impan.pl/shop/en/publication/transaction/download/product/113099)
- Friedlander–Iwaniec 的不规则密度筛以给定 \(A_d=g(d)X+r_d\) 估计一个序列中的真素数。其异常零应用提供的是最小进程素数；将其他两枚指定素数纳入序列本身，需先核验该序列的 \(A_d\) 与异常局部密度，源文未给这一固定仿射三式的余项。Merikoski 定理 15 也从给定的非负母序列和带角色的 Type I 输入抽一枚真素。[不规则密度筛](https://arxiv.org/html/2206.03479#S5) · [Merikoski 定理 15](https://arxiv.org/html/2108.01355#S4)
- Germán–Kátai 2010 定理 2 估 \(\lambda(n)\lambda(n+1)\) 的平均大小；他们与 De Koninck 的 2015 论文则是反射的 Liouville 卷积。Jaskari–Sachpazis 2025 改进多个固定 Liouville 移位的误差，端点仍无 \(\Lambda\)。Benli–Goel–Twiss–Zaman 的 2026 版 Deuring–Heilbronn 定理改进 Dirichlet \(L\) 零点排斥；量词涉及零点实部、导子和高度，未给固定整数移位的三个 \(\Lambda\) 权。[Germán–Kátai 原文](https://doi.org/10.1007/s10986-010-9070-8) · [反射卷积](https://doi.org/10.1007/s10986-015-9284-x) · [2025 的改进](https://arxiv.org/abs/2409.10663) · [零排斥定理](https://arxiv.org/html/2410.06082v3)
- Heath-Brown 原文及 Tao–Teräväinen 对旧定理的陈述覆盖固定双素。Wright 在异常零下可取得未预选位置的三枚以上真素簇，其结论未把 \(v,5v-8,5v-2\) 或 \(v,5v-2,5v+4\) 固定为三枚胜出位置。TT 的 \(k\le2\) 限制在 §7 的 Type I 替换实际使用，直接把两额外 \(\sqrt x\) 标签同时并入时，(2.20) 的绝对值项至少为 \(x^{3/2}\) 再除原尺度 \(x\)，与二次角色零排斥常数是否改进无关。公开官仓未检出给上述固定三式真实正量的 Lean 接口。[Heath-Brown 原文](https://doi.org/10.1112/plms/s3-47.2.193) · [Wright](https://arxiv.org/abs/2111.14054) · [TT 的两轴预算](https://arxiv.org/html/2109.06291#S2.SS4)
- 官仓同名路线中，QuadraticGaussNormPrime 先假定 \(p\) 是奇素，只计算二次 Gauss 和的范数。NoUniformConductorThreshold 构造人工 profile \(c,\psi\) 的例子，其 witness 显式取 \(n=2^{d+1},\beta=d/(d+1)\)，无 \(L(\beta,\chi)=0\) 条件和三素计数。[Gauss 范数锁定源码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/386e03601011a29075b0ce6c1f08ea328a96c121/lean/Conjectures/Goldbach/QuadraticGaussNormPrime.lean#L91) · [预算反例锁定源码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/386e03601011a29075b0ce6c1f08ea328a96c121/lean/Conjectures/Goldbach/NoUniformConductorThreshold.lean#L293)

## 独立核查 8.2 节的无 GRH 稀右库扣除

本节用 Grimmelt–Teräväinen 的无条件双陈证明。记 \(W(t)=\Lambda(t)\Lambda_2(t+2)\) 并用原 \((N/2,N]\) 支撑，\(\kappa=(1-\widetilde\beta)\log N\)。对 \(\sigma_1(n)<-1/2\) 的支，选左 \(\chi(p)=\chi(p+2)=+1\)，右 \(\chi(q)=-1\)。原 §8.2 给该有向卷积至少 \(c_\delta\kappa N\mathfrak S(n)\)。\(\log p\asymp\log N\) 给 \(1-p^{\beta-1}\ll\kappa\)，下界为 \(\gg\min(\kappa,1)\)。按 Definition 7.1，此处 \(\kappa\ll1/\delta_1\)，可将下界写成 \(\gg\delta_1\kappa\)；其固定幂依赖可由指数小误差支付。[Lemma 8.4 与两支](https://arxiv.org/html/2508.16400v2#S8.SS2)

令 \(B\) 为一份预置坏右集合。以 \(C_\delta^{-1}\mathbf1_B(q)\mathbf1_{\chi(q)=-1}W(q)\) 作 Proposition 7.11 的对边伴侣，取 \(C_\delta\ll\delta_1^{-8}\)，因 \(W\le C_\delta\Omega\Omega^+\)。左边先用 \(\Lambda_2(p+2)\le C\Omega(p+2)\)，再换掉双正项的 \(\Lambda(p)\)。绝对误差至多 \(\kappa\,\delta_1^{-O(1)}e^{-c\delta_1^{-1/2}}N\mathfrak S(n)\)，只需为此一份伴侣扣原幂次例外。换模型后由 \(0\le\Omega-r_{P_1}\le\Omega-\omega\) 及 \(r_{P_0}(p)\le C_\delta\Omega(p)\)，Corollary 6.4 在先提出 \(\kappa\) 后正好支付将 \(\Omega(p+2)\) 换为 \(r_{P_1}(p+2)\) 的误差。模型剩余正量去掉特征指标作上界，调用高分母二根 Gram 便得
\[
 \ll C_\delta\kappa L^4\bigl(|B|J^2/L^2+N/L^7\bigr).
\]
 若 \(|B|\ll N/(D L^2J^2)\)，先选固定小的 \(\delta\)，后选足够大的固定 \(D\)。强支及无异常支用同一 Gram 直接扣除。两轴素数幂的总权 \(N^{1/2+o(1)}\) 由 (7.2) 的 \(\kappa\gg N^{-\delta_1^5+o(1)}\) 吸收。困难支中最后解权只给 \(\gg_\delta\kappa N\mathfrak S(n)/L^4\) 枚候选见证。[伴侣量词](https://arxiv.org/html/2508.16400v2#S2.SS4) · [两次替换](https://arxiv.org/html/2508.16400v2#S7.SS4) · [坏点及高分母界](finite-recheck/NeighborAudit.md)

原 Lemma 7.2 中 \(\delta_1\) 可在 \(\{\delta,\delta^2\}\) 取。若 \(\delta\) 档有导子 \(>N^{2\delta^5}\) 的异常零，\(\delta^2\) 档的模上限 \(N^{2\delta^6}\) 已排掉这个导子。而两档的实部阈值同时落在旧大模上限的 Landau–Page 唯一带，放宽后的质量为 \(\lambda\delta\)。故小档也无另一异常零。固定正粗度可统一选在两档皆适用的范围内。

取 \(B\) 为最小半径参数 \(DL^2J^2\) 的双向坏右点。每个未删 \(q\) 的最大部分和性质给两个方向的每个更大物理半径内都有相应数目的粗真陈近邻，故无需对全部半径另取例外并。若同时要求同一表示的弱端 \(p\) 在同样短半径也有全部近邻，把 \(\mathbf1_B(p)\) 乘在需要替换的左侧超出了 Proposition 7.11 的伴侣量词。一个直接留下两端的非对称版本是对弱端用半径参数 \(D'L^4/\min(\kappa,1)\)：按坏点计数，弱端坏库至多 \(O(N\min(\kappa,1)/(D'L^4)+1)\)，逐目标按每枚见证权 \(O(L^4)\) 扣除即可，余量仍为原量级。两端非坏后各自在相应参数上保留全部较大半径。
