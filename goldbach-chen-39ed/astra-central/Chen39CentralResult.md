# 39ed 的原窗同点结果与真素缺口

## 已证明的原窗结论

令 \(X\) 为充分大的整数，\(X+\lfloor X/2\rfloor<n\le2X,\ n\equiv4\bmod6\)，右物理窗 \(I=(\lfloor5X/6\rfloor,\lfloor7X/8\rfloor]\)。写 \(n=p+q,\ t=q+6,\ v=q+2\)。在 \(n\equiv4,16\bmod30\) 上取可行轮 \(q\equiv47\bmod150\)，\(u=(q+8)/5\)。在 \(n\equiv10,22,28\bmod30\) 上取 \(q\equiv11\bmod150,\ u=q+8\)。两种轮都在模 7 避开原六根，完整轮模为 1050。所有因子数 \(\Omega\) 均计重。

存在固定 \(\rho>0\)，除 \(O(X^{1-\rho})\) 个原目标外，每个目标至少有 \(\gg X/\log^6X\) 个不同见证。每个见证保留同一真陈素数 \(p\)、真素数 \(q\in I\)、六式 \(p(p+2)q(q+2)(q+6)(q+8)\) 平方自由，且 \(t\) 真素或为两异素 \(r<s\) 的乘积，\(.105<\log_Xr<.491\)。下表各行在自身点权和自身主项单位内成立，可选择其中任一行，所得见证可随行变化。

| 同一点的 \((\Omega(v),\Omega(u))\) 上限 | 短因子 \(r\) 额外删去的闭区间 | 原粗左单位的严格余量 |
|---|---|---:|
| \((13,13)\) | 无 | \(>.00012553M_n\) |
| \((12,16)\)，或指定相反的 \((16,12)\) | 无 | \(>.00146806M_n\) |
| \((14,14)\) | \([.290,.296]\cup[.46975,.47025]\) | \(>.00028976M_n\) |
| \((14,14)\) | \([.290,.296]\) | \(>.00179517M_n\) |

等 P13 使用 \(c=.0022,L=.291\)。向下移半标记截止后，四真素积恰有一枚标记的剩余额度单独扣入。近平方与真三素两项的严格节约合计 \(>.00548632M_n\)，抵过较紧 Buchstab 包络下的前向缺口 \(.00536080M_n\)。非对称行采用 \(c_v=.0033,c_u=.0010\)，对两条坏尾各用本形式的真实乘积母列。转移后不沿用表中的粗左系数。[原端点 P13 同点证明](weight-part/Chen39P13OriginalEndpoints.md) · [非对称 P12、P16 证明](weight-part/Chen39AsymmetricCompanions.md)

**P13 证明的核验范围。** 真素 \(q\) 母列使用普通 Bombieri–Vinogradov。双素、三素、四素和陪伴坏尾来自固定数目真因子的乘积 BV，应用于各自物理窗。越过半级的两项节约用 Maynard 命题 5.3 及其对模数分解、相容余类、Siegel–Walfisz 变量的具体限制。维数一、二的筛函数、Buchstab 分箱与截断、Selberg 支撑和物理主项的推导属于纸面解析证明。有理程序只认证在这些主项和余项成立时的积分上下界。项目中的 Lean 接口把逐目标的相对粗供给当作前提，接通固定右轮到真左陈及幂次例外的转移。实际因子点权、素因子计重与若干物理比较极限已编译。完整 P13 的解析主项尚未逐行形式化。[Heath-Brown–Li，Lemmas 1–2](https://arxiv.org/pdf/1504.00533#page=10) · [Maynard，命题 5.3](https://arxiv.org/pdf/2006.08250#page=8) · [项目中有前提的全窗左陈转移](../Chen39PrimeQWholeWindow.lean)

其中带整段内带的等 P14 结论可写为
\[
  \Omega(v),\Omega(u)\le 14,\qquad
  t\ {\rm prime}\quad\text{或}\quad
  t=rs,\quad r<s\ \text{真素},\quad
  \log_X r\in(.105,.491)\setminus[.290,.296].
\]
同一点态权先删两个伴随坏尾、两外端和完整内部带，再在逆筛母列上校正 Buchstab 标记和 Selberg 支撑。原粗供给的联合有理余量 \(>.00179517M_n\)。左陈相对转移给新的正隐常数。初始数值余量属于低粗左端阶段。[原窗 P14 定理与整数积分](weight-part/Chen39P14FullInterior.md)

另有同点双内带 P15 版本。除 \([.290,.296]\) 外，在同一半素 \(t\) 分支还删闭区间 \([.46944,.47056]\)，两外端仍为 \(.105,.491\)。困难行联合余量 \(>.00027969M_n\)。第一段半标，第二段满标，终端费用用越半级的同一份上界替换。此前得到的等 P13 版本保留完整内部带、把上外端改为 .4992，粗余量 \(>.00060191M_n\)。这些是各自独立的见证结论。[两段同权的逐项扣费](Chen39JointCentral.md) · [P13 积分证书](weight-part/Chen39CompanionInverse.md)

## 实际中心双线性和

对任意坏目标候选集 \(E\) 及实际陪伴掩码 \(H\)，排序中心费用为
\[
 \sum_{\substack{r<s,\ r,s\ {\rm prime}\\rs-6\in I,\ rs-6\equiv b(1050)}}
 \Lambda_{\mathbb P}(rs-6)\ H(rs-6)
 \sum_{n\in E}1_{\rm Chen}(n+6-rs).
\]
式中限定 \(r\) 的指数带，并在左端使用原物理块。困难行的两个伴随就是 \(rs-4,(rs+2)/5\)。左端在选定轮类内去均值后，零频是 \(|E|\bar A\sum_{r<s}\Lambda_{\mathbb P}(rs-6)H(rs-6)\)。队长的物理对数乘积极限 \((b-a)/24\) 校准真因子 \(\log r\log s\) 的未加掩码质量。换入 \(\Lambda_{\mathbb P}(rs-6)\) 会引入固定移位素性。已核的裸 Möbius 固定移位估计和平方自由估计不提供此处的带权零频。[物理双线性式](Chen39CentralZeroMode.md) · [固定移位文献量词](Chen39MaskedParity.md) · [对数乘积 Lean 定理](../Chen39PhysicalLogMoment.lean)

在困难行，取 \(a=.105,c=.001,\ M_n=|I|V_0(n,X^\kappa)V(a,c,c)/\varphi(1050)\)。在真实 \(q,u\) 为素、\(v\in P_2\) 的库存，整个 \(.105<\log_X r<.491\) 的未加权 \(\log q\) 费用 \(<.002684 M_n\)，保留原半标余额时 \(<.001864 M_n\)，改乘 \(J_2(t)J_2(v)\) 时 \(<.000257 M_n\)。三种估计均可乘同一真实左陈掩码，使用 \(M_n\) 时也须保留两左低根。如果只假定转移实际给的较弱 \(P^-(p+2)>X^\sigma\)，另有针对 \(\sigma,\kappa\) 的真正左陈全段上费。上述 \(P_{14}\) 供给尚不要求 \(u\) 真素和 \(v\in P_2\)，不能用它支付此处全部真实条件的费用。[真实伴随全中心上费](Chen39ActualCentralFee.md) · [实际左陈因子标记](Chen39GenuineLeftCentral.md)

## 同点矩、符号和可检查的剩余输入

在已证 \(P_{14}\) 的真实右集合 \(F\)，取 \(j=J_2,\ P(z)=z^3(2z-1)^3\)。困难行令 \(L(t)\) 数 \(X^{.105}<\ell\le X^{.491}\) 的真素因子，取
\[
 S_\star=(\log q)\,j(v)P(j(u))^2[2j(u)-1-L(t)],\qquad
 T=(\log q)j(v)1_{\{u,t\ {\rm prime}\}}.
\]
中心半素上 \(L(t)=1\)，素点上 \(L(t)=0\)。在所有 \(u\) 真素点，包括整段 \(t=rs\)，这两个权完全相同。对每个原困难目标在同一低粗支撑、任选同一非负真左掩码时，无条件有
\[
 0\le\sum(T-S_\star)<7.18\cdot10^{-9}M_n.
\]
这里的 \(c=.0015\) 属于 \(P_{14}\) 库存。单一 \(t\) 标签的最大模指数 .491，完整二阶矩只留在 \(v,u\) 两式。其余三行第四式本身只须 \(P_2\)，可直接用非负分数 \((\log q)j(v)j(u)[1-L(t)]\)，正支撑恰满足该行真右目标。[两种物理单标签分数与真正左陈能量条件](Chen39SingleMiddleMarker.md) · [已编译的点态 Lean 定理](Chen39DirectedParity.lean)

在原端点的等 P13 库存上，同一次数的六次最小二乘多项式给出更紧的同点一侧界 \(0\le\sum(T-S_P)<1.897\cdot10^{-11}M_n\)。对应 P14 值为 \(8.83\cdot10^{-12}M_n\)。使用固定十次多项式时 P13 误差上界为 \(1.40\cdot10^{-17}M_n\)。优化的变量是同一个实际 \(j(u)\)，新增的显式模数仍只有一枚 \(t\) 素标签。这些一侧界允许乘同一真实左掩码，并且没有给 \(\sum S_P\) 正性。[有理 Gram 矩阵证书](Chen39PreparedMoment.py)

从未经 \(P_2(t)\) 预筛的真实母列出发，只保留一个完整矩 \(j(v)\) 也能估计正误收。分别数 \(t,u\) 的短素因子，用分数 \((\log q)j(v)(1-N(t)-N(u))\)，两标签不相乘。取 \(X^{.49999}\) 时，同点正误收 \(<2.656\cdot10^{-8}M_n\)。截为 \(\sqrt X/\log^B X\) 时，每个目标上的同点正误收 \(O_{\kappa,B}(M_n\log\log X/\log X)\)，证明只用固定真 \(r\) 的六根整数上筛。分数的负项需要另外控制。把 \(v\) 指定为高粗 \(P_2\) 的实际母列给出了严格反向估计。凡分数是两个各自合格的短标签函数之和、在双素点归一为 1，实际零频均 \(<-.00167 M_R\)。各原目标的低粗同点总和也 \(<-.00167M_n\)。在转移给出的真左陈、同时带两个实际短标签的库存上，相应负分项为 \(\le-c_0X/\log^5X\)。[短标签一侧估计与分离函数的算术反例](Chen39SeparateShortTags.md)

还得到严格正的真实短矩分项。固定 \(v\in P_2\) 的 Chen 母列，在 \(.0011<\log_X r,\log_X s\le.0012\) 分别指定 \(r\mid t,s\mid u\)，筛两个余因子成 \(P_{14}\) 且排除其余短素因子。粗左质量 \(>.000049M_n\)，冻结后可令同一 \(p,q\) 均真陈。此时 \(t,u\) 都是真合数且在 \(P_{15}\)。两个 \(J_1\) 短矩相对联合二、三阶检验的改善乘积有严格下界 \(5.9\cdot10^{-11}M_n\)。再回到指定 \(t\in P_2\) 的原中心母列，用两枚至多 \(X^{.000001}\) 的素标签替换原低筛模级的一部分，可保留同一原两外端，且 \(v,u\) 均是真合数、各在 \(P_{14}\)，粗左联合质量 \(>.0000602M_n\)。这条构造把原 \(X^{.0022}\) 的伴随粗截止施于去标余因子，两个伴随本身的最小素因子都在指定短带。[实际正的有号矩分项与两种真库存](Chen39UniqueShortMoment.md)

完整的 \(J_2(3J_2-2J_3)\) 在平方自由整数上等于素数指示。截在 \(X^{.4}\) 时，带一枚可见素因子的半素 \(rs\) 留下 \(\psi(y)=y^3(2-y)(3-2y)\)，\(y=\log r/\log(rs)\)。看不见素因子时仍取 1。在预备 \(P_2\) 支撑上，任意固定幂的这份检验只用一枚短素标签，与 \(J_1\) 同模级。已见因子上的错误至多为截短 \(J_1\) 的 \(3/4\)。原 \((.105,.491)\) 比较母列的 \(\log r\log s\) 错误质量仍占 \(30.1203\%\)。两个真实 \(q\)、真左陈、六式平方自由的反例分别在 \(t\) 与 \(u\) 上显示短矩都为 1。二级换列还给真实耦合混合矩的独立有理负损失界。单独各式的正边缘不能提供同一 \(q\) 的正联合分数。[同点矩的物理校准与有限反例](Chen39ShortMoment.md) · [保留耦合的 Gram 费用](bilinear-part/CoupledSemiprimeFees.md)

另有直接检验三个目标的有限反例。取 \(X=10^9\)、原右窗、\(q\equiv47\bmod150\)、额外粗截止 31，并逐点要求真 \(q\)、真左陈及全积平方自由。设 \(A=\{t\text{ 素}\},B=\{v\in P_2\},C=\{u\text{ 素}\}\)。在原测试的 \(t\in P_2,\ v,u\in P_{15}\) 预筛母列上，\(n=1855519654\) 的 \((|AB|,|AC|,|BC|,|ABC|)=(28,8,24,0)\)，\(n=1843006426\) 的四个数为 \((27,3,25,0)\)。去掉这三个预筛上限，第三个数分别变为 35、33，其余数值照旧。本轮在同一分段整数筛中复核了两套口径。该反例适用于所选轮类的逐目标拼接，两个目标换轮类仍有真解。[实际窗口审计脚本](Chen39PhysicalJointMoment.py) · [另一份完整枚举](../check_hard_cofactor_counts.py) · [替换轮类的真见证](../Chen39TwoFiniteTargets.lean)

一项充分输入可直接写在真正的左陈卷积上。逐轮令 \(s=S_\star/\log X\) 或取上述其余轮的对应非负分数，\(K=\sum s\)，\(A\) 为原物理块的真左陈指示，\(C_b\) 为原四右粗根参考库存，\(e=s-(K/|C_b|)1_{C_b}\)。若对每个充分大 \(X\) 有 \(K>0\)，且
\[
 \int_0^1|\widehat A|^2|\widehat e|^2
      \ll K^2 X^{1-\delta}/\log^4 X
\]
对某固定 \(\delta>0\) 成立，则原窗除幂次例外外有同一 \(n=p+q\) 使 \(p,q,q+6\) 均真陈。这两条实际估计均待证明。有限的 \(10^9,10^{10},10^{11}\) 在四个所查轮上都有正的相应右零频。它们没有给出渐近能量界。[有限四轮完整枚举和该充分条件](Chen39SingleMiddleMarker.md)

## 复算

以下在本目录运行。Python 证书使用外向有理界。最后的整数枚举只对指定尺度得出结论。解析输入及其适用模级在各证明文件中分别列出。Lean 核验点态逻辑和队长提供的物理端点引理，目前尚无原三陈结论的无条件 Lean 证明。

~~~powershell
python -B -u weight-part/Chen39BuchstabForwardCertificate.py --fine --hybrid --variable --joint --composite-tags --continuous-tags --retuned-layers --companion-cap 13 --companion-exponent 22 --tail-mesh 4000 --mark-cut .291 --require-positive
python -B -u weight-part/Chen39AsymmetricCompanions.py --enhanced
python -B -u weight-part/Chen39BuchstabForwardCertificate.py --fine --hybrid --joint
python -B -u Chen39JointCentralCertificate.py
python -B Chen39ActualCentralFee.py
python -B Chen39GenuineLeftCentral.py
python -B Chen39ShortMomentCertificate.py
python -B Chen39UniqueShortMoment.py
python -B Chen39PreparedMoment.py
python -B bilinear-part/verify_double_composite.py
python -B Chen39PhysicalJointMoment.py 1000000000 1855519654 1843006426 --cut 31 --mod 150 --wheel 47
python -B Chen39RightParityCensus.py 1000000000 --wheel 347 --cross-check
python -B Chen39RightParityCensus.py 1000000000 --easy-endpoints --wheel 11 --cross-check
~~~

在工作区的 \(\texttt{goldbach-two-sol-1130/lean}\) 使用仓库配置的 Lake v4.36 并把项目已有 \(\texttt{finitefamily}\)、\(\texttt{audit39public}\)、\(\texttt{fast-sol/.build}\) 加入 \(\texttt{LEAN_PATH}\)，运行 \(\texttt{lake env lean -DautoImplicit=false -DwarningAsError=true goldbach-chen-39ed/astra-central/Chen39DirectedParity.lean}\)。九个已列出定理的公理均只有 \(\texttt{propext},\texttt{Classical.choice},\texttt{Quot.sound}\)。队长另将每个固定约化轮类上排序双素比较母列的符号比极限 \(-121/879\) 编入 \(\texttt{signed_ratio_limit}\)。该母列没有施加真 \(q=rs-6\)、两个伴随或真实左陈掩码。[固定约化轮类的符号比极限](../Chen39PhysicalSignedBenchmark.lean)

P13 所用的实际整数四素单标及两个伴随的同点扣费在 \(\texttt{actual_joint_score_four_le_factor_test}\) 中编译通过。联合示例中真陈 \(p,q\) 的结论属于上述互补 \(v\)-指定母列，对原三陈题的条件性结论另要求实右零频和真左相关。[实际整数点权](weight-part/Chen39LowerMarkerPointwise.lean)
