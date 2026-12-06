# 39ed 模 30 余 4 支路的左因子区间

令 \(p=5v-2\)、\(q=T-p\)。原窗口是 \(p,q\in(\lfloor3X/5\rfloor,2\lfloor3X/5\rfloor]\)，并要求 \(p\equiv23\)、\(q\equiv11\pmod{30}\)。原计数中 \(q,v\) 都是真陈素数。于是 \(p+2=5v\) 恰有两个素因子。这次保留同一个见证及原幂次例外集，并把 \(p\) 的最大、最小因子推离均分区间。 [原窗口成员](Chen39FiveDilatedOriginal.lean#L28)

## 原窗口中的因子区间

对每个充分大的固定筛秩 \(Q\)，有 \(c_Q,\gamma_Q,\rho_Q,\delta_Q>0\) 和 \(K=K_0+(4D+12)(\lfloor\log_2 Q\rfloor+1)\)。充分大 \(X\) 时，除了至多 \(210^2X^{1-\rho_Q}\) 个目标，在每个 \(X+\lfloor X/2\rfloor<T\le2X\)、\(T\equiv4\pmod{30}\) 上有至少 \(c_QX/(1+\log X)^7\) 个不同的 \(q\)，且六个原式全积平方自由。

若某个见证的 \(j=\Omega(p)\ge2\)，则有素数 \(r\mid p\) 满足 \(r>T^{1/j+\delta_Q}\)。余因子 \(d=p/r<T^{1-1/j-\delta_Q}\) 且 \(\Omega(d)=j-1\)。特别地，\(j=2\) 时两个素因子分别落在 \(T^{1/2+\delta_Q}\) 之上和 \(T^{1/2-\delta_Q}\) 之下。\(j=3\) 时另有不同素因子 \(s<T^{1/3-\delta_Q/2}\)。所有左因子还保留旧下界 \(X^{\gamma_Q}\)。这些同点约束与 \(\Omega(p)+\Omega(q+6)+\Omega(q+8)<K\) 同时成立。 [原窗口净计数](Chen39FiveDilatedPrimeGapFinal.lean#L161) [互补因子区间](Chen39FiveDilatedLeftIntervals.lean#L11)

## 标记筛与费用

用 \(N=(\lfloor3X/5\rfloor)/5\)、\(S=(T+1)/5\)、\(B=3(5N+1)\) 的整数坐标。令 \(Y=\lfloor(3N)^\gamma\rfloor\)，\(V_S(w)\) 为七个实际式在共同锚点的 Euler 积。对标记素数 \(r>Y\)，条件 \(r\mid5v-2\) 把 \(v\) 固定到唯一的模 \(r\) 类。八根仿射上筛给这一行至多 \(9B V_S(Y)/r\) 个候选。小标记 \(r\le Y\) 的纤维由左掩码为空。对 \(r\le T^{3/4}\) 的整段标记，筛余项 \(Y^{4128}\le B^{1/8}\)，而 \(B V_S(Y)/r\gg B^{1/4}/(\log B)^7\)，故每一个标记的余项都进入系数 9。 [标记行界](Chen39FiveDilatedPrimeBand.lean#L45)

Mertens 的区间估计给 \(\sum_{T^a<r\le T^b}r^{-1}\le(b-a)/a+\varepsilon\)。若 \(\zeta\log(B+3)\le\log Y\)，用七根积比较把 \(V_S(Y)\) 换成至多 \(C V_S(w)(1/\zeta)^7\)。因此原候选中落入该标记带的费用至多
\[
 C' N V_S(w)(1/\zeta)^7\big((b-a)/a+\varepsilon\big).
\]
对 \(2\le j\le K\) 取 \(a_j=1/j-\delta\)、\(b_j=1/j+\delta\)。证明中用 \(\varepsilon=4K\delta\)，并取 \(\delta=\min(1/(4K),c/(16C'(1/\zeta)^7K^2))\)，其中 \(c N V_S(w)\) 是预留的费用。以原相对主项的一半作为费用，即在每个真目标上保留至少一半已得计数下界。若一个余下的 \(j\) 因子整数所有素因子都不超过 \(T^{b_j}\)，避开该带会迫使 \(p\le T^{1-j\delta}\)。物理窗口给 \(T\le4p\)，而充分大时 \(T^\delta>4\)，矛盾。原窗口映射只损失两个边界点。 [薄带费用和选择](Chen39FiveDilatedPrimeGap.lean#L88)

## P₃ 和 P₂ 所需的额外输入

固定五的另一支路从真素余因子出发，对唯一的高截断仿射式使用 Richert 权，余下各式只过很小截断。其分块参数 \(a=1/4-\eta\)、\(b=1/4+3\eta/4\) 给出正的筛主项余量，约为原线性下筛系数 \(f_0/4\)。这里还要同一个 \(v\) 满足 \(\Omega(v+2)\le2\)。在那组 P₃ 参数下，标记后的预算把主高块推到级别 \(a+b=1/2-\eta/4\)。如果再独立乘上一个截到 \(N^{1/11}\) 的正线性下筛，它至少需要指数 \(2/11\)，两者超过半次水准至少 \(2/11-1/400\)。这条数值障碍只针对这一乘权方案。 [前向 P₃ 余量](../goldbach-chen-39ed/fast-sol/Chen39VectorRichertProof.md) [级别算术](Chen39FiveDilatedLeftSpectral.lean#L79)

直接给已证明的左陈误差项乘 Richert 权也产生可精确核验的费用。对每个标记素数 \(r>7\)，\(r\mid5v-2\) 是一个约化斜率下的单模类，非零 Fourier 频率恰有既约分母 \(r\)。不同素数的这些频率两两不交。若权为 \(1-\sum_r w_r\mathbf1_{r\mid5v-2}\)，\(w_r\ge0\)，其合并后绝对系数和恰为
\[
 \left|1-\sum_r\frac{w_r}{r}\right|+\sum_r w_r(1-1/r).
\]
有限恒等式允许任意单位相位，因而覆盖实际模类的平移。用旧一致 Fourier 界逐个平移时，费用按权总质量增长。固定幂次素数带上的权总质量可为多项式量级，超过原小频节省 \(\kappa_Q/4\)。要在这一位置真扣掉四因子及以上，需证明带素因子标签的左误差平均抵消，或另给直接的左端供给。 [实际 AP 变换](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L19037) [精确谱费用](Chen39FiveDilatedLeftSpectral.lean#L47)

一个单侧供给足够。取实际 \(v\) 行及 \(q=5(S-v)+1\)。在同一兼容轮行、\(v,S-v\in(N,2N]\) 上，要求至少 \(aQ^{-d}NV_S(w_R)\) 个 \(v\) 具备 `IsChen v`、\(\Omega(5v-2)\le3\) 及固定幂次左清洁，且 \(q,q+2,q+6,q+8\) 通过锚点筛。这里只筛右端的粗糙度。把这个固定的真左支撑和右 canonical 权卷积，右模型主项至少 \(aQ^{-d}c_0\alpha_Q^2N\log B\,V_S(w_R)\)。右端两个原扣减在左权上界一时分别为同一 \(B\log B\,V_S(w_R)\) 乘 \(\operatorname{poly}(Q)(\delta_Q^{\mathrm{rank}}+2^{-Q})\) 与 \(\operatorname{poly}(Q)2^{-2Q}\)，另有可吸收的平方尾。右残差的 Fourier 阈值可取充分小的固定倍数 \(N/(\log N)^6\)。Lean 的有限不等式已把选定真左支撑送到同一点的真 Chen 右端，右边只收取一个有符号项和两个右费用。严格的缺口是同时检测 \(v+2=P_2\) 与 \(5v-2=P_3\) 的左仿射筛主项。 [有限单侧传递](Chen39FiveDilatedLeftSupply.lean#L132) [实际扣减](Chen39FiveDilatedBudgets.lean#L135)

Heath-Brown–Li 的平移三元结果给 `(prime,P₂,P₇₆)`。其论文式 (54) 用所报常数计算得主项余量约 `0.01252`，其中第二伴项的粗糙阈值指数为 `1/410`。Cai 的定理 1 把平移型附加项改到 `P₁₄`，Zhu 的定理 1.1 给 `P₁₁`。Jiamin Li–Jianya Liu 在两伴项同时加权的设定得到无条件 `(prime,P₃,P₆)`。这里的仿射式在切换坐标 \(m=v+2\) 下是 \(5m-12\)。当 \(\ell>7\) 时，\(m,m-2,5m-12\) 的三根不同，普通平移三元筛的基本大素局部因子仍适用。要引用那些常数还需在实际物理窗与随 \(T\) 移动的四个粗糙掩码下重新建立各项带标记主项。已查到的结果没有给上述单侧 P₃ 供给。 [Heath-Brown–Li](https://arxiv.org/pdf/1504.00533#page=18) [Cai 定理 1](https://www.impan.pl/shop/publication/transaction/download/product/92206#page=2) [Zhu 定理 1.1](https://doi.org/10.1142/S1793042125500071) [Li–Liu](https://files.sciengine.com/pdfs/1674-7283/03A30B8ADFEE4523AEABAB417865EBA1.pdf)

若最终要求 \(p\) 为真素，这条支路会给随窗口趋无穷的仿射素对 \(v,5v-2\)，且 \(v+2\) 同时为 \(P_2\)。因子区间定理保留所有这些量词和同一点约束中的已验部分。原冻结题在此支路还缺 \(p\)、\(q+6\) 的素性和 \(q+8=P_2\)。
