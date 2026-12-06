# 39ed 固定五支路的正向、标记与逆筛主量核验

**fixed_five_p2_supply** 和 **fixed_five_p2_with_true_left** 已严格编译。它们对原窗的困难类给出同一右点上的 \(q+6\in P_2\) 及 \(q+8=5u\)、\(u\) 真素。后者在一个幂次节省的目标例外集之外保留真陈左端和六式全积平方自由。公理检查仅列出 Lean 的三个标准公理。冻结题还需要同一个 \(q\) 上的 \(q,q+6\) 真素性及 \(q+2\in P_2\)。[无条件 P₂ 供给](Chen39P2SupplyClosed.lean#L24) [同点真陈左端](Chen39P2SupplyClosed.lean#L38) 严格编译日志

## 当前已接通的主项

以 \(E=e^\gamma\)、\(Z=\lceil X^{91/1000}\rceil\)、\(Y=\lceil X^{1/3}\rceil\)、\(S=\lfloor X^{249/1000}\rfloor\) 记当前参数。正向主量单位是 \(\overline M=(B-A)/(\varphi(210)\log X)\)。对物理轮 \(1050\)，全库存的已证上界给 \(C(J)/\varphi(1050)\le(11/20)\overline M\)。这里使用已严格编译的 \(a=1/11\) 库存作为上包络，实际正向的 \(Z\) 更大。逆方的深度二上筛取 \(D_T=S^2\)，与正方共用同一个 Farey–Brun 小块 \(B_A\)。密度比为 \(V_1(S,w)/V_1(Z,w)\le 91/249+o(1)\)。[原整数窗口归一与库存上界](Chen39P2SwitchMass.lean) [同一个小块模型](Chen39ReverseFareyBrun.lean#L343) [大块密度比](Chen39SwitchDensityRatio.lean#L81)

令 \(P=2E\overline M B_A V_1(Z,w)\)。逆向的实际无权扣项 \(T\) 已接为 \(T\le(101/1000)P+\varepsilon X/\log^6X\)，其中不等式右端的对数误差系数可任意小。同一正向载体中，使用 \(\omega(u)=\log u/\log X\) 同时计基本项 \(S_1^\omega\) 与标记项 \(S_2^\omega\)。真实右端 \(P_2\) 纤维的有限上游条件是
\[
 S_1^\omega-\frac12S_2^\omega\ \ge\ \frac{21}{400}P .
\]
接上后 Lean 给出 \(\frac1{500}P-\frac{\varepsilon}{2}X/\log^6X-\#\operatorname{rightBad}(2X,w)\) 的纤维下界。逆端粗糙代替真 \(u\) 只在上界中使用，正向得分保持真 \(u\) 和同一点的所有小素数条件。[真实正向载体和平方自由扣项](Chen39P2SwitchFiber.lean#L27) [逆向扣项和条件出口](Chen39P2SwitchApplication.lean#L166)

正向的数值余地来自深度 \(4\) 的归一系数至少 \(1098/4000\)，以及标记全项的上界 \(443/1000\)。这两个系数留下 \(0.053P\)，高于条件出口的 \(0.0525P\)。标记在指数 \(0.133,0.224\) 分开控制。真实基本余项、标记倒数和、标记 BV 及全窗低块误差已在同一正向载体上合并，因而条件出口的前提已无条件给出。[深度四与可变上筛](Chen39P2ForwardSieveMain.lean) [三段标记积分和数值余量](Chen39P2MarkingCap.lean) [正向基本余项与全窗低块误差](Chen39P2BasicRowBudget.lean#L200) [正向净计分](Chen39P2SupplyClosed.lean#L19)

当前实现直接令 \(s_r=\min(4,(.497-\log r/\log X)/.091)\)、\(D_r=\lfloor Z^{s_r}\rfloor\)。Lean 已证明 \(\lceil D_r^{1/s_r}\rceil=Z\)、\(3/2\le s_r\le4\) 和 \(rD_r\le16X^{.497}\)。对充分大的 \(X\)，含固定 \(210\) 轮和小块级别 \(X^{1/2000}\) 的总模数进入 \(\lfloor X^{.4995}\rfloor\)。大块因子严格低于 \(Z\le r\)，每个合成模数的最大素因子就是 \(r\)，标记误差只求和一次。真实标记行的总绝对余项和真实标记主系数 \(<443/1000\) 均已严格编译。正向主量和实际余项已在同一个载体上装配，全窗低块损失用偶截断的超量支付。[实际整数标记级别](Chen39P2MarkerIntegerLevel.lean#L149) [正向原窗加权 BV](../Chen39MixedBV.lean#L180) [实际标记余项](Chen39P2MarkedRowBudget.lean#L182) [实际标记主系数](Chen39P2MarkedCapApplied.lean#L120) [正向同点装配](Chen39P2ForwardObserved.lean#L142)

## 同一目标、同一点与局部根

固定原窗内的硬目标 \(n\equiv4\pmod6\)、\(n\equiv1,4\pmod5\)。记 \(A=\lfloor X/6\rfloor\)、\(B=\lfloor7X/40\rfloor\)，以 \(u\in I=(A,B]\) 为正向变量。逆向的准确窗是 \(t\in J=(5A-2,5B-2]\)，其中 \(t=5u-2=q+6\)、\(q=t-6\)、\(p=n+6-t\)。固定 \(a_n=131\) 若 \(n\bmod 7\in\{0,2\}\)，否则固定 \(a_n=191\)。正向取 \(u\equiv a_n\pmod{210}\)，逆向取 \(t\equiv5a_n-2\pmod{1050}\)。两者都是约化类，且由 \(u=(t+2)/5\) 恢复同一点。\(t\bmod7\) 依次是 2、1，两种选择均使六式避开 7。两正向类均为 \(11\pmod {30}\)，四个伴随式及 \(u,t\) 对 2、3、5 的条件已由轮和硬目标类满足。[确切窗与仿射换元](Chen39TripleSwitch.lean#L90) [七轮选行](Chen39TripleSwitchSeven.lean#L7)

在 \(t\) 坐标记

\[
R_\ell=\{0,-2,4,6,n+6,n+8\}\pmod\ell,\qquad \nu_\ell=|R_\ell|,\qquad
g_A(\ell)=\frac{\nu_\ell-1}{\ell-1},\qquad
V_A(n,w)=\prod_{7<\ell\le w}(1-g_A(\ell)).
\]

积中均取素数。正向的真素 \(u\) 在这段排除 \(t=-2\)，逆向的三素积各因子 \(\ge Z>w\) 排除 \(t=0\)。因此正向的小块禁根在 \(u\) 坐标为 \(5^{-1}\{2,6,8,n+8,n+10\}\setminus\{0\}\)，逆向在 \(t\) 坐标为 \(R_\ell\setminus\{0\}\)。两边在单位类中均扣 \(\nu_\ell-1\) 项，根碰撞仍给相等密度。对 \(w<\ell<Z\)，正向筛 \(t\) 指定禁根 \(u=2/5\)。对 \(w<\ell<S\)，逆向筛 \(u\) 指定禁根 \(t=-2\)。正向的标记素数 \(r\in[Z,Y)\) 同样指定 \(u=2/5\)，并且 \(r\) 在大小块素数之外。单根密度均为 \(1/(\ell-1)\)。[共同根数](Chen39TripleSwitch.lean#L152) [正向单根类](../fast-sol/Chen39CofactorP4Rows.lean#L12) [逆向单根类与 CRT 支撑](Chen39TripleBVCompression.lean#L105)

## 逐类分母、共同归一与两套逆扣

写 \(V_1(H,w)=\prod_{w<\ell<H}(1-1/(\ell-1))\)，\(M_{210}=(\pi(B)-\pi(A))/48\)。对平方自由除数记 \(\Phi(d)=\prod_{\ell\mid d}(\ell-1)\)。一个实际约化 CRT 类的无权中心分别为

| 行 | 合成模 | 一个约化类的中心 |
|---|---|---|
| 正向 | \(210d_A d_T\) | \(M_{210}/(\Phi(d_A)\Phi(d_T))\) |
| 正向标记 \(r\mid t\) | \(210r d_A d_T\) | \(M_{210}/((r-1)\Phi(d_A)\Phi(d_T))\) |
| 逆向库存 | \(1050d_A d_T\) | \(C_h(J)/(240\Phi(d_A)\Phi(d_T))\) |

每行约化类数恰为 \(\prod_{\ell\mid d_A}(\nu_\ell-1)\)。逆方第一步的 \(C_h(J)\) 是与物理模数 \(h=1050d_A d_T\) 互素的库存。两枚高素数不会碰到 \(h\)，唯一的低素 \(r\) 只有在 \(r\mid d_T\) 时被互素中心删去。可用已编译的有符号中心更换在全行的余项中把 \(C_h(J)\) 换成无模限制的 \(C(J)\)。此后逆方主量是 \(C(J)/\varphi(1050)\) 乘两个筛块模型。正向比较尺度为 \(M_{210} V_A(n,w)V_1(Z,w)\)。[逆方分母与 CRT 类数](Chen39TripleBVCompression.lean#L176) [互素中心与足量余项](Chen39TripleBVReverseSieve.lean#L19)

采用现有正向对数权时，直接用 \(\vartheta_X(u)=\mathbf1_{\mathrm{Prime}(u)}\log u/\log X\)。正向及标记同用此权，逆扣和平方项用无权上界。在 \(I\) 上 \(0\le\vartheta_X(u)\le1\)，这使有限计分仍给真实点数的下界。正向精确 BV 中心归一后为 \(\overline M=(B-A)/(48\log X)\)。由于 \(|J|=5(B-A)\)、\(\varphi(1050)=240=5\varphi(210)\)，必有

\[
\frac{C(J)/\varphi(1050)}{\overline M}=\frac{C(J)\log X}{|J|}.
\]

同一 \(J\) 的两个端点都与 \(X\) 同阶。若选用无权写法，PNT 给 \(M_{210}\sim\overline M\)。有限证明可以一直保留 \(\overline M\)。[标记的实际对数权中心](../fast-sol/Chen39CofactorMarkedBV.lean#L134) [有限记分与归一权](Chen39P2SwitchDebit.lean#L64) [端点 PNT](Chen39TripleBVStockAudit.lean#L11)

旧 Matomäki–Shao 四项账本用 \(a=1/10\)、\(b=1/3-\varepsilon\)、\(c_s=1/6\)，即 \(Z\approx X^a\)、\(Y\approx X^b\)、\(S\approx X^{c_s}\)。两逆扣的库存是 \(T_1\) 的一低两高有序积除以 2，以及 \(T_2\) 的三高有序积除以 6。评分中的额外系数依次是 \(1/2\)、\(1\)。两个库存 \(C_j(J)\) 分别在同一个 \(J\) 上计，去高素重复只产生 \(O(X/Z)\) 误差。两项的逆筛高度比均为 \(V_1(S,w)/V_1(Z,w)\to3/5\)；共同前向尺度下的合计扣项为

\[
\frac35 F((1/2-3\varepsilon)/c_s)\left(\frac12 I_1+I_2\right)+o(1),
\quad
I_1=\int_a^b\int_b^{(1-h)/2}\frac{dk\,dh}{hk(1-h-k)},\quad
I_2=\int_b^{1/3}\int_h^{(1-h)/2}\frac{dk\,dh}{hk(1-h-k)}.
\]

原四项稿用 30/150 轮，\(M_{30}=6M_{210}\) 且 \(C_j(J)/\varphi(150)=6C_j(J)/\varphi(1050)\)，其小块产品另含 \((7-\nu_7)/6\)。固定单一合格七轮行后去掉该因子。若把所有 \(7-\nu_7\) 个合格七轮行相加，则正反两侧都恢复 30/150 轮的主量。原文 A.4 中以斜率的 Euler 因子配平的步骤在此由轮的两枚 totient 与窗长配平。该旧方案用 \(D_A=X^\varepsilon\)、总大块额度 \(D=X^{1/2-3\varepsilon}\)、标记额度 \(D/r\)，模数 \(\ll X^{1/2-2\varepsilon}\)。正、标、逆的大块深度分别为 \(5-30\varepsilon\)、\((1/2-3\varepsilon-h)/a\)、\(3-18\varepsilon\)，其中 \(h=\log r/\log X\)。这些额度是本地同点改造的安全额度。原文前后不分五维小块，其基本、反向层级取 \(x^{1/2-\varepsilon}\)，标记积分用经移动截断的 \(5-10\varepsilon-10h\)。[原四项账本与切换假设](https://arxiv.org/pdf/1512.03213#page=29) [原文 A.4–A.5](https://arxiv.org/pdf/1512.03213#page=32) [本地旧参数](39ed-固定五的陈氏P2切换.md)

当前 Heath-Brown–Li 单项账本用 \(Z=\lceil X^{1/11}\rceil\)、\(Y=\lceil X^{1/3}\rceil\)、\(S=\lceil X^{1/6}\rceil\)，记 \(a=1/11,b=1/3,c_s=1/6,d=249/500\)。\(t<Y^3\) 排除三高支路。一低两高的有序库存除以 2，评分仍另扣其一半。原文 §4.3 对整段的 \(\#W\) 给渐近式，局部窗上相同的主量写为

\[
C(J)=\tfrac12\sum_{\substack{Z\le r<Y,\ Y\le s,v\le X\\L<rsv\le U}}1
      =\frac{|J|}{\log X}(I(a)+o(1)),\qquad
I(a)=\int_a^{1/3}\frac{\log(2-3h)}{h(1-h)}\,dh.
\]

这里求和变量为真素，\((L,U]\) 是确切 \(J\)。\(s=v\) 的原始有序库存 \(O(U/(Y-1))\)。从双积分消掉高素数的比例变量来自 \(\int_{1/3}^{(1-h)/2} dk/[k(1-h-k)]=\log(2-3h)/(1-h)\)。逆方高度比 \(V_1(S,w)/V_1(Z,w)\to6/11\)，因此逆扣的原单位系数为 \(\frac12(6/11)F(d/c_s)I(a)\)。若除以 \(2e^\gamma\)，系数是 \(a I(a)/(2d)\)。当前 Lean 已编库存端点公式、两端 PNT 的一致近似、对角上界、加权 BV 和把单项逆扣注入同点库存。要完成库存主量只需上述渐近的上界方向。[Heath-Brown–Li §4.3，式 (42)–(43)](https://arxiv.org/pdf/1504.00533#page=14) [本地库存核](Chen39TripleBVStockAudit.lean#L49) [逆扣注入](Chen39TripleBVReverseSieve.lean#L131)

## 前后余项与可用筛深度

当前取 \(D_A\le X^{1/1000}\)、逆向 \(D_T\le X^d\)，标记行 \(D_T(r)\le X^d/r\)。物理模数至多 \(1050X^{499/1000}\)，最终可置于 \(X^{999/2000}\) 以下。分块按 \(\ell\le w\)、\(w<\ell<Z\)、\(r\ge Z\) 分开，标记是合成模数中最大素因子。同一 \(n\) 的不同标记和除数用不同模数。逐行约化类数最多 \(5^{\omega(d_A)}\)。Heath-Brown–Li §3.5 Lemma 2 对每一素因子独立闭区间、所有约化类的最大误差和带 \(\tau(h)^k\) 模数和给出 BV，中心为同模互素库存。\(J\) 及 \(I\) 都取两个前缀之差。旧 \(T_1,T_2\) 在纸面上都可代这些因子区间，当前已编译的 `actual_reverse_stock_upper` 参数是 \([\lceil X^{1/11}\rceil,\lceil X^{1/3}\rceil)\) 一低、\(\lceil X^{1/3}\rceil\) 起两高，并直接给出 \(C(J)\) 的有符号 CRT 主项与 \(\epsilon X/\log^6X\) 余项。该类型仍需传入真正的点态逆筛上权。[Heath-Brown–Li Lemmas 1–2](https://arxiv.org/pdf/1504.00533#page=10) [本地已编译逆筛上界](Chen39TripleBVReverseSieve.lean#L73) 核验日志

正方的 `affine_divisor_box_remainders` 与 `marked_box_remainders` 使用同一组小块偶截断，对一般有限 `rows r` 有一次总误差，准确留有 \((r-1)^{-1}\)。取 `Chen39MixedBV.weighted_class_error` 的 \(\theta=999/2000\)、根重数 5、\(W=210\)、\(z=X\)，直接支付两者的 \(\sum 5^{\omega(d)}\operatorname{classError}(A,B,210d)\)。该通用定理的端点恰是 \(A,B\)。`finite_p3_row_context` 也采用这套根和窗，其类型固定幂次为 \(B_0^{16},B_0^{48},B_0^{36}\)，可复用低块构造和 `smallGap` 证明。HBL 行级的范围可直接取通用的 `rows r`。\(\vartheta_X\) 的误差比原对数权的界再除 \(\log X\)。[正方标记余项](../fast-sol/Chen39CofactorMarkedBV.lean#L134) [通用亚半次加权 BV](../Chen39MixedBV.lean#L180) [现成 P₃ 行上下文](../fast-sol/Chen39CofactorP3RowContext.lean#L56)

当前满额线性正筛深度 \(d/a=2739/500\)，标记行的深度在 \([2717/1500,2239/500]+o(1)\)，逆筛深度 \(d/c_s=747/250\)。原稿拟用大于 4 的正筛比较。已有 `fixed_rosser_lower_at_depth` 可选固定深度 4，正向改用 \(D_T=Z^4\)，归一系数 \(f_0(4)=\log3/4\)。对标记选择

\[
D_T(r)=\min\{Z^4,\lfloor X^d/r\rfloor\},\qquad s_r=\frac{\log D_T(r)}{\log Z}.
\]

这样整数筛点 \(\lceil D_T(r)^{1/s_r}\rceil\) 恰为 \(Z\)，深度最终在 \([3/2,4]\)。逆方取 \(D_T=\lfloor X^d\rfloor\)、\(s_S=\log D_T/\log S\)，同样精确得到整数筛点 \(S\)。官仓 `exists_upperRosserDensity_at_natCeil_of_suzuki_allDepth` 与 `eventually_all_odd_depth_suzuki_error_upper_window` 覆盖两类深度。前者还需 \(s\le\operatorname{sourceSigma}(D;16)\)，在统一门槛下由固定上限 4 支付。\([3/2,3]\) 用 \(F_0(s)=1/s\)，\([3,4]\) 用已编的第二段积分公式。快组严格编译的 `cofactor_upper_two` 和 `cofactor_band_lower_at_three` 只有深度 2 上和深度 3 下。最高标记指数 \(1/3\) 加固定二上预算 \(2/11\) 已超过半次。固定三下的 \(f_0(3)=\log2/3\) 低于该方案两项扣减总量，固定二上的逆筛系数也会吃掉原净余量。[全窗口上筛](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/BalancedThreeFactorGap.lean#L17795) [统一上筛误差](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/BalancedThreeFactorGap.lean#L17639) [第一段下筛](../fast-sol/Chen39LinearSieveAuditNear.lean#L55) [第二段上筛](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/RoughFifthMass.lean#L33140) 快组二上 快组三下

## 五维小块模型与进入 \(P_2\) 的计分条件

正反可以用同一组 `FareyBrun` 素数块及同一截断阶数，因两侧逐素 \(g_A\) 完全相等。对 \(\ell\ge11\)，\(0\le g_A(\ell)\le5/(\ell-1)\le6/\ell\)，每块的 \(g_A\) 总和由 `block_mass` 给到 24。`farey_rank_tail` 给统一 \(e_K=e^{168}/2^{2K}\)，`rank_support` 保证支撑 \(d_A\le w^{8(K+2)}\)。令 \(B_A\) 为偶截断模型，`product_even_truncations_ge_product` 和 `product_truncation_upper` 给出

\[
V_A\le B_A\le e^{e_K}V_A .
\]

相同块的点态偶截断 \(A^+\) 非负且覆盖实际小块指示 \(I_A\)。从 `prod_truncation_eq_sum_choices` 展开时，每个平方自由除数由块交唯一恢复选择，系数为 \((-1)^{\omega(d_A)}\) 或 0。因此逆方将 `A⁺` 和大块 Rosser 上权相乘后满足 `actual_reverse_stock_upper` 的逐行绝对值一，`rowResidues_card` 和 `row_totient` 使主项拆成 \((C(J)/240)B_A\) 乘线性上筛模型。以 \(f,F\) 记原单位线性筛函数。扣除余误前，正向下筛、正向标记上筛、逆向上筛依次比较到

\[
\overline M B_A V_1(Z,w)(f(4)-\epsilon),\qquad
\overline M B_A V_1(Z,w)\frac{F(s_r)+\epsilon}{r-1},\qquad
\frac{C(J)}{240} B_A V_1(S,w)(F(s_S)+\epsilon).
\]

标记主量再对 \(r\in[Z,Y)\) 求和并乘评分系数 \(1/2\)，即积分型的扣项。旧两逆项分别把最后一式的 \(C(J)\) 换成 \(C_j(J)\)，并使用各自的评分系数。正方下筛可以用同一个 \(A^+\)，再以 `observed_box_gap` 支付 \(\sum \vartheta_X(A^+-I_A)\)。它用的是同窗余项，依次把单块截断次数从 \(2r_j\) 增至 \(2r_j+1\)。归一后损失至多

\[
\overline M V_A(\exp(e_K)-1+e_K\exp(e_K))+(2+2m)E_X,
\]

其中 \(m\) 是块数，\(E_X\) 是归一后 BV 界。取 \(\beta=\texttt{lowExponent}(K)/5\)、\(w=\lfloor X^\beta\rfloor\)，则小块支撑至多 \(X^{1/2000}\)。`eventually_rank_gap_le_lowExponent` 允许误差因子小于 \(\beta\) 的任意固定倍数。`exists_goldbach_inverse_interval_bound` 给 \(V_1(Z,w)\gg\beta/a\)，这能支付全窗小块 gap。逆扣需要另一方向 \(V_1(S,w)/V_1(Z,w)\le6/11+o(1)\)，可直接用 `mertensSecond` 对两端给 \(\sum_{Z\le\ell<S}1/\ell\) 的下界，再用 \(\log(1-1/(\ell-1))\le-1/\ell\)。\(V_A\gg\log^{-5}X\) 对 \(n\) 一致，可由六根轮产品乘一枚 Mertens 因子恢复。以上只需固定一个足够大的 \(K\)。[低块尾与选秩](../fast-sol/Chen39CofactorP4Rank.lean#L21) [观察值的低块 gap](../fast-sol/Chen39CofactorBrunGap.lean#L12) [正向低块 gap 的应用](../fast-sol/Chen39CofactorP4Hybrid.lean#L63) [Farey–Brun 模型上界](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/FareyInitialSieveLower.lean#L611) [低块产品的六根分解](../fast-sol/Chen39CofactorRoughSupply.lean#L64) [区间 Mertens](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/RoughFifthMass.lean#L44224) [反积上界](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/RoughFifthMass.lean#L44787)

因此可把下一个 Lean 接口压成一条统一的有余量三项式。记 \(\mathcal M=\overline M V_A(n,w)V_1(Z,w)\)，令 \(S_1^{\vartheta},S_2^{\vartheta}\) 为真正的正向及标记计数，\(T^+\) 为放宽 \(u\) 到 \(S\)-粗糙后的同点无权库存。所需为某固定 \(\delta>0\) 的

\[
S_1^{\vartheta}-\tfrac12 S_2^{\vartheta}-\tfrac12 T^+\ge\delta\mathcal M
\qquad\text{对所有充分大的 }X\text{ 和每个硬目标 }n .
\]

前后余项的接口已涵盖各个物理窗及约化类，统一 `cofactor_upper_by_depth`、正向 `cofactor_hybrid_lower_four` 和带权 `p2_count_ge_debits` 的最近严格日志均只有标准公理。总装使用实际前向和逆向筛行、点态权及其因子式、归一标记主量的上界和真实库存上界。平方自由项可令 `sf u := rightOf u ∉ rightBad (2*X) w`。`right_squarefree` 以三右式 `Clean`、\(u>w\) 真素和 \(q+8=5u\) 给真右四式平方自由，继而给 \(t\) 平方自由。`rightOf` 在原窗单射，`right_bad_card` 把扣去的点数界在 \(18X^{1-\beta}\)，这一界可由已有 `absorb` 消化。统一筛比较日志 有限计分日志 [通用右平方自由预算](../Chen39FixedCofactorSquarefree.lean#L21) [已有同窗注入示例](../fast-sol/Chen39CofactorP3HighRough.lean#L74)

用 \(V_n(w)=\prod_{7<\ell\le w}(1-\nu_\ell/\ell)\) 表示真左转移的六根密度，则 \(V_A=V_n\prod_{7<\ell\le w}(1-1/\ell)^{-1}\)。这个反积 \(\gg\log w\)，且 \(V_1(Z,w)\gg\beta/a\) 和 \(\overline M\asymp X/\log X\)，所以 \(\mathcal M\gg_\beta X V_n(w)\)。上述三项式经有限计分给出逐目标的 \(q+6\in P_2\) 库存。相对供给与真陈转移已合成，保留同一个 \(q\)。冻结结果还需要同一个 \(q\) 的 \(q,q+6\) 真素及 \(q+2\) 的 \(P_2\) 条件。[轮上 Mertens 因子](../fast-sol/Chen39CofactorDensityScale.lean#L19) [已编真陈转移](Chen39AffineP2Transfer.lean#L29) [冻结声明](../../public/statement.txt)
