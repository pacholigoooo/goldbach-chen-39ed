# 39ed 的 A 未命中集与 B 支真实交叉费用

核查点为官网 39ed 冻结题和官仓 main 提交 \(\texttt{0120cd5b1a0a834c07588b2629ce4229cf4ac772}\)。相对原 \(83b0918\) 的提交 \(\texttt{75740829}\)，GitHub 列出 111 个后续提交。按数学文件的公开冻结声明核对，最接近本题的接口如下。[原冻结题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-cut-39ed11f55ca954f1bb1e72b3#route=representations) · [官仓核查点](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0120cd5b1a0a834c07588b2629ce4229cf4ac772)

- \(\texttt{Taske62fa6098059cb6a4d7e7975}\) 和 \(\texttt{Task0b016850fec2779575d0d080}\) 给小固定模约化类的单列 \(\psi(x;q,a)\) 误差 \(x/(840\log x)\)，阈值 \(x\ge8\cdot10^9\)。它们的冻结左边各只有一个 \(\Lambda\)。其他同批模数拆分也保持单列。[模 12、14、16 的冻结声明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0120cd5b1a0a834c07588b2629ce4229cf4ac772/lean/Conjectures/Cuts/Taske62fa6098059cb6a4d7e7975.lean#L18904) · [模 18、20 的冻结声明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0120cd5b1a0a834c07588b2629ce4229cf4ac772/lean/Conjectures/Cuts/Task0b016850fec2779575d0d080.lean#L15903)
- \(\texttt{ChenTailGrh}\) 在明确的 Dirichlet GRH 下，于 \(\log x\ge4600\) 给 \(p\le x,\ p\) 真素、\(p+2\) 平方自由且为 \(P_2\) 的 \((1/250)x/\log^2x\) 下界。它计前缀中的单陈素数。该前缀结果及 \(\texttt{ChenAllRangeReduction}\) 的中段条件都缺同一 \(p\) 的 \(p+6\) 真素及 \(p+8\) 伴随。[陈素高端声明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0120cd5b1a0a834c07588b2629ce4229cf4ac772/lean/Conjectures/TwinPrimes/ChenTailGrh.lean#L19577) · [全范围归约](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0120cd5b1a0a834c07588b2629ce4229cf4ac772/lean/Conjectures/TwinPrimes/ChenAllRangeReduction.lean#L121)
- \(\texttt{ShiftedChenSwitching}\) 对 \(\epsilon p+h,\ \epsilon=\pm1\) 和任意非负 \(w(p)\) 给带权 \(P_2\) 下界。右边衡量扣掉中素标记、排序三素和平方项后的余额。将另外两个真素指示放进 \(w(p)\) 合法，这些扣项及余额仍须估计。冻结斜率仅为 \(\pm1\)。[带权换序声明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0120cd5b1a0a834c07588b2629ce4229cf4ac772/lean/Conjectures/TwinPrimes/ShiftedChenSwitching.lean#L73)
- \(\texttt{RedTeamAGeometryProgressionShadow}\) 从任给有限母库取出完全无 \((k,n-k)\) 反射同点的子库，所有短区间与进程偏差仍 \(\ll n^{1/4}\)，在母库为真素时另省 \((\log n)^{1/8}\)。\(\texttt{WheelLocalParityCountermodel}\) 构造在全部素数上零值的 \(0\le a\le2\)，同时保有多对数模的 Type I、普通 Möbius 与 Liouville 误差。两条是限制从边际推联合的反例。[反射进程声明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0120cd5b1a0a834c07588b2629ce4229cf4ac772/lean/Conjectures/Goldbach/RedTeamAGeometryProgressionShadow.lean#L4223) · [筛奇偶反例](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0120cd5b1a0a834c07588b2629ce4229cf4ac772/lean/Conjectures/Goldbach/WheelLocalParityCountermodel.lean#L2865)

在这批公开接口中尚无可以调用来给 \(u,5u-2,5u+4\) 或 \(u,5u-8,5u-2\) 同点增长下界的声明。下文的交叉不等式直接用现有真实库存及整数上筛，独立于上述条件性供给。

## 真实 B 正权在 A 命中目标上的上界

令 \(H_X=(X+\lfloor X/2\rfloor,2X]\cap(16+30\mathbb Z)\)，\(L=\log X,\ J=1+\log L\)，\(\mathsf C(x)\) 为真正陈素条件，负值及非正整数视为空。令 \(\mathcal A\) 是任意实际 A 右库，取 \(a\le2X,\ a\equiv17\bmod30,\ \mathsf C(a),\mathsf C(a+6)\)，可取该行的全部实际 A 右端。记 \(m_A=|\mathcal A|\)，

$$
A_0(n)=\sum_{a\in\mathcal A}\mathbf1_{\mathsf C(n-a)},\qquad
E_A=\{n\in H_X:A_0(n)=0\}.
$$

在 B 支沿用 \(p=5w-2,\ v=5u-2,\ n=p+v\)，窗为 \(I_p=(X/2,X]\)、\(I_v=(5X/6,7X/8]\)。设 \(D=\lfloor\sqrt X/L^5\rfloor\)、\(Y=\exp(L/J^4)\)。原实际 \(B_{\pm,t}\) 保留真 \(u,v+6,(v+8)/t\)，\(t\) 为 \(v+8\) 的最小素因子。正臂 \(v=r_1r_2r_3\)、\(Y<r_1<r_2<r_3\le D\)，权为 \(\log u\log v\)。负臂 \(v=rP\)、\(Y<r\le D/Y,\ P>D\)，权为 \(\log u\log r\)。这些中心因子均是真素。真素 \(p,w\) 的左右卷积记 \(P_\pm(n)\)。原 \(V_\pm(n)\) 保留真 \(p\)、左 \(G(w)\mu^2(wv)\) 与同一 \(B_{\pm,t}\)，其中 \(G(w)=\Lambda_2(w)/\log^2w\)。在 \(L^{40}<t\le X^\kappa,\ \kappa<.01\) 内，可按目标独立挑选真实标签及任意固定 \(W\) 的相容轮次。正权的上界均可用完整的标签和轮次覆盖，常数允许依赖 \(W\)。这里所需上界不使用 GRH。[原两类中心和实际权](../normal-sol/39ed-中段半素与三素真权常数.md#升序因子和原权的常数) · [原物理窗及真实标签](Chen39RightSignedModel.md)

对任意 \(E\subseteq H_X\)，令 \(D_\lambda=P_+-\lambda P_-\)，或 \(D_\lambda=V_+-\lambda V_-\)，\(\lambda\ge0\)。对任意整数 \(k\ge1\)，有统一的真实带号不等式

$$
\begin{aligned}
\sum_{\substack{n\in E\\A_0(n)<k}}D_\lambda(n)
&\ge \sum_{n\in E}D_\lambda(n)
-\frac{C_Wm_A}{k}\frac{X^2J^2}{L^6}.
\end{aligned}
\tag{1}
$$

\(k=1\) 即只保留 A 未命中。关键的新混合矩是

$$
\sum_{n\in H_X} A_0(n)V_+(n)\ll_W m_A X^2J^2/L^6 .
\tag{2}
$$

真 \(P_+\le V_+\)，因为实际素 \(w\) 大于右中心每枚因子，且 \(G(w)=1\)。删去一个 \(A_0(n)\ge k\) 的目标时，只需支付其 \(V_+\)，而 \(V_+\le A_0(n)V_+/k\)。这证明 (1)。

### 固定一个 A 右端和一个 B 正点

固定 \(a\in\mathcal A\) 和原右正点 \(v\asymp X\)，写 \(h=v-a\)。同一目标的 A 左值必须为 \(p+h\)。\(h\equiv6\bmod30\) 保证 \(h(h-2)(h+2)\ne0\)，超出原窗的行只会缩小真计数。定义

$$
C_4(h)=\prod_{\substack{\ell\ge17\\\ell\mid h(h-2)(h+2)}}(1-1/\ell)^{-2}.
$$

对左原窗内同时满足 B 的真 \(p\) 条件、左二次权，及 \(\mathsf C(p+h)\) 的总非负质量，有

$$
\sum_{p}\mathbf1_{\mathbb P}(p)G(w)\mu^2(wv)\mathbf1_{\mathsf C(p+h)}
\ll_W XJ\,C_4(h)/L^4+X^{.6}.
\tag{3}
$$

先用 \(O(\sqrt X)\) 支付 \(2\le p+h\le\sqrt X\)。其余真 \(\mathsf C(p+h)\) 行给复合 \(p+h+2\) 的唯一最小素因子标记 \(r\le X^{1/32}\)，超过阈值或 \(p+h+2\) 为素时记 1。标记非 1 时除去一次后的商真素且 \(\gg X^{15/32}\)。B 左 \(w\) 真素或最小因子 \(>X^{1/32}\) 时不用额外标记。否则 \(w\) 是两异素数乘积，用其真最小素数 \(\rho\) 标记，并留 \(G(w)\ll \log\rho/L\)。每条相容行的步长含 \([r,\rho]\)，重复标签只含一次，有冲突时直接为空。

对没有固定在步长里的素数，四个禁根在 \(p\bmod\ell\) 中为 \(0,-2,-h,-h-2\)。两对各自不同，发生碰根时至多合并两个根。删掉固定小素及至多两个标签素给常数损失。取 \(z=\lfloor X^{1/200000}\rfloor\) 用有限 Brun 上筛，每行是 \(O_W(X C_4(h)/([r,\rho]L^4)+X^{1/16})\)。无碰根处有四个根，碰根处的局部比值至多 \(g_\ell^2(1+O(\ell^{-2}))\)。标签 \(r\) 的倒数总费为 \(O(J)\)，\(\rho\) 另带 \(\log\rho/L\) 后的倒数总费为 \(O(1)\)。重复时仍有 \(\sum_\rho\log\rho/(L\rho)\ll1\)。取整项只需加至多 \(O(X^{1/16})\) 条标签行，最后与小端点一起写成 \(X^{.6}\)。平方伴随和真实公因子掩码均允许原来的处理。对真 \(P_+\) 行直接略去 \(\rho\) 即可。[有限进程上筛](../../tools/ChenEightSieve39.lean#L278) · [四根碰撞积](../../tools/Chen39UniformShiftOverlap.lean) · [左二次权的真实小因子](../Chen39QuadraticMobius.md#极不平衡两素的逐目标费用)

### 在真实 B 正库上支付碰根

令 \(B^+(v)\) 为该原右正点的全部保留标签权，唯一真实标签使每个 \(v\) 至多计一次。对平方自由 \(d\le X^{1/8}\)、所有素因子 \(17\le\ell\le Y=\exp(L/J^4)\)，写 \(g(d)=\prod_{\ell\mid d}(1-1/\ell)^{-1}\)。任意类 \(c\bmod d\) 上

$$
\sum_{v\equiv c\ (d)} B^+(v)
\ll_W \frac{Xg(d)^4(J+\omega(d))}{dL^2}+X^{.75}.
\tag{4}
$$

固定 \(k_0=r_1r_2\) 为正中心 \(v=r_1r_2r_3\) 升序的前两枚。\(r_i>Y\) 保证 \((k_0,d)=1\)。\(t\mid k_0\) 与 \(t\mid v+8\) 冲突；\(t\mid d\) 时同余可相合，只合一次模。真实相容行步长为 \(O_W(k_0[d,t])\)。对余下素数筛 \(u,v+6,(v+8)/t,r_3=v/k_0\)，四根在 \(v\) 坐标为 \(0,-2,-6,-8\)。四条真素在这里都超过一个充分小的固定幂。放过 \(d\) 中的筛素造成 \(O(g(d)^4)\)，因 \((1-4/\ell)^{-1}/g_\ell^4=1+O(\ell^{-2})\)。另有至多三个固定标签素，费用为绝对常数。

记 \(V_0=5X/6,\ V_1=7X/8,\ D=\lfloor\sqrt X/L^5\rfloor\)。按 \(r_2>V_0/(Dr_1)\) 和 \(r_2\le\sqrt{V_1/r_1}\) 部分求和。下沿 \(\gg X^{1/6}\)，两端的商至多 \(O(\sqrt{r_1})\)，所以 \(r_2\) 的素数倒数和至多 \(O_W((1+\log r_1)/L)\)。再按素数 \(r_1\) 求和得 \(\sum_{k_0}1/k_0\ll_W1\)。标签合并的倒数和 \(\sum_t1/[d,t]\ll(J+\omega(d))/d\)。真实权至多 \(O(L^2)\)，故归一后得 (4)。同一个 \(z=\lfloor X^{1/200000}\rfloor\) 使每行取整余量低于 \(X^{.03}L^3\)，至多 \(O(X^{2/3+\kappa})\) 行，计入 \(X^{.75}\)。在 \(d=1\) 的情形也得到原 \(\|B^+\|_1\ll XJ/L^2\)。

碰根积中大于 \(Y\) 的素数统一只乘 \(1+O(L/Y)\)。对余下的素数展开 \(C_4=\sum_{d\mid h(h-2)(h+2)}\gamma(d)\)，\(\gamma(\ell)=g_\ell^2-1=O(1/\ell)\)。小 \(d\le X^{1/8}\) 对 \(v\bmod d\) 至多有 \(3^{\omega(d)}\) 类，代入 (4)。主积 \(\sum_d \gamma(d)3^{\omega(d)} g(d)^4(1+\omega(d))/d\) 绝对收敛，取整只乘固定对数幂。大的 \(d>X^{1/8}\) 用 Rankin 指数 \(1/2\)，逐 \(h\) 为 \(X^{-1/16+o(1)}\)，因为坏素是一个 \(O(X^3)\) 非零整数的素因子。乘原右 \(\ell^1\) 量仍可忽略。故一致于每个真 A 右端 \(a\)，

$$
\sum_v B^+(v)C_4(v-a)\ll_W XJ/L^2.
\tag{5}
$$

现在对 \(a\) 求和，将 (3) 与 (5) 合并即得 (2)。原始 B+ 的 \(u,v+6,(v+8)/t\) 与中心三真素都保留在被计的同一点。筛只用于交叉费用上界。[原排序体积与真中心系数](Chen39TrueCenterBands.md#真-pt-上晚段的二次相关误差)

如果在全原目标窗另有 \(\sum D_\lambda\ge cX^2J/L^4\)，且完整 \(m_A\le c_1L^2/J\)（\(c_1\) 依赖 \(c,W\)），(1) 给 A 未命中集中仍有固定正比例的实际有号主量。用原奇异积平方均值与真 \(V_\pm\) 的逐目标上盖，至少 \(\gg X\) 个 A 未命中目标有 \(D_\lambda(n)\gg XJ/L^4\)。这里只需要 B 正负的实际零频比较及相应左有向转移。它不要求从 B 的大库存同时推出全窗的幂次失败界。对于任意大小 \(M\asymp X^{1-\eta}\) 的 \(\mathcal E\)，(1) 仍成立，但全局交叉预算本身不足以在这个尺度替代待证的逐集合 B 下尾。[原 \(V\) 的奇异积平方均值](Chen39RightSignedModel.md#只检验零频时的正比例结论)

## 完整真右端的 A/B 无重复贡献

令 \(F_0\) 为 \(I_v\) 内任意实际 B 右族，\(b\equiv23\bmod30,\ \mathsf C(b),\mathsf C(b+6)\)。将它同时作左右库存，所有 \(b+b'\) 均落在原目标窗。令 \(F=F_0\setminus(\mathcal A+6)\)、\(m_B=|F|\)，并定义 \(R=1_F*1_F\)。在 \(E_A\)，\(1_{F_0}*1_{F_0}\) 与 \(R\) 相等。理由是若 \(b=a+6\) 且 \(b'\in F_0\)，则 \((p_A,q_A)=(b'+6,a)\) 是同一个 \(n=b+b'\) 的真 A 见证。冻结题只限制目标 \(n\) 的窗。交换两端也成立。这正好处理混合上筛中 \(b-a=6\) 的双碰根退化。有限真例 \(X=6231,\ a=5297,\ b=b'=5303,\ n=10606\) 落在原窗，A 左端为 5309。试除核实这三枚均为素数，伴随依次是 \(5299=7\cdot757,\ 5305=5\cdot1061,\ 5311=47\cdot113\)。[原配对真整数](Chen39HardUnion.md#全右窗的模-5-和模-7-限制)

对任意 \(E\subseteq H_X\)，有

$$
\sum_{n\in E\cap E_A}R(n)
\ge \sum_{n\in E}R(n)-
C\frac{XJ^2}{L^6}
\min\!\left(m_A m_BJ^2,\ \min(m_A,m_B)\frac{XJ}{L^4}\right).
\tag{6}
$$

验证时固定 \(a\in\mathcal A,b\in F\) 并设 \(h=b-a\)，左变量 \(p\in F\) 同时给 A 左 \(p+h\)。检查六根 \(0,-2,-6,-8,-h,-h-2\)。对于 \(\ell\ge17\)，两列的交叉碰根只在 \(h\equiv -2,0,2,4,6,8\bmod\ell\)，至多合并两个根。整数 \(h\) 本身无法等于这些整数，因为 \(h\equiv6\bmod30\) 且已经移除 \(h=6\)。给 \(p+8\) 和 \(p+h+2\) 各一个真实小素标签，沿 (3) 的最小公倍数与小端头支付。得到每对上盖 \(CXJ^2 C_6(h)/L^6+O(X^{.6})\)，其中 \(C_6\) 是这些六个差的积上坏素的 \(g_\ell^2\) 乘积。逐 \(h\) 有 \(C_6(h)\ll J^2\)。对固定 \(a\) 在真 \(F\) 内求和，或对固定 \(b\) 在真 \(\mathcal A\) 内求和，都可沿 (5) 的方法及真右 \(P_2\) 进程上盖得到 \(O(XJ/L^4)\)。小于 \(\sqrt X\) 的真 A 右端单列 \(O(\sqrt X/d+1)\) 每进程即可。两种预算均可吸收 \(m_Am_B X^{.6}\)。用实际 \(A_0 R\) 的混合上界支付所有从 \(E\) 删除的 B 权，得 (6)。[真实三素加伴随的进程上界](Chen39Hard16Symmetric.md#实际-ab-库存的上界)

特别地，若实际 \(m_B\gg XJ/L^4\) 且 \(m_A\le c_2L^2/J\) 足够小，(6) 在全原窗给出 \(\gg m_B^2\) 个在 A 未命中集中的有序真 B 对。原八根自和二阶矩进而给 \(\gg X\) 个不同的真 B 成功目标。这一条件仅假定去掉真 A 配对后的真实 B 库达到兼容尺度，对 B 左侧没有另加一条素对分布假设。这里仍未证明实际 B 库达到该规模，更强的逐目标幂次下尾也仍待证。[原八根二阶矩](Chen39Hard16Symmetric.md#在可行库存尺度上有正比例目标)
