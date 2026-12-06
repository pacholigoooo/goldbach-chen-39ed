# 39ed 物理窗口的指定差六零阶系数

## 精确分解与联合筛界

沿用 AP83 的共同窗口
\[
L=\left\lfloor\frac{\lfloor5X/6\rfloor+8}{5}\right\rfloor,\qquad
U=\left\lfloor\frac{\lfloor7X/8\rfloor+2}{5}\right\rfloor,\qquad
L<u\le U.
\]
令 \(w(m)=1_{\mathbb P}(m)\log m\)，并令 \(F_i(t)=\sum_{L<u\le U}w(5u+c_i)e(ut)\)，其中 \(c_A=-8,c_B=-2,c_C=4\)。\(M_A,R_A\) 分别是 \(F_A\overline{F_B}\) 在共同主弧、余弧上的零阶积分。\(M_B,R_B\) 用 \(F_B\overline{F_C}\) 定义。两支起点为 \(q_A=5u-8,q_B=5u-2\)。

当 \(X\ge48\)，所有 \(q_i+6\le X\)，且两支起点分别余 \(2,3\bmod5\)。两支合起来从 \((i,u)\) 到 \(q_i\) 仍是单射。非真素对的权为零，每个真素对权至多 \(\log^2 X\)。以 \(P_6(X)=\#\{q<X:q,q+6\text{ 均为素数}\}\) 记原证书的计数，有
\[
0\le W_i=\sum_{L<u\le U} w(q_i)w(q_i+6),\qquad
W_A+W_B\le P_6(X)\log^2 X\le KX.
\]
最后一个不等式对所有充分大 \(X\) 成立，且直接沿用原筛的同一个 \(K\)。互补指示函数的积分分拆和原零系数公式在 Lean 中给出复数恒等式 \(M_i+R_i=W_i\)。因而
\[
-\Re M_i\le\Re R_i\le KX-\Re M_i,\qquad
\Re R_A+\Re R_B\le KX-\Re(M_A+M_B).
\]
复数范数也满足
\[
\|R_A\|+\|R_B\|\le P_6(X)\log^2 X+\|M_A\|+\|M_B\|.
\]
这些是同一 \(X\) 的真零滞后，不含移动滞后的平均。

普通数学源码将同一纯 Mathlib 容量命题接在两个环境中。容量一端直接用原筛定理，傅里叶一端直接用 AP83 的物理精确公式。完整合并的本地审计使用 Lean 的内核 replay 重检容量证书的 164 条缺失传递依赖。直接同时导入原来的两个较大模块时，$\texttt{FrontierNoSiegelZero}$ 与 $\texttt{FrontierGrhMediumZones}$ 的声明 $\texttt{GoldbachGrhGrowth.charMean}$ 冲突。带 replay 的两个文件是本地交叉审计，普通数学源码是独立可编的容量与傅里叶两端。 [容量一端](Chen39PhysicalZeroCapacity.lean) · [傅里叶一端](Chen39PhysicalZeroUpper.lean) · [本地合并审计](Chen39PhysicalZeroLocalReplayAudit.lean) · [快组窗口及弧定义](../goldbach-chen-39ed/fast-sol/ap83b0918/README.md)

## 主弧的无条件纸面余项

对同一共同主弧取 \(Q=(\lfloor\log_2(5U+6)\rfloor)^{12}\) 和弧半宽 \(D=Q/(L-2)\)。于是 \(Q\asymp(\log X)^{12}\)，\(D\asymp Q/X\)，\(H=U-L=X/120+O(1)\)。两不同约分中心间距至少 \(1/Q^2\)，故充分大时弧不交。分母一的两段端弧可用周期性合起来。

对 \(a/d\) 约分且 \(d\le Q\)，按 \(u\bmod d\) 分行后模数为 \(5d\)。所有前缀的物理参数在 \([4X/5,X]\) 内，且 \(5d\le(\log x)^{13}\) 对每个这样的参数 \(x\) 最终成立。Siegel–Walfisz 对真素数对数权在该范围给出统一前缀误差 \(O_B(X/\log^B X)\)。非互素行只含整除 \(5d\) 的真素数，因单射总权至多 \(\log(5d)\)。逐行分部求和的损失为 \(O(1+HD)=O(Q)\)，行数至多 \(Q\)。因此在 \(|\beta|\le D\) 上
\[
F_i(a/d+\beta)=B_i(d,a)V(\beta)+O_B\!\left(\frac{XQ^2}{\log^B X}\right),
\quad
B_i(d,a)=\frac5{\varphi(5d)}
\sum_{\substack{r\bmod d\\(5r+c_i,5d)=1}} e(ar/d),
\quad V(\beta)=\int_L^U e(\beta t)\,dt .
\]
这一步用 \(\lfloor t\rfloor\) 作每个前缀端点，其取整差只引入 \(O(1)\)。主弧总长 \(O(Q^3/X)\)，而 \(|B_i V|\le5H/4\)。相乘后在全部主弧上的总误差为 \(O_B(XQ^5/\log^B X+XQ^7/\log^{2B} X)\)。取 \(B=80\) 即为 \(o(X/Q)\)。[Thorner–Zaman, §1.2](https://arxiv.org/pdf/2108.10878#page=3)

若 \(5\mid d\) 或 \(d\) 含平方素因子，允许剩余类在平移 \(r\mapsto r+d/\ell\) 下闭合，取 \(\ell=5\) 或任一指数至少二的素因子。该平移使原始加法特征乘上非平凡 \(\ell\) 次单位根，故 \(B_i(d,a)=0\)。对其余 \(d\)，容斥只留下唯一的禁根 \(r_i\) 所在的项，给 \(B_i=(5/4)\mu(d)e(ar_i/d)/\varphi(d)\)。相邻两支满足 \(5(r_i-r_j)\equiv6\bmod d\)，故按约分分子求和给 \((25/16)\mu^2(d)c_d(6)/\varphi(d)^2\)。平方自由 \(d\) 上 \(|c_d(6)|\le 2\)。

取平方自由支撑的乘法权 \(g\)，其素数处为 \(g(p)=(p/(p-1))^2-1\le6/p\)。展开 \((n/\varphi(n))^2=\sum_{d\mid n}g(d)\) 得
\[
\sum_{n\le t}(n/\varphi(n))^2\le t\prod_p(1+6/p^2)\ll t.
\]
二进区间求和即有 \(\sum_{d>Q}1/\varphi(d)^2\ll1/Q\)。另一方面，\(\int_{-D}^D|V|^2=H+O(1/D)\)，这是连续 Parseval 和 \(|V(\beta)|\le1/(\pi|\beta|)\) 的直接结果。故两个复主弧积分均满足
\[
M_i=\sigma_{5,6}H+O(X/Q),\qquad
\sigma_{5,6}=\frac{75}{16}\prod_{p\ge7}\left(1-\frac1{(p-1)^2}\right)>0.
\]
因子 \(75/16\) 含 \(p=2,3\) 的局部因子 \(2,3/2\)，模五轮已单独归一化。该主弧误差和其无条件 Siegel–Walfisz 路线是纸面结论。联合筛界与之合用得到 \(\|R_A\|+\|R_B\|=O(X)\)。

## 全题仍需的下界

逐支有 \(\Re R_i/X\ge-\sigma_{5,6}/120-O(1/Q)\)。这个界允许 \(\Re R_i=-\Re M_i\)，对应该支真素对计数为零。若有固定 \(\delta>0\) 使一支或两支合计超过相应的负主弧质量至少 \(\delta X\)，则直接在物理窗口内得到至少 \(\delta X/\log^2 X\) 个真差六素对。该正裕量仍缺。原题还要求同一见证满足额外右端式和左陈素数条件。
