# 39ed 原窗的同点双素与有符号平均

## 真陈右端上的第一步

固定 \(X\) 及 \(Z=\lfloor X^\eta\rfloor\)。令 \(F_X\) 为已构造的
\(\mathtt{cappedP11Rights}\) 的一支，\(A_n=\mathtt{roughFiber}(X,n,Z,F_X)\)。
右集合只依赖 \(X,Z\) 和所选轮模支，左行要求 \(p=n-q,p+2\) 粗糙。
已得母量 \(M_n=|A_n|\gg X V_6(n,Z)\gg X/\log^6 X\)。
这里 \(q\) 已经是真陈素数，且 \(t=q+6\) 满足 \(1<t<X\) 和 \(\Omega(t)\le11\)。

令 \(\lambda\) 为 Liouville 函数，\(\Omega\) 按重数计，令
\[
  T(t)=\mathbf 1_{\Omega(t)\ {\rm odd},\ \Omega(t)\ge3}.
\]
逐点有 \(\mathbf 1_{t\ {\rm prime}}=(1-\lambda(t))/2-T(t)\)。
因此同一 \(q\) 上的差六双素数恰为
\[
  P_6(n)=\frac{M_n-C_t(n)}2-O_t(n),\qquad
  C_t(n)=\sum_{q\in A_n}\lambda(q+6),\quad
  O_t(n)=\sum_{q\in A_n} T(q+6).
\]
\(O_t\) 由同一批真 \(q\) 上的 \(k=3,5,7,9,11\) 五个互斥库存构成。
偶尾不出现在这个恒等式。其输入 \(\lambda(q+6)\) 保留了
\(q\) 真素且 \(q+2=P_2\) 的条件。以 \(q\) 为母变量的普通 BV 和
以 \(t\) 为母变量的未加权乘积 BV 都没有给出该条件下的奇偶偏差。
[单端符号和有限奇尾](Chen39DoubleParity.lean)
[同点第一步的加权恒等式](Chen39DoubleParityMoment.lean)

一个足够的逐尺度平均估计如下。记 \(m_X\) 为母量的统一正下界。
取固定 \(\alpha,d\) 使 \(\Delta_6=1-\alpha-2d>0\)，证明
\[
 \sum_{n\in G_X}\left[
 (C_t(n)-\alpha M_n)_+^2+4(O_t(n)-d M_n)_+^2\right]
 \ll X^{3-\rho}/\log^{12} X
 \qquad(\rho>0),
 \tag{1}
\]
其中 \(G_X\) 是这一支的原窗目标。若某行
\(P_6(n)<\Delta_6 M_n/4\)，两项正亏损之和
\((C_t-\alpha M_n)_++2(O_t-dM_n)_+\) 超过 \(\Delta_6 M_n/2\)。
平方后以两项平方和控制，坏行数至多为式 (1) 左侧乘
\(8/(\Delta_6 m_X)^2\)，故为 \(O(X^{1-\rho})\)。
这一步只要求 \(q,q+6\) 成为同一对素数，继续保留 \(q\) 的真陈性。
[真实 P11 纤维上的两项矩和坏行界](Chen39GapSixParityRows.lean)

## 固定五支的两个符号

在困难行 \(n\bmod5\in\{1,4\}\)，选 \(q\equiv47\bmod150\)，
令 \(g=\operatorname{stripFive}(q+8)=(q+8)/5\)。在实际右集合中
\(\Omega(g)\le127\)，且 \(q+8\) 恰含一个 \(5\)。完整右端的选择条件是
\(t\) 与 \(g\) 同时真素。定义
\[
  B(t,g)=
    T(t)\,\frac{1-\lambda(g)}2
    +\mathbf1_{t\ {\rm prime}}T(g).
\]
两项互斥。\(B\) 恰为两端奇因子重数且至少一端为合数的指示。
单点恒等式为
\[
 \mathbf1_{t\ {\rm prime}}\mathbf1_{g\ {\rm prime}}
  =\frac{1-\lambda(t)-\lambda(g)+\lambda(t)\lambda(g)}4-B(t,g).
\]
因此用同一行定义 \(C_t,C_g,C_{tg}\) 为三个符号和，\(B_n\) 为上述扣项之和，
真右端的数目为
\[
 4P_{t,g}(n)=M_n-C_t(n)-C_g(n)+C_{tg}(n)-4B_n.
 \tag{2}
\]
若只分别知道两个端点的正比例，二者可以出现在互斥的候选子集。
若两端各已限制在 \(P_2\)，\(B_n=0\)，混合项仍是同一个 \(q\) 上的乘积。
已有的固定五 \(P_2\) 余因子分支选出真素 \(g\) 和 \(t\le P_2\)，
在那个分支 \(q,q+2\) 仍只受粗筛，故不能把它同本段的真陈右集合互换。
[现有固定五分支的范围](../../tools/Chen39CofactorParityP2.lean#L50)

取常数 \(a,b,c,d\) 使 \(\Delta=1-a-b-c-4d>0\)。足够的平均估计为
\[
\begin{split}
\mathcal E_X=\sum_{n\in G_X}\big[&
(C_t(n)-aM_n)_+^2+(C_g(n)-bM_n)_+^2\\
 &+(-C_{tg}(n)-cM_n)_+^2+16(B_n-dM_n)_+^2\big]
 \ll X^{3-\rho}/\log^{12}X .
\end{split}
\tag{3}
\]
分开控制四项即足够。扣项也可用 \(O_t+O_g\) 的上界，
后一个只含同一真右集合中的 \(k=3,5,\ldots,127\) 标签。
若 \(P_{t,g}(n)<\Delta M_n/8\)，四项亏损的带权和至少为 \(\Delta M_n/2\)。
Cauchy–Schwarz 给出
\[
\#\{n\in G_X:P_{t,g}(n)<\Delta M_n/8\}
\le \frac{16\mathcal E_X}{(\Delta m_X)^2}.
\]
幸存行保留每条自己的 \(X V_6(n,Z)\) 尺度。把固定候选右集合滤为
\(t,g\) 同时素，其相对供给仍可接原真陈左端传递，得到同一点
\(n=p+q,n+6=p+t\)，而 \(q+8=5g\) 按重数恰有两个因子。
不含强制五的分支可在第一步的 \(P_6\) 中扣除同一批
\(\Omega(q+8)\ge3\) 的候选。若该扣项小于 \(P_6\) 的固定份额，
相对供给同样保留。对两个目标分支分别得到幂次节省后，可合并例外集。
[有限二阶矩常数](Chen39DoubleParityMoment.lean)
[实际困难行及真陈传递接口](Chen39HardParityRows.lean)

## 可直接计算的傅里叶形式

令 \(L_Z(p)\) 是左块上 \(p,p+2\) 通过 \(Z\) 粗筛的指示，令
\(R_f(q)=\mathbf1_{F_X}(q)f(q)\)。在模 \(N>6X\) 的循环群上用未归一化
离散傅里叶变换。物理目标区间没有环绕，各行恰为 \((L_Z*R_f)(n)\)。
对 \(f=\lambda(t),\lambda(g),-\lambda(t)\lambda(g),B(t,g)\) 及中心系数
\(\xi=a,b,c,d\)，对应项的全平方和为
\[
\frac1N\sum_{j\bmod N}|\widehat L_Z(j)|^2
  |\widehat{R_f-\xi R_1}(j)|^2 .
\]
这些量分别达到式 (3) 的尺度即足够，也可以直接估计较弱的单侧矩。
\(f\) 和四个中心都定义在同一个固定右库存上，可以逐尺度检验。
有额外增长窗口假设。Green–Tao 的线性形式结论排除了两条仿射相关的形式。
当 \(q=5u-8\) 时，要求同时取素的 \(u,5u-8,5u-2\) 仍是同一个变量上的仿射相关形式。
[Tao 的对数平均两点定理](https://arxiv.org/abs/1509.05422)
[Green–Tao 的线性形式条件](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n3-p08-p.pdf)

式 (1) 和 (3) 是待证的分析输入。它们所需的奇尾与符号估计在这里分别保留。
有界间距或各端的一次分布未给出这些平均估计。
