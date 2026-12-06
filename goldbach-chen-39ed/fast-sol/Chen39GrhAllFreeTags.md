# GRH 下普通半级的全部相容真标签

设 \(L=\log X\)，沿用自由伴随标签的原右窗 \(I=(\lfloor5X/6\rfloor,\lfloor7X/8\rfloor-6]\)、目标三行 \(n\bmod30\in\{10,22,28\}\) 及 \(q\equiv11\bmod30\)。取 \(\{\gamma_0,\gamma_1\}=\{2,8\}\) 的任何次序，令 \(q+\gamma_0=su,\ v=q+\gamma_1=su+h\)，其中 \(h=\pm6\)。固定轮 \(W\) 和阈值 \(s_0\) 如原自由标签证明。相容指 \(s>s_0\) 为素数且 \(s\nmid(n+\gamma_0)(n+\gamma_0+2)\)。[原逐标定理及物理归一](../Chen39FreeCompanionLabels.md)

**结论。** 采用项目的全 Dirichlet 零线前提，存在固定 \(c,\lambda,\xi,\rho>0\)。对每个充分大的 \(X\)，在这三行合计至多 \(O(X^{1-\rho})\) 个目标以外，每个相容 \(s\le X^\lambda\) 及两个次序，都有至少
\[
c\,\frac{X\mathcal S_6(n)}{s L^6}
\]
个不同的原窗右点。每个点的 \(p=n-q\) 是真陈素数，\(u\) 是真素数，\(v\) 是素数或两枚不同且都大于 \(X^{.1685}\) 的素数之积，\(p,p+2,q,q+6\) 都是 \(X^\xi\)-粗的。例外目标对所有标签及两个次序共用。这个推导使用普通半级的 .1685 证书。官仓的复对数导数输入已有 Lean 声明，下面的素积推广和逐标签推论是纸面证明。

## 逐个进程的素积误差

固定 \(k\ge1,C>0\)。令 \(\mathcal R_i\subset[2,CX]\) 是任意实区间，\(J\subset[1,CX]\) 是乘积区间。对 \(m\le X^C\)、约化类 \(a\bmod m\)，以 \(N_k(J;m,a)\) 计满足 \(p_i\in\mathcal R_i\)、\(\prod_i p_i\in J\)、\(\prod_i p_i\equiv a\bmod m\) 的有序真素数元组。以 \(N_k^\times(J;m)\) 计同一元组中与 \(m\) 互素者。则
\[
N_k(J;m,a)=\frac{N_k^\times(J;m)}{\varphi(m)}
     +O_{k,C}\!\left(\sqrt X\,L^{3k+1}\right).                            \tag{1}
\]
端点、行及本原性均在一致量词内。只要 \(m,a\) 互素，主项就是字符正交的精确主字符项。

令 \(\delta=1/L\)。对非主字符 \(\chi\bmod m\)，官仓的 \(\mathtt{norm\_logDeriv\_regularizedL\_le}\) 给出 \(\Re z\ge1/2+\delta/2,\ \Re z\le2\) 上的
\[
 |L'(z,\chi)/L(z,\chi)|\ll (1+\delta^{-1})\log(2m(2+|\Im z|)).
\]
此时 regularized \(L\) 就是 \(L(s,\chi)\)。\(\mathtt{regularizedL\_zero\_line}\) 在全零线前提下给每个正实部零点 \(\rho\) 的距离下界 \(|z-\rho|\ge\delta/2\)，故该声明可用于非本原非主字符。再往右用绝对收敛。这个输入控制竖截线的全部复高度，并显式保留了距离倒数。[官仓对数导数声明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/GrhProgressionError.lean#L1900) · [零线与已调用的前提](rh-gap-six/RH与间距六审计.md)

给定 \(z=\sigma+it\) 其中 \(1/2+\delta\le\sigma\le2,\ |t|\le X^{10}\)，对 \(\sum_{n<Y}\Lambda(n)\chi(n)n^{-z}\) 在半整数 \(Y\le CX+1\) 用截断 Perron。起始线 \(\Re w=2\)，高度取 \(U=X^{20}\)，移到 \(\Re w=-\delta/2\)。被积函数为 \(-L'(z+w,\chi)Y^w/(L(z+w,\chi)w)\)。截断误差 \(O(X^3L/U)\) 可由半整数近端距离 \(|n-Y|\ge1/2\) 与原系数上界得到，水平边为 \(O_C(X^2L^2/U)\)。只经过 \(w=0\) 的留数，左边线大小为 \(O_C(Y^{-\delta/2}L^2\log(2U/\delta))\)。故和式为 \(O_C(L^3)\)。高素幂的绝对和由 \(\sum_{n\ge2}(\log n)n^{-1-2\delta}\ll\delta^{-2}=L^2\) 上盖。去掉高素幂，再对 \(1/\log p\) 分部求和，对任意 \(\mathcal R\) 得
\[
\left|\sum_{p\in\mathcal R}\chi(p)p^{-z}\right|\ll_C L^3.                 \tag{2}
\]
分部求和中 \(p^{-it}\) 一直留在已估的和内。[截断 Perron 公式](https://www.numdam.org/article/AMBP_2016__23_1_109_0.pdf)

将 \(k\) 个有限素数 Dirichlet 多项式相乘后，对乘积端点再次使用半整数 Perron。系数绝对值至多 \(k!\)。从 2 移到 \(1/2+\delta\) 无留数，高度 \(X^{10}\)，由 (2) 与 \(X^\delta=e\) 得 \(O_{k,C}(\sqrt X L^{3k+1})\)。硬窗 \(J\) 用两个端点相减。最后对 \(\chi\) 做正交，\(1/\varphi(m)\) 抵消非主字符数，得到 (1)。因子区间及乘积窗仍可各自有硬端点。

## 从每模误差到每枚标签

令 \(\eta=.1685,\ g=.234,\ D=.49998\)。对 \(v\) 中 \(\eta<\log_X r\le g\) 的相异素因子各标半分。因为 \(\eta+4g>1\)，在平方自由且各因子 \(>X^\eta\) 的点上，正反换费用只涉及三、四素积。费用是 \( (1-j/2)_+\)，其中 \(j\) 为落在 \((X^\eta,X^g]\) 的因子数。反换恰可对两种有序矩形分别作 (1)，即所有因子 \(>X^g\) 或恰有一枚落在标记带。按矩形在有序指标上的放置数和 \(1/k!\) 计重，乘积限于真正的 \(I+\gamma_1\)。原半级账付过相对误差后，净有理下界严格大于 \(.000078\)。[半级点态权和证书](Chen39SegmentedSecondPrime.md#点态权与三个解析项) · [有理数核验](CheckChen39SegmentedSecondPrime.py)

固定 \(s\)。原 \(u>s\) 为素，故 \(s\nmid u\)，实际反换上权乘
\[
 \mathbf 1_{v\equiv h\bmod s}-\mathbf 1_{v\equiv h\bmod s^2}.
\]
单次 \((v,W s^j d_0 d)=1\) 进程展开的根数和权重均由 \(\tau(d_0d)^{O(1)}\) 上盖，因 \((d_0d,Ws)=1\) 而且 \(s^j\) 已固定。\(d_0\) 为低筛模，\(d\) 为反换上筛模，以 \(d_0d\le X^{D+\Delta}\) 表示全部自由模预算，\(\Delta>0\) 为选定低模开销。模数上界 \(W s^2 X^{D+\Delta}\) 仅进入 (1) 的对数和统一常数。对 \(j=1,2\) 分别求和，两次的总误差为
\[
 E_s^{\rm rev}\ll X^{1/2+D+\Delta}L^{O(1)}.                              \tag{3}
\]
公式 (3) 的自由模数个数没有 \(s^2\) 因子，且余类可以随 \(n,s\) 改变。

如将 (1) 的主字符项用同矩形的未限制母数 \(N_k(J)\) 替代，原模中大于 \(X^\eta\) 的素因子只有 \(O_\eta(1)\) 枚。含任一指定素因子 \(r>X^\eta\) 的原积元组至多 \(O_k(X/r)\)，故主项的附加误差为 \(O_k(X^{1-\eta}/\varphi(Ws^j d_0d))\)。对 \(d_0d\) 求和只添固定的对数幂，所得 \(O(X^{1-\eta}L^{O(1)}/s)\)。这样两个主项的 \(s\) 因子恰为
\[
     \frac1{\varphi(s)}-\frac1{\varphi(s^2)}=\frac1s.
\]
完整上权先乘余类之差，再展开上权中的有号系数。互素主项和误差均使用两次展开。重复素因子可在矩形上盖中保留，其未筛总量 \(O(X^{1-\eta}+\sqrt X)\) 对下面的逐标签主量也可忽略。

正向在 \(X/s\) 尺度上直接使用普通素数 BV，若 \(D+\Delta<(1-\lambda)/2\) 则对每枚 \(s\) 各给相对任意对数节省。主下项和单标上价一同乘 \(L/\log(X/s)+o(1)\)，因二者差为正而且 \(L/\log(X/s)\ge1\)，这个变动不会削掉证书余量。反向仍以物理 \(X\) 为尺度。逐标签主量下界为 \(\gg X/(sL^6)\)。只要
\[
       \lambda+\Delta<1/2-D,\qquad
       D+\Delta<(1-\lambda)/2,                                        \tag{4}
\]
(3) 与正向误差均能支付。\(\Delta\) 包含低筛及自由模边界的余隙，\(\lambda\) 还需小于原平方尾余隙。选原低筛后按 (4) 缩小 \(\lambda\)。例如模预算可用 \(\Delta\le.000005,\ \lambda\le.000001\)。真左转移需要时再减 \(\lambda\)。使用同一有理程序把 \(D\) 换成 \(.49996\) 时净量仍严格大于 \(.000010\)，(4) 的模级余隙相应为 \(.00004\)。最终指数还受真左转移的参数约束。

这一步给每个兼容 \(n,s\) 的低筛候选量 \(K_{n,s}\gg X\mathcal S_6(n)/(sL^6)\)。沿用原四右根的整数上筛与 (P) 的左端相对条件，再套原真陈转移。若单个预置库的坏目标为 \(O(X^{1-\rho_0})\)，取 \(\lambda<\rho_0/2\) 后，对固定轮和全 \(O(X^\lambda)\) 个标签取并仍留共同幂次例外。这里计数的真实 \(p\) 与右端使用同一个 \(q\)。[原相对条件和预置库取并](../Chen39FreeCompanionLabels.md#将每枚指定标的库存配到同点真陈左端)

当 \(s\le L^B\) 且 \(B\) 固定时，普通素积 BV 在全部 \(W s^j d_0d\) 上的 \(O_A(X/L^A)\) 已足以对每枚标签支付，取 \(A>B+7\) 并加大以吸收除数权。正幂标签使用 (1) 才得到这里的逐标保证。提升到 .172 的已有账在三素角允许自由模指数超过 \(1/2\)，(3) 的直接逐模求和只覆盖 (4) 的半级预算。两个中心 \(q,q+6\) 在本证明中仍是 \(X^\xi\)-粗的。[普通素积 BV，引理 2](https://arxiv.org/pdf/1504.00533#page=10) · [.172 的角分布](../Chen39SwitchedCompanionCut.md#三素角采用较大的-selberg-支撑)
