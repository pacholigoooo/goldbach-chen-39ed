# 真陈左端和强制五素余因子

取原窗内满足 $T\equiv4\pmod6$、$T\equiv1,4\pmod5$ 的硬目标。设 $N=\lfloor3X/5\rfloor$、$B=3N$、$Z=\lfloor X^{1/500000}\rfloor$、$L=\log B$。目标无关的右集合 $S_X$ 由物理窗内的 $q=5u-8$ 组成，$u$ 来自带整数端点的 $(X/6,7X/40]$ 且 $u\equiv11\pmod{30}$，$u>Z$ 为素数，$q,q+2,q+6$ 没有不超过 $Z$ 的素因子，$\Omega(q+6)\le3$，四个原始右式的乘积平方自由。[物理位置](../goldbach-chen-39ed/fast-sol/Chen39CofactorPrimeSieve.lean#L17) · [右集合定义](Chen39CofactorChenCore.lean#L27)

## Richert 主项与真六根因子

对素数 $\ell>7$，在坐标 $q+8=5u$ 上，六个禁根是 $0$ 和 $\{8,6,2,T+8,T+10\}$ 的并集。乘 $5$ 是置换，裸素 $u$ 的单位类禁根数 $\rho_T(\ell)$ 是后一个集合去掉零后的大小。因此含重复、含零根的所有目标都满足
\[
(1-1/\ell)(1-\rho_T(\ell)/(\ell-1))
   =1-\#\operatorname{rightRoots}(T,\ell)/\ell.
\]
乘积给出 $V(T,Z)=P(Z)V_0(T,Z)$，其中 $P(Z)=\prod_{7<\ell\le Z}(1-1/\ell)$。像 $T+8$ 或 $T+10$ 可被 $\ell$ 整除的情形已经由删零处理。小素数 $2,3,5,7$ 由 Richert 的单个约化模 $210$ 类处理。 [单位类禁根](../goldbach-chen-39ed/fast-sol/Chen39CofactorPrimeSieve.lean#L53) · [已验有限欧拉恒等式](../goldbach-chen-39ed/Chen39PrimeCofactorDensity.lean#L72)

Richert 的真素加权净质量为 $\gg X V_0(T,Z)V_1$。第二筛段 $V_1=\prod_{Z<\ell<X^{23/200}}(1-1/(\ell-1))$ 只作用于 $q+6$。由 Mertens 及恒等式 $1-1/(\ell-1)=(1-1/\ell)(1-1/(\ell-1)^2)$，$V_1\asymp(1/500000)/(23/200)>0$，且 $P(Z)\log X\asymp500000$。各正权至多 $\log X$，而 $u\mapsto5u-8$ 在这段上单射。故有固定 $a_R>0$，对每个大尺度的硬目标，
\[
\#\{q\in S_X:T-q,T-q+2\text{ 均在 }Z\text{ 处无小素因子}\}
 \ \ge\ a_R X V(T,Z).
\]
这里保留了原目标的实际欧拉乘积。常数吸收 $V_1/(P(Z)\log X)$，不需要假设素数对分布。四右式平方自由已包含在源稿六式平方自由的扣除后。 [单素 Richert 下界及余项](../goldbach-chen-39ed/fast-sol/Chen39CofactorRichert.md) · [线性筛引理 2.5](https://arxiv.org/html/2405.19063#S2.SS3)

## 同一右集合上的真陈左端

取充分大的固定秩 $Q$，记 $\alpha=Q^{-3}$、$w=\lfloor B^{2\alpha}\rfloor\le Z$。官仓左端点态下界为 $\nu\ge m+u_L-v_L$，其中 $m(p)=m_0$ 乘以左端两式在 $w$ 的粗糙指示，$m_0\ge c_0\alpha^2 L$。设 $R_X=L\,\mathbf1_{S_X}$。同一个全块常数 $L$ 同时乘主项和扣减，真右支撑保持一致。统一密度比较给 $V(T,Z)\ge(\alpha/C)^{30}V(T,w)$。记 $P_Q=(a_Rc_0/C^{30})\alpha^{32}$，则 $(m*R_X)(T)\ge P_Q N L^2 V(T,w)$。 [秩与密度比较](Chen39CofactorRankDebit.lean) · [同点主项](Chen39CofactorChenCore.lean)

在每个左端块尾底部 $y\le w$，当 $p,p+2$ 都在 $y$ 处无小素因子时，右集合四式在 $\ell>7$ 也满足同一个六根限制。对 $q+8=5u$，这是因为 $u>Z$ 是素数。因此原整数扣减可直接取 $Y=w$、$\zeta=\alpha$，得到
\[
(v_L*R_X)(T)
\le 16C_Q^3 C_1\frac{\delta_Q+18/2^Q}{\alpha^D}\,B L^2 V(T,w)
   +L^2\lfloor B/z\rfloor.
\]
$C_Q$ 对 $Q$ 至多多项式增长，$\delta_Q$ 指数衰减，$z\ge B^{1/16}$。选 $Q$ 使首项系数至多 $P_Q/12$，再取大 $X$ 使平方尾也至多 $(P_Q/12)B L^2V(T,w)$，两项共支付主项的一半。这个扣减只用了已验的普通整数筛。裸素 Bombieri–Vinogradov 用于上面的 Richert 主项。 [已验的同窗扣减](Chen39CofactorChenCore.lean#L82)

左 Fourier 界为 $N^{1-\kappa}$，$\kappa=\alpha/2^{28}$。$R_X$ 只取 $0$ 或 $L$，所以平方误差总和至多 $N^{3-2\kappa}L^2$。用 $V(T,w)\ge A_0/L^6$，阈值 $t=(P_QA_0/4)N/L^4$ 的异常数至多 $X^{1-\kappa/2}$。同一个右数组控制全部目标。余下真加权质量至少为 $(P_Q/4)N L^2V(T,w)$，每个正项的左端 $p=T-q$ 是真陈素，每项至多 $L^2$。由 $X\le2N$，每个剩余硬目标有至少 $(P_Q/8)X V(T,w)$ 个不同的同点见证。四个陈锚式共同无不超过 $\lfloor X^\alpha\rfloor$ 的素因子。 [原物理窗传递](Chen39CofactorChenTransfer.lean)

四右式乘积已经平方自由，左端是真陈素并保留两式的粗糙度。已有单侧平方自由损失界逐目标最多再删 $(64/\alpha+12)X^{1-\alpha}$ 个。固定秩后，这小于上述逐目标下界的一半，因此同一个例外集外还保留至少一半候选，且六个原始整数的乘积平方自由。 [单侧平方自由损失](../goldbach-chen-39ed/Chen39OneSidedSquarefree.lean#L63) · [全积装配](Chen39CofactorChenSquarefree.lean#L58)

Lean 传递把纸面的归一化 Richert 计数作为唯一的计数前提。右端的冻结要求仍是 $q$ 与 $q+6$ 为素数，且 $q+2$ 至多有两个素因子。
