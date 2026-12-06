# 39ed 的共同加数与短间距

设 $L=\log X$。目标始终取在 $X+\lfloor X/2\rfloor<n\le2X$ 且 $n\equiv4\pmod6$。记 $A(n)$ 为能作为 $n$ 的双陈表示左加数的所有整数。下文的陈素数按原题计重数。 官仓结论沿用项目已接收的解析输入。

### 规定间距 6 时的精确缺口

官网 ChenForcedThree 使用的端点 $p$ 为大于 3 的素数。当 $3\mid p+2$ 时，它允许先去掉一个因子 3。若两个这样的素数之和为 $4\bmod6$，它们必同时为 $2\bmod3$，所以两端的 $p+2$ 都没有这个因子。应用官网结论于 $n$ 和 $n+6$，至少一组 $A$ 为空的目标至多有 $2C(2X+6)^{1-1/10000}$ 个。这里对第二组例外使用单射 $n\mapsto n+6$。[官网冻结声明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7038cd12c4beaf0ad91f0f75447450257d9ccd3f/lean/Conjectures/Goldbach/ChenForcedThree.lean#L43736) · [Lean 类型核对与移位界](Chen39OfficialShiftedRows.lean#L112)

原题在 $n$ 有解当且仅当 $A(n)\cap A(n+6)\ne\varnothing$。失败目标分成两个不交集合，一类至少有一个空集，另一类是两个均非空却不相交。官网的例外界消去了第一类，故原冻结题与第二类具有幂次节省严格等价。这里对完整原窗证明了等价，包括上端的六个整数。Lean 用定义等价比对官网声明的原文类型，本机单独编译了归约。[精确计数与原题等价](Chen39OfficialShiftedRows.lean#L172)

### 同余到 $X^\theta$ 的两组真陈表示

存在固定 $\theta,\delta,C>0$，$\delta<1$。对充分大的 $X$，一个大小至多 $32X^{1-\delta}$ 的例外集同时适用于两个目标和每个整数 $1\le d\le X^\theta$。记 $N=\lfloor3X/5\rfloor$，$L_N=1+\log(3N+1)$。对每个好目标 $n$，若模 $d$ 的三个余数 $a,b,c$ 满足
$$
 a+b\equiv n,\quad a+c\equiv n+6\pmod d,\qquad
 \gcd(a(a+2)b(b+2)c(c+2),d)=1,
$$
则 $n$ 的模 $(a,b)$ 行和 $n+6$ 的模 $(a,c)$ 行各有至少 $CN/(d L_N^4)$ 个不同左加数。两边的加数均为真陈素数，且都在同一个 $(N,2N]$ 内。选择 $d$ 和同余行可以依赖 $n$。对每个模数的各行先用已有的双陈计数界，再对 $d$ 求并。$n$ 和 $n+6$ 同时落入该估计的物理窗口，因此没有遗漏靠近 $2X$ 的目标。[逐行解析输入](ChenNearRightStandalone.lean#L2822) · [统一例外与计数](Chen39PolynomialMatchedRows.lean#L54)

两个目标存在这种共享左余数的可用行，当且仅当 $5\nmid d$，或 $n\bmod5\in\{0,2,3\}$。模 2、3 可分别取共同左余数 1、2。模 5 的四项 $b,b+2,b+6,b+8$ 要求 $b=1$，于是左余数是 $n-1$，须避开 0 和 3。对每个素数 $\ell\ge7$，六个条件最多排掉六个余数。中国剩余定理把这些选择合并，素数的高次幂也包括在内。这个判定只涉及上述两行的互素条件。原题允许 $p+2$ 等伴随数含因子 5，故困难的两个目标类仍须保留。[局部条件的双向 Lean 证明](Chen39PolynomialMatchedRows.lean#L180)

特别地，在全部目标上可取 $d=18$，共同左余数取 5。对 $n\bmod18=4,10,16$，右余数分别是 17、5、11，$n+6$ 的右余数正好向后轮换一格。也可以取不超过 $X^\theta$ 的最大 7 的幂，得到 $d>X^\theta/7$。两组左加数在该模数上相同，两个实际整数仍可能相差非零倍数的 $d$。[带数量的模数匹配](Chen39PolynomialMatchedRows.lean#L202)

在 $X=200000$ 的同一物理窗口，取 $n=300034$、$d=49$、$a=3$。这对可用行分别有 6 和 11 个真左加数，交集为空。同一目标在另一行有完整见证 $300034=121181+178853$，且 $178859$ 也是陈素数。在同一目标上，将六式的粗筛截止固定为 7，136 个初始表示全有后继，$h\le50$ 中共出现 30 种不同间距倍数。程序还遍历了 22,500 组目标与模数，并对 505 个短间距计数逐点比较了直接枚举和分箱界。[整数复核程序](../tools/CheckChen39ShiftedRows.py)

### 保留给定目标和四个真陈端点

记 $S_n$ 为 $n$ 在模 6 余数 $(5,5)$ 这一行的真陈左加数。对上述好目标，$|S_n|\ge CN/(6L_N^4)$。任给整数 $H\ge1$，将 $S_n\subseteq[0,2N]$ 按商 $\lfloor q/H\rfloor$ 分箱。每箱至多有一个 $q$ 在其后 $H$ 个整数内找不到第二个 $r\in S_n$。对其余的 $q$，令 $p=n-q$。两个加数 $q,r$ 模 6 同余，故 $r=q+6h$，其中 $1\le6h\le H$，且

$$ n=p+q=(p-6h)+(q+6h),\qquad p,\ q,\ p-6h,\ q+6h\ \text{均为陈素数}. $$

因此不同 $q$ 的数目至少为 $CN/(6L_N^4)-\lfloor2N/H\rfloor-1$。取 $H=\lceil(48/C)L_N^4\rceil$，在原幂次例外外每个 $n$ 有 $\gg X/L^4$ 个这样的 $q$，而 $1\le h\ll L^4$。再按 $h$ 取一格，每个好目标至少有一个 $h=h(n,X)$ 对应 $\gg X/L^8$ 个不同的 $q$。冻结题要求 $h=1$。上述结果保留了原目标和四个真陈条件，正的短间距可随目标改变。[有限间隔计数和真正端点](Chen39ShortChenShifts.lean#L42) · [对数四次幂短间距定理](Chen39ShortChenShifts.lean#L86)

### 官仓证明中带粗糙条件的候选数

这里直接取官仓双陈证明中还保留权的那一步。令 $Y=2^k$，物理目标 $m\in[Y,2Y)$，$s=Y/18$。由接收的筛数据、四个接口和 `step5`，充分大的每个尺度和每一行均可取 `strongSide`。对 $m\equiv4\pmod6$ 的三行，左类均为 $5\bmod18$，两端都使用未去 3 的分支。每个正权点是大于 $Y/5$ 的真陈素数 $v$，$v+2$ 避开所有不大于 $\max(3,\lceil(2Y)^{1/10}\rceil-1)$ 的素数。这里使用 $v=6u+5$ 与 $u\ge\lfloor Y/24\rfloor$，仅在充分大尺度应用。[九行的同余表](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7038cd12c4beaf0ad91f0f75447450257d9ccd3f/lean/Conjectures/Goldbach/ChenForcedThree.lean#L4248) · [真权定义](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7038cd12c4beaf0ad91f0f75447450257d9ccd3f/lean/Conjectures/Goldbach/ChenForcedThree.lean#L3107) · [粗筛截止](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7038cd12c4beaf0ad91f0f75447450257d9ccd3f/lean/Conjectures/Goldbach/ChenForcedThree.lean#L25305) · [最终装配](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7038cd12c4beaf0ad91f0f75447450257d9ccd3f/lean/Conjectures/Goldbach/ChenForcedThree.lean#L43723)

两个亏损的平方和在各行至多为 $C s^{3-2(0.000055)+1/100000}$。将某一亏损超过 $s/10^{27}$ 的目标除去，其总数是 $O(Y^{0.9999})$。其余点的真权卷积由官仓逐点不等式下界为
$$ s\left(\frac{37}{10^{11}}\frac{27}{256}-\frac{2100000000000000}{10^{27}}\right)>10^{-11}s. $$
每个单端权是 $\log(v)/V_y$。由 $V_y=\frac13\prod_{5\le\ell<\lceil(2Y)^{1/10}\rceil}(1-1/\ell)$ 和 Mertens 乘积界，单端权为 $O(\log^2 Y)$。固定 $m$ 后，每个有序表示贡献至多 $O(\log^4 Y)$。卷积中的索引支撑小于周期的一半，其等式给出实际整数加法。于是原窗除 $O(X^{0.9999})$ 个目标外，每个 $n$ 有 $\gg X/L^4$ 个这样的真表示，两个加数及其加二都通过同一固定正幂的粗筛。跨二进尺度时分别取所属尺度，其数目有绝对上界。该提取是对官仓中间声明的纸面推导。[逐点卷积不等式](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7038cd12c4beaf0ad91f0f75447450257d9ccd3f/lean/Conjectures/Goldbach/ChenForcedThree.lean#L2857) · [亏损阈值与整数支撑](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7038cd12c4beaf0ad91f0f75447450257d9ccd3f/lean/Conjectures/Goldbach/ChenForcedThree.lean#L2929) · [固定幂次余量](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7038cd12c4beaf0ad91f0f75447450257d9ccd3f/lean/Conjectures/Goldbach/ChenForcedThree.lean#L7890)

### 三个真陈端点时，间距可进一步缩短

记 $J=\log L$，$H_0=\lceil D L^2 J^2\rceil$，其中 $D$ 为足够大的固定常数。在 $[0,2X]$ 的模 6 余 5 的真陈素数中，令 $F$ 包含那些在其后 $6H_0$ 内没有同类真陈素数的点，搜索右界同样取 $2X$。同类数的下标为 $(q-5)/6$。其中任两个 $F$ 下标相距大于 $H_0$，故 $|F|\ll X/H_0+1$。这一集合在选目标 $n$ 前已固定。

只对 $T_0<\ell\le w$ 的两根作分块 Brun 上筛，其中 $T_0=L^{21}$，$w=X^\epsilon$，固定 $0<\epsilon<1/10$ 足够小使展开模数不超过 $\sqrt X$。这样保留下来的非零约分频率的分母均含一个大于 $T_0$ 的素因子，零频直接等于上权平均值乘 $|F|$。分块上权的平均值至多常数倍的 $\prod_{T_0<\ell\le w}(1-2/\ell)\ll J^2/L^2$。展开中每个平方自由模数的系数绝对值至多 1，既约系数满足 $|a_k|\ll L^2/k$。前稿的二次型给出对角核 $O(L^6)$、非对角核 $O(L^{5+o(1)}/T_0)$，其中 $0,\pm2$ 单列。在阈值 $X/L^7$ 处，后者乘 $L^{14}$ 后趋于零，余下例外为 $O(L^{20})$。这个上界只用到 $F$ 预先固定且支撑长度为 $O(X)$。允许 $n-q$ 为任意整数来展开同余筛，上界仍覆盖官仓实际的正左端。因此在其余目标上，
$$
 \#\{q\in F: n-q,n-q+2\text{ 均避开所有 }T_0<\ell\le w\}
 \ll |F|\frac{J^2}{L^2}+O(X/L^7).
$$
这里直接放掉了所有小于等于 $T_0$ 的素数。孤立陈素数集合 $F$ 没有额外的分布假设。[按大素因子分母的二次型](Chen39LogSparseTrueLeft.md) · [高块上权及零频](Chen39PolylogRightSupply.md)

上式的第一项为 $O(X/(D L^4))$。选定大 $D$ 后，能从官仓每行的 $\gg X/L^4$ 个表示里扣掉全部 $F$，且至少保留固定比例。因而对除 $O(X^{0.9999})$ 个以外的每个原目标 $n$，有 $\gg X/L^4$ 个不同 $q$，满足
$$
 n=p+q,\qquad p,q,q+6h\text{ 均为陈素数},\qquad 1\le h\ll L^2(\log L)^2 .
$$
按 $h$ 取一格还可使同一 $n,h$ 有 $\gg X/(L^6 J^2)$ 个不同 $q$。此处选取的后继 $q+6h$ 来自整份真陈素数集合。第四个整数 $p-6h$ 的陈素性只在上一节的 $O(L^4)$ 间距结论中得到。 由于本节的 $p\gg X$，所选后继也满足 $q+6h<n$。独立复核确认了三个端点、同一 $n$ 以及 $0.9999$ 的例外指数。若同时要求前述全部多项式模数的结论，应取两个例外集的并，指数节省取 $\min(10^{-4},\delta_{\mathrm{poly}})$。[独立复核记录](队员进展/独立复核-Astra.md)

### 每个好目标有多少种短间距

在前一节定义 $F$ 时，将搜索集合换成
$$ \mathcal R_X=\{r\le2X:r\equiv5\pmod6,\ r\text{ 为陈素数},\ r,r+2\text{ 均通过 }w=X^\epsilon\text{ 的粗筛}\}. $$
取充分小的固定 $\epsilon$。官仓初始表示中的每个 $q$ 都在 $\mathcal R_X$。在这份预先固定的集合里寻找后继，其长间隔起点仍至多有 $1+2X/(6H_0)$ 个。同一个上筛扣除给出 $\gg X/L^4$ 个不同的 $q$。现在 $p,q,q+6h$ 及其各自的加二都通过 $w$。

固定一个好 $n$ 和 $1\le h\le H_0$。记 $B_h$ 为符合这六个粗筛条件并给出三个真陈端点的 $q$ 数。以 $q$ 为变量，六根是 $0,-2,-6h,-6h-2,n,n+2$。它们是不同的整数，记全部成对差绝对值之积为 $\Delta$，则 $1\le\Delta\ll X^{15}$。对每个 $\ell\ge11$，局部根数 $\nu_\ell$ 在 2 和 6 之间，且 $\ell\nmid\Delta$ 时为 6。对六个线性式使用标准组合上筛，若需要先把 $w$ 降到较小的固定正幂以满足模级，从两端取整的总余项为 $O(X^{1/2})$。具体可令展开支撑 $d\le X^{1/4}$，各同余的端点余项至多 $6^{\omega(d)}$。局部维数上界恒为六，上筛常数一致于 $n,h$。故
$$
 B_h\ll X\prod_{11\le\ell\le X^{\epsilon'}}(1-\nu_\ell/\ell)+O(X^{1/2})
 \ll \frac{X}{L^6}\prod_{\ell\mid\Delta}(1-1/\ell)^{-4}
 \ll \frac{X J^4}{L^6}.
$$
中间一步在每个素数处用 $1-\nu/\ell\le(1-1/\ell)^\nu$，且 $6-\nu\le4$。最后一步使用整数 $\Delta$ 的 $\Delta/\varphi(\Delta)\ll1+\log\log(3\Delta)$。因此 $\sum_{h\le H_0}B_h\gg X/L^4$，而每个 $B_h$ 有上述上界。删去 $B_h<cX/(2H_0L^4)$ 的各项，损失至多是总量下界的一半。这证明每个好 $n$ 至少有
$$
 \gg\frac{(\log X)^2}{(\log\log X)^4}
$$
个不同的 $h\le H_0$，其中每个 $h$ 都给出 $\gg X/(L^6J^2)$ 个不同的 $q$。这里所有下界都对给定的同一个 $n$ 成立。是否包含 $h=1$ 仍是原题缺口。[组合上筛](https://arxiv.org/pdf/math/0209360) · [固定目标的六式筛](Chen39PolylogRightSupply.md)

还可在下界及上界中同时保留四根局部因子。取 $z=X^{\epsilon'}$，其中 $0<\epsilon'<\min(\epsilon,0.00005)$ 也足以满足六根上筛模级。令 $A=\{0,-2,n,n+2\}$，$\nu_4(\ell)=|A\bmod\ell|$，定义
$$ S_4(n;z)=\prod_{11\le\ell\le z}\frac{1-\nu_4(\ell)/\ell}{(1-1/\ell)^4}\gg1. $$
官仓构造的四根主项使用 $5\le\ell<\lceil(2Y)^{0.000056}\rceil$ 的全部素数。索引到物理左加数的映射 $u\mapsto6u+5$ 在这些素模上可逆，两个普通分支给出的四个禁类恰是 $A$。比 $z$ 大的各局部因子至少为 $1-O(\ell^{-2})$，其乘积有一致正下界。由于原物理主项本身至少为 $27s/256$，亏损成本 $2100000000000000\,s/10^{27}$ 可吸收到系数 $37/10^{11}$ 的固定一部分。因此有 $\gg X S_4(n;z)/L^4$ 个原始右端。长间隔扣除仍保留固定比例。[官仓四根及其定义](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7038cd12c4beaf0ad91f0f75447450257d9ccd3f/lean/Conjectures/Goldbach/ChenForcedThree.lean#L186) · [筛素数集合与截止](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7038cd12c4beaf0ad91f0f75447450257d9ccd3f/lean/Conjectures/Goldbach/ChenForcedThree.lean#L7099) · [实际行的主项](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7038cd12c4beaf0ad91f0f75447450257d9ccd3f/lean/Conjectures/Goldbach/ChenForcedThree.lean#L25258)

把六根的上筛乘积除以四根乘积和额外两根的普通密度。若两个新根均不同于四个旧根，商为 $1+O(\ell^{-2})$。其余的 $\ell\ge11$ 整除非零整数
$$ G_n(h)=\prod_{a\in A,\ b\in\{0,-2\}}(-6h+b-a),\qquad |G_n(h)|\ll X^8. $$
两个新根相差 2。碰撞处的密度商至多 $(1-1/\ell)^{-2}\le1+3/\ell$，无碰撞处的商至多 1。可取 $C_0=3$。令 $\sigma_n(h)=\prod_{\ell\mid G_n(h),\,\ell\ge11}(1+C_0/\ell)$，便有 $B_h\ll XS_4(n;z)\sigma_n(h)/L^6$。

对每个固定整数 $k\ge2$，一致地有 $\sum_{1\le h\le H_0}\sigma_n(h)^k\ll_k H_0$。大于 $L$ 且整除 $G_n(h)$ 的素数满足 $\sum 1/\ell\le \log|G_n(h)|/(L\log L)\ll1/J$。对较小素数展开乘积，每个素数的非平凡权 $u_\ell=(1+C_0/\ell)^k-1\ll_k1/\ell$。模 $\ell\ge11$ 的八条线性式各至多有一个根。按平方自由模数 $d$ 汇总，余类个数至多 $8^{\omega(d)}$，每类计数至多 $H_0/d+1$。主项由 $H_0\prod_{\ell\le L}(1+8u_\ell/\ell)\ll_k H_0$ 控制，所有端点误差的总和为 $O_k(\prod_{11\le\ell\le L}(1+8u_\ell))=J^{O_k(1)}=o(H_0)$。

保留 $B_h\ge cXS_4(n;z)/(2H_0L^4)$ 的 $h$，组成 $V_n$。剩下的总量仍为 $\gg XS_4(n;z)/L^4$。与六根上界比较并用 Hölder，
$$ L^2\ll\sum_{h\in V_n}\sigma_n(h)\ll_k |V_n|^{1-1/k}H_0^{1/k}. $$
于是对每个预先固定的 $\eta>0$，每个好目标有 $\gg_\eta L^2/J^\eta$ 个不同的 $h\ll L^2J^2$，各自带有 $\gg X/(L^6J^2)$ 个实际见证。取固定 $k>1+2/\eta$ 即可。例外仍是上述 $O(X^{0.9999})$，$h$ 的集合允许依赖 $n$。

当 $n\equiv1,4\pmod5$ 时，这一构造的六个数 $q,q+2,q+6,q+8,n-q,n-q+2$ 在 $h=1$ 必有一个是 5 的倍数。确实，前四个都避开 5 只留下 $q\equiv1\pmod5$，这时后两个分别迫使 $n\not\equiv1,4\pmod5$。在本文所用的窄窗，各素数端点都大于 5。原题若在这两类上取到 $h=1$，必须允许一个伴随数含因子 5，并证明其余因子为素数。增加本节已经计到的位移个数无法补上这一步。[模 5 的充要条件](Chen39PolynomialMatchedRows.lean#L181) · [伴随数除以 5 后的素性](ChenFiveBarrier.lean#L97)
