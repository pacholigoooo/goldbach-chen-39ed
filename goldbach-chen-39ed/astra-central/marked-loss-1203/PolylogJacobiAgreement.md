# 一枚对数幂素模上的有号通过量

沿用 [原真陈左与两条真实伴随的阶帽库](EqualLeftSignRightBanks.md)。原窗 \(X+\lfloor X/2\rfloor<n\le2X,\ n\equiv4\bmod6\)，中央 \(q,t=q+6\asymp X\)，\(p=n-q\) 真陈，\(q+2,q+8\in P_2\)（\(\Omega\) 计重）。原五行及容许轮不变。中心奇、互素、平方自由、均 \(X^\xi\)-粗，\(\xi=.0045\)，各自至多十二阶，至少一者至多十阶。下文每个数都附在同一实际 \(q\) 上。令 \(0\le w\le1\)，\(N=\sum_{q\in F_n}w(q)\)，\(P=\sum_{q,t\ {\rm prime}}w(q)\)，\(L=\log X\)。

取 \(A\ge0,\ B>1+2A,\ \eta=(1+2A)/B\)，
\[
 \mathcal L=\{\ell\ {\rm prime}:L^B<\ell\le2L^B,\ \ell=1\bmod4\},
 \qquad \Pi=|\mathcal L| .
\]
使用真实最小素标 \(r=P^-(q),s=P^-(t)\)。定义
\[
 \mathcal A=\frac1\Pi\sum_{\ell\in\mathcal L}\sum_{q\in F_n}w(q)
       1_{\left(\frac{qt}{\ell}\right)=\left(\frac{rs}{\ell}\right)} .
\]
对于**每个原目标**，有
\[
 \boxed{\quad |2\mathcal A-N-P|\le L^{-A}(N-P)
            +O\!\left(X^{\theta+o(1)}\right),\qquad
 \theta=\max\{(2-2\xi)\eta,(1+\eta)/2\} .\quad}                    \tag{1}
\]
若 \(A=0\)，可将 \(L^{-A}\) 换成任意预定常数 \(0<u<1\)，隐常数随 \(u\)。要有 \(\theta<1\)，须取 \((2-2\xi)\eta<1\)。全部误差独立于 \(n,w\)。尤其对原每一好目标的完整单位权库，\(N\gg\gamma_X X\mathfrak S_6(n)/L^6=X^{1-o(1)}\)。给定 \(A_0>0,\ c_0>0\)，选 \(A>A_0\)，再选 \(B\) 满足上述严格条件，只要同权的 \(\mathcal A/N\ge1/2+c_0L^{-A_0}\)，就有 \(P\gg c_0N L^{-A_0}\)。待证的算术估计因而只涉及**一枚** \(\ell\) 的平均与同一 \(q\) 的两个实际最小素标。若该输入仅对除 \(E_X\) 个好目标以外成立，最终例外至多 \(E_X+O(X^{1-\rho})\)。

## 素模平均的大值

对奇平方自由 \(m\) 且 \((m,\prod_{\ell\in\mathcal L}\ell)=1\)，写 \(v_m=\Pi^{-1}\sum_\ell(\ell/m)\)，\(v_1=1\)。若 \(Q=X^{\alpha+o(1)}\)，\(\alpha\) 在固定的正紧区间内，\(u=L^{-A}\)（或 \(A=0\) 且 \(u\) 固定），则
\[
   \#\{1<m\le Q: m\ {\rm as\ above},\ |v_m|\ge u\}
                   \ll Q^{\eta+o(1)}.                              \tag{2}
\]
令 \(k=\lfloor\log Q/\log(2L^B)\rfloor\)。取 \(k\) 个互异测试素的所有乘积，给每个乘积权 \(\binom{\Pi}{k}^{-1}\)。这些乘积皆为不超过 \(Q\) 的不同奇平方自由整数。奇平方自由双变量的二次大筛给这些权对所有 \(m\le Q\) 的角色和的平方总量 \(\ll_\varepsilon Q^{1+\varepsilon}/\binom{\Pi}{k}\)，其中 \(\varepsilon>0\) 任意固定。由固定模 4 素数定理，\(\Pi\asymp L^B/\log L\)，\(\binom{\Pi}{k}=Q^{1-1/B+o(1)}\)。[Heath–Brown，定理 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7234.pdf)

为保留两个符号的差，不以有放回抽样取代上述平方自由权。令 \(T_j\) 为 \(\Pi\) 枚符号 \(\epsilon_\ell=(\ell/m)\) 的 \(j\) 次初等对称和除以 \(\binom{\Pi}{j}\)。由 \(\prod(1+\epsilon_\ell z)\) 的对数导数，得
\[
 (\Pi-j)T_{j+1}=\Pi v_mT_j-jT_{j-1},\qquad T_0=1,\quad T_1=v_m .
\]
全部符号同乘 \(-1\) 至多改变 \(T_j\) 的奇次符号。故可设 \(v_m\ge u\)。若 \(T_j/T_{j-1}\ge u/2\)，则 \(T_{j+1}/T_j\ge(\Pi u-2j/u)/(\Pi-j)\ge u/2\)，因为 \(k=o(\Pi u^2)\)。所以 \(|T_k|\ge(u/2)^k\)。乘上 \((2/u)^{2k}=Q^{2A/B+o(1)}\) 即证 (2)。全文的 \(o(1)\) 容许先取任意固定 \(\varepsilon\)，再使 \(X\) 足够大。

## 回到同一实际中心

取 \(a=q/r,b=t/s,m=ab\)。四个整数在测试素上都是单位。互反律给 \((\ell/m)=(qt/\ell)(rs/\ell)\)。双素时 \(m=1\)；双合时 \(\sqrt{qt}\le m\le X^{2-2\xi}\)。固定 \(m\) 的每种有序分配 \(m=ab\) 只给模 \(m\) 的一条进程，原物理右窗长度小于 \(m\)，分配至多 \(2^{22}\) 种。由 (2)，双合例外总数至多 \(X^{(2-2\xi)\eta+o(1)}\)。恰一中心合成时，\(m\) 整除该轴，\(\sqrt{5X/6-O(1)}\le m\le X^{1-\xi}\)。在 \(D\le m<2D\) 每个 \(m\) 有 \(O(X/D+1)\) 个原像，故其例外合计至多
\[
   \sum_D D^{\eta+o(1)}(X/D+1)\ll X^{(1+\eta)/2+o(1)}.
\]
其余每个假点 \(|v_m|\le u\)。这就给出 (1)。计入任何外权 \(w\) 或任意真陈左过滤只会减少所付的例外数。[原窗纤维与余商大小](SmoothJacobiCofactors.md)

还有两个较窄的用法。

* 限制到 \(|\log(a/b)|\le(1/2-\xi/2)L\) 时，恰一素的点全在带外，所有双素和双合全在带内。取 \(u=.02,\ B=100\)，原窗中**所有双合点**至多 \(X^{.01991+o(1)}\) 个能在测试池取得至少 \(51\%\) 同号。在任何目标、该实带、原轮与原真伴随上，若有 \(X^{.02}\) 个不同右端至少 \(51\%\) 同号，则其中有真实双素。该数量尚未证出。
* 在 \([x,x+H]\) 和 \(q=c\bmod M\) 的相容二幂格上，单合模 \(m\asymp D\) 的纤维为 \(O(H/(MD)+1)\)，因为 \(m\) 奇。双合原像上界照旧。若 \(H\ge X^{1-\sigma},M\le X^\mu\)，\(\mu+\sigma\) 比 \(1-\theta\) 小，(1) 对每个格自己的 \(N\gg\gamma_X H\mathfrak S_6(n)/(ML^6)\) 都有相对负对数幂精度。格与窗可在同一个既有例外集外同时选取。[原库在同余格及短窗的下界](PowerOfTwoMotherProgressions.md)

原小模母列能处理一个具体 \((qt/\ell)\) 的局部值；\((rs/\ell)\) 来自同一行两个真实最小素标。落实 (1) 的正盈余须控制两者的相关。仅用半级 CRT 强制池内部分素数同号，至多固定 \(O(L/\log L)\) 枚，其在总平均内的显式贡献 \(O(L^{1-B})=o(L^{-A})\)。
