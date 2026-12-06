# 多个真陈端点的同一二次位移

设 \(A_i=i(i+1)\)，\(L=\log X\)。固定 \(k\ge1\)、正数 \(c<C\) 和方向 \(\varepsilon_j\in\{-1,1\}\)。基点 \(a_j\in[cX,CX]\) 是各自独立的整数。沿用项目的物理陈筛块，存在 \(\sigma_k>0\)，使每个固定 \(1/2-\sigma_k<\kappa<1/2\) 和 \(K=\lfloor X^\kappa\rfloor\) 都有如下结论。除至多 \(O(X^{k-\delta})\) 个基点向量外，凡在每个素数 \(\ell\le4k+1\) 上有至少一个 \(i\) 能让
\[
 T_j(i)=a_j+\varepsilon_j A_i,\qquad T_j(i)+2\quad (1\le j\le k)
\]
全为单位的向量，均有 \(\gg K/(\log X)^{4k}\) 个不同 \(1\le i\le K\)，让每一个 \(T_j(i)\) **同时为真陈素数**，且所有 \(2k\) 个数都通过某个固定正幂截止。这里 \(\delta>0\) 可依赖 \(k,\kappa,c,C\)。更精确的下界是 \(c_k K V_w(\mathbf a)\)，其中 \(V_w\) 是下文实际二次根数的局部积。它可小于通常的 \(1/L^{2k}\)。这是沿项目正式源块的纸面推论。[源块的定义、固定秩和 Fourier 界](../tools/QuantRowsToJoint39ExplicitFourier.lean#L87) · [平方采样官仓源码，内含能量界](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/007da9a1865efb904b817b5f0834b4f03aa20015/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean) · [二次窗的正比例下界与四次 Gauss 和路线](Chen39QuadraticShiftAudit.md)

## 原点态权和参数顺序

将宏观区间用有限个互相重叠的块 \((N,2N]\)、\(N\asymp X\) 覆盖，使每个基点与某块两边相距 \(\gg X\)。因 \(K^2=o(X)\)，该坐标的全部 \(T_j(i)\) 均在同一块内。对每一种块选择分别证明，再并有限个例外集。以下将其记为 \(N_j\)，取同一底秩 \(b\) 和横秩 \(Q\)。源块为
\[
 \nu_j(t)\ge m_j(t)+U_j(t)-v_j(t),\qquad
 a_* Q^{-6} L\,I_{w_j}(t)\le m_j(t)\le O(C_Q^3 L)I_{w_j}(t),
\]
其中 \(I_y(t)\) 是 \(t,t+2\) 同时通过 \(y\) 的粗筛指标，\(w_j=\lfloor(3N_j)^{2\alpha}\rfloor,\ \alpha=Q^{-3}\)。\(\nu_j\) 在本块是真粗陈指标的 \(\log(3N_j)\) 倍，\(\|\widehat U_j\|_\infty\le N_j^{1-\sigma}\)，\(\sigma=\alpha/2^{28}>0\)。源文件的 \(\mathtt{block\_energy}\) 给固定秩下 \(\|U_j\|_2^2\le X^{1+o(1)}\)。常数 \(C_Q\) 至多为 \(Q\) 的固定次幂。除全区间总量 \(O(X^{1-\zeta}L)\) 的非负大平方费外，\(v_j\) 的点态上盖是 \(O(C_Q^3 L)\) 乘下式
\[
 \delta_Q I_{w_j}(t) W(t)+\sum_h
       (2h+3)^2\,2^{-2b(Q+h+1)} I_{y_h}(t)W(t),\qquad
 W(t)=\tau(t)^4\tau(t+2)^4 .
\]
\(\delta_Q\) 比 \(Q\) 的任意固定负次幂小，\(y_h\) 为该块原端点，满足 \((1+L)/(1+\log(y_h+1))\ll2^{h+1}/\alpha\)。固定秩后 \(\zeta>0\)。先取下面仅依赖 \(k,c,C\) 的除数矩指数和 Brun 深度，由此选 \(b,Q\)，最后选 \(\kappa\)。[末个筛块的逐点上盖和几何求和](../tools/QuantRowsToJoint39Debit.lean#L49) · [秩误差的多项式支配](../tools/Chen39CofactorRankDebit.lean)

## 在同一个二次样本上支付结构误差

记 \(W_0=\prod_{\ell\le4k+1}\ell\)，只取上述局部许可的一条 \(i\bmod W_0\)。令
\[
 V_z=\prod_{4k+1<\ell\le z}\left(1-\frac{\nu_\ell(\mathbf a)}{\ell}\right).
\]
对 \(\ell\nmid W_0\)，有 \(0\le\nu_\ell\le4k<\ell\)，允许碰根。令 \(w=\max w_j\)。在 \(i\) 的进程中用有限分块 Brun 上下筛，得到 \(\sum_i\prod_j I_w(T_j(i))\gg K V_w\)，并有 \(V_w\gg_k L^{-4k}\)。具体地，按 \(w,w^{1/2},w^{1/4},\ldots\) 分块，各块禁根质量之和有界，取截断深度 \(2(b_0+h)\)。独立 CRT 模型中每块下界与上界的误差由相邻阶的阶乘尾控制，固定 \(b_0=b_0(k)\) 后乘积下权至少给真实乘积的一半。有限展开只用 \(m\le w^{4b_0+O(1)}\)。每模端点费 \(O((4k)^{\omega(m)})\)，合计 \(O(X^{1/16+o(1)})\)；这里和下文均先使 \(Q\) 足够大。模 \(W_0\) 只改变常数。

在原第 \(j\) 轴的任一端点 \(y\le w_j\)，需要上盖
\[
 \sum_i I_y(T_j(i)) W(T_j(i))\prod_{l\ne j}I_{w_l}(T_l(i))
   \ll K V_w\left(\frac{1+L}{1+\log(y+1)}\right)^{D_k}.               \tag{1}
\]
取 \(z=\min(y,\min_l w_l)\)，先把所有粗度放宽到 \(z\)。在样本上 \(T_j(i)\) 为奇数，故 \(T_j(i)\) 与 \(T_j(i)+2\) 互素。记 \(G=T_j(i)(T_j(i)+2)\le X^3\)。已有短除数不等式给
\[
 W(T_j(i))=\tau(G)^4\ll
 \sum_{\substack{d\mid G,\ d\le X^{1/32}\\\ell\mid d\Rightarrow\ell>z}}\tau(d)^{772}.
\]
其证明把带重数的大于 \(X^{1/64}\) 的素因子至多 192 枚逐一取出，再把其余分成至多 193 个乘积不超 \(X^{1/32}\) 的组，取除数函数最大的组。[短除数不等式及幂次](fast-sol/Chen39PolynomialTrueLeftCriterion.md#用短除数和得到固定容差)

对 \(\ell>4k+1\)，记 \(\rho_j(\ell^a)\) 为 \(\ell^a\mid T_j(i)(T_j(i)+2)\) 的根数。两个相差 2 的因子在奇素处互素。各自补平方式在模 \(\ell^a\) 上至多有 \(2\ell^{\lfloor a/2\rfloor}\) 根，因此
\[
 \rho_j(\ell^a)\le4\ell^{\lfloor a/2\rfloor}.
\]
在 \(d\) 的每条根类上对全部 \(2k\) 式施同一 \(z\) 上筛。由于 \((d,\prod_{4k+1<\ell\le z}\ell)=1\)，筛积是 \(V_z\)。所有 \(\ell\mid W_0\) 在本行本无根。模 \(d\) 的 \(\rho_j(d)\) 件根类已逐件计入。主上界乘数至多
\[
 \sum_d \frac{\tau(d)^{772}\rho_j(d)}d
 \ll \prod_{\max(z,4k+1)<\ell\le X^{1/32}}(1+C_*/\ell).
\]
其中一、二次幂各只花 \(O(1/\ell)\)，较高幂合计 \(O(1/\ell^2)\)，常数是绝对常数。由 Mertens，此积至多为 \(((1+L)/(1+\log(z+1)))^{O(1)}\)。取整时用 \(\rho_j(d)\le4^{\omega(d)}\sqrt d\)，全部端点只花 \(O(X^{3/64+1/16+o(1)})\)。此外 \(V_z/V_w\ll_k((1+L)/(1+\log(z+1)))^{4k}\)，而 \(z\) 被另一块截短时 \(\log z\asymp\log y\)。这给 (1)，常数、\(D_k\) 均与 \(Q\) 无关。

逐点展开多轴下界
\[
 \prod_j\nu_j\ \ge\ \prod_j m_j+
 \sum_j (U_j-v_j)\prod_{l<j}m_l\prod_{l>j}\nu_l .
\]
这是 \(\prod\nu-\prod m\) 的望远镜恒等式和其余因子的非负性。模型主项在本行至少为 \(c_k \alpha^{2k}L^k K V_w\)。由 (1) 及源秩的几何和，所有结构费合计至多
\[
 O_k\!\left(C_Q^{3k} L^k K V_w\,\alpha^{-D_k}
                  (\delta_Q+18\,2^{-Q})\right).
\]
取 \(b>D_k+3\)，再定 \(Q\)，使该费少于主项的四分之一。对大平方费，固定 \(i\)，让 \(a_j\) 走遍物理区间只计到某个原整数一次，另外 \(k-1\) 个坐标各有 \(O(X)\) 种。故乘其他非负权后对全部 \(\mathbf a\) 的总费为 \(O_Q(K X^{k-\zeta}L^k)\)。删去 \(O(X^{k-\zeta/2})\) 个向量即可付主项的另一固定小份额。

## 同位移的 Fourier 项

令 \(S(\theta)=\sum_i e(A_i\theta)\)，求和限于所选 \(i\bmod W_0\)。非零差 \(A_i-A_h=(i-h)(i+h+1)\) 的表示数至多 \(2\tau(|A_i-A_h|)\)。对角至多 \(K^2\)，故 \(\int_0^1|S|^4\le K^2X^{o(1)}\)。由源块两范数界，\(\int|\widehat U_j|^4\le X^{3-2\sigma+o(1)}\)。所以对每个实数 \(\beta\) 有
\[
 \int|\widehat U_j(\theta)|^2 |S(\pm\theta+\beta)|^2\,d\theta
                      \le X^{3/2-\sigma+o(1)}K .
\]
在 \(k\) 个基点变量上用 Plancherel。第 \(j\) 个有号项的 Fourier 变换是各轴 Fourier 变换之积，再乘 \(S(\sum_l\pm\varepsilon_l\theta_l)\)。先对第 \(j\) 轴用上式，再对其余 \(m_l,\nu_l\) 用平方和 \(X^{1+o(1)}\)。各有号项的总平方和均至多 \(K X^{k+1/2-\sigma+o(1)}\)。在 \(K X^{-e}\) 处截断，取 \(0<2e<\kappa+\sigma-1/2\)，得到 \(O(X^{k-\delta})\) 的例外数。小轮行、物理块和坐标的并集均有限。小轮选择可随基点改变。除回实际对数权即得陈素数计数。这里可取 \(\sigma_k=\sigma\)，具体数值取决于所选的固定秩。

## 回到 39ed 的同一目标

取 \(k=2\)，\(\mathbf a=(q,p)\)、\(p=n-q\)，方向为 \((+,-)\) 或 \((-,+)\)。二维例外集在 \((n,q)\) 下仍有相同数量。故除 \(O(X^{1-\delta/2})\) 个原目标外，每个目标至多损失 \(O(X^{1-\delta/2})\) 个底数 \(q\)。

将其与原同点双伴随库存相交。保住原来的真陈 \(p\)、\(q+2,q+8\in P_2\) 和两个粗中心。在 A 支 \(q=5u-8\) 用正方向，模 \(2,3,5,7\) 均可取 \(i=0\)。在 B 支 \(q=5u-2\) 用负方向，模 \(2,3,7\) 可取 \(i=0\)，模 5 取 \(i=1\)。此时 \(q-A_i\equiv1\bmod5\)，在所选 \(n\equiv10,22\bmod30\) 两行，\(p+A_i\) 及其加二均为模 5 单位。对每个原好目标，余下 \(\gg X\mathcal S_6(n)/L^6\) 个此种底数 \(q\)，**每一个**均给同一 \(n\) 至少 \(cK/L^8\) 个共享二次位移的真双陈表示
\[
                   n=(q\pm i(i+1))+(p\mp i(i+1)).
\]
删去中央窗端点两边 \(O(K^2)\) 个底数，还可让移动后的右端留在原中央窗。上述量词保留原底数及两伴随。冻结题要在原 \(q,q+6\) 上同时有真素性。把两个独立基点改为 \((q,q+6)\) 会将整个样本限制在一条直线上，二维例外数足以容纳这条直线；增长位移也不能保证 \(i=2\)。[原实际库存及 A/B 的目标类](Chen39SwitchedCompanionCut.md)
## 原双伴随库存内的四次对数分母

在上一节每个好目标上，仍可保留 \(\gg X\mathcal S_6(n)/L^6\) 个原底数，且**每个**底数产生同一 \(n\) 的 \(\gg K/L^4\) 个不同双陈表示。下面用真实库存的六根粗筛控制二次根数。这个加强不另加零点假设。[原库存的奇异积与左两式粗度](Chen39SparseWindowsSameWitness.md) · [物理左权的确切支撑](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L34120)

固定 \(n\) 及该行的方向。对 \(a=q,n-q\)，按相反的 \(\varepsilon_a\) 取四个判别式 \(D_{a,t}=1-4\varepsilon_a(a+t)\)，其中 \(t=0,2\)。记 \(H_\ell(q)=\sum_{a,t}(\frac{D_{a,t}}{\ell})\)。每个判别式是 \(q\) 的一次式，斜率为 \(4\) 或 \(-4\)，故对每个 \(\ell>7\)，\(H_\ell\) 的模 \(\ell\) 均值为零且 \(|H_\ell|\le4\)。二次方程补平方给
\[
       \nu_\ell(q,n-q)\le 4+H_\ell(q).
\]
碰根只会压低左侧。由于 \(0\le\nu_\ell\le8\)，Mertens 与 \(\sum_{\ell>7}1/\ell^2<\infty\) 给
\[
       V_w(q,n-q)\gg L^{-4}
       \exp\!\left(-\sum_{7<\ell\le w} H_\ell(q)/\ell\right).
                                                        \tag{2}
\]

取 \(U=L/100,\ W=\prod_{7<\ell\le U}\ell=X^{1/100+o(1)}\)。原六根在 \(\ell\) 上的禁数记为 \(b_\ell\le6\)。在避开这六根的模 \(W\) 余类中均匀抽取 \(q\)，各素数坐标独立，且 \(|\mathbb E H_\ell|\le 4b_\ell/(\ell-b_\ell)\)。因此 \(B(q)=\sum_{7<\ell\le U} H_\ell(q)/\ell\) 的均值与方差均为 \(O(1)\)，对 \(n\) 一致。\(B>M\) 的类占合格类的比例为 \(O(M^{-2})\)。

在每个合格类内对原六个线式从 \(U\) 上筛至 \(Z=X^\zeta\)。固定 \(\zeta>0\) 足够小，使库存中的六个线式在此段全粗，并令有限分块 Brun 上权只用 \(d\le X^{1/4}\)。固定的 5 因子已在首段之外。每个模 \(Wd\) 的 \(\le6^{\omega(d)}\) 条禁根类各花 \(O(1)\) 端点费。因此每个合格类的整数上界是
\[
    \ll {X\over W}\prod_{U<\ell\le Z}(1-b_\ell/\ell)+X^{1/4+o(1)}.
\]
所有坏类的主项合计 \(\ll M^{-2}X\mathcal S_6(n)/L^6\)，端点合计 \(\ll W X^{1/4+o(1)}\)。这里 \(\prod_{7<\ell\le Z}(1-b_\ell/\ell)\ll\mathcal S_6(n)/L^6\)，因为 \(b_\ell\le6\) 使归一积的尾部有一致正下界。选与原库存下界配套的固定 \(M\)，坏类所占至多为库存的四分之一。A、B 各自使用其对应方向，有限并不改估计。

对于 \(B'(q)=\sum_{U<\ell\le w}H_\ell(q)/\ell\)，直接在所有 \(q\) 上展开十六阶矩。一个素数若只出现一次，全周期均值为零。余下的每个非零项有至多八枚不同素数，重数 \(j\ge2\) 的素数和由 \(\sum_{\ell>U}\ell^{-j}\ll_j U^{1-j}\) 支付。按重复模式求和，主项 \(\ll XU^{-8}\)。每项按一次全周期取整，周期至多 \(w^{16}\)，所有有理系数的绝对和至多 \(O((1+\log\log X)^{16})\)。先取固定秩足够大使 \(w^{16}\le X^{1/4}\)，于是对每个 \(n\) 皆有
\[
 \#\{q\asymp X: |B'(q)|>1\}
       \ll X/L^8+X^{1/4}(1+\log\log X)^{16}.
\]
这也涵盖某个 \(D_{a,t}\) 恰为平方的底数。由 \(\mathcal S_6(n)\gg1\)，上述支出为原库存的低阶。再扣上一节二维传递已经计入的幂次例外和中央端片，每个保留底数在 (2) 中均有 \(V_w\gg L^{-4}\)。把它代回原有号下界 \(cK V_w\) 即得结论。固定差六的两中心仍是独立待证条件。
