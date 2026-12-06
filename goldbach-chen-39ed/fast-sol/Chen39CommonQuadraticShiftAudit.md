# 共同二次位移的真陈下界与固定差切片

记 \(B_i=i(i+1),\ K=\lfloor X^\kappa\rfloor,\ L=\log X\)。固定 \(k\ge1\) 和符号 \(\epsilon_j\in\{1,-1\}\)。取共同 canonical 陈块中的 \(k\) 个独立底数 \(a_j\)，各 \(t_j=a_j+\epsilon_j B_i\) 都须落在该块。可先取底数远离端点 \(K(K+1)\)，或把端片 \(O_k(X^{k-1+2\kappa})\) 计入例外。固定一个包含 \(\ell\le8k\) 的小素轮 \(W\)。结论适用于存在同一 \(i\bmod W\) 使所有 \(t_j,t_j+2\) 在轮上为单位的底数组。

**结论。** 先按 \(k\) 固定误差秩 \(b\)，再选大横秩 \(Q\)，记 \(\alpha=Q^{-3},\ \sigma=\alpha/2^{28}\)。固定任何 \(1/2-\sigma<\kappa<1/2\)。对除 \(O(X^{k-\delta})\) 个兼容底数组外的每一组，有
\[
       \gg_{k,Q,W} K V_{\boldsymbol a}(w)\gg_{k,Q,W} K/L^{4k}             \tag{1}
\]
个同一个 \(i\) 使所有 \(t_j\) 都是真陈，且 \(t_j,t_j+2\) 都经过 canonical 固定正幂粗筛。这里 \(w=\lfloor(3N)^{2\alpha}\rfloor\)，\(N\asymp X\) 是物理块尺度，\(V_{\boldsymbol a}(y)=\prod_{\ell\le y,\ \ell\nmid W}(1-\rho_{\boldsymbol a}(\ell)/\ell)\)，\(\rho_{\boldsymbol a}(\ell)\) 是 \(i\) 上这 \(2k\) 条二次式的根并集大小。[canonical 权与显式频谱指数](../../tools/QuantRowsToJoint39ExplicitFourier.lean#L93)

若底数只要求在固定比例范围 \([cX,CX]\) 内，可用有限个有固定比例重叠的物理块，使每个轴的全部位移留在自己所选块。各 \(w_j\asymp X^{2\alpha}\)。下筛取共同的 \(\max_j w_j\)，扣额端点取实际 \(y\) 与 \(\min_j w_j\) 的较小者，两处 Euler 比的差异有固定上界。有限个块组合共用同一秩和幂次节省。

## 四阶矩与 canonical 余项的绝对大小

固定一条合法 \(i\bmod W\) 行 \(\mathcal I\)，置 \(S(x)=\sum_{i\in\mathcal I}e(xB_i)\)。非零差 \(B_j-B_i=(j-i)(j+i+1)\) 的每种有号因子分解至多确定一对 \((i,j)\)，故其重数至多 \(\tau(|B_j-B_i|)\)。零差只有对角。由 Parseval 及最大除数函数界，\(\int_0^1|S|^4\ll K^2 X^{o(1)}\)。该估计甚至允许固定任意指标子集。

canonical \(U=\mathrm{blockRaw}-\mathrm{blockCore}\) 还需 \(\|U\|_2^2\ll X^{1+o(1)}\)。官仓的 \(\mathtt{CoreBounds.approx}\) 逐点给 \(\mathrm{blockCore}\) 与有界模型的绝对差，母权由 \(\mathtt{last\_occupied}\) 上盖在 \(L\tau(t)^4\tau(t+2)^4\) 的固定倍数内。原 \(\mathrm{raw}\) 的 Rosser 系数绝对值至多一，各移位行只数 \(t\) 或 \(t+2\) 的除数，标记素数也必须整除 \(t+2\)，\(\mathrm{switchCount}\) 至多 \(\tau(t+2)\)。Brun 箱各块素数范围不交，每个平方自由除数在任一个箱权中至多出现一项，原下箱至多多付 \(O(1+\log\log X)\) 个箱。由此 \(\mathrm{blockRaw}\ll L^{O(1)}\tau(t)^{O(1)}\tau(t+2)^{O(1)}\)。用通常固定阶除数矩求和即得 \(\|U\|_2^2\ll X L^{O(1)}\)。[原始点态权](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L34285) · [物理误差的绝对比较](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L36493)

也可独立核 \(\mathrm{blockCore}\) 中的短 Ramanujan 窗口。其卷积核为 \(H^{-1}1_{1\le m\le H}\sum_{d\le R}c_d(m)\)，其中 \(R=B^\gamma+O(1),\ H=B^{1-6\gamma}+O(1)\) 且 \(B=3N,\ \gamma\le1/128\)。傅里叶乘子是约化分数 \(a/d\) 上长度 \(H\) 的归一 Dirichlet 核之和。该分数集以 \(R^{-2}\) 分离。先取离频率最近的一项，再按距离求和，乘子绝对值 \(\ll1+R^2(1+\log R)/H=O(1)\)。剩余高部 \(\sum_{d\le R}\mu(d)c_d(t)/\varphi(d)\) 任意取子集后绝对值亦 \(\ll\tau(t)\log(2R)\)，因平方自由 \(d\) 的因子按是否整除 \(t\) 分开。这也足以支付 \(L^2\)。[原窗口与余项的定义](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L30549)

乘积改权用逐轴望远镜。每次只出现一个 \(U_j\)，其余因子 \(F_l\) 取实际 \(\nu_l\) 或模型 \(m_l\)，均非负且有界。在 \(\mathbb T^k\) 的频域，误差是 \(\widehat U_j(\theta_j)\prod_{l\ne j}\widehat F_l(\theta_l)\) 乘 \(S(\pm\sum_l\epsilon_l\theta_l)\)。先积 \(\theta_j\)，Cauchy 及 \(\|\widehat U_j\|_\infty\ll X^{1-\sigma}\) 给
\[
 \int |S|^2|\widehat U_j|^2\,d\theta_j
 \le (\textstyle\int |S|^4)^{1/2}(\textstyle\int|\widehat U_j|^4)^{1/2}
 \ll K X^{3/2-\sigma+o(1)}.
\]
其它坐标的 \(L^2\) 平方各为 \(O(XL^{O(1)})\)。因此 \(k\) 维总平方和 \(\ll K X^{k+1/2-\sigma+o(1)}\)。在 \(K X^{-c}\) 处取坏集，指数节省为 \(\kappa+\sigma-1/2-2c-o(1)\)。不同小轮行只有固定多份，每份可独立取并。

## 逐底数组的粗筛和漏项

模 \(\ell\nmid W\) 的非零二次首项给 \(\rho_{\boldsymbol a}(\ell)\le4k<\ell\)。有限基本引理在 \(i\bmod W\) 上用固定维数的深度与支撑 \(w^{C_k}\ll K X^{-c}\)，给 \(\gg K V_{\boldsymbol a}(w)\) 条共同粗样。这个支撑条件要求先按 \(k\) 选大 \(Q\)，再使用 \(1/2-\sigma(Q)<\kappa<1/2\)。

对第 \(j\) 轴的秩端点 \(y\le w\)，其余各轴的真、模型权只在全粗处非零。上盖时让全部轴一同只通过 \(y\)，则 \(V_{\boldsymbol a}(y)/V_{\boldsymbol a}(w)\ll_k ((1+\log X)/(1+\log(y+1)))^{4k}\)。因为 \(t_j\) 为奇数，\((t_j,t_j+2)=1\)，故 \(\tau(t_j)^4\tau(t_j+2)^4=\tau(t_j(t_j+2))^4\)。乘积 \(\le X^3\)。把大于 \(X^{1/64}\) 的素因子按重数取出，至多 192 枚。余因子逐枚装入乘积至多 \(X^{1/32}\) 的组，每个封闭组的乘积大于 \(X^{1/64}\)，组数至多 193。选 \(\tau\) 最大的组可用
\[
    2^{768}\sum_{\substack{d\mid t_j(t_j+2),\ d\le X^{1/32}\\P^-(d)>y}}
                \tau(d)^{772}
\]
上盖所需矩。

配方成 \((2i+1)^2\) 后，奇素模 \(\ell^a\) 的单式根数至多 \(2\ell^{\lfloor a/2\rfloor}\)。因为这两个整数式在奇素数处不能同时被整除，\(d\mid t_j(t_j+2)\) 的局部容量至多 \(4\ell^{\lfloor a/2\rfloor}\)，可按 CRT 相乘。固定一条模 \(d\) 的根后，对 \(i\bmod Wd\) 重用整数上筛。剥掉 \(p\mid d\) 的粗筛局部因子只费 \(\prod_{p\mid d}(1+C_k/p)\)。主项的 Euler 上盖每素为
\[
     1+(1+C_k/\ell)\sum_{a\ge1}4(a+1)^{772}\ell^{-\lceil a/2\rceil}
       =1+O_k(1/\ell).
\]
\(a=2\) 项和 \(a=1\) 项同为 \(O(1/\ell)\)。取整误差可直接上盖为 \(w^{C_k}X^{3/64+o(1)}\)，因为 \(\sum_{d\le X^{1/32}}\tau(d)^{772}\rho_j(d)\le X^{3/64+o(1)}\)。选秩后该项被 \(K V_{\boldsymbol a}(w)\) 吸收。各 \(y\) 的矩上界都是
\[
 \ll_k K V_{\boldsymbol a}(w)
         \left(\frac{1+\log X}{1+\log(y+1)}\right)^{D_k}.
\]
\(D_k\) 可先于 \(Q,b\) 选定。[短除数 772 的原分组](Chen39PolynomialTrueLeftCriterion.md#用短除数和得到固定容差)

把此式用于末占用块的底端，先取 \(b\ge D_k+3\)，再取大 \(Q\)。全秩扣额相对 \(L^kKV_{\boldsymbol a}(w)\) 至多 \(O_k(C_Q^{3k}\alpha^{-D_k}(\delta_Q+2^{-Q}))\)，其中 \(C_Q\) 为固定幂、\(\delta_Q\) 指数下降。该扣额小于模型的 \(\gg_k\alpha^{2k}\) 系数。平方余项是 \(L\,1_{\text{粗伴随含平方}}\)，对每个固定 \(i\) 在 \(a_j\) 平移后总质量 \(\ll X^{7/8}L\)，由原 \(\mathtt{rough\_lo}\)。对其它 \(k-1\) 轴和 \(i\) 累加，至多 \(K X^{k-1/8}L^{O(1)}\)。Markov 在 \(K X^{-c}\) 给另一个幂次坏集。除以每点真权的 \(O(L^k)\) 上界，得到 (1)。[官仓末块权与秩几何和](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L33665)

还可同时要求所有 \(W_0\mid W\le X^\tau\) 的全部合法指标类，其中 \(W_0\) 是上述固定小轮。每类的主项换成 \((K/W)V_{\boldsymbol a}(w)\)。四阶矩用实际类长 \(K'\asymp K/W\)，故单类在 \(K'X^{-c}\) 处的傅里叶坏集为 \(O(W X^{k-(\kappa+\sigma-1/2)+2c+o(1)})\)，合计所有模及余类只乘 \(O(X^{3\tau})\) 的量级。平方坏集按类计不含 \(W\) 倍数，合计只付 \(X^{2\tau}\)。只要 \(3\tau+2c<\kappa+\sigma-1/2,\ 2\tau+c<1/8\)，且整数筛的支撑余隙留出 \(\tau\)，仍是同一幂次小例外。

## 固定目标与真实双伴随

用 \(k=2,\ (a_1,a_2)=(q,n-q)\) 及相反符号，\(n\) 确实保留。该整数换元行列式绝对值为一。对坏集 \(O(X^{2-\delta})\) 按 \(n\) 切片，一般 \(n\) 只有 \(O(X^{1-\delta/2})\) 个坏底数，除 \(O(X^{1-\delta/2})\) 个 \(n\)。这足以和原来 \(\gg X/L^6\) 的双真伴随**底数**库存相交。所得 \(q'=q+\epsilon_1B_i\) 的 \(q'+8\) 或 \(q'+6\) 真值仍要在**新位置**检查。若 \(k=3\) 直接固定 \(a_2=a_1+6\)，全局 \(O(X^{3-\delta})\) 允许包含整个 \(O(X^2)\) 切片。变距版可取 \((a_1,a_2,a_3)=(q,q+h,n-q)\)、符号 \((+,+,-)\)。于是除 \(O(X^{2-\delta/2})\) 对 \((n,h)\) 外，每对至多 \(O(X^{1-\delta/2})\) 个底数失效，余下的兼容底数各有同一点的三真陈平移。这里 \(n,h\) 都保持实际数值，\(h\) 是平均变量。

还要检查模 5。取 \(q_0\equiv23\bmod30,\ n\equiv22\bmod30\) 的 B 支，\(q_0+B_i\) 模 5 只能是 \(3,4,0\)，而两移动端同时避开 5 的四根时只允许 \(q'\equiv1\bmod5\)。这一支必须改变符号或改变粗权。即使反向 \(q'=q_0-B_i\) 可达 \(1\bmod5\)，B 支本身规定 \(q'\equiv3\bmod5\) 时 \(5\mid q'+2\)，普通 canonical 右权在那里恒为零。

固定 \(h\) 的一项可检验联合输入为
\[
          A_h(r)=U(r)\nu(r+h)+m(r)U(r+h).
\]
逐点有 \(\nu(r)\nu(r+h)\ge m(r)m(r+h)+A_h(r)-v(r)\nu(r+h)-m(r)v(r+h)\)。在二维中保留真实右乘积作左 \(U\) 的另一轴，对右轴只需估计这一个合并的 \(A_h\)。若 \(\|\widehat A_h\|_\infty\ll X^{1-\sigma'}\) 且 \(\kappa+\sigma'>1/2\)，便能原样用四阶矩。还可直接以 \(\int|\widehat A_h|^4\ll X^{2+2\kappa-\beta}\) 的任意固定 \(\beta>0\) 替代。其余三个费用仍可由同一二次局部根和平方平均结算。对 \(h=6\) 的三条普通可行目标行 \(n\bmod5\in\{0,2,3\}\)，模型有可行小轮，故这个输入足以给固定差六和两真伴随的幂次例外。两条困难行须换用认识强制 5 的真实支撑。现有 \(\widehat U\) 界只覆盖没有同点右因子乘进去的情形。
