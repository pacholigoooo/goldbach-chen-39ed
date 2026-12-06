# 原窗逐行的三真陈二次位移

记 \(L=\log X,\ N=\lfloor 3X/5\rfloor\)，\(A_i=i(i+1)\)。目标仍是原来的 \(3X/2<n\le 2X,\ n\equiv4\bmod6\)。第三个陈素数为 \(q+\varepsilon A_i\)，其中 \(\varepsilon=1\) 或 \(-1\)。它沿用原 \(p=n-q\) 得到目标 \(n+\varepsilon A_i\) 的陈表示。

有固定 \(0<\beta,\delta\) 和 \(1/2-\sigma<\lambda<\kappa<1/2\)，其中 \(\sigma>0\) 来自一轴 canonical Fourier 界。令 \(K=\lfloor X^\kappa\rfloor\)。每个充分大 \(X\) 有同一原目标例外集 \(O(X^{1-\delta})\)。对每个其余 \(n\)、每个 \(1\le d\le X^\beta\)、\(b,s\bmod d\) 和 \(\varepsilon\)，若
\[
 \gcd\!\left(b(b+2)(n-b)(n-b+2)
       (b+\varepsilon A_s)(b+\varepsilon A_s+2),d\right)=1,                 \tag{1}
\]
则有 \(\gg X/(dL^4)\) 个不同的 \(q\equiv b\bmod d\)，使 \(q,p=n-q\) 都是真陈，且**同一个** \(q\) 在每个 \(I\subset[1,K]\)、\(|I|\ge3\lfloor X^\lambda\rfloor\) 的整数区间中，各有 \(\gg |I|/(dL^2)\) 个不同 \(i\in I,\ i\equiv s\bmod d\) 使 \(q+\varepsilon A_i\) 真陈。三者在 \((N,2N]\) 内，三条加二伴随也都保留某个固定正幂的粗糙度。取 \(\varepsilon=1,s=2\) 就得到 \(A_i\equiv6\bmod d\)。证明保留实际局部积及每条区间的反向重数，见下文。

## 相容性和物理窗口

原 [逐行声明](../Chen39PolynomialMatchedRows.lean#L54) 的见证集把第一剩余类赋给所数的变量，第二类赋给其反射。这里所数变量叫 \(q\)，故用参数 \(b,(n-b)\bmod d\)。这时 \(q,p\in(N,2N]\)。两者均为大于 3 的真素数且 \(n\equiv4\bmod6\)，故 \(q,p\equiv5\bmod6\)。预先在每条 \(q\bmod d\) 行去掉 \((N,2N]\) 的两边各 \(K(K+1)+2\) 个物理位置，损失 \(O(K^2/d+1)=o(X/(dL^4))\)。余下所有正、负位移都在同一个 canonical 物理块中。[见证集的物理定义](../ChenNearRightStandalone.lean#L667)

指标取 \(W=[d,210]\)。整除 \(d\) 的素数上，(1) 保证同支的两条移动形式为单位。其余小轮素数上，2 由 \(A_i\) 恒偶解决，3 可取 \(i\equiv0\)，5 和 7 各至多四个二次禁根。CRT 给出一个 \(r\bmod W\) 延伸 \(s\bmod d\)，可依赖 \(q\) 及符号。每个 \(d,s\) 至多 210 个这种扩张，指标子区间长度 \(J\) 中每条细行有 \(H\asymp J/d\) 个点。所有不整除 \(W\) 的素数至少为 11，至多四根。因此 (1) 已给出这套模型所需的完整小轮相容性。

在正向 \(s=2\) 的情况下，模 5 强迫 \(b\equiv1\bmod5\)，再要求 \(n\not\equiv1,4\bmod5\)。对 \(\ell\ge7\) 至多六个 \(b\) 禁根，对 2、3 可取上述原陈类。取所有素幂上的提升并用 CRT，存在至少一个兼容 \(b\) 的条件恰为 \(5\nmid d\) 或 \(n\not\equiv1,4\bmod5\)。困难两行仍可用 \(5\nmid d\)。此时上述指标细行自动给 \(6\mid A_i\)，故再删目标窗口的 \(O(K^2)\) 个上沿整数，也可令 \(n+A_i\) 落在原冻结目标集。增长位移只给 \(6\bmod d\)，实际位移恰为 6 在正指标中只有 \(i=2\)。

## 一个坏底点集合同时管所有行和指标区间

沿 [单轴 canonical 点态下界及秩误差](Chen39CommonQuadraticShiftAudit.md#逐底数组的粗筛和漏项)，记移动端的截止为 \(w=\lfloor(3N)^{2\alpha}\rfloor\)，\(\alpha=Q^{-3}\)，\(\sigma=\alpha/2^{28}\)。先按维数取监控秩，再取充分大的固定 \(Q\)。对一条上节的 \(i=r+Wj\) 细行，记
\[
 D_z(q,W,\varepsilon)=\prod_{\substack{\ell\le z\\ \ell\nmid W}}
                    (1-\rho_\ell(q,\varepsilon)/\ell),\qquad
\]
逐项保留 \(\ell\mid W\) 的单位条件。有限 Brun 模展开的主项为 \(H D_z\)，取整项是每个余类 \(O(1)\)。短除数矩只数与 \(W\) 互素的除数。奇素幂 \(\ell^a\) 上，两式根数之和至多 \(4\ell^{\lfloor a/2\rfloor}\)，因为单式配方后至多两条提升分支，零判别式按平方整除计。旧稿的短除数截止 \(X^{1/32}\) 导致总取整费 \(w^{C_1}X^{3/64+o(1)}\)，这里 \(C_1\) 是固定秩之前可选的常数。取 \(\lambda-\beta>2\alpha C_1+3/64\)，该项为 \(o(H/L^4)\)。秩主费的 Euler 比、系数、以及对主项的固定小比例沿用原证明，\(W\) 的素因子在所有局部积中同时略去。故在扣 Fourier 和大平方之前，净模型是 \(\gg H L D_w\)，其中 \(D_w\gg L^{-4}\)。[单变量除数矩及参数顺序](Chen39CommonQuadraticShiftAudit.md#逐底数组的粗筛和漏项)

对细行的指标集 \(\mathcal I\)，令 \(S(\theta)=\sum_{i\in\mathcal I}e(A_i\theta)\)。非零差 \(A_i-A_j=(i-j)(i+j+1)\) 的重数 \(\le 2\tau(|A_i-A_j|)\)，故 \(\int |S|^4\ll H^2X^{o(1)}\)，此处是实际样长 \(H\)。把物理块权 \(U\) 在块外置零。由 \(\|\widehat U\|_\infty\ll X^{1-\sigma}\) 与 \(\|U\|_2^2\ll X^{1+o(1)}\)，在所有底数上 Plancherel 给
\[
 \sum_q\left|\sum_{i\in\mathcal I}U(q+\varepsilon A_i)\right|^2
 \le \Big(\int |S|^4\int|\widehat U|^4\Big)^{1/2}
 \ll H X^{3/2-\sigma+o(1)}.
\]
在 \(HX^{-e}\) 截断，一条细行的坏底数为
\[
 \ll d\,X^{1-(\lambda+\sigma-1/2)+2e+o(1)}
\]
当 \(J\asymp X^\lambda\)。大平方费平移后每个 \(i\) 对所有 \(q\) 只有 \(O(X^{7/8}L)\) 质量。用同一阈值得每条细行 \(O(X^{7/8+e+o(1)})\) 个平方坏底数。这里 \(1/8\) 用源块的粗度下界，平方计数从 1 到 \(3N\) 因而没有另一个端点误差。两个阈值对真实模型都是 \(o(HL D_w)\)。[原 Fourier 权的形式化来源](../../tools/QuantRowsToJoint39ExplicitFourier.lean#L87) · [平方费与支撑](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L35155)

把 \([1,K]\) 以步长 \(J_0=\lfloor X^\lambda\rfloor\) 分成整块，忽略最后不足一块的尾。合并两符号、所有网格块和所有 \(d,s,r\)，一个全局底数坏集有大小
\[
 O\!\left(
 X^{1-(2\lambda-\kappa+\sigma-1/2-3\beta-2e)+o(1)}
 +X^{1-(1/8-(\kappa-\lambda)-2\beta-e)+o(1)}
 \right).                                                               \tag{2}
\]
其中 \(\sum_{d\le X^\beta}d^2\ll X^{3\beta}\)，平方项只需 \(\sum_d d\ll X^{2\beta}\)。必须让 (2) 的节省严格大于 \(\beta\)，才能从每个模数最大的富行吸收坏底数。充分条件是
\[
 4\beta+2e<2\lambda-\kappa+\sigma-\tfrac12,\qquad
 3\beta+e+\kappa-\lambda<\tfrac18.                                        \tag{3}
\]
例如 \(\kappa=1/2-\sigma/4,\ \lambda=1/2-\sigma/3,\ e=\sigma/32\)，取 \(\beta\le\sigma/32\) 且低于真陈富行指数即可。末占用块所需的筛支撑余隙可先在选 \(Q\) 时留下。若只证整个 \([1,K]\)，(3) 第一项的右侧改成 \(\kappa+\sigma-1/2\)，第二项去掉 \(\kappa-\lambda\)。只用 \(s=2\) 也可各少付一份 \(X^\beta\)。

每个足够长的实际区间所含完整网格块覆盖至少三分之一的区间。于是同一个 \(q\) 可用于任意多个合格区间，符号与指标行也可逐区间指定。整个下界由各块的不交样本相加，单位是 \(|I|D_w/d\)。如果只调用已有 unweighted 富行声明，到这里直接得到每个底点 \(\gg |I|/(dL^4)\) 的结论，不用下两节。

## 从四次到二次对数分母

静态富行的源证明实际上给同一条进程上带粗糙度的相对量。令 \(w_R=\lfloor(3N)^{2\alpha_R}\rfloor\) 是该源证明的固定幂截止，并记
\[
 V_R(n,d)=\prod_{\substack{\ell\le w_R\\\ell\nmid d}}\!
   \left(1-\nu_\ell(n)/\ell\right),\qquad
 \nu_\ell(n)=|\{0,-2,n,n+2\}\bmod\ell|.
\]
保留源证明的 pair margin，其扣完两臂结构费的主项正是 \(c\,(\log(3N))^2(3N/d)V_R\)。Affine density 跳过整除 \(d\) 的素数，genuine 的非零支撑同时给陈性和两条粗形式。以此下界一半为阈值，\(\nu*\nu\) 若过低仍逼同样两个 Fourier 卷积之一越过原多项式阈值，因为 \(V_R\gg L^{-4}\)。具体以源行 Fourier 指数 \(\kappa_R\) 取 \(e_R=\kappa_R/8\)，两项的平方和 \(\ll X^{3-2\kappa_R+2e_R}\)。用 \(X^{1-e_R}/d\) 截断给一行 \(O(d^2 X^{1-3\kappa_R/2})\) 个异常目标。再并所有剩余类和 \(d\le X^{\theta_R}\)，当 \(\theta_R\le\kappa_R/8\) 时仍有幂省。每个点的真权乘积至多 \((\log(3N))^2\)，所以余下每行有 \(\gg XV_R/d\) 个 \(p,q\) 均真陈且四式 \(w_R\)-粗的底点。此相对支撑是对现有证明的纸面保留。[源主项](../ChenNearRightStandalone.lean#L2670) · [精确局部积](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/ChenPrescribedProgressions.lean#L120) · [真权非零支撑](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L35155)

设 \(\chi_\ell\) 是勒让德符号，\(g_\ell(q)=\chi_\ell(1-4\varepsilon q)+\chi_\ell(1-4\varepsilon(q+2))\)。对 \(\ell\nmid W\)，两式的根互不相交且 \(\rho_\ell=2+g_\ell(q)\)。因此
\[
 D_w\gg V_2(d)\exp\!\left(-\sum_{\substack{7<\ell\le w\\\ell\nmid d}}
                                   g_\ell(q)/\ell\right),\qquad
 V_2(d)=\prod_{\substack{7<\ell\le w\\\ell\nmid d}}(1-2/\ell)\gg L^{-2}.
\]
取 \(U=c_0 L\)，\(P=\prod_{7<\ell\le U,\,\ell\nmid d}\ell\le X^{1/20}\)，\(c_0>0\) 固定足够小。允许的细类 \(q\bmod dP\) 在各 \(\ell\mid P\) 上只剔除 \(\nu_\ell(n)\le4\) 类。\(g_\ell\) 未条件化的模均值为零，在允许类上的均值绝对值 \(\le 8/(\ell-4)\)。CRT 独立性给 \(\sum_{\ell\mid P} g_\ell/\ell\) 条件二阶矩 \(O(1)\)。超过固定 \(M\) 的细类在允许细类中占 \(O(M^{-2})\)。每条允许细类的真实粗底点容量由四根 Brun 上筛给
\[
 \ll \frac{X V_R(n,d)}{dP}
        \prod_{\ell\mid P}(1-\nu_\ell(n)/\ell)^{-1}.
\]
可先把粗截止降到足够小的另一固定正幂。Mertens 的常数吸收两个固定幂截止之比。上筛模支撑可取 \(X^{1/8}\)，端点远低于 \(X/(dP L^4)\)。将容量乘以坏细类数，至多删 \(O(M^{-2} XV_R/d)\) 个底点，故固定大 \(M\) 足够。逐目标的 \(V_R\) 同时进入上下界，碰根附着在同一个乘积内。

高段在原 \(b\bmod d\) 行的全部物理整数上展开 16 次矩。一个 \(\ell\) 若只出现一次，全周期均值为零。其余重复型由 \(\sum_{\ell>U}\ell^{-j}\ll_j U^{1-j}\) 支付，给 \(O((X/d)U^{-8})\)。每项合周期是不同素因子的乘积，至多被加权分母完全抵消，所以总端点为 \(O(w^{16})\)。先选 \(Q\) 使 \(w^{16}\le X^{1/8}\)。因此高段绝对值大于 1 的数是 \(o(XV_R/d)\)，对任意 \(n,d,b\) 一致。取两符号的交集后，仍有 \(\gg XV_R/d\) 个底点满足 \(D_w\gg V_2(d)\)。每个给 \(\gg |I|V_2(d)/d\) 个真指标。全局底数坏集及原物理端片仍是低阶项。[既有双轴情形的同类比较](../Chen39QuadraticSingularFactorAudit.md#判别式先去重)

## 一个区间中有正比例的不同位移

固定原好 \(n,d,b,s,\varepsilon,I\)。上述 \((q,i)\) 总量至少 \(c\, (|I|/d)\,M_0\)，其中
\[
        M_0=\frac{X}{d} V_R(n,d)V_2(d)\gg X/(dL^6).
\]
对固定 \(i\ge2\) 写 \(h=\varepsilon A_i\)。原四根 \(R_n=\{0,-2,n,n+2\}\) 与移动两根 \(\{-h,-h-2\}\) 在整数上不交，因为 \(6\le |h|\ll K^2=o(X)\)。设 \(D_{n,i}=\prod_{a\in R_n,t\in\{0,2\}}(a+h+t)\ne0\)。相应六根上筛给本 \(i\) 的底点容量 \(\ll M_0 B_i\)，其中
\[
          B_i=\prod_{\substack{\ell>7,\ \ell\nmid d\\\ell\mid D_{n,i}}}(1+C/\ell).
\]
因子互不碰撞时 \(1-(\nu_\ell+2)/\ell\le(1-\nu_\ell/\ell)(1-2/\ell)\)，碰撞时比值至多 \(1+C/\ell\)。固定小轮的因子是常数，超过较小粗截止的两档 Euler 比仍由 Mertens 支付。端点 \(O(X^{1/8+o(1)})\) 低于 \(M_0\)。

为估 \(B_i^2\)，用小一点的 \(U=c_1 L\) 使低素数周期 \(\prod_{7<\ell\le U,\,\ell\nmid d}\ell\le X^{1/20}\)，它小于 \(I\) 中 \(i\equiv s\bmod d\) 的有效长度。每个 \(\ell\nmid d\) 对 \(D_{n,i}\) 至多 16 根，所以低部的完整周期均值是 \(\prod(1+O(\ell^{-2}))\ll1\)。高部用 \(D_{n,i}\) 的非零性及 \(\log |D_{n,i}|=O(L)\)，素因子倒数和为 \(O(L/(U\log U))\)。因此 \(\sum_{i\in I,\ i\equiv s(d),\,i\ge2}B_i^2\ll |I|/d\)。删去底点少于 \(cM_0/4\) 的 \(i\)，余下仍承载固定比例的 \((q,i)\) 对。用 Cauchy–Schwarz 比较容量，得到 \(\gg |I|/d\) 个不同位移，每个都有 \(\gg M_0\) 个底点。

若指标行的模为不同的 \(d_j\)，设 \(D=[d_1,\ldots,d_m]\le X^\beta\)。只要静态 \(q\) 剩余类彼此相容，各行满足对应的 (1)，就可先在这个共同静态模上选底点。基本全局坏集给每个原指标行 \(\gg |I_j|/(d_jL^4)\) 个指标。另可在 \(\ell\mid D,\ \ell\nmid d_j\) 上按固定小轮的同样根数条件选指标，再向模 \(D\) 提升。这样每行保留 \(\gg |I_j|/(DL^2)\) 个指标。不同进程可取各自的指标，底点与左端相同。

## 超短有向指标行的真实阻塞

固定 \(d\) 与一条兼容的 \(b\bmod d\)。取一条正向指标行里的 \(H_*\) 个连续指标，公差 \(d\)，起点任意且所有位移在 \(1\) 至 \(K(K+1)\)。如果 \(H_*=o(L\log L)\)，那么每一个原好 \(n\) 都有 \(X^{1-o(1)}\) 个该 \(b\) 行内的真实 \(q,p=n-q\)，让这**整条**短进程上所有 \(q+A_i\) 都失去陈性。每个 \(q+A_i\) 仍可要求落在 \((N,2N]\)。这个结论排除了在如此短的样本上对底点作统一 \(O(X^{1-\delta})\) 例外的版本，仍允许另有很多底点成功。

先设 \(z=H_*^{c_2}\)，\(c_2>0\) 取足够小的固定常数。对每个 \(11\le\ell\le z,\ \ell\nmid d\)，指定 \(q=b_\ell\bmod\ell\)，使 \(1-4b_\ell\) 是非零平方且 \(b_\ell\notin\{0,-2,n,n+2\}\)。前一条件有 \((\ell-1)/2\) 个类，后者只去至多四个，故可逐素选。这样 \(q+A_i\) 在 \(i\) 上恰堵两类，同时 \(q,q+2,p,p+2\) 仍是单位。它被该小素数整除的指标处 \(q+A_i>\ell\)，已强制合数。其余指标的数目由二维上筛给 \(\ll_d H_*/(1+\log H_*)^2\)。具体取固定维数支撑 \(z^C\le H_*^{1/3}\)，每个模的端点根数至多 \(2^{\omega(m)}\)，所以取整项小于主尺度。固定 \(d\) 后由 Mertens 得到 \((1+\log H_*)^{-2}\)。[Rosser–Iwaniec 上筛及基本引理](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/superscars-for-arithmetic-point-scatters-ii/3CCB969E058792C1803466AE0EF29136)

对每个剩余 \(i\)，另取互异的素数 \(r_i\in[L^2,2L^2]\)，避开 \(d A_i(A_i+2)(n+A_i+2)(n+A_i+4)\)，指定 \(q\equiv-A_i-2\bmod r_i^3\)。可选素数远多于已用素数与该非零整数在此段的 \(O(L/\log L)\) 个素因子。这个条件让 \(q+A_i+2\) 含三次幂，同时 \(q,q+2,p,p+2\) 仍为单位。用立方正是为了排除合法的素数平方伴随。[源代码按重数定义陈素数](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L17978)

CRT 的总新增模满足
\[
      \log D_*\ll H_*^{c_2}
              + \frac{H_*\log L}{(1+\log H_*)^2}=o(L).
\]
对 \(H_*\le L^{1/2}\) 可直接用每个指标的立方守卫估计。其上 \(\log H_*\gg\log L\)。将 \(dD_*\) 放回已验证的逐行真陈声明，\(n\) 事先固定且好集对所有模同时成立，所以 \(q,p\) 仍有 \(\gg X/(dD_*L^4)=X^{1-o(1)}\) 个。物理端片按新模逐行删，仍为低阶。若只取任意预选、非连续的正位移，不用第一层上筛，仍有 \(o(L/\log L)\) 个指标的同一结论，适用于 \(d=X^{o(1)}\)。

若把二次形状放开，富行另有直接的极短正向结论。在固定原 \(b\bmod d\) 行按宽 \(C m dL^4\) 分箱，每箱至多 \(m\) 个点没有同箱的 \(m\) 个后继。对任何固定正整数 \(m\)，取 \(C\) 足够大，则 \(\gg X/(dL^4)\) 个起点各有 \(m\) 个正位移 \(h\ll m dL^4\)，且 \(p,q,p-h,q+h\) 全是真陈。这些 \(h\equiv0\bmod d\)，当 \(d\mid6\) 也满足 \(h\equiv6\bmod d\)。一般 \(d\) 下，要用两条富行做 \(h\equiv6\bmod d\) 的极短版本还需同一物理小箱的有向跨行占用，两个全窗行总量允许分处相隔的区域。[已有单后继形式化及其原目标异常集](../Chen39ShortChenShifts.lean#L20)
