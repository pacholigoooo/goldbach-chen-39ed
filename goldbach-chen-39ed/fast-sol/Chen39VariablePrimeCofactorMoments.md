# 可变素模上的真余商角色与实际二阶矩

固定 39ed 原中央窗和一条 A 或 B 右轮，写 \(t=q+6,\ p=n-q,\ q=5U+b\)，其中 \(b=-8\) 或 \(-2\)。始终用原实际库 \(F_n(\xi)\)，真陈 \(p\)、真素 \(U\)、真实 \(V\in P_2\) 和指定的 \(5U\) 伴随都在同一点。两中心平方自由且 \(P^-(qt)>X^\xi\)。若一开始容许平方，先去量 \(O(X^{1-\xi}+\sqrt X)\)。记
\[
 R_0=P^+(q),\quad R_6=P^+(t),\quad A_0=q/R_0,\quad A_6=t/R_6 .
\]
\(A_i=1\) 恰表示该中心是真素。每点的 \(U,R_0,R_6\) 是三个不同的真素数，因为 \((q,t)=1\) 以及 \(b,b+6\) 都是非零小常数。\(A_0,A_6\) 的全部素因子与这三枚素也互异。允许使用任意预置的 \(0\le w_n(q)\le1\)，其中可以带原 Frobenian 权。所有目标和所有后述计数都使用同一实际 \(w_n\)。记 \(L=\log X,\ \mathcal Y_n=X\mathcal S_6(n)/L^6\)，原固定轮的因子进常数。[实际真伴随库](../Chen39TrueStockTemperature.md#真库存的相对大小与两轴收费) · [真中心的完全乘性权](../Chen39PeriodicPrimeFactorProbe.md)

## 同一素模、一个全阶特征及它的固定阶投影

预定固定整数 \(h\ge3\)，如 \(h=16\)，令 \(k_h=\mathbb Q(\zeta_h)\)、\(d_h=\varphi(h)\)。取 \(Y=X^\eta\)，其中 \(0<\eta<1/100\) 可先于 \(\xi\) 固定。考虑 \(k_h\) 中范数在 \((Y,2Y]\) 的一次素理想 \(\mathfrak l\)。其下有理素数是 \(\ell\equiv1\bmod h\)，每枚出现 \(d_h\) 次，总量 \(\asymp_h Y/\log Y\)。定义 \(\chi_{\mathfrak l}(v)=(v/\mathfrak l)_h\)。取同一个模 \(\ell\) 的全阶特征 \(\psi\)，满足
\[
                       \psi^{(\ell-1)/h}=\chi_{\mathfrak l}.       \tag{1}
\]
在以下平均中对 \(\mathfrak l\) 均匀，并在其所有全阶提升中均匀取 \(\psi\)。

对每 \(\ell\)，先删 \(\ell\mid qt\) 的点，最多 \(O(X/\ell+1)\)。\(U\asymp X\) 不会等于 \(\ell\)。这点删额对每个目标和全阶测试均一致。在模 \(\ell\) 的循环特征群中，所有满足 (1) 的提升是一个指数类 \(a\bmod h\)，\((a,h)=1\)。其中全阶者的比例恰是 \(\prod_{\pi\mid\ell-1,\ \pi\nmid h}(1-1/\pi)\gg L^{-C}\)。先对全提升类用正交，再限制全阶者，二阶矩只多 \(L^{O(1)}\)。全提升类的正交核支撑在 \(v^h\equiv1\bmod\ell\) 上。

令 \(B=X^u\)，其中 \(u=\min(\xi,\eta)/40\)。对非零整数向量 \(\mathbf j=(j_U,j_0,j_6)\)、\(\|\mathbf j\|_\infty\le B\)，有理数
\[
                       Z(q)=U^{j_U}R_0^{j_0}R_6^{j_6}
\]
在每点都不等于 1。二阶矩展开时，若 \(Z(q_1)=Z(q_2)\) 为有理数等式，固定一枚出现在该有理数中的素因子 \(r>X^\xi\)。则 \(r\mid q_2(q_2+6)U(q_2)\)，最多三条原物理余类，纤维大小 \(O(X^{1-\xi})\)。若 \(Z(q_1)\ne Z(q_2)\)，非零整数
\[
       \operatorname{num}\big(Z(q_1)\big)^h\operatorname{den}\big(Z(q_2)\big)^h
       -\operatorname{num}\big(Z(q_2)\big)^h\operatorname{den}\big(Z(q_1)\big)^h
\]
绝对值 \(\le X^{O_h(B)}\)。它至多被 \(O_h(BL/\log Y)\) 枚测试素数整除。因此，写和只计 \(\ell\)-单位点，有
\[
\mathbb E_{\mathfrak l,\psi}
       \left|\sum_q w_n(q)\,\psi(Z(q))\right|^2
                  \ll_h (X^{2-\xi}+X^2BL/Y)L^{O(1)}.              \tag{2}
\]
这项计算对固定物理目标的真权成立。跨两个右端使用的只是非零整数的素因子容量。

取 \(X^{1-u}\) 为每个 Fourier 系数的绝对截断，合并 \(O(B^3)\) 个频率，再对 \(O(X)\) 个目标平均。可对每个 \(X\) 选**同一** \((\mathfrak l_X,\psi_X)\)，除 \(O(X^{1-\delta})\) 个目标，三轴 \((\psi_X(U),\psi_X(R_0),\psi_X(R_6))\) 的任意圆弧箱计数是其 Haar 体积乘实际母质量，加 \(O(X^{1-\delta})\)，可取 \(\delta=u/2\)。这里用 Erdős–Turán–Koksma，截断项 \(O(X/B)\)，系数误差至多 \(O(X^{1-u}(\log B)^3)\)。加权形式由有理权的重复计数和有限逼近得到。可同时处理有限份预置真实权。[Saito–Yoshida，差异界引理 5.3](https://arxiv.org/pdf/2006.13930#page=26)

**实际正相位的双合库。** 取足够小的固定 \(\xi\)，从已有 \(\gg \xi^{-2}\mathcal Y_n\) 的真实库扣掉至少一枚原中心为素的 \(O(\xi^{-1}\mathcal Y_n)\) 点，剩下同量级的真正双合库。故同一个 \(\psi_X\) 可让 \(U,R_0,R_6\) 三个相位都落入任意预定固定正长窄弧，仍保真陈左端、两个真实伴随及 \(\gg_\xi\mathcal Y_n\) 个同点。取三弧都靠近相位 1，三个实部可同时严格大于 .9，原中心仍都合成。这份选相位同样适用于临界权。定量地，各轴预置两枚 \(2\bmod3\) 的真短标，其余因子都 \(>X^{\xi_*}\)，两轴剩余总秩 \(\le C_*=C(\xi_*)\)。两轴剩余惯性因子各为正奇数，故加权指数 \(K\le C_*\)。真实预标给未加权 \(\gg\mu^4\mathcal Y_n\)，\(\mu=\log(1/\xi)\)。在 \(z=\lambda_0/\mu^2\)、\(0<\lambda_0\le1\) 下，该双合相位库的加权下界为 \(\gg_{\lambda_0,\xi_*}\mu^{4-2C_*}\mathcal Y_n\)，同样只除幂次例外。此处的实际余商允许合成。[双合点和原六根容量](../Chen39TrueStockTemperature.md#真库存的相对大小与两轴收费) · [真实预置两枚短标](../Chen39TrueStockLargeDeviations.md#按原-172-权预置任意固定组真实短因子)

## 临界真素余商格的固定阶二阶矩

此处改用同一实际 \(w_n(q)\) 乘 \(z^K\) 的临界权。原 \(K\) 定义不变。先取
\[
         \kappa=\frac{\eta}{8d_h(h-1)},\qquad
         a_K=\min(\varepsilon_0/2,\kappa/(2K+2)).
\]
\(\varepsilon_0\) 小于外四式的真实粗度。用 \(a_K\) 替代原临界标签截止，先定 \(\eta,h\)，再取足够小的固定 \(\xi\)，最后令 \(X\) 大。标签乘积至多 \(X^\kappa\)，原逐标签六根整数上价仍为 \(O_{h,\eta}((1+K)^2)\mathcal Y_n\) 除以标签积。因为 \(a_K\gg_{h,\eta,\varepsilon_0}(1+K)^{-1}\)，原阶乘尾证明只改固定常数。含任一 \(1\bmod3\) 因子或标后余商合成的权仍 \(\ll_{h,\eta,\lambda_0}\mathcal Y_n/\mu\)。余下是真素余商格 \(G_n\)，恰有 \(A_0A_6\le X^\kappa\)，且所有小标签都属于 \(2\bmod3\)。两个 \(R_i\gg X^{1-\kappa}\)。真实双素完全在 \(G_n\) 内。[原临界六根算术及非主格](../Chen39FrobenianCriticalAudit.md#真实同权的临界上界与主格)

在 \(G_n\) 中，可对每个实际真假格 \(\epsilon_i\in\{\mathrm P,\mathrm C\}\) 分别收账。取指数 \(0\le b_0,b_6<h\)，令 \(D=A_0^{b_0}A_6^{b_6}\)。若至少一条合轴的指数非零，每个点有 \(D>1\)。其素因子大于 \(X^\xi\)，且 \((D)\) 是 \(h\) 次幂自由理想。这里用到 \(A_0,A_6\) 平方自由且互素，所有相关素数都不在数域有限分歧集。理想范数
\[
                       \operatorname{N}((D))=D^{d_h}\le Y^{1/8}.
\]
将实际词权合并为每个 \(D\) 的系数 \(a_D\)。由与 (2) 相同的真实纤维界，\(\sum_D|a_D|^2\ll X^{2-\xi}\)。

设 \(\mathfrak c\) 是固定的 Hecke 族模数，记该理想特征族为 \(\Psi_{\mathfrak b}\)。把 \(D\) 分到固定有理模 \(C\) 的单位类，取 \(C\mathcal O_{k_h}\subseteq\mathfrak c\)，并含 \(S\) 下的素数。给定一类的代表 \(D_*\)，\(D/D_*\equiv1\bmod\mathfrak c\)。由该族定义及其分子乘性，\((D/\mathfrak l)_h\) 与 \(\Psi_{(D)}(\mathfrak l)\) 只差一个依赖 \(\mathfrak l,D_*\) 的单位因子。再用其互反式换为 \(\Psi_{\mathfrak l}((D))\)，只添同一固定类的单位因子。两因子在对 \(D\) 求和之后取绝对值时一起消失。测试素理想比全部标签素因子大，互素条件成立。现在可用 de Faveri 的 \(h\) 次幂自由理想大筛，外长 \(2Y\)、内长 \(Y^{1/8}\)，其四项为 \(O_h(Y)\)。规范化后
\[
 \mathbb E_{\mathfrak l}\left|\sum_{q\in G_n} w_n(q)z^{K(q)}
                \chi_{\mathfrak l}(A_0^{b_0}A_6^{b_6})\right|^2
                 \ll X^{2-\xi/2}                                \tag{3}
\]
对上述任一真假格成立，常数允许依 \(\xi\)。若指数只落在真素轴，核恒等于 1，保留该格原始质量。用到的是公开预印本的无条件大筛陈述及其互反式。这一步无需假设 Dirichlet 或 Hecke GRH。[de Faveri 定理 1.1、定义 2.3.4 及互反式 (2.5)](https://arxiv.org/html/2610.04045v1)

再带真 \(U\) 和两枚最大真素的全阶相位。加入任一非零的 \(\psi(Z(q))\) 且 \(\|\mathbf j\|_\infty\le B\) 时，先固定 \(\mathfrak l\)，\(\chi_{\mathfrak l}(D)\) 只改变系数的单位相位。对 \(\psi\) 提升类用正交后，绝对上盖仍由真实的有理纤维和非零差整除计数给出 (2)。只带 \(U\) 时 \(U\) 在轮内单射，第一项可把 \(X^{2-\xi}\) 收紧为 \(X\)。取相同的 \(X^{1-u}\) 阈值，合并固定 \(h^2\) 份离散频率和 \(O(B^3)\) 个实相位频率，(2)、(3) 共用上节的同一 \((\mathfrak l_X,\psi_X)\) 和幂次目标例外。

## 真素原子、正量与剩余输入

记 \(N_{\epsilon_0,\epsilon_6}\) 为 \(G_n\) 每个真假格的原临界真权，\(\boldsymbol\theta_X(q)\) 为 \(U,R_0,R_6\) 三个全阶相位的圆周坐标。对任意圆弧箱 \(J\) 及 \(c_i\in\mu_h\)，同一模上
\[
\begin{split}
 &\sum_{q\in G_n}w_n(q)z^K
    \mathbf1_{\boldsymbol\theta_X(q)\in J}
    \mathbf1_{\chi_{\mathfrak l_X}(A_0)=c_0}
    \mathbf1_{\chi_{\mathfrak l_X}(A_6)=c_6}\\
 &= |J|\sum_{\epsilon_0,\epsilon_6}N_{\epsilon_0,\epsilon_6}
                 b_{\epsilon_0}(c_0)b_{\epsilon_6}(c_6)
                     +O(X^{1-\delta}),\\
 &\hspace{18mm}b_{\rm P}(c)=\mathbf1_{c=1},\qquad b_{\rm C}(c)=1/h .
\end{split}
                                                                    \tag{4}
\]
先展开离散角色指示得到各组全阶 Fourier 系数，再在非负的每组权上用差异界。若补回整个实际临界库，误差再付 \(O_{h,\eta,\lambda_0}(\mathcal Y_n/\mu)\)。这项联合公式在真素余商格给实际的独立角色筛价。通过全部角色 \(1\) 的对角含一个未知 \(N_{\mathrm P,\mathrm P}\)，双合真余商格也会贡献 \(N_{\mathrm C,\mathrm C}/h^2\)。

置 \(J_h(c)=(h\mathbf1_{c=1}-1)/(h-1)\)。它绝对值不超过 1，对离散均匀类的平均为 0。于是从 (4) 得可直接计价的实际一侧签名
\[
\begin{split}
 \sum_q w_n(q)z^K\mathbf1_{\boldsymbol\theta_X(q)\in J}
   J_h(\chi_{\mathfrak l_X}(A_0))J_h(\chi_{\mathfrak l_X}(A_6))
 &= |J|R_n \\
 &\quad+O_{h,\eta,\lambda_0}\bigl(X^{1-\delta}+\mathcal Y_n/\mu\bigr).
\end{split}                                                        \tag{5}
\]
其中 \(R_n\) 是原轮中同一权的真双素数。已在短余商格上同时付了两个合轴的实权。要推出 \(R_n>0\)，尚需对式 (5) 左边给超过其误差的原真权正下界。母列上的真 \(U\) 或固定短标签下界并不给这份签名的正量。若要求真 \(U\) 也用固定阶 \(\chi_{\mathfrak l_X}\)，对应 \(\psi\) 的频率 \((\ell-1)/h\) 超过 (2) 的低频范围。直接把 \(U\) 乘入 (3) 会使内长由 \(Y^{1/8}\) 增至 \(X^{d_h}\) 以上。

在短标签格 \(A_i<X^\kappa<\ell\)，精确要求全阶特征 \(\psi_X(A_i)=1\) 等价于 \(A_i=1\)。把相位窗缩至单个字符值所需的频率在 \(\ell\) 量级，现有圆弧差异界尚不足。双合相位库的 \(\mu^{4-2C_*}\) 下界来自实际预标，其强度不足以越过临界非主格的 \(1/\mu\) 上价。

## 有限复核

用整数穷举了 130 份全阶提升表、18,784 个字符正交支撑、24 个签名混合格。另用精确有理数核过六个阶数的 Hecke 范数预算和幂次异常余量，以及之前的两份同窗真伴随实例的 \(U,A_0,A_6,R_0,R_6\) 因子关系。本轮为纸面推导及有限核对。
