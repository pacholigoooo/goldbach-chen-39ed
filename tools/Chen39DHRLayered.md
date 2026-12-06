# 原窗同点的三个与六个素因子

## 计数与量词

令 \(u\in(\lfloor X/6\rfloor,\lfloor7X/40\rfloor]\)，\(q=5u-8\)，\(t=q+6\)，\(v=q+2\)，\(p=T-q\)。对每个充分小的固定 \(\kappa>0\)，记 \(y=\lfloor X^\kappa\rfloor\)。对所有充分大的整数 \(X\) 及每个 `hardTargets X` 中的 \(T\)，原右半窗有 \(\gg_\kappa X V_6(T,y)\) 个同一右端 \(q\)，使

- \(u\equiv11\bmod30\) 为真素数，\(q+8=5u\)，且 \(p,q\in(\lfloor3X/5\rfloor,2\lfloor3X/5\rfloor]\)。
- \(q,p,p+2\) 无 \(\le y\) 的素因子，\(v\) 无 \(\le X^{.040}\) 的素因子，\(t\) 无 \(\le X^{.070}\) 的素因子。
- 右四式的乘积平方自由，且 \(\Omega(t)\le3\)、\(\Omega(v)\le6\)，两项都在这一个 \(q\) 上。

`hardTargets X` 指原右半窗中 \(T\equiv4\bmod6\)、\(T\bmod5\in\{1,4\}\) 的分支。将上述相对供给交给左陈转移后，至多 \(X^{1-\rho}\) 个例外以外，每个目标有 \(\gg X/\log^6 X\) 个同一右端满足原有全部右条件、左端为真陈素数及六式全积平方自由。解析端的 `LayeredSupply κ` 按下文在纸面证明，数值用向外有理区间核验。左端、全积和整数见证已通过 Lean 4.36 严格编译，公理审计只有三项标准公理。原题仍需同一 \(q\) 上的 \(q,q+6\) 真素性及 \(v\in P_2\)。 [本次 Lean 转移](Chen39DHRLayered.lean#L31) · [本次有理区间证书](Chen39DHRLayeredCertificate.py)

## 对两套一维筛的独立核对

在各自独立坏根模型下记 \(\mathcal U_i\) 和 \(\mathcal L_i\) 为除以各色 Euler 密度及 \(2e^\gamma\) 后的主项。先用点态上、下权夹逼取期望，得 \(\mathcal U_i\ge\mathcal L_i\)，再由一维深度 4 取 \(\mathcal L_i\ge1098/4000\)、\(\mathcal U_i\le359/1250\)（都有严格解析余量）。于是 \(f(\mathcal U_t+\mathcal U_v)-\mathcal U_t\mathcal U_v\) 在 \(\mathcal U_t,\mathcal U_v\ge f=1098/4000\) 时分坐标递减。把两个上权换到上端点给下界。低层记 \(A^\pm\)，两色高权记 \(U_t,U_v,L_t,L_v\)，可明确用点态下权
\[
 A^+(L_tU_v+U_tL_v-U_tU_v) -(A^+-A^-)U_tU_v.
\]
其下界方向用到 \(A^+\ge0\)、\(A^+-A^-\ge0\) 和 \(U_tU_v\) 是高筛的非负上权。低秩误差以指数衰减而正密度只损失两个固定幂截止之积，择秩顺序成立。

两色共用素数时，实际 CRT 两根互斥，只有虚拟乘积多出错项。绝对权乘积由 \(\prod_{y<\ell\le X^C}(1+1/(\ell-1))^2=O_\kappa(1)\) 支付，逐素数的重叠为 \(O((\ell-1)^{-2})\)。固定 \(r\mid v\) 若落在 \(t\) 的高带，先从 \(t\) 的筛支撑删去它，因 \(t-v=4\) 原来已自动通过；相反方向同理。模型去一素数之差是 \(O(1/r)\)，乘标记密度求和得到 \(O_\kappa(1/y)\)。深度小于 2 的上筛以更短截止邻接深度 2，Euler 乘积比补偿到 \(1/s\)，各个所用的截点指数仍严格大于已择的 \(\kappa\)。分箱在右端点先扣标记指数，再配余级。两端点固定在 \(X/6,7X/40\) 附近，和轮模一起也小于半次分布级。右支持在左陈转移之前需先删 \(q,v,t\) 的大平方；\(5u\) 及右式之间的互素性已由轮处理。

原脚本独立重跑得 \(I_t\le8960741/125000000\)、\(I_v\le16611193/100000000\)，净余量证书为 \(16503133/47250000000\)。上述审查验证原稿的 \((P_3,P_{10})\) 纸面估计。 [原研究稿](../goldbach-chen-39ed/两个一维筛的三因子与十因子估计.md) · [独立复跑的原脚本](../goldbach-chen-39ed/check_two_linear_sieves.py)

## 共同二维筛、单色延伸、同一点权重

固定指数
\[
 D=.499,\qquad a=.040,\qquad c=.070,\qquad b_t=.408,\qquad b_v=.247.
\]
轮模 \(W=210\) 选一条实际合规约化类。逐 \(T\) 变轮类，右支持的定义却独立于 \(T\)。小根 \(7<\ell\le y\) 同时作用于 \(q,v,t,p,p+2\)。在 \(5u\bmod\ell\) 中，它们的坏根为 \(8,6,2,T+8,T+10\)，在约化类中按并集计数。原六根密度再加了 \(u=0\) 的根，故低层的准确密度和区间主因子为
\[
 V_0(T,y)=V_6(T,y)\prod_{7<\ell\le y}(1-1/\ell)^{-1},\qquad
 H=\frac{\lfloor7X/40\rfloor-\lfloor X/6\rfloor}{\phi(210)}.
\]
在 \(y<\ell\le X^a\) 筛掉 \(v,t\) 两根。在 \(X^a<\ell\le X^c\) 只筛掉 \(t\) 的根。令 \(V(a,c)\) 为这两个高带的准确 Euler 乘积，定义 \(V(a,x)\) 同理。固定 \(\kappa<a\) 时，\(V(a,x)\sim\kappa^2/(ax)\)。后面所有高筛计数以 \(HV_0(T,y)V(a,c)\) 为单位。两根分别是 \(5u\equiv6,2\)，对所有高素数在约化类中不同。

在已经过低、双根高带和单根高带的收集上，令 \(L=\log X\)，并定义
\[
 J_t=\sum_{\substack{X^c<r<X^{b_t}\\r\mid t}}\left(1-\frac{\log r}{b_tL}\right),\qquad
 E_v=\sum_{\substack{X^a<r<s<X^{b_v}\\rs\mid v}}\left(1-\frac{\log r}{b_vL}\right)\left(1-\frac{\log s}{b_vL}\right).
\]
这里 \(r,s\) 取不同素数。对平方自由的 \(t<X\)，\(\Omega(t)\ge4\) 给 \(J_t\ge T_t=4-1/b_t>0\)，因为计入所有因子的总量至少为 \(4-\log t/(b_tL)\)，丢掉非正项只增大和。

对平方自由的 \(v<X\)，\(\Omega(v)\ge7\) 则第一标记权的总和至少为 \(S=7-1/b_v\)。每一分量至多 \(M=1-a/b_v\)。可以削减若干分量使总和恰为 \(S\)，这只减小 \(E_v\)。固定总和时，\(2E_v=S^2-\sum w_r^2\)。将质量从一个未满的分量移到另一个较大的未满分量直至一满或一空，只会增大平方和。因此最小的二阶和出现在 \(k=\lfloor S/M\rfloor=3\) 个满分量和至多一个剩量，给出
\[
 E_v\ge T_v=\binom{3}{2}M^2+3M(S-3M)>3.
\]
权 \(1-J_t/T_t-E_v/T_v\) 正时，两个指定移位便同时满足所需因子数。这个点态判断不使用素因子分布模型。

较短的估计 \(\sum w_r^2\le M\sum w_r\) 也给 \(E_v\ge S(S-M)/2=190269/61009\)。Lean 核验了这个不等式及有序异素对除以 2 的计数；有理证书代入较弱阈值后仍给净余量 \(>.00487\)。 [Lean 二阶扣费](Chen39DHRLayered.lean#L73)

## 混合 Selberg 上界的精确归一

对高密度 \(g(\ell)=2/(\ell-1)\) 或 \(1/(\ell-1)\)，令 \(h=g/(1-g)\) 在平方自由数上乘法延拓。在模数级别 \(X^d\) 下，取 Selberg 半径 \(R=X^{d/2}\)，\(G(R)=\sum_{e\le R}h(e)\)，求和限于高带平方自由除数。最优平方权满足主项 \(1/G(R)\) 和 \(|\lambda_e|\le1\)。具体地，将 \(g([d,e])\) 拆成 \(g(d)g(e)\sum_{j\mid(d,e)}1/h(j)\)，以 \(z_j=\sum_{j\mid d}\lambda_d g(d)\) 对角化。\(\sum_j\mu(j)z_j=1\) 时取 \(z_j=\mu(j)h(j)/G(R)\)，反演给
\[
 \lambda_d=\mu(d)\prod_{\ell\mid d}(1-g(\ell))^{-1}
   \frac{G_d(R/d)}{G(R)},\qquad
 G_d(B)=\sum_{\substack{e\le B\\(d,e)=1}}h(e).
\]
分子计入 \(\sum_{f\mid d}h(f)G_d(R/d)\le G(R)\)，所以系数绝对值至多 1。合并 \([d,e]=m\) 时最多 \(3^{\omega(m)}\) 种分配，无论单色带宽度如何。 [Selberg 平方权，Green–Tao 引理 7.7–7.8](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.538.pdf#page=30)

精确恒等式 \(V(a,x)G(R)=\Pr(\sum_\ell B_\ell\log \ell/L\le d/2)\) 中，\(B_\ell\) 独立且概率为 \(g(\ell)\)。对每个固定 \(\kappa\) 和有限个分箱端点，展开 Laplace 乘积的对数，二次误差 \(O(\sum_{\ell>y}\ell^{-2})\) 趋于零。Mertens 定理在固定指数区间内给极限强度 \((1_{(\kappa,a]}+1_{(\kappa,x]})\,ds/s\)。加入 \((0,\kappa]\) 的独立非负跳跃只会增大随机和；此后是 \(aD_1+xD_2\)，其中 \(D_i\) 为独立 Dickman 变量，密度 \(e^{-\gamma}\rho\)。有限截断极限在正半径处连续，因为其非零部分由连续跳跃卷积组成。因而归一化的筛上界可用
\[
 U(a,x,d)=\Pr(aD_1+xD_2\le d/2)^{-1}
\]
加 \(o(1)\) 控制。这个函数随 \(x\) 不减，随 \(d\) 不增。此步骤计算 Selberg 权的模型主项，素数 \(u\) 的实测质量由 CRT 及 BV 余项控制。 [Dickman 与尺度不变 Poisson 过程](https://www.columbia.edu/cu/simontavare/STpapers-pdf/ABT99a.pdf#page=2)

## Buchstab 基线和两个扣费

先以二维 DHR 下筛得到共同带 \(V(a,a)f_2(D/a)\) 的基线。再用 Buchstab 按 \(t\) 的第一个坏高素数 \(r\in(X^a,X^c]\) 扣掉额外坏点。指数 \(x=\log r/L\) 的条件是 \(r\mid t\)，在此之前 \(t\) 与 \(v\) 服从 \((a,x)\) 混合带，模型标记密度为 \(1/(r-1)\)。若 \(x\) 落在固定格 \([l,h]\)，保持 \(t\) 至 \(X^l\)，把 Selberg 级别取 \(X^{D-h}\)，从高筛删除标记素数本身。于是主项下界为
\[
 B=\frac c a f_2(D/a)-c\int_a^c U(a,x,D-x)\frac{dx}{x^2},
\]
实际证书直接在每格使用右端的 \(U(a,h,D-h)\) 和左端的 \(1/l^2\)，故对固定分箱亦安全。扣费的高带 Euler 比为 \(V(a,l)/V(a,c)\to c/l\)。 [DHR 函数和余项形式](https://arxiv.org/pdf/1812.11280#page=5)

单标记扣费在同一个混合高带下用 \(U(a,c,D-x)\)，二标记扣费用 \(U(a,c,D-x-x')\)。标记若在另一式的高带，删去那素数的筛支撑即可，因为 \(t-v=4\) 且标记素数 \(>y>7\)。两个标记都在 \(v\) 上，固定不同 \(r,s\) 由 CRT 给密度 \(1/((r-1)(s-1))\)。删至多两素数产生 \(O(1/r+1/s)\) 的绝对 Euler 及分布误差，一致趋零，两标的倒数和有界。扣费上界为
\[
 I_t=\frac1{T_t}\int_c^{b_t}\frac{1-x/b_t}{x}\,U(a,c,D-x)\,dx,\qquad
 I_v=\frac1{2T_v}\int_a^{b_v}\int_a^{b_v}\frac{(1-x/b_v)(1-x'/b_v)}{xx'}\,U(a,c,D-x-x')\,dx\,dx'.
\]
非对角格对对应不同标记顺序，故有整体 \(1/2\)。相同格对直接以有序标记总和的平方除以 2 控制，重复素数的虚拟对只增加上界。每个格内使用高带右端余级和标记函数左端上界。统一用 \(\sum_{X^l<r\le X^h}(r-1)^{-1}=\log(h/l)+o(1)\le(h-l)/l+o(1)\)。

证书以精确有理数得到 \(B_{\rm lo}>.98413\)、\(I_{t,{\rm hi}}<.77198\)、\(I_{v,{\rm hi}}<.20163\)，净余量 \(>.01053\)。Dickman 密度的上下网格由 \(\rho'(s)=-\rho(s-1)/s\) 的单调端点积分得到；以完全落在 \(a u+xv\le d/2\) 的矩形取 CDF 下界，从而对 \(U\) 向上舍入。若 \(d/2\le a\)，整个三角未超出两条密度的常值段，直接用 \(e^{-2\gamma}d^2/(8ax)\)。DHR 常数输入为 \(\alpha_2\in[5.357,5.358]\)、\(\beta_2\in[4.266,4.267]\)。 [有理证书](Chen39DHRLayeredCertificate.py) · [DHR 区间常数](https://arxiv.org/src/1511.00601v2/anc/dhr.html)

## 真实列、级别和平方尾

对每个分箱设标记右上沿指数之和为 \(h_*\)。Selberg 半径为 \(X^{(D-h_*)/2}\)，从而 \([d,e]\prod r\le X^D\)。最大二标积指数为 \(2b_v=.494\)，最差尚留 \(.005\) 给 Selberg 高模，平方权半径指数是 \(.0025\)。低层基本引理取模数 \(d_0\le X^{1/4000}\)，故加固定轮和取整后所有模数在 \(X^{.4995}\) 内。普通 BV 在区间两个端点分别取误差，适用其固定亚半次模数级。 [低筛基本引理，第 19.1 定理](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf#page=206)

具体地，在每个高模和标记元组的实际约化类上，用低筛上下权夹逼绝对计数。低根最多五个约化坏根，低层模型相对误差为 \(O(s_0^{-s_0/2})\)，\(s_0=(1/4000)/\kappa\)。低根模型的维数条件一致于目标。高式涉及的总绝对主项至多 \(HV_0(T,y)\prod_{y<\ell\le X^D}(1+C_0/(\ell-1))=HV_0(T,y)O(\kappa^{-C_0})\)，其中 \(C_0\) 是固定常数，包含高筛权、最多两个标记和根计数。因此可先择 \(\kappa\) 足够小，使带符号计算中总低模型误差小于净余量的一固定部分；高密度只损失 \(\asymp\kappa^2\)。

把低、高模及标签并入同一个平方自由数 \(d=m/W\)，至多 \(C_1^{\omega(d)}\) 种分配，每种 CRT 根数至多 \(5^{\omega(d)}\)。两端点真素权余项由已编译的 `Chen39MixedBV.weighted_class_error` 支付。取 \(\theta=.4995\)、\(z=X\)、\(W=210\) 和一个覆盖 \(5C_1\) 的固定整数权底。所有参与的筛模 \(d\) 均在 `bvModuli z ⌊X^θ⌋ W` 内。定理已把两端点余项与素数幂误差统一放进 `classError`，给任意对数次节省。由 \(V_6(T,y)\gg_\kappa(\log X)^{-6}\)，余项是主项的 \(o(1)\)，一致于目标。每个分析分箱固定后才令 \(X\) 增大。 [已验两端点加权 BV](../goldbach-chen-39ed/Chen39MixedBV.lean#L180)

最后去掉 \(q,v,t\) 的大平方，损失至多 \(O((X/y+\sqrt X)\log X)\) 的正权。每式在 \(u\) 上单射，且无 \(\le y\) 的素因子。\(5u\) 自身平方自由，四个右式两两差的所有素因子在 \(\{2,3\}\)，它们都已由轮避开。余下的正权点每项权至多 \(\log X\)，对应的实际 \(q\) 互异。因为 \(u>X/6\) 且 \(\kappa<1\)，充分大时还满足右支持要求的 \(u>y\)。又 \(HV_0V(a,c)\gg_\kappa X V_6(T,y)\log X\)，所以得到第一节的相对供给。全积平方自由删除和真陈左端随后施于此固定右支持，保留相同的 \(q,t,v,u\)。 [物理窗及轮选择](../goldbach-chen-39ed/fast-sol/Chen39CofactorPrimeSieve.lean#L15)
