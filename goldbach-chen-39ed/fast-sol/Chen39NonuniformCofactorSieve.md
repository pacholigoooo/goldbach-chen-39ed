# 困难目标的非均匀筛

固定 \(0<\eta\le 1/100\)。存在 \(\kappa>0\)，使每个充分大的 \(X\) 和每个原窗口目标 \(n\equiv1,4\pmod5\) 都有 \(\gg_\eta X/(\log X)^6\) 个不同的候选。候选用同一个真素数 \(u\equiv11\pmod{30}\) 生成，满足
\[
u\in J_X=(\lfloor X/6\rfloor,\lfloor 7X/40\rfloor],\qquad
q=5u-8,\qquad p=n-q,\qquad t=q+6=5u-2.
\]
两枚加数都在原物理盒。\(q+8=5u\) 恰有两个素因子，\(t\) 至多有三个素因子且避开所有 \(\ell\le X^{1/4-\eta}\)。\(q,q+2,p,p+2\) 都避开所有 \(\ell\le X^\kappa\)，六式的乘积可以同时要求平方自由。下界是纸面证明，下面注明已在 Lean 核验的部分。[原窗几何和轮模](Chen39CofactorPrimeSieve.lean#L17)

## 两层筛和带权算术级数余项

取五个伴随式
\[
\mathcal F_n(u)=(5u-8)(5u-6)(5u-2)(n+8-5u)(n+10-5u).
\]
在上述两个困难类内，固定的 \(u\equiv11\pmod{30}\) 使五式都是模 \(30\) 的单位。还可将结论同时用于任意固定 \(A>0\) 下的附加同余 \(u\equiv a_0\pmod M\)，其中 \(30\mid M\)、\(M\le(\log X)^A\)、\(a_0\equiv11\pmod{30}\) 且 \(a_0\mathcal F_n(a_0)\) 在模 \(M\) 下可逆。这里在线性整数式上计算 \(\mathcal F_n(a_0)\)。相应计数为 \(\gg_{\eta,A}X/(\varphi(M)(\log X)^6)\)，起始规模统一于 \(n,M,a_0\)。

采用参数
\[
\begin{aligned}
a&=\tfrac14-\eta,& d&=\tfrac12-\tfrac{\eta}{4},
& b&=d-a=\tfrac14+\tfrac{3\eta}{4},\
d_0&=\tfrac{\eta}{16},&
d'&=d+\tfrac{\eta}{64},&
\sigma&=\tfrac12-\tfrac{\eta}{8}.
\end{aligned}
\]
小块在 \(\ell\le X^\kappa\) 上筛全部五式，级别 \(D_0=X^{d_0}\)。线性块在 \(X^\kappa<\ell\le X^a\) 上只筛 \(t\)，下筛级别 \(X^d\)。标记素数 \(r\in(X^a,X^b)\) 的上筛给线性块及该标记合计留出 \(X^{d'}\)。总级别满足 \(d_0+d' =1/2-11\eta/64<\sigma<1/2\)。素数分块互不相交。同一小素数若同时击中两个伴随式，五根并集只将它算一次。

以 \(A(u)=1_{u\in J_X,\ u\equiv a_0\ (M),\ u\ {
m prime}}\log u\) 为实际底权，令 \(H=\#J_X/\varphi(M)\)。对 \(\ell\nmid M\)，小块有 \(\rho_n(\ell)\le5\) 个单位禁根，密度 \(g_0(\ell)=\rho_n(\ell)/(\ell-1)\)。线性块及标记 \(r\) 的唯一根为 \(2\cdot5^{-1}\)，其密度 \(g_1(\ell)=1/(\ell-1)\)。\(g_0,g_1\) 在平方自由模数上乘法延拓。若 \(m=d_A d_L r\)，其中 \(d_A,d_L\) 分别只含小块和线性块的素因子，\(r=1\) 表示无标记，则相关除法条件的真素权主项为
\[
H g_0(d_A)g_1(d_L)g_1(r).
\]
CRT 在模 \(Mm\) 下恰组成 \(\prod_{\ell\mid d_A}\rho_n(\ell)\) 个约化类。所有有权的 \(u\) 都大于 \(Mm\)，所以不出现底素数等于模数素因子的例外。端点取 \(L=\lfloor X/6\rfloor\) 和 \(U=\lfloor7X/40\rfloor\)。真实素权与主项的误差绝对值至多
\[
5^{\omega(d_A)}\left(E_U(Mm)+E_L(Mm)+\psi(U)-\vartheta(U)\right),
\]
其中 \(E_T\) 是取遍约化类的端点误差。模数的分解唯一。标记 \(r\ne1\) 是唯一超过 \(X^a\) 的素因子，其余两块也可从素因子支撑恢复。即使累加全部标记，也只需为每个合成模数支付一次。[真素权端点误差](Chen39CofactorPrimeSieve.lean#L193)

设 \(D_*=X^{d_0+d'}\)。对大 \(X\)，\(MD_*\le\min(L,U)^\sigma\)，即使 \(M\le(\log X)^A\) 也成立。仓内 \(\sigma\) 版 BV 支付 \(\sum_{m\le D_*} E_T(Mm)\)。逐类平凡界给 \(E_T(Mm)\ll X\log X\,2^{\omega(m)}/m\)，用到了 \(2^{\omega(M)}/M\le1\)。Cauchy–Schwarz 将带根数的误差控制为
\[
\sum_{m\le D_*}5^{\omega(m)}E_T(Mm)
\le
\left(\sum_{m\le D_*}E_T(Mm)\right)^{1/2}
\left(\sum_{m\le D_*}25^{\omega(m)}E_T(Mm)\right)^{1/2}.
\]
第二个和在平方自由模数上是 \(O(X(\log X)^{51})\)，因为 \(50^{\omega(m)}=\tau_{50}(m)\)，其倒数加权和至多为 \((1+\log D_*)^{50}\)。将 BV 的对数指数先取得足够大，总和便是任意 \(O_B(X/(\log X)^B)\)。素数幂差额的总成本是 \(O(X^{1/2}D_*(\log X)^6)\)，也可支付任意对数幂。各界对目标和上述同余类统一。[仓内 BV](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Goldbach/RoughFifthMass.lean#L43576) · [Lean 加权 Cauchy 和标记唯一性](Chen39NonuniformCofactor.lean)

## 线性筛和 Richert 正余量

用 \(V_0=\prod_{7\le\ell\le X^\kappa,\ \ell\nmid M}(1-g_0(\ell))\) 和 \(V_1=\prod_{X^\kappa<\ell\le X^a}(1-g_1(\ell))\)。由于 \(g_0(\ell)\le5/(\ell-1)\)，五维 Iwaniec 条件的常数统一于 \(n,M\)。证明可直接比较 \((1-5/(\ell-1))^{-1}\) 与 \((1-1/\ell)^{-5}\)，其比值为 \(1+O(\ell^{-2})\)，再用 Mertens 乘积。于是 \(V_0\gg_\kappa (\log X)^{-5}\)，而 \(V_1\sim\kappa/a\)。在线性块外置零后的 \(g_1\) 也满足统一的维数一条件。

筛基本引理给小块卷积权 \(A^-_0\le I_0\le A^+_0\)，其中 \(I_0\) 是小块通过指示函数。权的模数支撑在 \(D_0\) 内，系数绝对值不超过 \(1\)。写 \(M^\pm_0\) 为代入 \(g_0\) 的两项理想主系数。由独立局部模型和基本引理，
\[
M^+_0\ge V_0\ge M^-_0,qquad
M^+_0\le(1+\epsilon_0)V_0,qquad
M^+_0-M^-_0\le2\epsilon_0 V_0.
\]
其中 \(\epsilon_0=O((d_0/\kappa)^{-d_0/(2\kappa)})\)，常数只依赖统一的维数五条件。选择 \(\kappa\) 足够小，可以让 \(\epsilon_0\) 小于任意预给定的 \(c_\eta\kappa\)。[筛基本引理定理 19.1](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf#page=206)

用非负序列 \(A(u)A^+_0(u)\) 作线性下筛。将它按 \(t\) 的线性块素因子部分归类，外于活跃素数集的平方自由模数使实际和与模型同为零。这样满足线性筛对全部模数的条件。差权 \(A(u)(A^+_0(u)-A^-_0(u))\) 也非负，可以直接用其未筛总量 \(2\epsilon_0 HV_0+O_B(X/(\log X)^B)\) 支付从上方替换 \(I_0\) 的误差。无需对可能很小的差权再假设相对分布。

标记素数 \(r>X^a\) 时，上筛使用非负序列 \(A(u)A^+_0(u)1_{r\mid t}\)，理想大小 \(H M_0^+g_1(r)\)。设该序列在允许级别的余项绝对和为 \(E_r\)。若 \(E_r\) 超过理想大小的 \((\log X)^{-100}\) 倍，直接用 \((1+(\log X)^{100})E_r\) 支付此坏标记的整个贡献。由标记唯一性，\(\sum_r E_r=O_B(X/(\log X)^B)\)。对其他标记，按 \(h=\log r/\log X\) 将 \([a,b]\) 分成宽至多 \(\eta/128\) 的固定有限网格。若一格上端为 \(h_*\)，在线性列上用固定级别 \(X^{d'-h_*}\)。它仍比 \(X^{d-h}\) 大至少 \(X^{\eta/128}\)，并有线性上筛参数统一严格大于 \(1\)。因而可取上界 \(F((d-h)/a)+o(1)\)。这个网格只依赖 \(\eta\)，所以不要求引用的线性筛对移动级别有额外一致性。边界 \(\ell\le X^a\) 可用筛截点 \(\lfloor X^a\rfloor+1\) 精确保留，各参数仅有 \(o(1)\) 的变化。[线性筛引理 2.5](https://arxiv.org/pdf/2405.19063#page=5)

线性下筛的主系数为
\[
f(d/a)=\frac{2e^{\gamma_E}a}{d}\log(b/a)>0.
\]
在此参数范围内 \(2<d/a<4\)，并有 \(1\le(d-h)/a\le b/a<3\) 对所有 \(h\in[a,b]\) 成立。在标记上使用 Richert 权 \((1-h/b)/\lambda\)，其中 \(\lambda=5\eta/(2b)\)。对素数和用 Mertens 公式作部分求和，标记积分为
\[
I=2e^{\gamma_E}a\int_a^b\frac{1-h/b}{h(d-h)}\,dh
=f(d/a)\frac{b-a}{b}.
\]
等式用到 \(d=a+b\)。因此 \(I/(\lambda f(d/a))=7/10\)。扣除标记后留下 \(3f(d/a)/10\) 的主系数。

具体地，在通过两块的同一批 \(u\) 上，令 \(W(t)=1-\lambda^{-1}\sum_{r\mid t,\ X^a<r<X^b}(1-\log r/(b\log X))\)。下筛和标记上筛给
\[
\sum_{u\,\text{通过两块}}A(u)W(t)
\ge H M^+_0 V_1\bigl(3f(d/a)/10-o(1)\bigr)
-2\epsilon_0 H V_0-O_B(X/(\log X)^B).
\]
先选择 \(\kappa\) 使 \(2\epsilon_0\le f(d/a)\kappa/(40a)\)，再令 \(X\) 充分大，右边为 \(\gg_{\eta,A}H V_0V_1\)。这两个小量可分别吸收，因为 \(V_1\sim\kappa/a\) 且 \(H\gg X/(\log X)^A\)。

## 从正权到同一个候选

平方因子与跨形式共有素因子可按原粗糙候选的办法删除。除已经固定在 \(q+8\) 内且不重复的 \(5\) 外，所有素因子都大于 \(X^\kappa\)。任一线性式的平方尾删除 \(O(X^{1-\kappa}+\sqrt X)\) 项。任意两式共有的大素因子必须整除一个非零的移位差或形如 \(n+s\) 的整数。这样的整数只有 \(O_\kappa(1)\) 个超过截断的素因子，每个素因子删去 \(O(X^{1-\kappa}+1)\) 项。若真素数 \(u\) 本身整除任一伴随式，它整除该式的非零常数项，再删至多 \(O(1)\) 个。由于 \(W\le1\)，删除最多损失这些项数乘 \(\log X\)，少于正主项。[原平方尾说明](Chen39CofactorPrimeSieve.md#L42)

对余下平方自由的 \(t\) 有 \(0<t\le X\)。若 \(\Omega(t)\ge4\)，截掉负的逐素因子费用只会增加总扣项，于是
\[
\sum_{r\mid t,\ X^a<r<X^b}\left(1-\frac{\log r}{b\log X}\right)
\ge 4-\frac1b=\frac{3\eta}{b}>\lambda.
\]
所以 \(W(t)>0\) 迫使 \(\Omega(t)\le3\)。每个正权候选最多贡献 \(\log X\)，给出文首的计数。真实 \(u\)、\(q+8=5u\)、\(q+6\) 的因子数和四个粗锚都属于这个同一候选。点态判据、真权向计数的转移、标记带等式和有限误差不等式在 Lean 核验。筛函数主项和对素数的积分渐近沿用上列纸面输入。[Lean 点态证书](Chen39NonuniformCofactor.lean)

## 保留一个真陈左加数

另有一个跨目标的结果。每个充分大的 \(X\) 先在任一困难目标上选取上一结果给出的一个真 \(u_X\)。固定 \(q_X=5u_X-8\)，再让左加数 \(p\) 在 \(N=\lfloor X/2\rfloor\) 的右半盒 \((3N/2,2N]\) 中变化。模 \(30\) 取 \(p\equiv17\) 或 \(29\)，分别得到 \(n\equiv4\) 或 \(16\pmod{30}\)。所有 \(p+q_X\) 都在原窗口。

仓内固定余类的 clean 真陈供给可由如下双计数取得。令两行都取 \(p\equiv a_0\pmod{30}\)，其中 \(a_0=17,29\)，并令目标 \(T\) 扫过 \((3N,7N/2]\) 中的行 \(T\equiv2a_0\pmod{30}\)。除幂次例外外，每个目标有 \(\gg N/(\log N)^4\) 个两端真陈且四式固定幂粗的有序对。\(T>3N\) 保证至少一端在右半盒。全盒的 clean 陈对左端候选数至多 \(O(N/(\log N)^2)\)，由两根上筛给出。不同 \((T,p)\) 给不同有序对，所以右半盒这个固定行有 \(\gg N/(\log N)^2\) 个真陈素数，且 \(p,p+2\) 同时粗至固定幂。把 \(\kappa\) 预先取为该幂次的一半以下，就保留共同的 \(X^\kappa\) 截断。若再要求新六式全积平方自由，去掉 \(p+2\) 为素数平方的 \(O(\sqrt X)\) 项，以及与固定四个右式共大素因子的 \(O_\kappa(X^{1-\kappa})\) 项即可。[固定行真陈计数](../../tools/ChenRoughQuantitativeBox39.lean#L286) · [全盒两根上筛](../../tools/Chen39NextPositiveSieve.lean#L130)

由平移的单射性，每个困难模 \(30\) 类中都得到 \(\gg X/(\log X)^2\) 个不同目标，同时保留真陈 \(p\)、真素余因子 \(u_X\)、\(q_X+6\) 为 \(P_3\) 以及共同粗糙度。这条固定行论证是纸面推导。它只给每行的正数量目标覆盖。逐目标同时保留真陈 \(p\) 仍需对带 \(1_{\mathrm{Chen}(n+8-5u)}\) 的真实素权建立新的分布输入。若要求 \(q\) 也是真陈，同一个 \(u\) 必须先同时满足 \(u\) 和 \(5u-8\) 的素性。
