# 共用的两条真素式与平方根除数带

令 \(L=\log X\)，固定 \(a_0\bmod210\)，取同一个右窗
\[
 I_X=\{u\equiv a_0\pmod{210}:\ A<5u-8,\ 5u+4\le B\},
 \qquad A=\lfloor5X/6\rfloor,\quad B=\lfloor7X/8\rfloor .
\]
这样两个支路的 \(q_i,q_i+6\) 都在 \((A,B]\)。相对于分别使用自己的右窗，每支至多删常数个端点。这里用 \(v=5u-2\) 表示两支共用的数。

| 支路 | \(q_i\) | \(q_i+6\) | 两个右伴随 | 左端及其伴随 |
| --- | --- | --- | --- | --- |
| A | \(v-6\) | \(v\) | \(v-4,\ 5u\) | \(n+6-v,\ n+8-v\) |
| B | \(v\) | \(v+6\) | \(5u,\ v+8\) | \(n-v,\ n+2-v\) |

原 \(n\equiv16\bmod30\) 上，B 左伴随固定含 5。当用 B 的真左谓词时，保留 \(p_B,(p_B+2)/5\) 同为素数。本文上界也适用于 B 的真实右权和左小素数掩码。A 有已得到的 \(p_A\) 真陈、\(u\) 真素、\(v-4\in P_2\) 的右库及左转移。在 A 的真表示里还要 \(v-6\) 为素，在 B 还要 \(v+6\) 为素。这两条都可直接放进下文权，仍需各自的供给。[真三伴随库存和 B 的范围](../astra-central/right-core-1203/TrueCofactorRightSupply.md) · [真左转移时的固定幂粗糙度](../Chen39LogSparseTrueLeft.md)

## 同一个整数上的二阶 von Mangoldt 权

对互素的 \(a,b>1\)，有精确恒等式
\[
  (\mu*\log^2)(ab)=2\Lambda(a)\Lambda(b).                         \tag{1}
\]
将除数分成 \(d=d_1d_2\)、\(d_1\mid a,d_2\mid b\)。展开 \(\log^2(a/d_1)+2\log(a/d_1)\log(b/d_2)+\log^2(b/d_2)\)。首项乘 \(\sum_{d_2\mid b}\mu(d_2)=0\)，末项乘 \(\sum_{d_1\mid a}\mu(d_1)=0\)，中项给 (1)。奇数 \(u\) 满足 \((u,5u-2)=1\)。若 \(u(5u-2)\) 平方自由，则 (1) 等于 \(2\log u\log v\) 乘两者皆素的指示。去掉平方自由条件后，比例窗内至多有 \(O(\sqrt X)\) 个 \(u\) 会因某个真素数幂误计，二阶权费用至多 \(O(\sqrt X L^2)\)。这里的素数幂指指数至少 2。

取 \(N>10X\) 和 \(\widehat f(h)=N^{-1}\sum_{x\bmod N}f(x)e(-hx/N)\)。则
\[
 \frac1N\sum_{u\bmod N}W(u)f(u)g(5u-2)
  =\sum_{h,k\bmod N}\widehat W(h)\widehat f(-h-5k)\widehat g(k)e(-2k/N).
\]
因此共享核心的加法零频仍含两列的非零频相关。外层 \(n=p+q_i\) 的卷积使用的是已经在同一个 \(u\) 上相乘的右权。此前的一列进程公式估计 \(\sum_{w\equiv b\bmod m}\mu(w)\Lambda_2(w)\)。若改用 \(w=v\)，乘上 \(1_{(w+2)/5\text{ 真素}}\) 和三个伴随的实际权，就得到新的进程和。[此前一列公式的范围](../Chen39QuadraticMobius.md#不带右库的进程主项以及替代筛的零频)

有一条能直接用于二次式裸母列的结论。在任一固定奇数进程及原比例窗上，
\[
       \sum_{u\equiv a\bmod M}\mu(u(5u-2))=o(X),
\]
其中求和只遍历窗内的 \(u\)，固定 \(2\mid M\) 且 \(a\) 为奇数。先写 \(\mu(u(5u-2))=\lambda(u)\lambda(5u-2)\mu^2(u)\mu^2(5u-2)\)。给定固定 \(Y\)，用避开所有 \(\ell\le Y\) 的 \(\ell^2\) 的指示代替两个平方自由指示。遗漏的 \(u\) 为 \(O(X/Y+\sqrt X)\)，因为对奇素 \(\ell>Y\)，\(\ell^2\mid u\) 和 \(\ell^2\mid 5u-2\) 各至多一个余类，\(\ell=5\) 的后者为空。固定 \(Y\) 后对整轮的有限个类用普通双点 Liouville 定理。若某类写为 \(u=a'+M'j\)，两式的行列式为 \(-2M'\ne0\)，原物理端点用两个前缀相减。先取 \(X\to\infty\)，再取 \(Y\to\infty\)，得到上式。这个输入控制的是裸母列的 \(X\) 尺度，实际右权和真左权分别需要 \(X/L^4\) 和 \(X/L^6\) 单位的有号估计。[普通双点 Liouville 的正式声明](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/TwoPointCorrelations/FinalMain.lean#L10)

## 在实际权上缩到平方根以下

令 \(W_i=W_{i,X,n}\) 取值于 \([0,1]\)，支持在 \(I_X\) 内实际的真 \(u\) 上。\(v\) 平方自由，最小素因子 \(>X^\beta\)，且 \(\Omega(v)\le K\)，其中 \(\beta>0\)、\(K\) 固定。A 的 \(v-6,v-4\) 都通过固定幂粗筛，B 对应 \(v+6,v+8\)。已得到的两支右库可取 \(K=12\)，任取充分小的 \(\beta<.0045\)。\(W_i\) 可以再保留现有的全部真伴随、真左端或者另一右式真素条件。只含右条件时记 \(B_i(n)=X/L^4\)。以下两种额外左筛也有自己的尺度。

* 若要求左两式避开 \(7<\ell\le T\) 的素数，其中 \(T=L^{B_0}\) 且 \(B_0>0\) 固定，取 \(B_i(n)=XD_{i,n}(T)/L^4\)。\(D_{i,n}(T)\) 是低部两条左根相对于四条右根的生存积，见下节。
* 若左两式也通过固定幂粗筛，取 \(B_i(n)=\mathfrak S_i(n)X/L^6\)。B 的左伴随在模 5 剥一次后使用这一条件。

任取 \(0\le\epsilon\le1/8\)，可随 \(X,n\) 变化，置 \(D=X^{1/2-\epsilon}/2\)，所以 \(D^2<v\)。对每个 \(u\) 定义
\[
 K_D(v)=\sum_{\substack{d\mid v\\d\le D}}\mu(d)
                       \left(1-\frac{2\log d}{\log v}\right).
\]
在原来的每一支及每一个目标上，有无条件公式
\[
 \sum_u W_i(u)\,1_{v\ {\rm prime}}
 =\frac12\!\sum_u W_i(u)K_D(v)
  -\frac12\!\sum_u W_i(u)\mu(v)K_D(v)
  +O\!\left((\epsilon+L^{-1})^2 B_i(n)+X^{1-\beta/2}\right).
                                                               \tag{2}
\]
隐常数与 \(\epsilon,n\) 无关。将 \(W_i\) 换成 \(W_i\log u\log v/L^2\)，乘 \(2L^2\)，同样得到原二阶对数权的式子。

确实，\(\mu(v/d)=\mu(v)\mu(d)\)。因 \(v\) 平方自由且 \(v>1\)，补除数配对无对角。当 \(\mu(v)=-1\)，对 \(d<\sqrt v\)，两项 \(\mu(d)\log(v/d)+\mu(v/d)\log d\) 等于 \(\mu(d)\log(v/d^2)\)。当 \(\mu(v)=1\)，\(v\) 为合数且 \(\Lambda(v)=0\)。故真素指示恰为
\[
 \frac{1-\mu(v)}2\left[
   K_D(v)+\!
   \sum_{\substack{d\mid v\\ D<d<\sqrt v}}\mu(d)\frac{\log(v/d^2)}{\log v}
 \right].                                                      \tag{3}
\]
中间带中的比值为 \(O(\epsilon+L^{-1})\)，且只有 \(\mu(v)=-1\) 的行留下。下一节对其真实点数再省一阶同样的带宽。

### 平方根带计数

设 \(D<d<\sqrt v\)、\(d\mid v\)。从 \(v/d\) 选最大真素 \(s\)，写 \(v=d e s\)。所以 \(d,e\) 全部素因子 \(>X^\beta\)，各至多 \(K\) 枚，\(s>X^\beta\)，并有 \(de\ll X^{1-\beta}\)。冻结 \(d,e\)，令 \(m=de\)。有 \(ms\equiv 5a_0-2\bmod1050\)。在可行行内 \((m,1050)=1\)，所以 \(s\) 在唯一的模 \(1050\) 进程内，物理长度为 \(O(X/m+1)\)。真实分解中 \(s\) 唯一。上筛时可放宽其最大因子条件。

取 \(z=\lfloor X^{\eta}\rfloor\)，其中 \(\eta>0\) 固定、小于所有适用的粗筛指数，并满足 \(4128\eta<\beta/2\)。每个 \(7<\ell\le z\) 都与 \(5\cdot1050m\) 互素。在物理坐标 \(x=ms\) 上筛 \(s,(ms+2)/5\) 和两条剩余右式，A 的四根为 \(\{0,-2,6,4\}\)，B 为 \(\{0,-2,-6,-8\}\)。这四个根对所有 \(\ell>7\) 互异。若左筛适用，A 再添 \(n+6,n+8\)，B 再添 \(n,n+2\)，合计根数记为 \(\nu_{i,n}(\ell)\)。把 \(s\) 参数化为进程后根数完全保留，除以固定因子 5 的式子在这些素模上同理。

逐行用六根 Brun 上筛，小素 \(2,3,5,7\) 在该上筛中置空。局部根质量至多 \(6/11<4/5\)，故行上界是
\[
 O\!\left((X/m+1)V_i(n,z)+z^{4128}\right),\qquad
 V_i(n,z)=\prod_{7<\ell\le z}\left(1-\frac{\nu_{i,n}(\ell)}{\ell}\right),
                                                               \tag{4}
\]
只筛右根时用 \(\nu=4\)，两左根只在 \(\ell\le T\) 参与时按同样公式。这里直接用整数进程计数和筛权。[逐行上筛的正式接口](../../tools/ChenSixUpper39.lean#L49)

低左筛时，
\[
  D_{i,n}(T)=\prod_{7<\ell\le T}
                   \frac{\ell-\nu_{i,n}(\ell)}{\ell-4},\qquad
  V_i(n,z)\ll D_{i,n}(T)/L^4 .
\]
左根筛到固定幂时，
\[
 \mathfrak S_i(n)=\prod_{\ell>7}
  \frac{1-\nu_{i,n}(\ell)/\ell}{(1-1/\ell)^6},\qquad
 V_i(n,z)\ll \mathfrak S_i(n)/L^6 .
\]
尾积的逐素因子至少为 \((1-6/\ell)/(1-1/\ell)^6=1-O(\ell^{-2})\)，故可用完整奇异积。四条固定右根都互异，局部相对损失至多 \((1-1/\ell)^{-2}\)，且只在整除根差积的素数发生。根差积非零且 \(O(X^{O(1)})\)。先截 \(\ell\le L^2\)，再用大素至多 \(O(L)\) 枚，可得一致上界 \(\mathfrak S_i(n)\ll(1+\log L)^2\)。

对 \(d\in(D,\sqrt v)\subset(D,\sqrt X)\)，再固定 \(d\) 的最大素因子以外的全部因子。最大素数的允许区间是 \((Y,Z]\)，其中 \(Y\ge X^\beta\)，\(\log(Z/Y)\le\epsilon L+\log2\)。由素数倒数和的 Mertens 估计，此素数的倒数和为 \(O_\beta(\epsilon+1/L)\)。其他至多 \(K-1\) 枚素数的倒数和各为 \(O_\beta(1)\)。从而 \(\sum 1/d\ll_{\beta,K}\epsilon+1/L\)。同法放松 \(e\) 的区间限制后有 \(\sum 1/e\ll_{\beta,K}1\)。加总 (4) 的主项，得到 \(O_{\beta,K}((\epsilon+L^{-1}) B_i(n))\)，其中 \(X/m\gg X^\beta\) 吸收了每行的 \(+1\)。因 \(de\le C X^{1-\beta}\)，每个乘积有至多 \(2^K\) 种实际标签分拆，故总取整误差为 \(O_{\beta,K}(X^{1-\beta}z^{4128})=O(X^{1-\beta/2})\)。这证明 (3) 的余项预算以及 (2)。整个带允许 \(d\) 与 \(v/d\) 都是多素积。

特别地，取 \(D=\sqrt X/(2L^C)\)，固定 \(C>0\)。原真左尺度上的误差一致为 \(O(X(1+\log L)^4/L^8+X^{1-\beta/2})=o(X/L^6)\)。低左筛时为 \(O((1+\log L)^2XD_{i,n}(T)/L^6+X^{1-\beta/2})\)，而 \(D_{i,n}(T)\gg (1+\log T)^{-2}\)，同样可相对于自己的尺度吸收。原来适用的例外集可保留，带的上界逐目标成立。

## 尚缺的进程和

式 (2) 所需的正量是同一 \(W_i\) 上
\[
 \sum_u W_i(u)K_D(v)-\sum_u W_i(u)\mu(v)K_D(v)
     \gg B_i(n) .                                                \tag{5}
\]
把带的上费吸收后，(5) 即给共用两素的真实正计数。若使用确定的较小供给尺度，可把右侧换成该尺度并将 (2) 的误差相应压低。第二项中 \(d=1\) 就有 \(\sum W_i(u)\mu(5u-2)\)，其余 \(d\) 满足 \(X^\beta<d\le D\)。逐行令 \(v=db\)，第二项准确等于
\[
 \sum_{\substack{d\le D\\ d\ {\rm sf}}}
 \sum_{\substack{db\equiv5a_0-2\bmod1050\\ (d,b)=1\\ (db+2)/5\in I_X}}
 \mu(b)\,W_i((db+2)/5)
 \left(1-\frac{2\log d}{\log(db)}\right).
                                                               \tag{6}
\]
引入同余后，即使分母 \(d\) 很小，\(\mu(b)\) 仍与真素 \((db+2)/5\) 及三个伴随逐点绑定。三色收尾用过的素积 BV 估计的是无号母料。在其最高模级约 \(X^{.49995}\) 的行里另乘一个一般 \(d\) 也会耗去原有半级余量。两个支路在同一 \(u\) 上的 \(\mu(v)K_D(v)\) 相同，乘上两份非负实际权后逐点同号。可用真实并集指标处理重复点，仍需 (5) 的算术下界。

有一个完全实际的 A 点可检验逐点权的符号。取
\[
 (X,n,u,v,q_A,p_A)=(3638356,\ 5457646,\ 618521,\ 3092603,\ 3092597,\ 2365049).
\]
\(n\equiv16\bmod30\)，\(u\equiv71\bmod210\)，\(q_A\equiv347\bmod1050\)。\(p_A,q_A,u\) 经试除为素，\(p_A+2=13\cdot181927\)，\(q_A+2=163\cdot18973\)，\(q_A+8=5u\)。\(v=23\cdot43\cdot53\cdot59\)，全六式的乘积平方自由。对 \(59\le D<989=23\cdot43\)，只有 1 与这四枚素因子进入 \(K_D(v)\)，故 \(K_D(v)=-1\)，特别包含 \(D=\sqrt X/2\)。真实权下界乘进 \(\sum W_iK_D(v)\) 前须处理符号。此点的 \(\mu(v)=1\)，两份和在 (2) 中恰好抵消。

有限复核包含 6,388 对互素输入的式 (1)、60,784 个式 (3) 的截断检验、2,128 个换序后根数比较，以及上面整数点的物理窗、原相容轮、三伴随和全积平方自由检验。

## 公开输入的确切范围

* Friedlander–Iwaniec 的 Theorem 1 对乘积指标 \(m=u(5u-2)\) 直接失去 (R)。取它的 \(x=X^2\)，该假设要求 \(D_{\rm FI}>x^{2/3}=X^{4/3}\)。在 \(X<\ell\le X^{4/3}\) 上，所有实际的 \(u,v<X\)，所以 \(A_\ell(x)=0\)。任一满足其 (1.9) 的局部因子 \(g\) 给
  \[
    \sum_{d\le D_{\rm FI}}\mu^2(d)|r_d(x)|
       \ge A(x)\sum_{X<\ell\le X^{4/3}} g(\ell)
       =(\log(4/3)+o(1))A(x).
  \]
  这与 (R) 的相对对数节省矛盾。改用单指标 \(m=v\)，在实际 \(X^\beta\)-粗权上，每个固定 \(\ell\) 最终有 \(A_\ell=0\)。若直接要求 (R)，则固定的 \(g(\ell)\) 对每个 \(\ell\) 都必须为零，又违反 (1.9)。若把 \(v\) 的粗筛另行留在外面，Friedlander–Iwaniec 的有号 (B) 仍要估计真实 \(\mu(ab)W_i((ab+2)/5)\) 行。普通 BV 不含此权。[Friedlander–Iwaniec，(1.9)、(R) 与 (B)](https://arxiv.org/pdf/math/9811186#page=3)
* Matomäki–Zúñiga-Alterman 的发表版给一真素与 \(P_3\) 的换序示例，现有调用未给特定第二条真素式。对应的官仓 ShiftedChenSwitching 是逐点的 \(\Omega\le2\) 下权，SiftedCorrelation 是筛到平方根和双素指示的有限集合等式。QuadraticMangoldtExactSupport 是 \(n^2+1\) 的一次 von Mangoldt 精确支撑。GoldbachTwinsDensityOne 对两个相邻总目标分别给 Goldbach 表示。固定到 0c65e28f55e731158b2ce3e67f43efa2329fbe24 的官仓增量中，Task282492 的最终声明是模 12、14、16、18、20 的单列 von Mangoldt 界。相关声明中未找到 (5) 的实际带号下界。[发表版换序](https://doi.org/10.1017/S0305004125000258) · [移位下权](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0c65e28f55e731158b2ce3e67f43efa2329fbe24/lean/Conjectures/TwinPrimes/ShiftedChenSwitching.lean#L73) · [平方根筛等式](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0c65e28f55e731158b2ce3e67f43efa2329fbe24/lean/Conjectures/TwinPrimes/SiftedCorrelation.lean#L24) · [二次支撑](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0c65e28f55e731158b2ce3e67f43efa2329fbe24/lean/Conjectures/QuadraticPrimes/QuadraticMangoldtExactSupport.lean#L462) · [原仓新定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/0c65e28f55e731158b2ce3e67f43efa2329fbe24/lean/Conjectures/Cuts/Task282492990738a7ed8a8105e2.lean#L27188)
