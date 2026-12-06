# 39ed 真陈右端的固定幂粗筛

修正后的独立逐点证明、固定的低筛指数 \(\eta=4\cdot10^{-17}\) 和同一归一商的
127 因子预算见[下一轮核验](Chen39P11QuotientOmega.md)。

## 同一目标行上的结论

设 \(X\) 为充分大的整数，\(n\in\mathrm{ChenPowerRows.window}(X)\)，即
\(X+\lfloor X/2\rfloor<n\le2X\) 且 \(n\equiv4\pmod6\)。
取 \(N=\lfloor3X/5\rfloor\)，
\(J_X=(5X/6,7X/8]\) 和 \(L=X^{1/200}\)。
存在绝对 \(c,\eta>0\)，令 \(Z=\lfloor X^\eta\rfloor\)，使每个这样的 \(n\) 都有至少
\[
cX V_6(n,Z),\qquad
V_6(n,Z)=\prod_{7<\ell\le Z}\left(1-\frac{\nu_\ell(n)}{\ell}\right),
\quad
\nu_\ell(n)=\#\{0,-2,-6,-8,n,n+2\}\pmod\ell
\]
个不同的 \(q\in J_X\)，满足
\[
q\text{ 为素数},\quad
\Omega(q+2)\le2,\quad P^-(q+2)\ge X^{1/13},\quad
\Omega(q+6)\le11,\quad P^-(q+6)\ge L .
\]
若 \(n\equiv1,4\pmod5\)，取 \(q\equiv47\pmod{150}\)、\(u=(q+8)/5\)。
其余类取 \(q\equiv11\pmod{150}\)、\(u=q+8\)。
各筛积仅取素数 \(\ell\)。令 \(p=n-q\)。
\(p,q\in(N,2N]\)，六个值 \(q,q+2,q+6,u,p,p+2\) 全部 \(Z\)-粗糙，
并且
\[
(p(p+2))((q(q+2))((q+6)(q+8)))
\]
平方自由。这里 \(p\) 受到粗筛，左陈性可另用通用的相对供给转移。
逐目标下界对 \(n\) 一致，且 \(V_6(n,Z)\gg_\eta(\log X)^{-6}\)。
下文修正 Cai 引理 6 的一个逐点扣项，并把四个切换项与四个因子尾项换成
Heath-Brown–Li 的 Selberg 上筛。全窗口的真陈左端在同一个右子集上由已形式化的传递给出。
[原窗定义](../../tools/ChenPowerRows.lean#L19)
[六根定义](../../tools/QuantRowsToJoint39FourMoment.lean#L235)
[Cai 原文](https://www.impan.pl/shop/publication/transaction/download/product/92206)
[Heath-Brown–Li 原文](https://arxiv.org/pdf/1504.00533)

## 轮模、碰根和低筛

取 \(W=1050\)。\(q\equiv47\pmod{150}\) 给
\(q\equiv5\pmod6,\ q\equiv2\pmod5,\ u\equiv11\pmod{30}\)，
使困难类的六个归一值在 \(2,3,5\) 上都是单位。
其余目标类中，\(q\equiv11\pmod{150}\) 给 \(q\equiv5\pmod6,\ q\equiv1\pmod5\)，
此时 \(p\bmod5\) 属于 \(\{4,1,2\}\)，\(p+2\bmod5\) 属于 \(\{1,3,4\}\)。
\(q,q+2,q+6,q+8\) 也全是模 30 的单位。
两种选择在模 7 至多禁六个类，所以对每个 \(n\)
可选一个合式类 \(q\equiv a_n\pmod W\)，且 \(q,q+2,q+6\) 在该类上约化。
物理位置由 \(5X/6<q\le7X/8\) 和 \(1.5X<n\le2X\) 直接给出。
此外 \(q+2,q+6,q+8<X\)，可以沿用原论文以 \(X\) 作乘积上界的逐项分类。

令 \(I_0\) 是六个归一形式在 \(\ell\le Z\) 上的共同粗筛指示。
在 \(\ell>7\) 下，用 \(q\)、\(m=q+2\) 或 \(m=q+6\) 作母变量时，
BV 的约化类先排除所选母变量为零的一个根。无论该根与其它形式是否碰撞，
剩下的禁类数恰为 \(\nu_\ell(n)-1\)。因此三种坐标统一得到
\[
V_0(n,Z)=\prod_{7<\ell\le Z}\left(1-\frac{\nu_\ell(n)-1}{\ell-1}\right)
=\frac{V_6(n,Z)}{\prod_{7<\ell\le Z}(1-1/\ell)}.
\]
界 \(0\le(\nu_\ell-1)/(\ell-1)\le5/(\ell-1)\le1/2\) 一致。
以 \(D_0=X^\delta\) 作基本引理的支持，先选择固定 \(\delta>0\)，再取
\(\eta\ll\delta\)。可取系数绝对值 \(\le1\) 的低上下权 \(L_0^\pm\)，其模型均值
在 \(V_0(1\pm \epsilon_0)\) 内，其中 \(\epsilon_0\) 可选任意固定正小量。
高筛区只筛原有的两式，其两根的差来自 \(2,4,6\)，故 \(\ell>Z\) 时互异，
各密度是 \(1/(\ell-1)\)。两高除数若有公共素因子，模型拆分的交叉误差为
\(O(Z^{-1}\log^C X)\)，由 \(\sum_{\ell>Z}\ell^{-2}\ll1/Z\) 给出。
标记素数均大于 \(Z\)，必要时在高筛中将其系数置零。
在三个母变量 \(q,q+2,q+6\) 中，两条原高式的根依次是
\((-2,-6),(2,-4),(6,4)\)。在固定五支的 \(\ell>7\) 上，\(5\) 可逆，
所以 \(u=(q+8)/5\) 对应的根仍是 \(q=-8\)。标记素数本身若是母积的因子，
由约化类排除后纳入下段的非单位误差。若标记的是另一式，则把该素数留在总模数里，
在该行仅删除已经固定或自动满足的高式筛条件。
[基本引理和高筛交叉项，Heath-Brown–Li §§3.2–3.3](https://arxiv.org/pdf/1504.00533#page=5)

对向量下界，若 \(U_j^\pm\) 为两高式的 Rosser 权，
使用点态下权
\[
L_0^-U_1^+U_2^++L_0^+U_1^-U_2^++L_0^+U_1^+U_2^--2L_0^+U_1^+U_2^+ .
\]
上筛可用 \(L_0^+U_1^+U_2^+\)。Selberg 情形把 \(L_0^+\) 乘到非负的
Selberg 平方权上，然后一起展开。这样低误差是主项中的相对
\(O(\epsilon_0)\)，各除数的 BV 余量才逐项取绝对值。

## 移动目标、BV 和物理区间

沿用蔡文的 \(D_1=X^{.475-\varepsilon}\)、\(D_2=X^{.025}\) 和 \(L=D_2^{1/5}\)。
向量权总模数在 \(W X^\delta(D_1D_2)^{1+\varepsilon}\) 内。
选 \(\delta<\varepsilon/10\) 留出固定幂余量。Selberg 高支持取
\(H=X^{1/4-\delta}\)，故总模数 \(W X^\delta H^2=WX^{1/2-\delta}\)。
直接母集上的单标签或双标签记作 \(R\)，第一坐标使用 \(D_1/R\)。
切换母集上的母积标签是库存索引的一部分，不能重新当成独立的筛模。
模数分拆、标签选取及低根枚举的重数由固定次幂的除数函数控制。
低根碰撞只改变具体约化类和类数上界。BV 对约化类取最大值，
所以 CRT 选出的 \(a_n\) 以及其它由 \(n\) 定出的类可随目标移动。
用到的输入是普通素数 BV 和固定个数素数积的加权 BV。
误差可取 \(O_A(X(\log X)^{-A})\)，其中 \(A\) 足以吸收固定的除数权和分段。
对 \(j=0,2,6\)，换元 \(m=q+j\) 给出精确窗口 \(J_X+j\) 和类 \(a_n+j\bmod W\)。
分别在两个端点应用加权 BV，取两个绝对余项之和。两端均与 \(X\) 同阶。
[Heath-Brown–Li 引理 2，式 (25)–(27)](https://arxiv.org/pdf/1504.00533#page=10)
[Cai 引理 3 和式 (4.16)–(4.18)](https://www.impan.pl/shop/publication/transaction/download/product/92206#page=14)
[物理窗口与非单位修正](Chen39SwitchedStock.lean)
[碰根后的 CRT 行](Chen39CaiCRT.lean)
[带标记的行余项](Chen39CaiSwitchedRows.lean)

原窗直接素数行现已用项目内的加权 BV 编译核验。把余因子窗口接口的尺度换为
\(5X\)，两个自然数端点恰是 \(5X/6\) 与 \(7X/8\) 的下取整。
轮模 \(1050\) 保持原值，平方自由的是外加的筛素数积。
逐点式可乘 \(\log q\)，使直接项的主尺度由 \(|J_X|/\log X\) 换为 \(|J_X|\)。
各切换项都是扣项，可用 \(\log q\le\log X\) 乘其未加权上界。
真正的合成母积仍调用 Heath-Brown–Li 引理 2。
[原窗直接素数行及任意平移端点](Chen39MixedBVWheel1050.lean)
[多素数母积的物理窗口、标签重数和小因子](Chen39CaiProductStock.lean)
[真实标签域的细箱 BV 与精确末素数端点](Chen39CaiTrueStockAudit.md)

复编使用项目固定的 Lean 4.36.0，在 Lake 环境的搜索路径前接本地
`fast-sol/.build/linear-audit-upstream`、`fast-sol/.build`、
`tools/audit39public/finitefamily`、`tools/audit39public`。
先编 `Chen39SwitchedStock`、`Chen39MarkedModuli` 和独立的 `Chen39CaiS8`，
再编 `Chen39CaiCRT`、`Chen39CaiSwitchedRows`。各模块关闭
`autoImplicit`、`relaxedAutoImplicit`，将警告作为错误。有限余项定理接收每个端点的
约化类误差界，素数积的渐近 BV 和纸面高筛主项由上列文献输入。

切换库存按原扣项所数的标签计重。引理 2 的素数积输入本身允许重数。
例如 \(q+2\) 的四个指定因子和后续粗余数对应原 \(S_{11},S_{12}\) 的标签，
另一端 \(q+6\) 的 \(k\) 个因子取有序分解一次。
所有母积的最小素因子至少 \(X^{1/200}\)，各库存对单个整数的重数有绝对上界。
因此若 BV 主项带 \((m,d)=1\)，恢复全母库存的绝对误差为
\[
\ll X^{199/200}\sum_{d\le X^{1/2}}
       \frac{\tau(d)^C(1+\omega(d))}{\varphi(d)}
 \ll X^{199/200}(\log X)^{C'}.
\]
这项估计也容许低权有符号。

对切换中有顺序或乘积约束的库存，在 \(\log p_i/\log X\) 坐标按固定小网格划箱。
尾部粗余数可先按其固定的素因子个数展开。每箱再保留精确乘积窗口 \(J_X+j\)。
跨越边界的小箱可加进负项的上筛母集。每个坐标仍与全局下限
\(p_i\ge X^{1/200}\) 取交。边界箱也先做同一上筛，从而在共同的 Euler 主尺度上
只付有界密度积分的 \(O(\text{网格宽})\)。固定网格后令 \(X\) 趋大，再缩网格。
正项使用直接素数母集及原标记条件。
对每个箱先应用加权 BV，再减两个端点。母量的主项也按窗口重算。
固定前 \(k-1\) 个因子，记乘积为 \(P\)，最后一个素数在
\((5X/(6P)+O(1/P),7X/(8P)+O(1/P)]\) 中。
在对数箱内部用 PNT，分母的指数是 \(1-\sum_{i<k}\log p_i/\log X\)。
该指数在非零项上一致离开零，边界再由相邻箱的上界处理。
对前 \(k-1\) 个因子按素数倒数求和，
得到相同的归一对数积分乘以 \(|J_X|/\log X\)。
这也适用于 \(m\) 为一个素数的直接库存及标记素数的倒数和。
\(|J_X|=X/24+O(1)\)。因此各项具有统一主尺度
\[
{\cal M}_{n,X}=\frac{4e^{2\gamma}(\log Z)^2}
                     {(\log D_1)(\log D_2)}
               \frac{|J_X|}{\varphi(W)\log X}V_0(n,Z)
    \asymp_\eta X V_6(n,Z).
\]
这里高带 \(\prod_{Z<\ell<t}(1-1/(\ell-1))\sim \log Z/\log t\)。
所付的 BV 误差、重数校正和高根交叉误差均为 \(o({\cal M}_{n,X})\)。
[Cai 四因子库存和 PNT 积分，式 (4.15)–(4.30)](https://www.impan.pl/shop/publication/transaction/download/product/92206#page=13)

## 修正逐点扣项并将撤尾门槛改为 11

Cai 引理 5 的撤尾从 \(k=r+1\) 开始，推引理 6 时取 \(r=14\)。
设 \(a=1/13,\ b=1/8.4,\ c=1/3.145,\ d=1/3.81\)，本节四个字母只表示切点。
所有项均可乘同一个 \(I_0\) 和轮模条件，并在母集中保留 \(P^-(q+2)\ge X^a\)。
引理 5 的两次初始计数在 \(q+6\) 有至少 \(12\) 个因子时分别扣掉各自的
粗筛指示，因此两次使用引理 5 就把四个 \(\Sigma_j\) 的起点统一变为 \(12\)。
平方例外仍为 \(O(X^{12/13})\)。标记重数有固定上限，所以丢掉重复标记也只花这一量级。

在 \(S_8\) 中，第二标记 \(p_2\) 可以小于 \(T=\sqrt{X/(p_1p_2)}\)。
蔡文式 (3.9)–(3.11) 的终项筛集 \(P(p_1)\) 会在这种情形把所标记的数自身筛掉。
例如 \(X=10^8,\ q=84714947\) 时，\(q,q+6\) 都是素数，且
\(q+2=11\cdot131\cdot58789\)。这一对标记的截断 \(T>263\)，原终项漏扣。
用 \(P(p_1p_2)\) 代替 \(P(p_1)\)，并把补项的第三标记上界从立方根改为 \(T\)。
对平方自由的 \(q+2\)，若两个标签已是前两小素因子，余数要么没有小于 \(T\)
的素因子，要么由最小的余因子唯一给出补标签 \(p_3\)。
此时
\[
p_3<T\le X^{(1-b-d)/2}<X^c ,
\]
所以补标签注入式 (3.12) 的首个正三标签和。这里 \(p_1\ge X^b\)，
与同式另外两个补项的 \(p_1<X^b\) 互斥。

式 (3.12) 的其余抵消可直接按最小两因子排序核对。对前两个负三标签和，
若第二标签就是全体因子的第二小者，则同一三标签进入正和。
对于第二个负和，其高标签至多 \(D_1X^{-3a}<X^c\)。
若第二标签比第二小因子大，则插入实际第二小因子，分别注入四标签项
\(S_{11}\) 和较宽的 \(S_{12}'\)。后一项统一用上限 \(D_1X^{-2a}/p_2\)，
其中 \(p_2\) 现为实际第二小因子。插入前的第二标签至少为 \(p_2\)，所以方向正确。
固定幂分界取半开区间，恰在端点的素因子只造成已计入的幂次误差。
[Cai 式 (3.6)–(3.12)](https://www.impan.pl/shop/publication/transaction/download/product/92206#page=7)
[余因子分类和数值例子的 Lean 核验](Chen39CaiS8.lean)
[含三标记补项的逐点 Lean 不等式](Chen39CaiPointwise.lean)
[精确整数幂端点及原窗加权总式](Chen39CaiPhysicalPointwise.lean)
[逐标签核验全部分界的独立穷举](Chen39CaiPointwiseModes.md)

\(S_1,S_2\) 的母变量是素数 \(q\)。\(S_3,S_4\) 给 \(q+2\) 标记两素，
\(S_5,S_6\) 标记一素。指定标记的模型因子是 \(1/(r-1)\)，可在相关积分中作
一致的 \(1/r\) 近似。\(S_9,S_{10}\) 切换到 \(q+2\)。
最小标记分别 \(\ge X^{1/3.145}\) 和 \(\ge X^{1/3.81}\)，都大于 \(X^{1/4}\)。
平方自由后，四因子超出 \(X\)，而两个标记的乘积小于等于 \(X^{2/3}\)，进不了
\(J_X+2\)。留下三素积，前两个排序因子就是原标记。
对四个正项 \(S_1,\ldots,S_4\) 和四个扣项 \(S_5,S_6,S_9,S_{10}\)
以同一个线性筛延迟方程重算常数。按较宽的末位舍入，合计至少
\[
3(2.4287)+1.5343+0.2194+0.4427-3.8071-3.1119
          -2(0.0068)-2(0.1479)=2.25410
\]
个主尺度。\(S_2\) 取了式 (4.8) 所列 \(1.53433\) 的下舍入。
[Cai 引理 5、6](https://www.impan.pl/shop/publication/transaction/download/product/92206#page=5)
[Cai 式 (4.7)–(4.14)、(4.25)–(4.26)](https://www.impan.pl/shop/publication/transaction/download/product/92206#page=10)

在 \(S_7,S_8,S_{11},S_{12}\) 中切换到 \(m=q+2\)，用 Selberg 筛
\(m-2=q\) 至 \(H\)，同时筛 \(m+4=q+6\) 至 \(L\)。
低项保留同一个 \(I_0\)。
若 \(G_{\rm orig}(H)\) 是此两式排除轮模素因子后的原 Selberg 和，
\(G_{\rm hi}(H)\) 只用大于 \(Z\) 的素因子，则
\[
G_{\rm orig}(H)\le
G_{\rm hi}(H)\prod_{\ell\le Z}(1+g_{\rm orig}(\ell)).
\]
按 \(d=d_{\le Z}d_{>Z}\) 拆分并放开低除数的大小即得。
\(\prod_{7<\ell\le Z}(1+g_{\rm orig}(\ell))\) 正好取消原模型的低 Euler 因子，
于是可用 Heath-Brown–Li 命题 2 的同一个 \(B\)。
记 \(\mathcal D(s)=\int_0^s\rho(t)(1-t/s)\,dt\)，其中 \(\rho\) 是 Dickman 函数。
\(B(1,s)e^{-2\gamma}=1/\mathcal D(s)\)。
在 \(\delta\downarrow0\) 时这四项的 Selberg 因子在 \({\cal M}_{n,X}\) 上统一至多
\[
\frac{(.475)(.025)}{.005\,\mathcal D(50)}
 \le\frac{19}{8}\frac{50}{49}e^{-\gamma}<1.362.
\]
利用 \(\int_0^\infty\rho=\int_0^\infty t\rho=e^\gamma\)，
因为 \(t>50\) 的被截部分非正。
[Heath-Brown–Li 式 (18)–(22)、(55)](https://arxiv.org/pdf/1504.00533#page=9)

这四个扣项的母库存相对 \(|J_X|/\log X\) 的上界分别取
\[
L_0<.784,\quad M_0<.721,\quad I_{11}<.0094,\quad I_{12}<.0528 .
\]
前两项是蔡文 (4.23)–(4.24) 的三素积外包积分。
\(S_7\) 的标记次小素数 \(\ge X^{1/3.145}\)，四因子已超 \(X\)。
修正后的 \(S_8\) 余因子全部 \(\ge\sqrt{X/(p_1p_2)}\)，因 \(q+2<X\) 至多一个。
两标签的乘积为 \(o(X)\)，进不了 \(J_X+2\)，故余数恰为一枚素数。
原 \(M_0\) 的积分区域已经放开余因子的排序及截断条件，
完整覆盖 \(p_2\in[X^{1/3.81},\sqrt{X/p_1}]\)，所以修正不增加该积分。
保留自然的三素积外包，上界可写成
\[
L_0=\int_{2.145}^{12}\log(2.145-3.145/(1+t))\,dt/t,\qquad
M_0=\int_{2.81}^{7.4}\log(2.81-3.81/(1+t))\,dt/t .
\]
对两个四标签库存，令 \(a=1/13,\ b=1/8.4,\ d=.475\)。
余数的 \(u=\log(\text{余数尺度})/\log p_2\) 分别一致大于 \(4\) 和 \(3\)。
用 Cai 引理 4 的完整渐近式在两个物理端点相减，两个 \(u\) 只差 \(O(1/\log X)\)。
Buchstab 函数在这段有界区间是 Lipschitz 的。因此主项按 \(|J_X|\) 缩放，
可用同一个 Buchstab 上界得到
\[
 I_{11}\le \frac{.5617}{2}\int_a^b
    \frac{\log(t/a)\log^2(b/t)}{t^2}\,dt,\qquad
 I_{12}\le .5644\int_a^b
    \frac{\log(t/a)\log(b/t)\log((d-2a-t)/b)}{t^2}\,dt .
\]
第二式把 \(p_4\) 的上界放宽为 \(D_1X^{-2/13}/p_2\)，涵盖原文相关两处的
\(p_2,p_3\) 记法差异。两个积分分别从 \(p_2\) 固定后积分 \(p_1,p_3,p_4\) 得出。
四标记上界按标签计重。每个母数的素因子个数至多 \(13\)，所以至多 \(13^4\)
组标签。固定幂端点若恰为素数，改变开闭区间只涉及其倍数，总损失至多
\(O_\eta(X^{199/200})\)。
[Cai 式 (3.12)、(4.20)–(4.24)](https://www.impan.pl/shop/publication/transaction/download/product/92206#page=14)

四个 \(\Sigma_j\) 的母变量是 \(m=q+6\)。
对 \(m-6=q\) 筛至 \(H\)，对 \(m-4=q+2\) 筛至
\(\min(H,X^b)\)，其中 \(b\) 依次是 \(1/13,1/8.4,1/3.145,1/3.81\)。
当两个 cutoff 相等时可从第二 cutoff 的较小固定幂趋近，满足命题 2 的严格排序。
在极限 \(\delta=0\) 把 \(b\) 截于 \(1/4\) 后，每个尾项的归一系数至多
\[
\frac{(.475)(.025)}{b\,\mathcal D((1/4)/b)}.
\]
后两项各为 \(.095\)，因为 \(\mathcal D(1)=1/2\)。
前两项的 \(s=(1/4)/b\ge2\)，并有
\[
\mathcal D(s)\ge
3-2\log2-\frac{11/4-2\log2}{s}.
\]
这是只用 \(0\le t\le2\) 的精确 Dickman 函数所得。
用 \(\log2<.694\) 即得四系数之和 \(<.424\)。
[Cai 式 (4.27)–(4.34)](https://www.impan.pl/shop/publication/transaction/download/product/92206#page=16)
[Heath-Brown–Li 命题 2](https://arxiv.org/pdf/1504.00533#page=9)

设 \(c_k(v)\) 是 \(v\) 次方根粗筛后恰有 \(k\) 个素因子的母积 \(\pi(X)\) 系数。
按最小素因子分解，换元 \(t=\log X/\log p_1-1\)，得
\[
c_1(v)=1\ (v\ge1),\qquad
c_k(v)=\int_{k-1}^{v-1}c_{k-1}(t)\,dt/t\ (v\ge k),
\qquad c_k(v)=0\ (v<k).
\]
这里素因子按重数计，重复因子的库存为 \(O(X^{199/200})\)。
对 \(q+6<X\) 只需 \(12\le k\le199\)，且下列整数核算给
\(\sum_{k\ge12}^{199}c_k(200)<.257\)。
排序后的完整因子串唯一，每个母数在一个给定尾项内只收一次。
故 \(4\) 倍候选数的严格正余量至少为
\[
2.25410-1.362(.784+.721+.0094+.0528)-.424(.257)=.0106056 .
\]
先取 \(\varepsilon,\delta\) 小，以连续性保留余量。再取基本引理相对误差
\(\epsilon_0\) 小、\(\eta\ll\delta\)。固定这些参数后让 \(X\) 充分大。
这给出上面的逐目标 \(P_{11}\) 下界。独立整数区间证书同时验证了保留八项和
替换八项的系数，见 [独立复算](chen39_p11_redteam.py)。
[Cai 尾积分 (4.29)–(4.30)](https://www.impan.pl/shop/publication/transaction/download/product/92206#page=17)

## 直接保留蔡文向量上筛的 P14 余量

独立的 \(P_{14}\) 证明可以沿用同一轮模、低权、物理区间和四个库存上包络，
对 \(S_7,S_8,S_{11},S_{12}\) 在母变量 \(m=q+2\) 上将 \(q\) 筛至
\(D_1^{1/2}\)，并把 \(q+6\) 筛至 \(L\)，采用蔡文的向量上界 \(F_0(2)F_0(5)\)。
\(F_0(2)=1\)，而
\(F_0(5)=1+\int_2^4\log(t-1)\,dt/t<1.407\)，下方代码核验该上界。
四个 \(\Sigma\) 从 \(k=15\) 开始。在母变量 \(m=q+6\) 上筛 \(q\) 至 \(D_2^{1/2}\)，
筛 \(q+2\) 至 \(\min(X^b,D_1^{1/2})\)，\(b\) 仍取四个蔡文指数。
向量系数之和为 \(F_0(6.175)+F_0(3.99)+2<5.4\)，
只需 \(F(s)\le F(3)=2e^\gamma/3\) 对 \(s\ge3\)。
\(\sum_{15\le k\le199}c_k(200)<.00392\) 也由同一整数网格验证。
因此留有
\[
2.25410-1.407(.784+.721+.0094+.0528)-5.4(.00392)=.0278816 .
\]
整条 \(P_{14}\) 路径使用纯向量高筛，并使用上文同一个物理窗口和母量重数。
[Cai 式 (4.19)、(4.21)–(4.34)](https://www.impan.pl/shop/publication/transaction/download/product/92206#page=14)

## 平方清理和最终转移边界

六个归一形式在轮行上的斜率为有理单位，模 \(\ell^2\) 的分母最多只用 \(5\)。
单式被 \(\ell^2\) 整除的候选，按 \(\ell>Z\) 计数总共
\(O(X/Z+\sqrt X)\)。两式要共享 \(\ell>Z\)，该 \(\ell\) 必须整除两个根之差。
同向差是固定非零小整数，反向差是 \(n+O(1)\)，有 \(O_\eta(1)\)
个大于 \(Z\) 的素因子。逐个支付 \(O(X/\ell+1)\)，合计仍为
\(O_\eta(X/Z+\sqrt X)=o(XV_6)\)。
困难类中的 \(q+8=5u\) 恰有一个因子 \(5\)，且 \(5\) 不整除其它五式。
其余类直接清理原 \(q+8\)。
因此清理后的结论对原六式积也成立。

在 Lean 中用 `factorCutRights 11 200 X Z` 的两个模 150 子集作为右集合。
它们保留 \(J_X\)、真陈 \(q\)、\(P_{11}\)、右式粗糙条件和
\(X\le \operatorname{minFac}(q+6)^{200}\)，并允许任一模 7 类。
在 \(n\equiv1,4\pmod5\) 的目标上以 \(q\equiv47\) 的子集作相对供给。
在其余目标上以 \(q\equiv11\) 的子集作相对供给。在 \(n\equiv3\pmod5\) 时，
两个模 \(150\) 类均可能满足左粗糙性，故这里固定右子集以保留预选分支。
若再保留右式平方自由，可用各自右集的相应子集。两项左粗糙条件只出现于供给计数。

在两支分别应用 `true_both_chen_of_shift_supply` 后，同一个 \(q\)
都能保留并与真陈 \(p=n-q\) 配对。取计数常数的最小值，合并例外集，
并取两支节省指数最小值的一半。对充分大的每个 \(X\)，全原窗至多排除
\(X^{1-\rho}\) 个目标，每个其余目标仍有 \(\gg X/\log^6 X\) 个不同 \(q\)。
如需原六式全积平方自由，可在转移后再对同一批 \(q\) 使用前段
以左截断 \(w\) 为截断的平方与公因子清理，右式平方自由由所选子集保留。
新损失 \(O(X/w+\sqrt X)\) 乘只依赖固定筛指数的常数，仍为 \(o(X/\log^6 X)\)。

同一批候选还可在真陈转移前施加十二阶标记上界。固定
\(\eta=4\cdot10^{-17}\)，并将 \(\Omega(\operatorname{stripFive}(q+8))\le127\)
加入两个固定右集。标记扣除后每条右行仍有至少 \({\cal M}_{n,X}/1000\) 项。
转移保留的同一 \(q\) 在固定五支给 \(\Omega(q+8)\le128\)，其余所选支给
\(\Omega(q+8)\le127\)。
这里正余量和十二阶矩可以直接输入有限计数定理。它在原物理窗口上输出
\({\cal M}_{n,X}/1000\) 的粗纤维下界，所用右集合就是后续真双陈传递的固定集合。
[固定参数与十二阶标记](Chen39P11QuotientOmega.md)
[从加权正余量到固定右集合的 Lean 定理](Chen39CaiCappedCount.lean)
[同点右集及计数的 Lean 接口](Chen39P11QuotientOmega.lean)

原冻结问题在同一 \(q\) 上继续要求 \(q+6\) 真素且 \(\Omega(q+8)\le2\)。
在固定五支，后者要求 \(u\) 真素。纸面混合筛的相对下界仍为 Lean 接口的输入。
[同点真陈传递](Chen39TrueChenShiftTransfer.lean)
[原有左陈传递](../../tools/Chen39CofactorChenTransfer.lean#L32)
[同点符号与奇合数扣项的待证平均](Chen39DoubleParity.md)

## 原发表版本的差别

Heath-Brown–Li 直接用式 (2) 的半权标记和三素反转扣减逼得第二式 \(P_2\)。
式 (4)–(6) 用 \(1-\log r/\log y\) 对第三式的素因子收费，
并在平方尾删掉后用 \(\Omega=\omega\)。
其 \(P_{76}\) 参数取 \(\theta_1=1/11,\theta_2=1/410,\theta=1/30\)。
末页先列 \(\lambda=.0145\)，该值只使 \(30+\lambda^{-1}<99\)。
由原文又给出的正性 \(\lambda<.0214\) 可选 \(\lambda=.0213\)，
使 \(30+\lambda^{-1}=76.948\ldots<77\)。
按原文列值复算 \(H=.0002815\ldots\)。这是对发表数值的代入核验。

在式 (38) 的 Selberg 分支，未扰动的 \(H=X^{1/4-\alpha/2}\)
已会在 \(\alpha>7/22\) 低于 \(\xi_1=X^{1/11}\)。
此时将第一筛截断降为 \(H\) 以取上界。
对 \(s_1<1\)，式 (21) 因 \(\rho=1\) 在 \([0,s_1]\) 上给
\(B(s_1,s_2)=B(1,s_2)/s_1\)，恰吸收 \(V(H)/V(\xi_1)\sim1/s_1\)。
\(N_0\) 以及式 (47)–(52) 原本就按更短的 \(H\) 筛。
这些项同样可以采用上述低头拆分和缩短高支持，同一证明适用于固定比例窗口。
此处低截断需满足 \(\eta<1/410\)。
[Heath-Brown–Li 式 (2)–(6)](https://arxiv.org/pdf/1504.00533#page=2)
[Heath-Brown–Li 式 (37)–(54)](https://arxiv.org/pdf/1504.00533#page=12)

2017 年的 Cai 定理 1 给 \(P_{14}\)，定理 2 的加法 \(N=p+P_2\) 只同时控制 \(p+6=P_{14}\)。
Cai 式 (4.30) 的逐项 \(c_{18}<.000011\) 和 \(c_{19}<.000001\)
与下列可复查区间不符，而其采用的总界 \(\sum_{k\ge15}c_k(200)<.00408\) 成立。
2025 年 Li Zhu 定理 1.1 才是发表的 \(P_{11}\)。
可复核原文中的 §4 式 (4.27)–(4.28) 的分箱素积和 §5 式 (5.9)–(5.11)
以 Selberg 支付因子尾的做法，以及 §6 的终式。
出版社完整正文入口返回 403。上面的 \(P_{11}\) 证明从可公开核查的
Cai 与 Heath-Brown–Li 两篇原文出发，独立重算了替换后的八项。
[Cai 定理 1、2](https://www.impan.pl/shop/publication/transaction/download/product/92206#page=2)
[Li Zhu DOI 页面](https://doi.org/10.1142/S1793042125500071)

## 整数上包络证书

令 \(S=10^{16}\)。前四个积分用 8192 等分，按分子的各个单调因子和左端分母取上包络。
\(1\le x\le3\) 时，用 \(t=(x-1)/(x+1)\) 的 24 项级数估计
\(2\operatorname{arctanh}t\)，剩余小于 \(10^{-16}\)。
\(c_k\) 随参数单调。对网格 \([j/N,(j+1)/N]\)，被积函数积分介于
\(c_{k-1}(j/N)/(j+1)\) 与 \(c_{k-1}((j+1)/N)/j\)。
以下仅用整数运算核验舍入。末项的 \(e^{-\gamma}<.562\) 用
\(\gamma>H_{32}-5\log2-1/64>.577\)，再取 \(e^{.577}\) 的前五项。
该调和下界由 \(1/t\) 的逐单位区间梯形上界求和得到。

~~~python
from fractions import Fraction as F
from math import factorial

S = 10**16

def ceil_div(x, y):
    return (x + y - 1) // y

def log_upper(x, y):
    # Returns an integer upper bound for S * log(x/y), with 1 <= x/y <= 3.
    assert y <= x <= 3*y
    t = ceil_div(S*(x-y), x+y)
    power, total = t, 0
    for j in range(24):
        total += ceil_div(power, 2*j+1)
        power = ceil_div(power*t*t, S*S)
    return 2*total+1

def three_stock(A, B, a, b):
    count = 8192
    den, width = 1000*count, b-a
    total = 0
    for i in range(count):
        left = a*count+i*width
        right = left+width
        log = log_upper(A*(den+right)-B*den, 1000*(den+right))
        total += ceil_div(width*log, left)
    return total

assert three_stock(2145,3145,2145,12000) < F(784,1000)*S
assert three_stock(2810,3810,2810,7400) < F(721,1000)*S

count = 8192
f05 = S
for i in range(count):
    left = 2*count+2*i
    right = left+2
    f05 += ceil_div(2*log_upper(right-count,count), left)
assert f05 < F(1407,1000)*S

den = 546*count
stock11 = stock12 = 0
for i in range(count):
    left = 42*count+23*i
    right = left+23
    l1 = log_upper(right,42*count)
    l2 = log_upper(65*count,left)
    l3 = log_upper(42*(167*den-520*left),2600*den)
    stock11 += ceil_div(23*den*5617*l1*l2*l2, 20000*left*left*S*S)
    stock12 += ceil_div(23*den*5644*l1*l2*l3, 10000*left*left*S*S)
assert stock11 < F(94,10000)*S
assert stock12 < F(528,10000)*S

grid = 256
last = 200*grid
low = [0]*grid+[S]*(last-grid+1)
high = low[:]
tail12 = tail15 = 0
for k in range(2,200):
    next_low = [0]*(last+1)
    next_high = [0]*(last+1)
    a = b = 0
    for i in range(k*grid+1,last+1):
        j = i-grid-1
        a += low[j]//(j+1)
        b += ceil_div(high[j+1],j)
        next_low[i], next_high[i] = a,b
    if k >= 12:
        tail12 += b
    if k >= 15:
        tail15 += b
    if k == 18:
        assert F(2149,10**8)*S < a <= b < F(2197,10**8)*S
    if k == 19:
        assert F(347,10**8)*S < a <= b < F(356,10**8)*S
    low,high = next_low,next_high
assert tail12 == 2566634425346155 < F(257,1000)*S
assert tail15 == 39195410911304 < F(392,100000)*S

gamma_lo = sum(F(1,j) for j in range(1,33))-5*F(log_upper(2,1),S)-F(1,64)
assert gamma_lo > F(577,1000)
assert sum(F(577,1000)**j/factorial(j) for j in range(5)) > F(1000,562)
assert F(19,8)*F(50,49)*F(562,1000) < F(1362,1000)

log2_hi = F(694,1000)
assert log_upper(2,1) < log2_hi*S
def tail_sieve(b):
    s = F(1,4)/b
    dickman = 3-2*log2_hi-(F(11,4)-2*log2_hi)/s
    return F(475,1000)*F(25,1000)/(b*dickman)

assert tail_sieve(F(1,13))+tail_sieve(F(5,42))+2*F(95,1000) < F(424,1000)
margin = F("2.25410")-F("1.362")*(F(".784")+F(".721")+F(".0094")+F(".0528"))-F(".424")*F(".257")
assert margin == F(".0106056")
vector_margin = F("2.25410")-F("1.407")*(F(".784")+F(".721")+F(".0094")+F(".0528"))-F("5.4")*F(".00392")
assert vector_margin == F(".0278816")
print("certified margins P11 and P14", margin, vector_margin)
~~~
