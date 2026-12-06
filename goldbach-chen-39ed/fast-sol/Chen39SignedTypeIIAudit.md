# 39ed 原窗真陈库存的有符号 Type II 行

## 同一个右端的因子行

取目标 \(N\)，原窗 \(J_X=(\lfloor5X/6\rfloor,\lfloor7X/8\rfloor]\)，
选中的模 \(W=1050\) 类为 \(a_N\)。令 \(t=q+6\)。在真实库存中，
\(q\) 为素数，\(q+2=rs\)。在 \(q+2\) 为素数时，取 \(r=1,s=q+2\)；
在真半素数情形，取 \(r<s\) 为它的两枚真素因子。
右端平方自由确保两因子不同。令 \(t=mu\)，其中 \(m\mid t\)
是至多 \(X^{1/3}\) 的正因子。所有保留条件仍施加于同一个 \(q\)。
特别地，六根遮罩、商的因子上限、乘积平方自由、剪裁和左端条件
均可原样吸收在有限行内点的权里。

对整个 \(\Omega(t)\ge3\) 部分，可以唯一选 \(m=P^-(t)\)，此时
\(m^3\le t<X\)。也可以使用 \((X^{1/7},X^{1/3}]\) 内任意多个平方自由标签。
每个 \(q\) 最多有 \(2^{11}\) 个这样的 \(m\)。最新剪裁后的 \(k=11\)
确有该带标签。若次大指数处于 \((1/7,1/3]\)，取次大因子即可。
若次大指数不超过 \(1/7\)，去掉最大因子后的积至少 \(\gg X^{.15}\)。
逐个相乘，第一次超过 \(X^{1/7}\) 时产物至多 \(X^{2/7}\)。
若次大指数大于 \(1/3\)，最新大两素因子剪裁迫使二者积至多 \(X^{.84}\)。
去掉两大因子后的积处于 \((X^{1/7},X^{1/3}]\)，因下端为
\(\gg X^{.16}\)，上端来自两大因子各超过 \(X^{1/3}\)。
这里用到“次大 \(>.33\) 时”才触发大两积限制。

\(m,r,W\) 两两互素。对 \(m,r\)，共因子整除 \(t-(q+2)=4\)，
同时为奇数。与 \(W\) 互素来自所有右因子的固定大幂粗性。
\(\mu(t)=\mu(m)\mu(u)\)，因 \(t\) 平方自由。
每个 \((m,r)\) 的整行在约化 CRT 类
\[
 b\equiv a_N\pmod W,\qquad b\equiv-6\pmod m,\qquad b\equiv-2\pmod r
\]
上。记 \(L=Wmr\)，则整行中的每个点可写成
\[
 q=b+Lj,\quad u=(b+6)/m+Wrj,\quad s=(b+2)/r+Wmj.
\]
最后两个式子的常数是整数。端点留在原 \(J_X\) 内。
取 \(\vartheta(z)=1_{z\ {\rm prime}}\log z\)。
在这些原平方自由变量上，\(\vartheta(q),\vartheta(s)\)
可逐点换成 \(\Lambda(q),\Lambda(s)\)，无需真素幂近似。
[原库存与十一层实际过滤](Chen39P10OriginalWindow.md)
[有限符号、乘积与步长 Lean 接口](Chen39SignedTypeIIRows.lean)

## 可支出的对角、短滞后和共因子项

令 \(w(q;m,r)\) 为上述真实行中的有符号权，\(|w|\le B_X\)，
其中 \(B_X=(\log X)^{O(1)}\) 允许 von Mangoldt 权和有限除数权。
对外行 Cauchy 后，平方和逐行展开为对角和两点项。对角的
\(\sum |w|^2\le 2^{11}XB_X^2\)，外行至多 \(O(X^{5/6})\)，
故在开方后至多 \(O(X^{11/12}B_X)\)。
同一 CRT 行的另一点有 \(q'=q+Wmrh\)，所以每个点在
\(0<|h|\le H\) 最多有 \(2H\) 个候选。
取 \(H=\lfloor X^{1/12}\rfloor\)，短滞后连同对角的贡献至多
\(O(X^{23/24}B_X)\)。这两个估计作用于保留完整算术条件的实际点集。
它们也适用于 \(\sum_{m,r}|\sum_q w(q;m,r)|\) 的 Cauchy 展开。

接下来按 \(m\asymp M,r\asymp R\) 分箱，\(r=1\) 单独取 \(R=1\)。
\(q'=q+Wmrh\) 给 \(0<|h|\ll X/(MR)\)，且
\[
 u'=u+Wrh,\qquad s'=s+Wmh.
\]
若 \((u,u')>1\)，某素数 \(\ell\mid u\) 也整除 \(u'\)。
因 \((u,Wr)=1\)，有 \(\ell\mid h\)。每个 \(u\) 最多有 11 枚素因子，
每枚都至少 \(X^{1/200}\)。
排除 \(h=0\) 后，对每枚 \(\ell\) 只计不超过
\(2\lfloor O(X/(MR))/\ell\rfloor\) 个实际滞后，无加一损失。
全箱最多 \(2^{11}X\) 个带标记点，因此这一类平方和至多
\(O(B_X^2 X^2/(MR X^{1/200}))\)。
乘外行数 \(O(MR)\) 开方，得到 \(O(B_X X^{1-1/400})\)。
对数个箱的合并保留幂次节省。

若 \(u\) 与另一点的 \(s'\) 共因子，\(s'\) 为真素，故 \(s'=\ell\)
是 \(u\) 的一个素因子。随 \(h\) 的仿射式每个 \(\ell\) 至多相等一次，
所以按对角同样支付。交换两点也成立。
对于半素数档，\(q,q'\asymp X\) 而 \(s,s'\ll X^{1-1/13}\)。
对于素数档，\(s=q+2\)，而非零滞后的 \(|q'-q|\ge Wmr>2\)。
两档中的四个实际素点 \(q,q',s,s'\) 在非对角均不同。
[Lag、有限短滞后和无加一整除计数](Chen39SignedTypeIIRows.lean)

## 真素进程可付的一项和剩余相关

对固定 \((m,r)\) 取完整进程 \(\mathcal R\subseteq J_X\)，
其中只要求轮模和 \(m\mid q+6,r\mid q+2\)。
写 \(F(q)\) 为其余实际算术指示乘 \(\mu(m)\mu(u)\)，
并保留真 \(s\) 测试。可置 \(F(q)=0\) 执行所有几何和原掩码。
先用 \(|F|\le1\) 的对数真素权版本。
若 \(\mathcal R\ne\varnothing\)，取
\[
 \bar F=\frac{\sum_{\mathcal R}F}{|\mathcal R|},\qquad
 c_L=\frac{|J_X|}{\varphi(L)|\mathcal R|}.
\]
空行直接去掉。恒有
\[
 \sum_{\mathcal R}F(q)\vartheta(q)
 =
 c_L\sum_{\mathcal R}F(q)
 +\bar F\left(\sum_{\mathcal R}\vartheta(q)-\frac{|J_X|}{\varphi(L)}\right)
 +\sum_{\mathcal R}(F(q)-\bar F)(\vartheta(q)-c_L).
\]
这是一个精确有限分解，\(|\bar F|\le1\)。
对 \(L\le X^\theta\) 且固定 \(\theta<1/2\) 的所有行，
现有原窗真素进程 BV 可同时支付中项绝对和
\(O_A(X/\log^A X)\)。平方自由增量为 \(mr\)，行标签取 \((m,r)\)，
每个标签整除增量，两个高约化根分别为 \(-6,-2\)。
所有移动 \(N\) 的依赖都允许留在 \(\bar F\)。
若另展开固定若干小筛权，加入相应标签、保持合成级别和固定除数权也可。
[原窗实际带标记 BV](Chen39MixedBVWheel1050.lean#L49)
[有限中心化公式](Chen39SignedTypeIIRows.lean)

最后一项仍耦合 \(\vartheta(q)\) 与 \(\mu(u)\) 及 \(s\) 真素性。
AP BV 只控制完整进程的常数测试。
例如在一个固定约化类，允许任意 \(|F|\le1\) 时取
\(F=\operatorname{sgn}(\vartheta-c_L)\)，可得到
\(\sum|\vartheta-c_L|=(2+o(1))|J_X|/\varphi(L)\)，
即使同一行的素数进程误差有任意固定对数节省。
所以不能把进程 BV 的标量误差乘进程内变化的 \(F\)。
当 \(Wmr\) 超过已有模数级别时，连上述中项也需要别的分布输入。

在前述对角、短滞后和共因子项已支出后，未知平方和只涉及
\[
 \mu(u)\mu(u+Wrh)\,
 \vartheta(q)\vartheta(q+Wmrh)\,
 \vartheta(s)\vartheta(s+Wmh)
\]
在两份原窗和真实掩码内的长滞后平均。
这里两项 Möbius 作用于互素的因子余数，四个素点互异。
若使用不带对数的素指示，则足以有每箱
\(o(X^2/(MR(\log X)^{16}))\) 的中心剩余估计，这已预留箱数 \(O((\log X)^2)\) 的损失。
固定 \(h\) 时要求的是在四个真素点上的两个 Möbius 的耦合相关。
放开 \(h\) 时，三个移位 \(Wrh,Wmrh,Wmh\) 一起变化。
即使只取 \(k=11\)，每点的原始 \(\mu(m)\mu(u)\) 恒等于 \(-1\)。
指望取消其原始符号和会要求该层本身很稀，除非先构造能混合不同奇偶层的有符号量。

## 原始 Type II 定理的口径

Friedlander–Iwaniec《Asymptotic sieve for primes》的 (B)
要求对 \(A=(a_t)\) 证明
\[
 \sum_m\left|\sum_{\substack{N<v\le2N\\mv\le x}}
 \gamma(v,C)\,\mu(mv)\,a_{mv}\right|
 \le A(x)(\log x)^{-2^{22}},\qquad
 \gamma(v,C)=\sum_{d\mid v,\ d\le C}\mu(d).
\]
同时需要 \(1\le C\le x/D\)，
\(\Delta^{-1}\sqrt D<N<\delta^{-1}\sqrt x\)，以及单独的
(R),(R1) 带绝对余项且 \(D>x^{2/3}\)。
这是额外双线性假设，论文明确将固定双素数列上的 (B) 列为未支付。
若令 \(a_t\) 为 39ed 真实库存，两个真素测试和移动遮罩进入 \(a_{mv}\)；
已有真素 BV 对该序列既不验证 (B)，也未提供 (R1) 所需级别。
几何上长余因子 \(\asymp X/m\ge X^{2/3}\)，不能直接把它当作 (B1) 的短变量。
[FI (R)–(B3)，原 PDF 第 3–4 页](https://arxiv.org/pdf/math/9811186#page=3)
[FI 对固定双素的讨论，原 PDF 第 6 页](https://arxiv.org/pdf/math/9811186#page=6)

Pascadi arXiv:2505.00653v2 Proposition 4.5 允许两个除数有界序列，
短变量 \(N\) 在 \(x^\varepsilon\le N\le x^{3/8}\)，
其系数满足低粗界 \(x^{1/(\log\log x)^3}\) 和 Siegel–Walfisz，
模权须 triply well-factorable，级别 \(x^{5/8-100\varepsilon}\)。
结论支付的是 \(\alpha_n\beta_m\) 对固定余数的乘积中心化
\(1_{mn\equiv a\bmod d}-1_{(mn,d)=1}/\varphi(d)\)。
真素短标签及裸有符号长标签可在合适的独立箱内符合部分前提；
\(\vartheta(mn-6)\) 与 \(\vartheta((mn-4)/r)\) 不能作为两个分离系数。
较大的单素标签也未自动给三重可分解模权。
Pascadi 的 Theorem 1.3 延长的是特殊模权下的裸素进程级别，仍只作用于常数行测试。
[Def. 4.3 与 Prop. 4.5](https://arxiv.org/pdf/2505.00653#page=22)
[Theorem 1.3](https://arxiv.org/pdf/2505.00653#page=2)

Heath-Brown–Li 的 Lemma 2 对固定数目的带区间素积控制相对单位类主项的
加权 BV 余差。固定 \(\Omega(u)=j\) 时，每个因子箱乘 \((-1)^j\)
仍可用这个余差。若把两个真素权展开成确实只有短除数测试的 Type I 子和，
可在 \(\operatorname{lcm}(W,d,re,d_0)\le (X/m)^{1/2-\varepsilon}\)
时给 \(u\) 的这种因子箱余差。一例是
\(m\le X^{1/3},r\le X^{1/5},d,e\le X^{1/100},d_0\le X^{10^{-13}}\)。
在这里 \(d\mid mu-6,re\mid mu-4\) 是有限 CRT 测试。
精确的商上限或真左陈若继续作为变化的权，仍需额外的联合分布。
大除数或真素权的 Type II 余项也未被这个一维调用覆盖。
[HBL Lemma 2](https://arxiv.org/pdf/1504.00533#page=10)

Lichtman–Teräväinen Theorem 1.2 平均的是 Möbius/Liouville 移位，
同时将其它移位尤其是素权移位固定。这里的 \(h\) 同时改变素权和
Möbius 移位。Grimmelt–Merikoski–Pandey–Pascadi 对二次多项式的
Theorem 1.1 与 1.3 也分别处理裸 \(\Lambda(n^2+h)\) 和对许多 \(h\)
平均的裸 \(\mu(n^2+h)\)，不能转作上述同点乘积。
[平均 HLC](https://arxiv.org/pdf/2111.08912#page=2)
[二次多项式上的原始定理](https://arxiv.org/pdf/2610.41356#page=2)

## 一维粗 \(P_{11}\) 的符号主项

保留 \(t\) 的物理窗和轮模，先只看右 \(t\) 自身的平方自由、
\(P^-\) 与最新因子形状条件。
设 \(a_1=.00500009\)，\(z=1/a_1\in[199,200]\)。
对于只规定 \(\Omega(t)=k\) 和最小素因子截断 \(X^{a_1}\) 的库存，
统一的原窗末素 PNT 给 \(c_k(z)|J_X|/(\varphi(1050)\log X)\) 的主项。
先固定其它 \(k-1\) 枚因子，末素在实际平移窗除以其积、
且位于固定约化剩余类。端点投影和排序在有限分箱后令网格缩小。
这也解释固定轮模使主项恰多 \(1/\varphi(1050)\)。

写 \(C(z)=\sum_{k\ge1}(-1)^k c_k(z)\)，只含有限项。
由 \(c_1=1\)、\(c_k'(z)=c_{k-1}(z-1)/(z-1)\) 得
\(C'(z)=-C(z-1)/(z-1)\)，在 \([1,2]\) 上 \(C=-1\)。
故 \(C(z)=-\rho(z-1)\)。
整数网格证书给 \(c_{12}(199)>.181\) 和
\(\sum_{k\ge13,\,k\ {\rm odd}}c_k(200)<.057\)。
于是
\[
 \sum_{k\le11}(-1)^k c_k(z)<-.124.
\]
现有几何再去掉的部分均为奇数个因子的合数。
旧五个近均衡带的母量 \(<.00375\)，旧最大因子带 \(<.00560\)，
旧五个极端高带 \(<.000010\)，
最新十一层升最小因子带 \(<.02235\)，三组最大两素因子带 \(<.00557\)，
新九、十标记之和 \(<.00035\)。
极端高带的纯母量可取
\(2\sum_{j=2,4,6,8,10} .003^j/j!\)。
九、十标记纯母量可取
\(11(6\cdot1.065^9/9!+1.224^{10}/10!)\)。
合计 \(<.038\)。故在每个选定的模 \(1050\) 约化类，
仅对 \(t\) 本身保留全部几何的 \(\mu(t)\) 有负主系数，
对充分大 \(X\) 可取严格小于 \(-.085\) 的上界。
这项结论不需要对 \(q=t-6\) 为真素或 \(q+2\) 为真陈伴随加假设。
把这些实际条件加入后仍需联合相关估计。
[真实窗末素 PNT](Chen39CaiLastFactor.lean#L219)
[Cai 素积递推](https://www.impan.pl/shop/publication/transaction/download/product/92206#page=16)
[旧形状的母量](Chen39OddBuchstabDebit.md)
[最新形状的母量](Chen39P10OriginalWindow.md)

以下证书用 \(1/256\) 步长、按被积函数分子单调分别用右分母和左分母，
直接给上面两个尾数的整数区间。无需浮点输入。

~~~python
from fractions import Fraction as Q

grid, scale = 256, 10**18
stop = 200 * grid
lower = upper = [0] * grid + [scale] * (stop + 1 - grid)
c12_lower, odd_upper = 0, 0
for k in range(2, 200):
    next_lo, next_hi = [0] * (stop + 1), [0] * (stop + 1)
    lo = hi = 0
    for i in range(k * grid + 1, stop + 1):
        j = i - grid - 1
        lo += lower[j] // (j + 1)
        hi += (upper[j + 1] + j - 1) // j
        next_lo[i], next_hi[i] = lo, hi
    lower, upper = next_lo, next_hi
    if k == 12:
        c12_lower = lower[199 * grid]
    if k >= 13 and k % 2:
        odd_upper += upper[stop]
assert Q(c12_lower, scale) > Q(181, 1000)
assert Q(odd_upper, scale) < Q(57, 1000)
~~~
