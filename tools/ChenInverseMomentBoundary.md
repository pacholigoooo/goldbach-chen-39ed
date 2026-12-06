# 39ed 的逆矩估计与固定间隙

令 \(W_X=[X+\lfloor X/2\rfloor+1,2X]\cap\mathbb N\)。\(S_X\) 是其中模六余四且对每个 \((d,30)=1\)、\(7\le d\le\log X\) 都有同余匹配的目标。令 \(R(n)\) 计数满足 \(p+(n-p)=n\) 且 \(p,n-p,n-p+6\) 都是陈素数的不同 \(p\)，记 \(M_X=\sum_{n\in S_X}(1+R(n))^{-1}\)。现有文献和官仓接口能给真实成功数下界，幂次上界 \(M_X\ll X^{1-\eta}\) 仍缺少固定间隙的算术输入。

## 逆矩需要的多重性

记 \(L_X(B)=\#\{n\in S_X:R(n)\le B\}\)。对每个 \(B\ge0\)，有

\[
L_X(B)\le(1+B)M_X,\qquad
M_X\le L_X(B)+\frac{|S_X|}{1+B}.
\]

因此 \(M_X\ll X^{1-\eta}\) 会给 \(L_X(X^{\eta/2})\ll X^{1-\eta/2}\)。反过来，若存在固定 \(\tau,\sigma>0\) 使 \(L_X(X^\tau)\ll X^{1-\sigma}\)，则逆矩有指数 \(\min(\tau,\sigma)\) 的节省。证明后一处使用 \(|S_X|\le X\)。两条有限不等式已列入 [Lean 源码](ChenInverseMomentBoundary.lean)。

令 \(A_X=S_X\cap\{n:n\equiv16\pmod{30}\}\)。官仓同余定理的异常数是 \(O(X^{1-\gamma})\)，所以充分大 \(X\) 有 \(|A_X|\ge X/240\)。对同一个实际窗口，Cauchy–Schwarz 给

\[
 \frac{X^2}{240^2}\le |A_X|^2
 \le M_X\left(|A_X|+\sum_{n\in A_X}R(n)\right).
\]

若 \(p,q>5\) 且 \(p+q=n\in A_X\)，则 \(p,q\equiv5\pmod6\)，而 \(p,q,q+6\) 的素性及 \(n\equiv1\pmod5\) 强制 \(q\equiv2\) 或 \(3\pmod5\)。因此 \(q\) 落入下面两族之一，每行前三式均为素数，最后一式最多含两个素因子，计重数。

| \(q\) | \(q+6\) | 被迫为素数的余因子 | 另一个移位 |
| --- | --- | --- | --- |
| \(30j+17\) | \(30j+23\) | \((q+8)/5=6j+5\) | \(30j+19\) |
| \(30j+23\) | \(30j+29\) | \((q+2)/5=6j+5\) | \(30j+31\) |

令 \(T_X\) 计数两族中至多 \(2X\) 的不同 \(q\)。映射 \((n,p)\mapsto (p,n-p)\) 是单射，而任一端点至多为五的表示至多贡献 \(12\pi(2X)\) 对。故 \(\sum_{n\in A_X}R(n)\le\pi(2X)(T_X+12)\)。代入 \(\pi(2X)\log X\le4X\) 和拟证的 \(M_X\le C X^{1-\eta}\)，充分大 \(X\) 得

\[
 T_X+12\ \ge\ \frac{X^\eta\log X}{460800 C},\qquad
 T_X\ \ge\ \frac{X^\eta\log X}{921600 C}.
\]

这保留原逆矩的 \(\eta\)，且在每个充分大的尺度成立。相较于原冻结命题推出的对数级计数，逆矩要求两种指定三素数组合合计具有多项式级数量。[Lean 的计数与常数](ChenInverseMomentBoundary.lean)

## 逐模数匹配与真正粗糙权

逐模数定理的量词是 \(\forall d\,\exists(p,q,r,s)\)，它只给 \(d\mid p-r\)。要用中国剩余定理累积整除性，必须先获得跨模数共用的同一对 \((p,r)\)。用某个 \(d>n+6\) 将同余提升为等式是有效的，该模数范围超出当前行定理。若准备通过取更多小模数来换取共同端点，须给出独立的见证一致性估计。

官仓的指定进程定理对每一行要求 \((a(a+2)b(b+2),d)=1\)。在 \(n\equiv16\pmod{30}\) 上，模五的两行没有共同的相容余类。若弱化条件而为真实 Chen 行提供新的模五匹配幂次异常估计，本地 `ChenFiveBarrier.unbounded_linear_prime_pair_of_power_saving` 已证明它会给无界的真素数对 \((u,5u-2)\)。这一输入不能从原指定进程结论的量词中取得。[独立的模五必要条件](../goldbach-chen-39ed/ChenFiveBarrier.lean)

周期 192 的同一集合给出一个精确模型。取
\(T=\{1,3,5,7,10,13,15,18,20,22,24,26,28,30\}\subset\mathbb Z/32\mathbb Z\)，定义集合 \(H\) 的剩余类为 \(6a+5\)，其中 \(a\in T\)。\(T+T\) 覆盖所有模 32 剩余类，而 \(T\cap(T+1)=\varnothing\)。对每个 \(n\equiv4\pmod6\)、每个 \((d,30)=1\) 且 \(192d\le n\) 的正整数 \(d\)，两行都能使第一加数落在任意指定的同一模 \(d\) 剩余类。对单行亦可同时指定任意和相容的两个模 \(d\) 剩余类。两个行和均使用 \(H\)，而 \(H\) 中从来没有相距 6 的一对。这个模型验证匹配结论的逻辑边界。其底层集合是周期剩余类。[有限检查与中国剩余定理的 Lean 证明](ChenMatchingPeriodicModel.lean)

官仓 `ChenSquareSample.ChenMinor.genuine B w` 的非零支持要求 \(p\) 与 \(p+2\) 都没有至多 \(w\) 的素因子。当 \(w\ge5\) 时，若 \(q,q+6\) 的真正权都非零，则 \(q,q+2,q+6,q+8\) 都不被五整除，故 \(q\equiv1\pmod5\)。左端的真正权非零又要求 \(p\pmod5\in\{1,2,4\}\)。于是整个三项卷积在 \(n\equiv1,4\pmod5\) 逐项为零，覆盖了本题的两个正密度子类。任何利用这个权的三项模型都需要额外处理固定因子五的分支。[卷积零值的 Lean 证明](ChenInverseMomentBoundary.lean)。[官仓 genuine 定义及支持定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b17cfa099340988b7f9f45a04039cdf6/lean/Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean#L35155)

## 已发表输入的适用条件

- Bienvenu–Shao–Teräväinen Theorem 1.1 要求仿射系统具有有限复杂度，且其 Chen 权还筛去 \(p+2\) 的小素因子。Green–Tao Lemma 1.6 刻画有限复杂度并排除仿射相关的两式。即便同时对 \(n,q\) 求和，\(q\) 与 \(q+6\) 的齐次部分仍相同。[Bienvenu–Shao–Teräväinen 原文](https://arxiv.org/pdf/2106.09001) [Green–Tao 原文](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n3-p08-p.pdf#page=11)
- Heath-Brown–Li 第 1 定理实现 \(p\) 素、\(p+2\) 为 \(P_2\)、\(p+6\) 为 \(P_{76}\)。Cai 2017 第 1 定理改至 \(P_{14}\)。另一篇同名论文把第三项降到 \(P_{11}\)。这些结果给的是第三项的因子数上限，而本题在该位置需要真正素数，且还要求 \(p+8\) 为 \(P_2\)。[Heath-Brown–Li](https://arxiv.org/pdf/1504.00533) [Cai](https://www.impan.pl/shop/publication/transaction/download/product/92206#page=2) [第三项为 \(P_{11}\) 的发表版本](https://doi.org/10.1142/S1793042125500071)
- Maynard Proposition 4.2 在较大的可容族中保证某个子族取素数，指定的差 6 不由该存在性结论确定。Bin Chen Theorem 1.2 保证间隙有界的一组素数，但它们各自的加二移位的因子数允许随组大小增长。该文末段明确指出把因子数收紧到标准 Chen 的 \(2\) 仍是一个障碍。[Maynard 原文](https://annals.math.princeton.edu/wp-content/uploads/annals-v181-n1-p07-p.pdf#page=6) [Bin Chen 原文，第 4 节](https://arxiv.org/pdf/2402.00748#page=20)

## 纸面上的真实成功计数及逆矩的减项

Lewulis Theorem 1.3 保证 \([x/2,x-2]\) 内在指定可容模数剩余类的粗糙陈素数。其 §§4–6 的同一证明适用于每个固定 \(1/2<\lambda<1\) 的 \([\lambda x,x-2]\)。令 \(H=(1-\lambda)x\)、\(z=x^{1/8}\)，令 \(\mathfrak{k}_d=\Pi_2\varphi(d)^{-1}\prod_{r\mid d,\,r>2}(1-1/(r-1))^{-1}\)。用 \(U=\mathfrak{k}_d H/\log z\) 归一后，(4.5)、(5.6)、(6.5)–(6.6) 分别给 \(A_1\ge(\log3-o(1))U\)、\(\sum A_{2,r}\le(\log6+o(1))U\)、\(A_3\le(I+o(1))U\)。这里 \(d=30\) 固定。[Lewulis 原文](https://arxiv.org/pdf/1601.02873)

在 §§4–5，原序列的算术级数主项由 \(x/2\) 改为 \(H\)。普通 Bombieri–Vinogradov 对两个端点取差，筛层级和积分范围保留。在 §6，把切换序列的产物区间限制为 \([\lambda x+2,x]\)。固定 \(x\) 后，因子盒 \(x^{1/8}\le p_1\le x^{1/3}<p_2\le p_3\) 在两个产物截断端点使用同一盒，卷积 Bombieri–Vinogradov 取差。小因子唯一，故有序写法给的是三素数乘积集合的指标。上端及下端均为 \(x\) 的固定倍数，模数范围仍可取 \(x^{1/2-o(1)}\) 并保留原对数节省。[Li 等，式 (1.5) 和 Lemma 2.1](https://files.sciengine.com/pdfs/1674-7283/03A30B8ADFEE4523AEABAB417865EBA1.pdf#page=3)

对固定的 \(p_1,p_2\) 令 \(Y=x/(p_1p_2)\)，则第三个素数位于 \([\max(p_2,\lambda Y+2/(p_1p_2)),Y]\)。用完整的 \([\lambda Y,Y]\) 作上界。素数定理一致给 \((1-\lambda+o(1))Y/\log Y\)，因为 \(Y\ge p_2>x^{1/3}\)。两个素因子上的 Mertens 积分与原 (6.6) 相同。该积分具有简单的保守证书

\[
 I=\int_{1/8}^{1/3}\frac{\log(2-3t)}{t(1-t)}\,dt
 \le \frac56\log\frac83+\frac{20}3\log\frac{16}{21}+\frac{175}{128}<0.373.
\]

第一个不等式用 \(\log(1+u)\le u-u^2/2+u^3/3\)，其中 \(u=1-3t\in[0,5/8]\)。末项可用 \(\log(8/3)<0.981\)、\(\log(21/16)>0.2719\) 验证。对 \(u=(v-1)/(v+1)>0\)，用 \(\log v=2\sum_{j\ge0}u^{2j+1}/(2j+1)\)，前者取至 \(j=5\) 加余量上界 \(2u^{13}/(13(1-u^2))\)，后者用前三项下界。因 \(\log(3/2)>0.4\)，总权系数 \(\log3-\frac12\log6-\frac12 I\) 为正。平方项和素数幂项均为 \(o(U)\)。去掉素数幂并除以单个素数权上界 \(\log x\)，得到 \(\gg_{\lambda,d} x/\log^2x\) 个真实陈素数。

取 \(x=2X\)、\(\lambda=4/5\)、\(p\equiv11\pmod{30}\)。这里 \(p\) 和 \(p+2\) 的固定剩余类都与 30 互素。删去 \(p>2X-5\) 的至多三个值，令 \(n=p+5\)，得到 \(W_X\) 内模 30 余 16 的 \(\gg X/\log^2 X\) 个真实成功。每个真成功都有同一个左端点在两行，故自动属于 \(S_X\)。这些 \(n\) 对逆矩各贡献至多 \(1/2\)，其余项至多为 1。利用 \(|S_X|\le X/12+1\)，纸面上得到 \(M_X\le X/12-cX/\log^2 X\)，某个 \(c>0\) 和所有充分大的 \(X\) 成立。

Lean 版本复用本地已经核过的对数四次幂成功数下界，在同一个逆矩上给 \(M_X\le X/12-cX/(1+\log(3X+1))^4\)。固定 \(q=5\) 只能给每个成功目标一个见证。这类减项与第一个小节所需的多重性估计之间仍有差距。[Lean 的逆矩上界](ChenInverseMomentBoundary.lean)
