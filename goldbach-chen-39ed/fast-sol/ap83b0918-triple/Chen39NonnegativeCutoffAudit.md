# 39ed 普通素数投影核的非负平滑边界

取共同物理窗 \(I=(u_{\rm low},u_{\rm up}]\cap\mathbb Z\)，\(|I|=X/120+O(1)\)，分母上界 \(P\asymp(\log X)^{12}\)，记 \(L=\log P\)。对每一支分别取真素权 \(b(u)=w(5u+c)w(5u+c+6)\)，\(c=-8,-2\)。以下比较保留同一点的两枚真素和原窗口。

沿用平方自由权 \(R_p(u)=-1\) 若 \(p\mid u\)，否则 \(R_p(u)=1/(p-1)\)，并令 \(R_d=\prod_{p\mid d} R_p\)。记
\[
K_T^{(M)}(u)=\sum_{\substack{d\le T\\(d,M)=1}}\mu^2(d)R_d(u),\qquad
\widetilde K_T^{(M)}(u)=\frac{M}{\varphi(M)}1_{(u,M)=1}K_T^{(M)}(u),
\quad K_P=K_P^{(1)}.
\]
\(M\) 可以固定，也可以取 \(\prod_{p\le z}p\) 且 \(z=c_0L^{1/80}\)，\(c_0>0\) 固定。概率平均是 \(G_{\nu,P}^{(M)}=\int\widetilde K_{P^t}^{(M)}\,d\nu_P(t)\)，其中 \(\nu_P\) 是 \([0,1]\) 上的概率，允许依赖 \(P\)。分母的实际系数是 \(v_P(d)=\nu_P\{t:P^t\ge d\}\)。原中央带内共同角宽产生的时间核有界且为正，以下加权绝对上界保留该因子时只多一个绝对常数。[真素对加权上筛与原截断](Chen39CentralNegativeTail.md)

## 1. 三标域上的真实逐点式

记 \(E_3\) 为 \(u\) 恰有三个不同的素因子 \(p_i\le P\)，且均在 \([P^{13/25},P^{11/20}]\) 的条件。允许这些素因子有重数。置 \(x_i=\log p_i/L\)，\(q=p_1p_2p_3\)。在该域，两个不同标记的积都超过 \(P\)，且 \((u,M)=1\) 最终自动成立。令 \(A_b(Y)=\sum_{j\le Y,(j,b)=1}\mu^2(j)/\varphi(j)\)，\(A_b(Y)=0\) 若 \(Y<1\)。对每个 \(T\in[1,P]\) 有精确式
\[
K_T^{(M)}(u)=A_{Mq}(T)-\sum_{i=1}^3 A_{Mq}(T/p_i).
\tag{1}
\]
把分母拆成其整除 \(u\) 的素因子与其余素因子，前者取零标或一标，得到 (1)。

在固定轮上，\(A_{Mq}(Y)=\frac{\varphi(Mq)}{Mq}(\log Y)_++O_M(1)\) 对全部 \(Y>0\) 一致，因三个新标记只给有界局部因子。增长轮上也有足够的一致精度。沿用 \(A_b(Y)=c_b\log Y+C_b+O(Y^{-1/4}\prod_{p\mid b}(1+p^{-3/4}))\)，\(c_b=\varphi(b)/b\)。在该式的卷积证明中令 \(F_b(s)=\sum_d g_b(d)d^{-1-s}\)，其中 \(1*g_b=\mu^2(n)n1_{(n,b)=1}/\varphi(n)\)。Euler 因子给
\[
F_b(s)=F_1(s)\prod_{p\mid b}\left(1+\frac{p^{-s}}{p-1}\right)^{-1},
\qquad \frac{C_b}{c_b}=\gamma_{\!E}+F_1'(0)+\sum_{p\mid b}\frac{\log p}{p}.
\]
因此 \((M/\varphi(M))|C_{Mq}|\ll1+\log z\)。若 \(Y\ge\exp(L^{1/160})\)，余项在归一后仍 \(o(1)\)，因 \(\prod_{p\mid Mq}(1+p^{-3/4})\le\exp(O(z^{1/4}))\)。更小 \(Y\) 用 \(A_{Mq}(Y)\le A_1(Y)\ll1+(\log Y)_+\)。代回 (1)，并用 \(\prod_{i}(1-1/p_i)=1+O(P^{-13/25})\)，得到
\[
\frac{\widetilde K_{P^t}^{(M)}(u)}L=f_{\boldsymbol x}(t)+o(1),
\qquad f_{\boldsymbol x}(t)=t-\sum_{i=1}^{3}(t-x_i)_+.
\tag{2}
\]
误差对整个 \(E_3\) 和 \(0\le t\le1\) 一致。增长轮可取绝对核误差 \(O((1+\log L)L^{1/160})\)。原 \(K_P\) 直接用 \(M=1,t=1\)。故 \(K_P/L\) 在该域为 \(-[2-\sum_i x_i]+o(1)\)，括号在 \([7/20,11/25]\)。

## 2. 消负需要的移动幅度与实际代价

令 \(\mu_P=\int (1-t)\,d\nu_P(t)\)，记 \(s=\sum_i x_i\)。函数 \(f_{\boldsymbol x}\) 凹，\(f(0)=0\)、\(f(1)=s-2\)，而斜率最小为 \(-2\)。所以
\[
(2-s)\mu_P\le \int f_{\boldsymbol x}(t)\,d\nu_P(t)-f_{\boldsymbol x}(1)\le2\mu_P.
\tag{3}
\]
若概率支撑在 \([\max x_i,1]\)，则右端等号。此时每个三标点的归一负量从 \(2-s\) 降为 \((2-s-2\mu_P)_+\)，计入 (2) 的 \(o(1)\) 误差。一般分布要在指定三标点上达到非负，仍须 \(2\int t\,d\nu_P\le s+o(1)\)，因为 \(f_{\boldsymbol x}(t)\le s-2t\)。对任一三标点这要求 \(\mu_P\ge7/40-o(1)\)。若要求在整个三标域非负，则靠近三个下沿 \(x_i=13/25\) 的点要求 \(\liminf\mu_P\ge11/50\)。固定 \(t=77/100\) 给该域处处正的主项，最小为 \(1/50\)，且相对硬核每个点都移动 \((23/50+o(1))L\)。

设 \(W_3(X)=\sum_{u\in I\cap E_3}b(u)\)。若一个核 \(G\) 在实际素对的三标点上非负，则有直接的真实权下界
\[
\sum_{u\in I} b(u)|K_P(u)-G(u)|\ge(7/20-o(1))L W_3(X).
\tag{4}
\]
式 (3) 也直接乘以真实 \(b(u)\) 给三标域上的改变量，因此固定 \(t=77/100\) 在这一域的真实加权绝对代价是 \((23/50+o(1))L W_3(X)\)。对任何 \(\mu_P=o(1)\) 的概率平均，每个三标点仍为负，保留至少 \((7/20-o(1))L\) 的负量。上轮允许的所有短概率平均都在此范围。

在 CRT 模型中，记 \(\mathbb P_*\) 为各素数上独立均匀选两条对手式允许类的概率。对 \(p\ge7\) 有 \(\mathbb P_*(p\mid u)=\omega_p=1/(p-2)\)；\(2,3,5\) 处依次为 \(0,1/2,1/5\)。由 Mertens，
\[
\mathbb P_*(E_3)=\prod_{p\le P}(1-\omega_p)
 \sum_{P^{13/25}\le p_1<p_2<p_3\le P^{11/20}}
   \prod_{i=1}^3\frac{\omega_{p_i}}{1-\omega_{p_i}}\asymp L^{-1}.
\tag{5}
\]
三元组因子趋于 \((\log(55/52))^3/6>0\)。同式适用于任意固定的下沿附近三个标记。式 (4) 在此模型中给非负化的 \(L^1\) 代价 \(\gg1\)，对应 \(X\) 归一尺度；现有真素对上筛只给 \(W_3=O(X/L)\)。若真实 \(W_3\gg X/L\)，式 (4) 同样给真实代价 \(\gg X\)。这里的下界前提仍缺。

模型中也可精确计算这一片的量。置 \(\mathcal B=[13/25,11/20]^3\)，\(d\varpi=dx_1dx_2dx_3/(x_1x_2x_3)\)，以及
\[
C_*=\frac32e^{-\gamma_{\!E}}\prod_{p\ge7}\left(1-\frac{2}{(p-1)(p-2)}\right)
=\lim_{P\to\infty}L\prod_{p\le P}(1-\omega_p)>0.
\]
若 \(\nu_P\) 弱收敛到 \(\nu\)，令 \(g_{\nu}(\boldsymbol x)=\int f_{\boldsymbol x}\,d\nu\)。在三标域上，模型中的变更代价与软核剩余负量分别趋于
\[
\frac{C_*}{6}\int_{\mathcal B}\left[g_\nu(\boldsymbol x)-(s-2)\right]d\varpi,
\qquad \frac{C_*}{6}\int_{\mathcal B}(g_\nu(\boldsymbol x))_-d\varpi.
\]
由 (5) 对三枚素数作三维 Mertens 样本和，单变量的极限权为 \(dx/x\)，重复标记总权趋零，按无序三元组除以 \(3!\)。\(\int f_{\boldsymbol x}\,d\nu_P\) 对 \(\boldsymbol x\in\mathcal B\) 一致收敛，因为 \(f_{\boldsymbol x}\) 对各 \(x_i\) 一致 Lipschitz。若 \(\nu\) 支撑在 \([11/20,1]\)，差即为常数 \(2\mu\)，负量损失在被积式中精确为 \(\min(2-s,2\mu)\)，其中 \(\mu=\int(1-t)d\nu\)。

允许任意非负函数作比较时，最小真实代价恰为 \(\sum_I b(u)(K_P(u))_-\)，由逐点取 \(G=(K_P)_+\) 达成。因此对任意非负替换可支付 \(o(X)\) 的问题，等价于真实总负部 \(o(X)\)。若要求替换属于概率截断平均，式 (4) 仍为必要条件。作为相反方向的实际充分条件，若某个尺度上真素对总权 \(\sum_I b=o(X/L)\)，则 Cauchy–Schwarz 与已有 \(\sum_I bK_P^2\ll XL\) 使常数核 \(K_1=1\) 的真实代价为 \(o(X)\)。

## 3. 局部可容整数上的非负平均必压低全部幂尺度

记 \(\mathcal D_P\) 为两条对手式均没有 \(p\le P\) 素因子的整数集合，\(V_2(P)\asymp L^{-2}\) 是其局部允许密度。对 \(S_P(u)=\{p\le P:p\mid u\}\) 的任意实函数 \(F\)，\(|F|\le P^A\)，有
\[
\sum_{u\in I\cap\mathcal D_P}F(S_P(u))
=|I|V_2(P)\mathbb E_*F+O_A(X^{1-10^{-6}}).
\tag{6}
\]
这里等式只对局部可容整数。证明沿用原加权上筛的小素数部分，并同时取偶深度 \(2k\) 和奇深度 \(2k+1\) 的容斥。取 \(k=\lfloor(\log X)/(1000L)\rfloor\)。对一个 \(|S|\le k\) 的模式，固定 \(d_S=\prod_{p\in S}p\) 整除 \(u\)；若某个 \(p\in S\) 禁止零类，该模式空。对剩余素数同时排除两式和 \(u\) 的根。上下权在模型中的差至多 \((\sum_{p\le P}3/p)^{2k+1}/((2k+1)!d_S)\)，按 \(S\) 求和有幂节约，因为 \(\sum_S1/d_S\ll L\)。两个容斥的支撑均 \(\le P^{2k+1}\le X^{1/500}P\)。每模式的周期计数余项至多 \(O(d_S (X^{1/500}P)^2)\)，求和至多 \(X^{1/1000}\) 个模式，再乘 \(P^A\)，仍小于 \(X^{1/10}\)。模式 \(|S|>k\) 在真实整数和在独立模型上均用 \(k\) 个素因子的倒数阶乘尾支付。这里可以逐模式将误差取绝对值后再乘任意符号的 \(F\)。式 (5)–(6) 特别给 \(\#(I\cap\mathcal D_P\cap E_3)\asymp X/L^3\)，故局部模型的短平均负值确实出现在原窗整数中。[两支同时保留的小素数模式](Chen39CentralNegativeTail.md#2-对任意低素数整除模式的加权上筛)

若 \(G_{\nu,P}^{(M)}\) 对每个充分大 \(X\) 在 \(I\cap\mathcal D_P\) 逐点非负，则
\[
\nu_P\Longrightarrow\delta_0\qquad(P\to\infty).
\tag{7}
\]
证法是取任意弱收敛子列。如果极限 \(\nu\) 的支撑上沿 \(t_0>0\)，在 \((t_0/2,t_0)\) 取无原子的 \(x\)，令 \(\tau=\nu([x,1])>0\)。取足够多但固定的 \(k_0\) 个不同素数 \(p_i\asymp P^x\)，例如逐个用 Bertrand 的不交双倍区间，它们最终不整除轮模。对 \(\mathcal C=\{(u,M)=1,\ p_i\mid u\text{ 对所有 }i\}\) 条件化。记 \(m_p=\mathbb E_* R_p\)，平方自由地乘法延拓。条件均值满足
\[
\mathbb E_*\left[\int K_{P^t}^{(M)}(u)\,d\nu_P(t)\ \\middle|\ \mathcal C\right]
=\sum_{(d,M\prod_i p_i)=1}m(d)
       \sum_{J\subseteq\{1,\ldots,k_0\}}(-1)^{|J|}
          v_P(d\prod_{i\in J}p_i).
\tag{8}
\]
外和取平方自由 \(d\)，函数 \(v_P\) 在 \(P\) 以上为零。若轮在增长，\(\sum_{d>1,(d,M)=1}|m(d)|=O(1/z)\)，因为 \(m_p=O(p^{-2})\)；故 (8) 中 \(d=1\) 以外合计为 \(o(1)\)。\(d=1\) 项趋于 \(1-k_0\tau\)，因单标趋于 \(\tau\)，至少双标的指数大于 \(t_0\)，所以权趋于零。固定轮也一样得到负条件均值。此时空标项最多 \(\sum_{(d,M)=1}|m(d)|<\infty\)，单标的极限是 \(\tau\sum_{(d,M)=1}m(d)>0\)，多标趋零。取 \(k_0\) 足够大。绝对收敛给逐项极限，且 \(\sum m(d)=\prod_{p\nmid M}(1+m_p)>0\)。

条件 \(\mathcal C\) 的模型概率至少为 \(P^{-O(k_0)}\)，因各 \(p_i\asymp P^x\)，并且轮内不整除条件只损失 \(1/\log(2z)\) 或一个常数。将 (6) 用于 (8) 的带条件核，幂次误差小于负主项，故原窗至少有一个 \(\mathcal D_P\) 整数在轮内未被排除且给负核，矛盾。这证明 (7)。所以在所有局部可容整数上的全局非负性迫使对每个固定 \(\epsilon>0\)，截止 \(T\ge P^\epsilon\) 的概率趋零。该结论是关于正的截断混合权及其覆盖的整数域。

## 4. 实际可转移的软化区间还能扩大

对每个固定 \(0<\gamma<\delta_F/(1+\delta_F)\)，其中 \(\delta_F=1-(1+\log\log2)/\log2\)，可将 \(K_P^{(M)}\) 替换为 \(1\le a\le\exp(L^\gamma)\) 内 \(K_{P/a}^{(M)}\) 的任意概率平均，真素对加权绝对误差为 \(o(X)\)。固定轮与上面的增长轮均可用，并可同轮内分母合并。这个范围仍有 \(\log a=o(L)\)，故三标域的负主项由 (2) 保留。

具体取 \(s>1\) 固定，\(\vartheta=1-1/s\)，再令 \(\rho=\vartheta\delta_F/(1+\vartheta\delta_F)>\max(\gamma,1/80)\)。记 \(B=\exp(L^\rho)\)，近除数域为 \((P/B^3,P]\)。Ford 主定理在 \(2y\le z\le y^2\) 的式子给该域在通常独立整除模型中的概率 \(\ll u^{\delta_F}(\log(2/u))^{-3/2}\)，其中 \(y=P/B^3,z=P\)，\(u=\log(z/y)/\log y\asymp L^{\rho-1}\)。这里 \(y,z\) 固定在每个 \(P\)，把计数上沿送到无穷取自然密度。独立模型只需平方自由除数，普通整数含任意除数可作上界。两局部概率模型的密度比有任意固定 \(L^s\) 矩，因为大素数处两 Bernoulli 参数差 \(O(p^{-2})\)，二阶余项给每个因子 \(1+O_s(p^{-3})\)。经 Hölder，CRT 模型概率 \(\ll L^{-\vartheta\delta_F(1-\rho)}=L^{-\rho}\)。[Ford 主定理第 1(v)](https://arxiv.org/pdf/math/0401223#page=5)

在目标分母带上，CRT 二次矩 \(O(1+\log a)=O(L^\gamma)\)。无额外 \(r\le B,r\nmid M\) 的概率至多 \(O(\log(2z)/L^\rho)\)，故这部分与 Ford 部分经一次 Cauchy–Schwarz 都为 \(O(L^{-(\rho-\gamma)/2}\sqrt{\log(2z)})\)。良好部分用原两重差，误差 \(\ll\exp(O(z^{1/4}))(aB/B^3)^{1/4}\) 仍指数小。转移到真素对时，用统一的非负模式上筛。对于增长轮，轮内 \(e\mid M\) 的归并将 \(\gamma\) 换为 \(\max(\gamma,1/80)\)，并独立多付 \(\prod_{p\le z}(1+\mathbb E_*|R_p|)\ll(\log(2z))^2\)。对所有 \(e\) 的绝对差之和点态 \(\le P\tau(M)\le P^2\)，故整个上筛仅调用一次。上述仍为 \(o(X)\)。例如 \(\gamma=1/16,\rho=1/15,s=6\) 时，Ford 项所需不等式是 \(\delta_F>3/35\)，严格成立，可保守给 \(O(XL^{-1/500})\)。[原硬顶带与真实加权上界](Chen39CentralNegativeTail.md#3-硬分母顶部的二次矩)

## 5. 有限真素对上的算术核查

独立取分母测试值 \(P=1000\)，原窗尺度取 \(X=642799320\)。B 支有
\[
u=110827469=37\cdot41\cdot43\cdot1699\in(107133221,112489881],
\quad (5u-2,5u+4)=(554137343,554137349).
\]
四个因子与两枚差六数均经完整试除判素。\(37,41,43\) 用整数幂比较验证在 \([P^{13/25},P^{11/20}]\) 内，第四因子大于 \(P\)。对每个整数截断 \(333\le T\le1000\)，精确有理数求和均给 \(K_T<-1\) 和 \(K_T^{(30)}<-1\)。这个有限算术核查中 \(P\) 可独立选择，前面渐近结论用的是实际 \(P\asymp(\log X)^{12}\)。

```javascript
const u = 110827469, P = 1000;
function prime(n) {
  if (n < 2) return false;
  for (let d = 2; d * d <= n; d++) if (n % d === 0) return false;
  return true;
}
function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a < 0n ? -a : a;
}
const primes = Array.from({length: P - 1}, (_, i) => i + 2).filter(prime);
if (![37, 41, 43, 1699, 5*u-2, 5*u+4].every(prime)) throw Error('primality');
for (const p of [37n, 41n, 43n]) {
  if (p**25n < 1000n**13n || p**20n > 1000n**11n) throw Error('factor band');
}
for (const wheel of [1n, 30n]) {
  let n = 0n, d = 1n;
  for (let k = 1; k <= P; k++) {
    if (gcd(BigInt(k), wheel) === 1n) {
      let j = k, a = 1n, b = 1n;
      for (const p of primes) {
        if (p > j) break;
        if (j % p !== 0) continue;
        j /= p;
        if (j % p === 0) { a = 0n; break; }
        if (u % p === 0) a = -a;
        else b *= BigInt(p - 1);
      }
      n = n*b + a*d;
      d *= b;
      const g = gcd(n, d);
      n /= g;
      d /= g;
    }
    if (k >= 333 && n >= -d) throw Error('kernel sign');
  }
}
```

本稿给纸面估计与上述有限算术核查。真实素对上是否存在非负的 \(o(X)\) 替换，仍取决于该实际权在负域的质量。局部可容整数和 CRT 模型的否定结论均已分别量化。
