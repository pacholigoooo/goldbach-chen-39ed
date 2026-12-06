# 单素模判定在完整整数轴上误收多少合数

记 \(L=\log X,\ A(m)=3H(3m^2)\)，并令 \(N_s(X)\) 计 \(X\le m\le2X,\ m\equiv5\bmod6\) 中为合数而 \(A(m)\equiv m+2\bmod s\) 的整数。这里没有任何伴随、粗度或平方自由假设。所有结论可在原同点权 \(0\le w_n(q)\le1\) 上分别用于 \(q,q+6\)，因只要求至少一个轴误收。[线性同余、原实际库的更细误差及固定模 5 的真实正余量](HeckeOnePrimeModulus.md)

## 小模的无条件一致上界

存在绝对 \(c,C>0\)，使每个 \(5\le s\le\exp(c\sqrt L)\) 的素数满足
\[
                             N_s(X)\le C X/s.                                  \tag{1}
\]
特别对任一 \(s\asymp L^6\log L\) 即为 \(o(X/L^6)\)。大模和小模的两条估计都可对 \(m\le2X\) 作同量级求和。对于 (1)，把 \(m\le\sqrt X\) 平凡扣掉，余下二倍尺度上略缩所用绝对 \(c\)，便可逐段求和。

取 \(y=\exp(\sqrt L)\)。若最大素因子 \(r\le y\) 或 \(r>y,\ r^2\mid m\)，按初等 Rankin 与平方倍数界，合计 \(O(Xe^{-c_1\sqrt L})\)。其余 \(m=vr,\ v>1,\ (v,r)=1,\ P^+(v)\le r,\ r>y\)。在 \(v\in[V,2V)\) 中令 \(R=2X/V\)，则 \(r\le R,\ P^+(v)\le R,\ R\ge y\)。

对唯一根的非退化式 \((A(v)-v)r\equiv2-c_r A(v)\bmod s,\ c_r=0,2\)，固定 \(v\) 后两类 \(r\) 各至多 \(O(R/(s\log R))\) 个。这里用 Brun–Titchmarsh，因 \(s\le y^{1/3}\)；零余类只有 \(r=s\)，已被 \(r>y\) 排除。退化时 \(v\equiv1\bmod s\)，用 \(O(R/\log R)\) 个真素 \(r\) 上盖。两种情形现在都用 \(v\) 的光滑性再结算。[Brun–Titchmarsh 原大筛界](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=6)

当 \(V\ge s^2\) 时，\(R\)-光滑的 \(v\in[V,2V)\) 在全区间及指定的 \(1\bmod s\) 类的个数，分别至多
\[
             C V e^{-\log V/\log R},\qquad
             C (V/s) e^{-\log V/\log R}.                                      \tag{2}
\]
为证 (2)，取非负乘性 \(f\)。对 \(p\le R,\ p^j\le 2X\) 取 \(f(p^j)=p^{j/\log R}\)，其余素幂取 1。在所计的光滑 \(v\) 上 \(f(v)=v^{1/\log R}\)，且全族满足 \(f(p^j)\le e^j,\ f(n)\ll_\epsilon n^\epsilon\)，隐常数一致。后者可将 \(p\ge e^{1/\epsilon}\) 用 \(e^j\le p^{\epsilon j}\) 处理；其余有限素数上 \(f(p^j)\le\exp(C\sqrt{\log(p^j)})\)，因 \(R\ge y,\ p^j\le 2X\)。又
\[
 \sum_{p\le 2V}\frac{f(p)-1}{p}
 \ll\frac1{\log R}\sum_{p\le R}\frac{\log p}{p}\ll1.
\]
Shiu 定理在进程长 \(V\)、模 \(1\) 或 \(s\ll V^{1/2}\) 上给 \(\sum f(v)\ll V\) 或 \(O(V/s)\)，证明 (2)。[Shiu 的乘性函数进程定理](https://doi.org/10.1515/CRLL.1980.313.161) · [定理的函数族条件](https://www.pollack-math.net/brunmultiplicative4.pdf#page=1)

于是每个大 \(V\) 段在两种情形下都至多花 \(C(X/s)e^{-\log V/\log R}/\log R\)。这些二倍段的系数和 \(O(1)\)：置 \(t=\log V,\ L'=\log(2X)\)，对应积分变换 \(z=t/(L'-t)\) 后为 \(\int_0^\infty e^{-z}(1+z)^{-1}dz\)；被积函数随 \(t\) 递减。若 \(v<2s^2\)，则 \(\log(2X/v)\asymp L\)。非退化的 \(\sum 1/v\ll\log(2s)\)，退化的 \(\sum_{v>1,v=1(s)}1/v\ll\log(2s)/s\)。贡献均为 \(O(X\log(2s)/(sL))\)，此处去掉 \(v=1\) 不能省。再取 \(c<c_1\) 吸收起初的光滑与平方整数，得 (1)。

## 所有大模的幂次上界

对任一素 \(s\ge5\)，有
\[
  N_s(X)\ll \big(X/\sqrt s+X^{11/15}\big)\log(2X).
                                                                                \tag{3}
\]
完全初等的版本把 \(11/15\) 换成 \(3/4\)。取 \(s\ge X^\beta\) 的任一素，\(\beta>0\) 固定，(3) 即为全整数的幂次稀疏界。式 (1)、(3) 都可与初等的 \(N_s(X)\ll XL/s+Xe^{-c_1\sqrt L}\) 取较小者。

若 \(m\) 有一个完整素幂 \(r^e>X^{2/3}\) 且 \(e\ge2\)，包括这样的全部整数至多 \(X^{2/3+o(1)}\)。确实对 \(r^e\le2X\) 用 \(2X/r^e\) 上盖倍数数。\(e=2\) 的尾部为 \(O(X^{2/3})\)，\(e\ge3\) 依 \(e\le C L\) 用 \(O(X^{1/3+2/(3e)})\) 或直接整数幂倒数尾合并。若一枚真素 \(r>X^{2/3}\) 刚好一次，则 \(v=m/r\le2 X^{1/3}\)。唯一根进程数 \(O(X/(v s)+1)\)，退化须 \(v\equiv1\bmod s,\ v>1\)，总得 \(O(XL/s+X^{1/3})\)。

其余 \(m\) 可用完整素幂组成两个互素因子 \(u,v\)，二者均在 \([cX^{1/3},C X^{2/3}]\)。若有一簇在此带取该簇即可，否则逐簇相乘到首次达到 \(X^{1/3}\)。此时 (2) 式的单枚公式换为 \(A(u)A(v)-uv\equiv2\bmod s\)。在模 \(s\) 的仿射平面中，这是点 \((u,A(u))\) 位于直线
\[
                         -v x+A(v)y=2 .
\]
零系数对不能成立，直接略掉。在长度至多 \(s\) 的 \(u,v\) 段中，分别没有重复的点与线：点读第一坐标，线的右端是同一个非零数 2，所以其两个系数也唯一。固定二倍尺度 \(U\le V,\ UV\asymp X\)，可以对全部候选 \(u,v\) 计关联，上盖原来的互素分解。若需把 \(u,v\) 的分工互换，公式对称。

任意 \(M\) 点、\(N\) 条不同直线的关联数 \(I\le N+M\sqrt N\)，因为每对不同点至多同在线上一次，再对每条线上的点数用 Cauchy。将两个整数段按长度 \(s\) 分块。若 \(s\le U\)，该界给 \(O(UV/\sqrt s)\)；若 \(U<s\le V\)，给 \(O(V+UV/\sqrt s)\)；若 \(V<s\)，给 \(O(V+U\sqrt V)\ll X^{3/4}\)。相容的二倍尺度对只有 \(O(L)\) 个，这证明初等版本。

对 \(V<s\) 一种情况，可以用 Stevens–de Zeeuw 定理 3。把缺去的点、线补至 \(M\asymp U,\ N\asymp V\)，数目至多 \(s\)；亦可将常倍长的端点段切成固定份。若 \(N\ge M^{8/7}\)，初等界中 \(M\sqrt N\le (MN)^{11/15}\)，而 \(N\ll X^{2/3}\)。其余 \(M^{7/8}<N<M^{8/7}\)，且 \(M^{-2}N^{13}\ll s^{15}\)，因为 \(N\le s\)。定理给 \(I\ll(MN)^{11/15}\)，得 (3)。[Stevens–de Zeeuw 定理 3](https://arxiv.org/pdf/1609.06284#page=2)

在 \(s\) 很大时，若 \(s\mid A(m)-m-2>0\)，可能的正缺陷值只有 \(O(X(1+\log\log X)^2/s)\) 个。每个非常规纤维至多 \(X^{3/5+o(1)}\)。对常规 \(m=ar\)，\(a\) 全分裂而 \(r\) 为惰性素；此时 \(a>1,\ a\equiv1\bmod s\)，其总数 \(O(XL/s)\)。因此还可用 \(N_s(X)\ll X^{8/5+o(1)}/s\)。当 \(s>\max_{m\le2X}(A(m)-m-2)\)，误收为空。[缺陷纤维分类及有限逐支复核](HeckeUnrestrictedFibers.md)

这些上界能支配任意目标所用的同点权，或直接作为一个与目标无关的稀疏坏右端集，从预置右库中整批扣去。要恢复冻结结论，还需在扣除后对幂次例外外的目标证出正量。
